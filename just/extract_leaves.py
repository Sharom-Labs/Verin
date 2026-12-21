"""Partition the linked Aeneas output without changing its Lean definitions."""

import hashlib
import re
from dataclasses import dataclass


# This handles Aeneas' generated layout, not arbitrary hand-written Lean.
COMPONENT = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)"
IDENT = rf"{COMPONENT}(?:\.{COMPONENT})*"
DECLARATION = re.compile(
    rf"(?m)^(?:@\[[^\n]*\] )?(?:def|axiom|inductive|structure|impl_def|abbrev|theorem)"
    rf"\s+({IDENT})(?=\s|:|\()"
)
TOKEN = re.compile(rf'/-|--[^\n]*|"(?:\\.|[^"\\])*"|{IDENT}')
DELIMITER = re.compile(r"/-|-/")
BOUNDARY = re.compile(r"(?m)^/-- |^mutual$|^end$")
NAMESPACE = re.compile(rf"(?m)^namespace ({IDENT})\n\n")


def identifiers(text):
    """Names in code only; doc strings and nested block comments have no edges."""
    pos = 0
    while match := TOKEN.search(text, pos):
        token = match[0]
        pos = match.end()
        if token == '/-':
            depth = 1
            for delimiter in DELIMITER.finditer(text, pos):
                depth += 1 if delimiter[0] == '/-' else -1
                if depth == 0:
                    pos = delimiter.end()
                    break
            else:
                raise ValueError('unterminated block comment in extracted Lean')
        elif not token.startswith(('"', '--')):
            yield token


@dataclass(frozen=True)
class Unit:
    names: tuple[str, ...]
    text: str


def units(text):
    """Decompose the Aeneas namespace, retaining mutual groups as one unit."""
    opening = NAMESPACE.search(text)
    if opening is None:
        raise ValueError('expected a generated Lean namespace')
    namespace = opening[1]
    closing = f'end {namespace}\n'
    if not text.endswith(closing):
        raise ValueError(f'expected {closing.strip()} at the end of the model')
    body = text[opening.end():-len(closing)]
    starts = []
    mutual = False
    for match in BOUNDARY.finditer(body):
        if match[0] == 'mutual':
            if mutual:
                raise ValueError('nested mutual group in extracted Lean')
            mutual = True
            starts.append(match.start())
        elif match[0] == 'end':
            if not mutual:
                raise ValueError('unexpected end in extracted Lean')
            mutual = False
        elif not mutual:
            starts.append(match.start())
    if mutual or (body and (not starts or starts[0] != 0)):
        raise ValueError('expected a sequence of generated Lean declarations')
    blocks = []
    names = set()
    for start, stop in zip(starts, [*starts[1:], len(body)]):
        block = body[start:stop]
        declared = tuple(DECLARATION.findall(block))
        if not declared or (len(declared) != 1 and not block.startswith('mutual\n')):
            raise ValueError(f'unexpected declaration block: {block.splitlines()[0]}')
        for name in declared:
            if name in names:
                raise ValueError(f'duplicate generated declaration {name}')
            names.add(name)
        blocks.append(Unit(declared, block))
    return text[:opening.end()], namespace, blocks, closing


def module(path):
    return '.'.join(path.relative_to('lean').with_suffix('').parts)


def leaf_name(namespace, block):
    name = block.names[0]
    readable = re.sub('[^a-zA-Z0-9_]', '_', name.rsplit('.', 1)[-1])[:48]
    # Fully qualified names distinguish overloads and case-folding filesystems.
    suffix = hashlib.sha256(f'{namespace}.{name}'.encode()).hexdigest()[:16]
    return f'Fn_{readable}_{suffix}.lean'


def insert_imports(header, imports):
    if not imports:
        return header
    existing = set(re.findall(r'(?m)^(?:public )?import (\S+)$', header))
    text = ''.join(f'public import {name}\n' for name in sorted(imports - existing))
    return header.replace('module\n', 'module\n' + text, 1)


def resolve(text, namespace, owners):
    found = set()
    if not owners:
        return found
    for name in identifiers(text):
        # Projections and generated helper suffixes can extend a declaration.
        while name:
            canonical = name.removeprefix('_root_.')
            owner = owners.get(f'{namespace}.{canonical}', owners.get(canonical))
            if owner is not None:
                found.add(owner)
                break
            name, _, _ = name.rpartition('.')
    return found


def partition(root, output, manifest, external, text):
    """Old declarations keep their module; independent new ones get named leaves.

    A newly generated prerequisite of the existing core must stay in it:
    the core cannot import a leaf that imports the core. The same is true
    for a new member of an existing mutual group. No unrelated leaf is
    added to those imports. All module edges follow Aeneas' code order.
    """
    header, namespace, blocks, closing = units(text)
    core_names = set((root / manifest).read_text(encoding='utf-8').splitlines())
    core = {i for i, block in enumerate(blocks) if core_names.intersection(block.names)}
    local = {f'{namespace}.{name}': i for i, block in enumerate(blocks) for name in block.names}
    deps = [resolve(block.text, namespace, local) - {i} for i, block in enumerate(blocks)]
    todo = list(core)
    while todo:
        i = todo.pop()
        for dep in deps[i] - core:
            core.add(dep)
            todo.append(dep)

    external_owners = {}
    for path in external:
        _, owner_namespace, declarations, _ = units((root / path).read_text(encoding='utf-8'))
        for block in declarations:
            for name in block.names:
                external_owners[f'{owner_namespace}.{name}'] = module(path)
    core_text = ''.join(block.text for i, block in enumerate(blocks) if i in core)
    outputs = {output: insert_imports(header, resolve(core_text, namespace, external_owners))
               + core_text + closing}
    leaves = {i: output.parent / 'Leaves' / leaf_name(namespace, block)
              for i, block in enumerate(blocks) if i not in core}
    for i, path in leaves.items():
        block = blocks[i]
        imports = {module(output), *(module(leaves[dep]) for dep in deps[i] if dep in leaves)}
        imports |= resolve(block.text, namespace, external_owners)
        outputs[path] = insert_imports(header, imports) + block.text + closing
    return outputs


def publish(root, expected, existing_leaves, *, check):
    """Compare both contents and inventory, or update only the files that changed."""
    stale = sorted(set(existing_leaves) - expected.keys())
    expected_bytes = {path: text.encode('utf-8') for path, text in expected.items()}
    changed = [path for path, data in expected_bytes.items()
               if not (root / path).is_file() or (root / path).read_bytes() != data]
    if check:
        return [*changed, *stale]
    for path in changed:
        target = root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(expected_bytes[path])
    for path in stale:
        (root / path).unlink()
    return []
