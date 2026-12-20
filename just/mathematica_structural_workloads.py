"""Wolfram Language translations of structural benchmark programs.

These are explicit algorithms where the kernel has no equivalent builtin.
Only the requested operation is timed; input construction and checking are
outside the measured region, as in the Verin programs.
"""

import re

from mathematica_local_data import load


# A structural CSE returning {expression with temporaries, definitions}.
# Smaller terms are considered first, so every definition may depend only
# on earlier bindings. No assignment to a fresh symbol escapes the call.
LIFT = (
    "lift[z_] := Module[{body=z, forward={}, defs={}, candidates, candidate, tmp}, "
    "candidates=SortBy[First /@ Select[Tally[Cases[z, q_ /; !AtomQ[q] && Head[q]=!=List, "
    "{0,Infinity}]], Last[#]>1 &], LeafCount]; "
    "Do[candidate=Fold[ReplaceAll, term, forward]; "
    "If[Count[body, _?(SameQ[#, candidate]&), {0,Infinity}]<2, Continue[]]; "
    "tmp=Unique[\"temp\"]; AppendTo[forward,candidate->tmp]; AppendTo[defs,tmp->candidate]; "
    "body=body /. Last[forward], {term, candidates}]; {body,defs}]; "
)

BABY = "f = (Sin[x1/x2]+x1/x2-Exp[x2])*(x1/x2-Exp[x2]); vs = {x1,x2}; "
LIGHTHOUSE = ("vs = {nu,gamma,omega,t}; p = Tan[omega*t]; "
              "f = {{nu*p/(gamma-p)},{nu*gamma*p/(gamma-p)}}; ")
BABY_JACOBIAN = "Table[{D[f,v]}, {v,vs}]"
LIGHTHOUSE_JACOBIAN = "Table[D[row[[1]],v], {row,f},{v,vs}]"


def calculus(name, item):
    if name == "griewank_baby":
        return item(BABY, BABY_JACOBIAN, "structural_values")
    if name == "griewank_lighthouse":
        return item(LIGHTHOUSE, LIGHTHOUSE_JACOBIAN, "structural_values")
    return None


def repeated(name, item):
    if match := re.fullmatch(r"alternating_(\d+)_(\d+)", name):
        count, terms = match.groups()
        setup = (f'vs = Array[Symbol["x"<>ToString[#-1]]&, {terms}]; '
                 f'f = Table[Sum[(-1)^(i+j) vs[[j+1]], {{j,0,{int(terms)-1}}}], {{i,0,{int(count)-1}}}]; ')
    else:
        sample, _, mode = name.partition("_")
        if sample == "baby":
            setup, jacobian = BABY, BABY_JACOBIAN
        elif sample == "lighthouse":
            setup, jacobian = LIGHTHOUSE, LIGHTHOUSE_JACOBIAN
        else:
            return None
        if mode == "jacobian":
            setup += f"f = {jacobian}; "
        elif mode == "combined":
            setup += f"f = {{f,{jacobian}}}; "
        elif mode != "example":
            return None
    return item(setup + LIFT, "lift[f]", "lifted_values",
                "Wolfram Language structural CSE; expand both sets of bindings to check the input")


# This is the published forcing-vector formula, also used to generate the
# redistributable inputs in the Rust programs. No fixture data is copied.
FORCING = (
    'qq=Array[Symbol["q"<>ToString[#-1]][t]&,6]; '
    'uu=Array[Symbol["u"<>ToString[#-1]][t]&,6]; '
    'ls=Array[Symbol["l"<>ToString[#-1]]&,5]; ms=Array[Symbol["m"<>ToString[#]]&,5]; '
    'vs=Array[Symbol["x"<>ToString[#-1]]&,12]; ps=Join[qq,uu]; '
    'f=List /@ Prepend[Table[Total[Table[-g*ls[[k]]*Cos[qq[[k+1]]]*ms[[j]],{j,k,5}]] + '
    'Total[Flatten[Table[If[i==k,{},Table[ls[[i]]*ls[[k]]*ms[[j]]*uu[[i+1]]^2*'
    '(Sin[qq[[i+1]]]*Cos[qq[[k+1]]]-Sin[qq[[k+1]]]*Cos[qq[[i+1]]]),{j,Max[i,k],5}]],'
    '{i,1,5}]]], {k,1,5}], Total[Flatten[Table[ls[[i]]*uu[[i+1]]^2*Cos[qq[[i+1]]]*ms[[j]], '
    '{i,1,5},{j,i,5}]]]]; '
    'rules=Thread[ps->vs]; '
)


def large_expressions(name, item):
    if name == "jacobian_with_respect_to_symbols":
        source = load("benchmarks/eom.txt", coordinates=True)
        return item(f'f = {source}; vs = Array[Symbol["x"<>ToString[#-1]]&,12]; ',
                    "Table[D[row[[1]],v], {row,f},{v,vs}]", "structural_values")
    setup = FORCING
    if name == "substitution":
        return item(setup, "f /. rules", "structural_values")
    if name in ("jacobian_with_respect_to_functions", "manual_jacobian_with_respect_to_functions"):
        body = "Table[D[row[[1]],v], {row,f},{v,ps}]"
        if name.startswith("manual"):
            body = f"Flatten[{body}]"
        return item(setup, body, "structural_values", "the twelve dependent calls are differentiation coordinates")
    if name == "lift_long_sum":
        return item(setup + "f = Total[Flatten[f /. rules]]; " + LIFT, "lift[f]", "lifted_values",
                    "Wolfram Language structural CSE, not a compiled function")
    if name in ("free_symbols_of_cube", "operation_count_of_cube"):
        setup += "f = Expand[First[Flatten[f /. rules]]^3]; "
        if name == "free_symbols_of_cube":
            return item(setup, "DeleteDuplicates[Cases[f, _Symbol, {0,Infinity}]]", "symbol_set")
        return item(setup, "Total[Cases[f, z_ /; !AtomQ[z] :> "
                    "If[MemberQ[{Plus,Times},Head[z]],Length[z]-1,1], {0,Infinity}]]", "verin",
                    "counts tree operations, not the number of leaves")
    return None


def gait(name, item):
    if name != "gait_jacobian":
        return None
    source = load("slow_benchmarks/core/artifacts/dis_eom.txt")
    variables = load("slow_benchmarks/core/artifacts/partials.txt")
    # `vs` is a physical constant in the gait data, not the list of coordinates.
    return item(f"gaitCoordinates = {variables}; f = {source}; ",
                "Table[D[row[[1]],v], {row,f},{v,gaitCoordinates}]",
                "gait_fingerprint", "Gait2D with real coordinates; exact fingerprints on both contact sides")
