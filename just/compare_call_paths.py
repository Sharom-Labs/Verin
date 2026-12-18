import ctypes, statistics, sys, os
CALLS, ROUNDS = 20000, 15
libc = ctypes.CDLL(None); buf = ctypes.create_string_buffer(512); pid = ctypes.c_int(os.getpid())
def ins():
    libc.proc_pid_rusage(pid, 4, buf); return int.from_bytes(buf.raw[248:256], "little")
def measure(stmt, names):
    code = compile(f"for _ in range({CALLS}):\n    {stmt}\n", "<m>", "exec")
    exec(compile(f"for _ in range(2000):\n    {stmt}\n", "<w>", "exec"), names)
    s = []
    for _ in range(ROUNDS):
        a = ins(); exec(code, names); s.append((ins() - a) / CALLS)
    return statistics.median(s)
lib = sys.argv[1]
if lib == "verin":
    from verin import Symbol
else:
    from symrs import Symbol
x, y = Symbol("x"), Symbol("y"); s = x + y; big = (x + 1)**2 * (y + 2) + x*y/3
n = dict(x=x, y=y, s=s, big=big)
rows = [("pass (loop floor)", "pass"), ("x == y", "x == y"), ("hash(x)", "hash(x)"), ("x + y", "x + y"),
        ("x * y", "x * y"), ("x / x", "x / x"), ("2*x + 3*x", "2*x + 3*x"), ("str(s)", "str(s)"), ("str(big)", "str(big)"), ("repr(big)", "repr(big)")]
for label, stmt in rows:
    try: print(f"{lib:6} {label:20} {measure(stmt, n):10,.0f}")
    except Exception as e: print(f"{lib:6} {label:20} error {type(e).__name__}: {e}")
