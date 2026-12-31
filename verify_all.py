"""Self-contained cold verifier for the Sun 24 / PPL-021 Lean 4.36.0 package.

Uses Python 3 stdlib, g++ (C++17), Lean 4.36.0, and lake env leanchecker.
Run via: python3 -IB verify_all.py [--json-out <path>]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent

CORE_MODULES = [
    "Sun24",
    "Primitive",
    "Bridge",
    "Inert",
    "Bounds",
    "Board",
    "Closed",
    "Avoid",
    "Windows",
    "Masks",
    "Range",
    "AllPairs",
]
OBSTRUCTION_MODULES = ["Obstacle", "Escape"]
MODULES = [
    "Sun24",
    "Primitive",
    "Bridge",
    "Inert",
    "Bounds",
    "Board",
    "Closed",
    "Obstacle",
    "Escape",
    "Avoid",
    "Windows",
    "Masks",
    "Range",
    "AllPairs",
]

ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN_EXTS = {".olean", ".o", ".pyc", ".so", ".a"}
FORBIDDEN_DIRS = {".lake", "__pycache__", ".venv", ".git"}
MAX_FILE_BYTES = 2 * 1024 * 1024
ALLOWED_OPTIONS = {
    "Closed.lean": {
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 4000000",
    },
    "Masks.lean": {
        "set_option maxRecDepth 32768",
        "set_option maxHeartbeats 20000000",
    },
}

EMAIL_RE = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
PRIV_IP_RE = re.compile(
    r"\b(?:"
    r"100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}|"
    r"192\.168\.\d{1,3}\.\d{1,3}|"
    r"10\.\d{1,3}\.\d{1,3}\.\d{1,3}|"
    r"172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}|"
    r"127\.0\.0\.1"
    r")\b"
)
# Build path patterns dynamically so this script does not match itself.
ABS_PATH_RE = re.compile(
    r"(?:"
    + "/" + "home/"
    + "|" + "/" + "Users/"
    + "|" + "/" + "tmp/"
    + "|" + "/" + "private/" + "tmp/"
    + "|" + "file:" + "///"
    + r"|[A-Za-z]:\\Users\\"
    + r")"
)
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|run_tac|run_cmd|extern|meta|partial)\b"
)
STALE_VERSION_RE = re.compile("4\\.37" + "\\.1")
TEXT_EXTS = {".lean", ".cpp", ".py", ".sh", ".md", ".txt", ".json", ".toml", ""}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def gate1_hygiene() -> dict:
    file_count = 0
    total_bytes = 0
    max_file_bytes = 0
    max_file_rel = ""
    set_options: dict[str, list[str]] = {}

    for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
        for d in dirnames:
            full_d = Path(dirpath) / d
            require(not full_d.is_symlink(), f"symlink dir: {full_d.relative_to(ROOT)}")
            require(d not in FORBIDDEN_DIRS, f"forbidden dir: {full_d.relative_to(ROOT)}")
        for fname in sorted(filenames):
            p = Path(dirpath) / fname
            rel = str(p.relative_to(ROOT))
            require(not p.is_symlink(), f"symlink file: {rel}")
            require(p.suffix not in FORBIDDEN_EXTS, f"forbidden ext: {rel}")
            data = p.read_bytes()
            require(not data.startswith(b"\x7fELF"), f"ELF binary: {rel}")
            size = len(data)
            require(size <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({size} B)")
            file_count += 1
            total_bytes += size
            if size > max_file_bytes:
                max_file_bytes = size
                max_file_rel = rel
            if p.suffix in TEXT_EXTS or p.name in {"LICENSE", "lean-toolchain"}:
                text = data.decode("utf-8")
                require(EMAIL_RE.search(text) is None, f"email hit in {rel}")
                require(PRIV_IP_RE.search(text) is None, f"private IP hit in {rel}")
                require(ABS_PATH_RE.search(text) is None, f"absolute path hit in {rel}")
                require(STALE_VERSION_RE.search(text) is None, f"stale version hit in {rel}")

    lean_dir = ROOT / "lean"
    lean_files = {p.stem for p in lean_dir.glob("*.lean")}
    require(lean_files == set(MODULES), f"lean file set mismatch: {sorted(lean_files)}")

    seen = {"Init"}
    import_graph: dict[str, list[str]] = {}
    for m in MODULES:
        p = lean_dir / f"{m}.lean"
        raw = p.read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        imports = re.findall(r"^import (\S+)\s*$", code, re.M)
        require(bool(imports) and set(imports) <= seen, f"{m}: bad imports {imports}")
        if m == "Sun24":
            require(imports == ["Init"], f"Sun24 must import Init only, got {imports}")
        require(FORBIDDEN_LEAN_RE.search(code) is None, f"{m}: forbidden Lean token")
        opts = [line.strip() for line in re.findall(r"^set_option .*$", code, re.M)]
        if opts:
            allowed = ALLOWED_OPTIONS.get(f"{m}.lean", set())
            require(set(opts) <= allowed, f"{m}: unapproved set_option {opts}")
            set_options[f"{m}.lean"] = opts
        seen.add(m)
        import_graph[m] = imports

    return {
        "file_count": file_count,
        "total_bytes": total_bytes,
        "max_file_bytes": max_file_bytes,
        "max_file": max_file_rel,
        "lean_modules": len(MODULES),
        "set_options": set_options,
        "symlinks": 0,
        "binaries": 0,
        "email_hits": 0,
        "private_ip_hits": 0,
        "abs_path_hits": 0,
        "forbidden_lean_hits": 0,
        "import_graph": import_graph,
    }


def read_closed_tables(closed_path: Path) -> dict[str, list[int]]:
    text = closed_path.read_text(encoding="utf-8")
    out: dict[str, list[int]] = {}
    for key in "PGBC":
        m = re.search(rf"def miss{key} : List Nat := (\[.*\])", text)
        require(m is not None, f"missing miss{key} in Closed.lean")
        out[key] = json.loads(m.group(1))
    return out


def enumerate_small() -> tuple[dict[str, set[int]], dict[str, list[int]], dict[str, tuple[int, ...]]]:
    n_max = 4096
    tails = {z * z + w * w: (z, w) for w in range(65) for z in range(w + 1) if z * z + w * w <= n_max}
    yes: dict[str, set[int]] = {k: set() for k in "APGBC"}
    direct: dict[int, tuple[int, ...]] = {}
    for y in range(65):
        for p in range(9):
            x = p * p
            q = isqrt(x + 24 * y)
            if q * q != x + 24 * y or x * x + y * y > n_max:
                continue
            positive = any(y % u == 0 and (y // u - 6 * u) ** 2 == x for u in range(1, y + 1))
            for t, (z, w) in tails.items():
                n = x * x + y * y + t
                if n > n_max:
                    continue
                yes["A"].add(n)
                direct[n] = (x, y, z, w, p, q)
                if y:
                    yes["B"].add(n)
                    if t % 3:
                        yes["C"].add(n)
                if positive:
                    yes["P"].add(n)
                    if t % 3:
                        yes["G"].add(n)
    require(len(yes["A"]) == n_max + 1, "Sun small")
    out = {k: [m for m in range(1, n_max + 1) if m % 16 and m not in yes[k]] for k in "PGBC"}
    require([len(out[k]) for k in "PGBC"] == [33, 54, 7, 29], "cardinality")
    require(read_closed_tables(ROOT / "lean" / "Closed.lean") == out, "Lean lists")
    require(set(out["B"]) <= set(out["C"]) and set(out["C"]) <= set(out["G"]), "tower inclusion")
    return yes, out, {str(m): direct[m] for m in out["C"]}


def check_entries(entries: dict[str, tuple[int, ...]], out: dict[str, list[int]]) -> None:
    require([int(m) for m in entries] == out["C"], "missing entry")
    for m_str, (x, y, z, w, p, q) in entries.items():
        m = int(m_str)
        require(
            all(type(t) is int and t >= 0 for t in (x, y, z, w, p, q))
            and x == p * p
            and x + 24 * y == q * q
            and x * x + y * y + z * z + w * w == m,
            "bad Sun witness",
        )
        require((y == 0) == (m in out["B"]), "wrong positive status")
        require(not y or (z * z + w * w) % 3 == 0, "unexpected guard")


def gate2_small_and_witnesses() -> tuple[dict, dict[str, set[int]], dict[str, list[int]], dict[str, tuple[int, ...]]]:
    yes, out, entries = enumerate_small()
    check_entries(entries, out)
    # Cross-check shipped data/exceptions_29.json directly.
    shipped = json.loads((ROOT / "data" / "exceptions_29.json").read_text(encoding="utf-8"))
    require(isinstance(shipped, list) and len(shipped) == 29, "exceptions_29 count")
    shipped_entries: dict[str, tuple[int, ...]] = {}
    for row in shipped:
        m = row["m"]
        require(row["P_high"] is (m not in out["B"]), f"P_high mismatch at {m}")
        require(row["G_high"] is False, f"G_high mismatch at {m}")
        wt = row["witness"]
        shipped_entries[str(m)] = (wt["x"], wt["y"], wt["z"], wt["w"], wt["p"], wt["q"])
    check_entries(shipped_entries, out)
    return (
        {
            "range_inclusive": 4096,
            "all_A_covered": len(yes["A"]),
            "exceptions_P": len(out["P"]),
            "exceptions_G": len(out["G"]),
            "exceptions_B": len(out["B"]),
            "exceptions_C": len(out["C"]),
            "shipped_witnesses_verified": len(shipped_entries),
            "exception_lists": out,
        },
        yes,
        out,
        entries,
    )


def gate3_full_bitset(out: dict[str, list[int]]) -> dict:
    limit = 1 << 23
    width = 896
    sq = sum(1 << (w * w) for w in range(width))
    sums = 0
    for n in range(width - 1, -1, -1):
        sums |= sq << (n * n)
    div3 = ((1 << (3 * ((2 * width * width + 2) // 3))) - 1) // 7
    sums &= ~div3
    support: set[int] = set()
    for v in range(1, 181):
        for u in range(1, 22):
            q = 6 * u + v
            y = u * v
            x = q * q - 24 * y
            f = x * x + y * y
            if f < limit:
                support.add(f)
    hit = 0
    for f in sorted(support, reverse=True):
        hit |= sums << f
    allbits = (1 << limit) - 1
    primitive = allbits ^ (allbits // 65535)
    need = primitive & ~hit
    require(need == sum(1 << n for n in out["G"]), "absolute plane")
    return {
        "inclusive_limit": limit,
        "primitive": primitive.bit_count(),
        "primitive_G": (hit & primitive).bit_count(),
        "primitive_P": primitive.bit_count() - len(out["P"]),
        "positive_weights": len(support),
        "beyond_4096_new_exceptions": 0,
    }


def crt_samples() -> tuple[list[int], list[int]]:
    seeds: dict[int, tuple[int, int, int, int]] = {}
    for u in range(1, 4):
        for v in range(1, 12):
            for z in range(9):
                for w in range(9):
                    if (z * z + w * w) % 3:
                        n = (v - 6 * u) ** 4 + (u * v) ** 2 + z * z + w * w
                        seeds.setdefault(n % 48, (u, v, z, w))
    require(len(seeds) == 48, "CRT seeds")
    primes = [7]
    targets = [(1, 6, 10, 2)]
    for f in range(1, 13):
        for p in range(11, 500, 4):
            if p in primes or f % p == 0 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
                continue
            t = next((a for a in range(p * p) if (a * a - f) % (p * p) == 0), None)
            if t is not None:
                primes.append(p)
                targets.append((0, 0, (1 + 2 * p) * t, 0))
                break
    require(len(primes) == 13, "prime count")
    moduli = [48] + [p * p for p in primes]
    d = prod(moduli)

    def solve(items: tuple[int, ...]) -> int:
        return sum(x * (d // m) * pow(d // m, -1, m) for x, m in zip(items, moduli, strict=True)) % d

    result: list[int] = []
    for residue in range(48):
        u, v, z, w = (solve(coords) for coords in zip(seeds[residue], *targets, strict=True))
        n = (v - 6 * u) ** 4 + (u * v) ** 2 + z * z + w * w
        require(n % 48 == residue and u * v > 0 and (z * z + w * w) % 3 != 0, "CRT witness")
        result.append(n)
    return result, primes


def verify_gap(ns: list[int], ps: list[int]) -> None:
    for n in ns:
        for f, p in enumerate(ps):
            require((n - f) % p == 0 and (n - f) % (p * p) != 0, "wrong valuation")


def gate4_crt() -> tuple[dict, list[int], list[int]]:
    ns, ps = crt_samples()
    verify_gap(ns, ps)
    return {"classes": len(ns), "offsets": len(ps), "primes": ps}, ns, ps


def gate5_cpp(yes: dict[str, set[int]]) -> dict:
    with tempfile.TemporaryDirectory(prefix="sun24_cpp_") as tmp:
        work = Path(tmp)
        outputs = []
        for name in ("factors", "roots"):
            src = work / f"{name}.cpp"
            exe = work / name
            src.write_bytes((ROOT / "checks" / f"{name}.cpp").read_bytes())
            cp = subprocess.run(
                ["g++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O1", str(src), "-o", str(exe)],
                capture_output=True,
                text=True,
                timeout=60,
            )
            require(cp.returncode == 0, f"g++ failed for {name}: {cp.stderr}")
            res = subprocess.run([str(exe)], cwd=work, capture_output=True, check=True, timeout=60)
            outputs.append((res.stdout, [int(tok) for tok in res.stderr.decode().split()]))
        bits, stats = outputs[0]
        require(outputs[0] == outputs[1] and len(bits) == 65537 and stats[-1] == 4 and len(stats) == 6, "C++ agreement")
        for n in range(4097):
            require(bits[n] == (n in yes["P"]) + 2 * (n in yes["G"]), f"chart replay mismatch at {n}")
            require(bits[n * 16] == (n in yes["B"]) + 2 * (n in yes["C"]), f"lift replay mismatch at {n}")
        return {
            "through": 65536,
            "nodes": stats[:-1],
            "depth": stats[-1],
            "both_levels_compared": 4097,
        }


def parse_axioms(log: str, decls: list[str]) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for line in log.splitlines():
        hit = re.fullmatch(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            line,
        )
        if not hit:
            continue
        name = re.sub(r"^_private\.(?:[^.]+\.)+\d+\.", "", hit.group(1))
        deps = set(hit.group(2).split(", ")) if hit.group(2) else set()
        require(deps <= ALLOWED_AXIOMS and name not in found, f"unapproved/duplicate axiom on {name}: {deps}")
        found[name] = sorted(deps)
    require(set(found) == set(decls), f"axiom coverage mismatch: {sorted(set(found) ^ set(decls))[:20]}")
    return found


def gate6_and_7_lean_and_controls(out: dict[str, list[int]], entries: dict[str, tuple[int, ...]], ns: list[int], ps: list[int]) -> tuple[dict, list[dict]]:
    controls: list[dict] = []

    def expect_value_error(name: str, fn, diagnosis: str) -> None:
        try:
            fn()
        except ValueError as exc:
            require(str(exc) == diagnosis, f"{name}: unexpected diagnosis {exc!r} != {diagnosis!r}")
            controls.append({"name": name, "kind": "data", "diagnosis": str(exc)})
        else:
            raise RuntimeError(f"negative control accepted: {name}")

    missing = dict(entries)
    del missing["1784"]
    expect_value_error("omit 1784", lambda: check_entries(missing, out), "missing entry")

    changed = dict(entries)
    x, y, z, w, p, q = changed["1724"]
    changed["1724"] = (x, y, z, w + 1, p, q)
    expect_value_error("alter tail 1724", lambda: check_entries(changed, out), "bad Sun witness")

    wrong_b = {**out, "B": out["B"] + [1724]}
    expect_value_error("erase positive-y 1724", lambda: check_entries(entries, wrong_b), "wrong positive status")

    expect_value_error("shift CRT endpoint", lambda: verify_gap([ns[0] + 48], ps), "wrong valuation")

    with tempfile.TemporaryDirectory(prefix="sun24_cold_") as tmp:
        cold = Path(tmp)
        (cold / "lean").mkdir(parents=True)
        lib = cold / ".lake" / "build" / "lib" / "lean"
        lib.mkdir(parents=True)
        (cold / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        (cold / "lakefile.toml").write_bytes((ROOT / "lakefile.toml").read_bytes())

        base_env = dict(os.environ)
        base_env.pop("LEAN_NUM_THREADS", None)
        base_env.pop("LEAN_PATH", None)
        base_env["LAKE_NO_CACHE"] = "1"
        lean_env = dict(base_env, LEAN_PATH=str(lib))

        def run(cmd: list[str], env: dict[str, str], expected: int = 0, limit: int = 900) -> str:
            cp = subprocess.run(
                cmd,
                cwd=cold,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=limit,
            )
            require(cp.returncode == expected, f"{cmd} exited {cp.returncode}: {cp.stdout[-400:]}")
            return cp.stdout

        lean_ver = run(["lean", "--version"], base_env, limit=60)
        lake_ver = run(["lake", "--version"], base_env, limit=60)
        require("version 4.36.0," in lean_ver, f"unexpected Lean version: {lean_ver.strip()}")
        require("4.36.0" in lake_ver, f"unexpected Lake version: {lake_ver.strip()}")

        declarations: dict[str, list[str]] = {}
        for m in MODULES:
            code = (ROOT / "lean" / f"{m}.lean").read_text(encoding="utf-8")
            ns_list = re.findall(r"^namespace (\S+)$", code, re.M)
            require(len(ns_list) == 1, f"{m}: expected 1 namespace, got {ns_list}")
            ns_name = ns_list[0]
            decls = re.findall(r"^(?:private )?theorem ([\w']+)\b", code, re.M)
            require(bool(decls) and len(set(decls)) == len(decls), f"{m}: bad declaration list")
            declarations[m] = [f"{ns_name}.{n}" for n in decls]
            # Preserve original bytes as an exact prefix; append #print axioms only.
            extra = [n for n in decls if f"#print axioms {n}\n" not in code]
            if extra:
                code += f"\nnamespace {ns_name}\n" + "".join(f"#print axioms {n}\n" for n in extra) + f"end {ns_name}\n"
            (cold / "lean" / f"{m}.lean").write_text(code, encoding="utf-8")

        axioms: dict[str, dict[str, list[str]]] = {}
        compile_seconds: dict[str, float] = {}
        kernel_seconds: dict[str, float] = {}
        module_thm_counts: dict[str, int] = {}

        for m in MODULES:
            t0 = time.monotonic()
            log = run(
                ["lean", "-R", "lean", "-j1", "-DElab.async=false", "-o", str(lib / f"{m}.olean"), f"lean/{m}.lean"],
                lean_env,
                limit=420,
            )
            compile_seconds[m] = round(time.monotonic() - t0, 2)
            require("warning:" not in log and "error:" not in log, f"diagnostic in {m}: {log[:400]}")
            mod_axioms = parse_axioms(log, declarations[m])
            axioms[m] = mod_axioms
            module_thm_counts[m] = len(mod_axioms)

        contract_src = (ROOT / "checks" / "Contract.lean").read_bytes()
        (cold / "Contract.lean").write_bytes(contract_src)
        contract_log = run(["lean", "-j1", "-DElab.async=false", "Contract.lean"], lean_env, limit=420)
        require(not contract_log.strip(), f"Contract diagnostic: {contract_log[:400]}")

        lean_controls = [
            ("FailP", "1784 \u2208"),
            ("FailG", "1724 \u2208"),
            ("FailGuard", "% 3 \u2260 0"),
            ("FailWindow", "cover 1 0 92"),
        ]
        for name, needle in lean_controls:
            (cold / f"{name}.lean").write_bytes((ROOT / "checks" / f"{name}.lean").read_bytes())
            log = run(["lean", "-j1", "-DElab.async=false", f"{name}.lean"], lean_env, expected=1, limit=420)
            require(
                needle in log
                and log.count("error:") == 1
                and "Tactic `decide` proved" in log
                and "is false" in log
                and "warning:" not in log,
                f"wrong rejection in {name}: {log[:400]}",
            )
            controls.append({"name": name, "kind": "lean_kernel", "diagnosis": "decide proved false", "needle": needle})

        for m in MODULES:
            t0 = time.monotonic()
            log = run(["lake", "env", "leanchecker", "-v", m], base_env, limit=900)
            kernel_seconds[m] = round(time.monotonic() - t0, 2)
            require(f"replaying {m}" in log.splitlines() and "error" not in log.lower(), f"leanchecker failed on {m}")

    require(len(controls) == 8, f"expected 8 negative controls, got {len(controls)}")
    total_thms = sum(module_thm_counts.values())
    core_thms = sum(module_thm_counts[m] for m in CORE_MODULES)
    obs_thms = sum(module_thm_counts[m] for m in OBSTRUCTION_MODULES)
    used_axioms = sorted({a for g in axioms.values() for deps in g.values() for a in deps})

    lean_report = {
        "version": "4.36.0",
        "imports": "Init only",
        "modules": MODULES,
        "core_modules": len(CORE_MODULES),
        "obstruction_modules": len(OBSTRUCTION_MODULES),
        "explicit_theorems": total_thms,
        "core_theorems": core_thms,
        "obstruction_theorems": obs_thms,
        "module_theorem_counts": module_thm_counts,
        "standard_axioms": used_axioms,
        "sorry": 0,
        "native_decide": 0,
        "contract_passed": True,
        "leanchecker_replayed": len(MODULES),
        "compile_seconds": compile_seconds,
        "kernel_seconds": kernel_seconds,
    }
    return lean_report, controls


def main() -> int:
    parser = argparse.ArgumentParser(description="Cold verifier for Sun 24 / PPL-021 Lean 4.36.0 package")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON report")
    args = parser.parse_args()

    t_start = time.monotonic()
    hygiene = gate1_hygiene()
    small_report, yes, out, entries = gate2_small_and_witnesses()
    bitset_report = gate3_full_bitset(out)
    crt_report, ns, ps = gate4_crt()
    cpp_report = gate5_cpp(yes)
    lean_report, controls = gate6_and_7_lean_and_controls(out, entries, ns, ps)
    wall_seconds = round(time.monotonic() - t_start, 2)
    peak_rss_kib = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss

    report = {
        "package": "s10-ppl021-sun24-lean4",
        "all_passed": True,
        "wall_seconds": wall_seconds,
        "child_peak_rss_KiB": peak_rss_kib,
        "hygiene": hygiene,
        "small_check": small_report,
        "bitset_2e23": bitset_report,
        "crt_gap": crt_report,
        "cpp_dual": cpp_report,
        "lean": lean_report,
        "negative_controls": controls,
        "negative_control_count": len(controls),
    }
    if args.json_out is not None:
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(
        f"PASS: {lean_report['leanchecker_replayed']}/{len(MODULES)} Lean 4.36.0 modules "
        f"({lean_report['explicit_theorems']} theorems = {lean_report['core_theorems']} core + "
        f"{lean_report['obstruction_theorems']} obstruction), "
        f"{bitset_report['primitive']} primitive cores to 2^23, "
        f"{len(controls)}/8 negative controls rejected, "
        f"{wall_seconds}s wall, {peak_rss_kib} KiB peak child RSS"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
