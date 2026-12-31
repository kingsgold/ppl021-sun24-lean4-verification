from pathlib import Path
import json, sys, hashlib
here = Path(__file__).resolve().parents[1]
project = here.parent
frozen = here / "lead_audit" / "baseline.json"

def snapshot():
    result = {}
    for p in sorted(project.iterdir()):
        if p.name in ("r04_codex",".git","reusable_assets") or p.name.startswith(".env"):
            continue
        if p.is_dir() and p.name not in {"r00_phase0","r01","r02","r03_pi","lead_audit","tools","verifier"}:
            continue
        for item in sorted(p.rglob("*")) if p.is_dir() else [p]:
            if item.is_symlink() or not item.is_file() or item.name.startswith(".env"):
                continue
            with item.open('rb') as fd:
                h = hashlib.blake2b(digest_size=20)
                for b in iter(lambda: fd.read(1<<18),b''):
                    h.update(b)
            result[str(item.relative_to(project))]=[item.stat().st_size,h.hexdigest()]
    return result

def check():
    old = json.loads(frozen.read_text())
    current = snapshot()
    if not old or old!=current:
        raise ValueError("protected files changed")
    return len(current)

if __name__=="__main__":
    if sys.argv[1:]==["freeze"]:
        with frozen.open("x") as f:
            json.dump(snapshot(), f, indent=1)
    print("baseline",check())
