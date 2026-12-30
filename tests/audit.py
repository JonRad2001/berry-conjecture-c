"""Replay all modules in the Lean kernel and check the axioms behind BerryC.lean.
Run after `lake build`.
"""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
permitted = {"propext", "Classical.choice", "Quot.sound"}
modules = sorted(p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
                 for p in root.rglob("*.lean") if ".lake" not in p.parts)
used = {"BerryC"}
for m in modules:
    text = (root / (m.replace(".", "/") + ".lean")).read_text("utf-8")
    used |= set(re.findall(r"^import (BerryC\S*)", text, re.M))
    bad = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|run_tac|elab|extern|"
                    r"implemented_by|opaque|set_option)\b", text)
    if bad:
        raise SystemExit(f"Review {bad[0]!r} in {m}")
if used != set(modules):
    raise SystemExit(f"Unused or missing modules: {used ^ set(modules)}")
names = ["amendment_iff", "positive_part_iff", "integer_records", "good_small", "bad_all",
         "Berry.witnesses", "Amendment.four_example", "Amendment.common_equal",
         "Amendment.common_strict", "LemmaS13.strict_mean", "LemmaS13.equal_mean", "LemmaS13.not_lemmaS"]
subprocess.run(["lake", "env", "leanchecker", *modules], cwd=root, check=True)
print("Kernel replay of", len(modules), "modules passed.")
query = "import BerryC\n" + "".join(f"#check @{n}\n#print axioms {n}\n" for n in names)
p = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=query.encode(),
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
out = p.stdout.decode("utf-8", "replace")
print(out)
if p.returncode:
    raise SystemExit(p.returncode)
seen = {n: {d.strip() for d in deps.split(",") if d.strip()}
        for n, deps in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", out, re.M)}
seen.update({n: set() for n in re.findall(r"^'([^']+)' does not depend on any axioms", out, re.M)})
if set(seen) != set(names) or any(d - permitted for d in seen.values()):
    raise SystemExit("Unexpected axiom or missing theorem")
print(len(names), "theorems use only", ", ".join(sorted(permitted)))
