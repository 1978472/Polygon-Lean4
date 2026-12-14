import pathlib, re, subprocess, sys
root=pathlib.Path(__file__).resolve().parent
files=[root/"Polygon.lean",*sorted((root/"Polygon").rglob("*.lean"))]
names=[]
for f in files:
    t=f.read_text(encoding="utf-8")
    bad=re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern|opaque)\b",t)
    if bad: sys.exit(f"Review {f.name}: {bad.group()}")
    names+=re.findall(r"^theorem\s+(\w+)",t,re.M)
if len(set(names))!=len(names):sys.exit("Duplicate names")
required={"main_inequality","counterexamples","optimal_range","simple_attains","smooth_realization","signed_curvature","chain_strict","closed_bound","triangle_counterexample","exterior_angles","acute","diameter","admissible_pair","second_variation"}
if not required.issubset(names):sys.exit("Missing key theorem")
script="import Polygon\n"+"".join("#print axioms Polygon."+n+"\n" for n in names)
audit=root/"Audit.lean"
if "--generate" in sys.argv:
    audit.write_text(script,encoding="utf8")
    sys.exit(0)
if audit.read_text(encoding="utf8")!=script:sys.exit("Outdated Audit.lean")
def run(args):
    r=subprocess.run(args,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    t=r.stdout.decode("utf8",errors="replace")
    print(t,flush=True)
    if r.returncode:sys.exit(r.returncode)
    return t
run(["lake","build"])
out=run(["lake","env","lean","Audit.lean"])
matches=re.findall(r"'Polygon\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",out)
accepted={"propext","Classical.choice","Quot.sound"}
for name,deps in matches:
    extra=set(map(str.strip,deps.split(",")))-accepted
    if extra:sys.exit(f"{name}: {extra}")
clean=re.findall(r"'Polygon\.(\w+)' does not depend on any axioms",out)
if sorted(clean+[n for n,_ in matches])!=sorted(names):sys.exit("Incomplete axiom output")
print("AUDIT PASS",len(names))

