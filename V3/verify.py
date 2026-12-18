"""Verify the optical comparison in the sibling C19 workspace, without refetching pins."""
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
dm = root.parent
lens = dm.parent / "LeanLensingDerivation"
out = root / ".lake"
out.mkdir(exist_ok=True)
modules = ["DentBridge", "DentMomentum", "DentForce", "DentProbe", "DentSignal", "DentResult", "DentSign",
    "DentFront", "DentLag", "DentGain", "DentDecay", "DentEcho", "DentPlane", "DentSymmetry", "DentControl", "DentDirection", "DentCone", "DentHeading",
    "DentWake", "DentStorage", "DentTrain", "DentTag", "DentPairField", "DentRead", "DentDensity", "DentBalance", "DentReference", "DentSubsequent",
    "DentFlight", "DentArrival", "DentTransit", "DentRim", "DentRay", "DentOpticalScale", "DentCertificate", "DentSigns", "DentDelayRead", "DentClear", "DentWindow", "DentDelays",
    "CenterRows", "CenterLift", "CenterOptics", "CenterRead", "CenterTransfer", "CenterDepth", "CenterWindow", "CenterContrast", "CenterDelays",
    "RegionalCheck", "RegionalEnergy", "RegionalForward", "RegionalSurplus"]
inputs = [
    (dm, "0f34d373678f5fc92211c49ebe38862cd8477119", "LeanDarkMatterDerivation.DynamicPulse"),
    (lens, "330cf96f23d1d8394564776c45533498a5e6c3d8", "LightDeflection.GlobalImpulse"),
]


def lake_args(repo):
    path = repo / ".lake/package-overrides.json"
    return ["lake", "--packages=.lake/package-overrides.json"] if path.is_file() else ["lake"]


def capture(repo, args):
    return subprocess.check_output(args, cwd=repo, text=True).strip()


def check_inputs():
    pins = {}
    for repo, rev, target in inputs:
        paths = [target.split(".")[0], "lakefile.toml", "lake-manifest.json", "lean-toolchain"]
        subprocess.run(["git", "diff", "--exit-code", "--quiet", rev, "--", *paths],
                       cwd=repo, check=True)
        data = json.loads((repo / "lake-manifest.json").read_text(encoding="utf8"))
        for dep in data["packages"]:
            key = dep["name"]
            if pins.setdefault(key, dep["rev"]) != dep["rev"]:
                raise SystemExit("Conflicting revisions for " + key)
        local = repo / ".lake/package-overrides.json"
        if local.exists():
            for dep in json.loads(local.read_text(encoding="utf-8-sig"))["packages"]:
                key = dep["name"]
                if dep["type"] == "path" and key in pins:
                    here = repo / dep["dir"]
                    if capture(here, ["git", "rev-parse", "HEAD"]) != pins[key]:
                        raise SystemExit("Override revision mismatch for " + key)
        print("Checked", repo.name, rev, flush=True)
    if (dm / "lean-toolchain").read_text().strip() != (lens / "lean-toolchain").read_text().strip():
        raise SystemExit("Inconsistent Lean versions")


check_inputs()
if {p.relative_to(root).as_posix()[:-5] for p in root.rglob("*.lean") if ".lake" not in p.parts} != set(modules + ["AuditV3"]):
    raise SystemExit("Update the V3 build list and audit together")
for repo, _, target in inputs:
    targets = [target, "LightDeflection.BrightPlane"] if repo == lens else [target, 'LeanDarkMatterDerivation.Signal',
        'LeanDarkMatterDerivation.SpatialScale', 'LeanDarkMatterDerivation.DynamicObserver',
        'LeanDarkMatterDerivation.Persistence', 'LeanDarkMatterDerivation.CompactMeter',
        'LeanDarkMatterDerivation.CostScale']
    subprocess.run([*lake_args(repo), "build", *targets], cwd=repo, check=True)
path = capture(lens, [*lake_args(lens), "env", sys.executable, "-c",
                      "import os;print(os.environ['LEAN_PATH'])"])
parts = [str((lens / p).resolve()) for p in path.split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), str(dm / ".lake/build/lib/lean"), *parts]))
for name in modules + ["AuditV3"]:
    print("Checking", name, flush=True)
    cmd = ["lean", "-DwarningAsError=true", "-o", str(out / (name + ".olean")), name + ".lean"]
    result = subprocess.run(cmd, cwd=root, env=env, text=True, encoding="utf8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
seen = {line.split()[-1] for line in result.stdout.splitlines() if "V3_AUDITED_MODULE " in line}
if seen != set(modules) or "V3_ENVIRONMENT_AUDIT_PASS" not in result.stdout:
    raise SystemExit("Incomplete V3 audit")
check_inputs()
print("V3 verified")
