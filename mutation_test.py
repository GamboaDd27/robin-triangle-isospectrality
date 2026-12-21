"""Run with 'lake env python3 ../mutation_test.py' from Lean/ after check.sh."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess


def main():
    root = Path(__file__).resolve().parent / "Lean"
    env = os.environ.copy()
    env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
    if not (root / "Weights.olean").is_file():
        raise SystemExit("Build the original project first")
    source = (root / "CoeffA1.lean").read_text(encoding="utf-8")
    n = 3214488931782080123563828049072
    token = "def p : P := [\n  [" + str(n) + ","
    if source.count(token) != 1:
        raise SystemExit("The original constant was not found exactly once")
    edited = source.replace(token, token.replace(str(n), str(n+1)))
    with TemporaryDirectory() as temp:
        target = Path(temp) / "Tamper.lean"
        target.write_text(edited, encoding="utf-8")
        result = subprocess.run(
            ["lean", "-j1", "-s", "65536", "-DwarningAsError=true", str(target)],
            cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
    msg = result.stdout
    if result.returncode != 1 or msg.count("error:") != 1 or (
            "Tactic `decide` proved that the proposition" not in msg or "is false" not in msg):
        raise SystemExit(f"Lean exited {result.returncode}. Did not observe the expected rejection\n" + msg[:750])
    print("PASS. The kernel rejected a +1 change to the constant numerator of A1.p.")
    print("The other coefficients and all proposed contraction values were unchanged.")


if __name__ == "__main__":
    main()
