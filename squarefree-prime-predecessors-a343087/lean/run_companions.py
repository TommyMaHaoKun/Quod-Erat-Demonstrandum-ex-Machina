"""Compile the A343087 comparison and finite-witness lemmas in a Lake environment."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("oma", type=Path, help="open-math-agents checkout")
    cli.add_argument("--source", type=Path, default=Path(__file__).resolve().parent,
                     help="folder containing the signed reduction and all companion modules")
    cli.add_argument("--proof", type=Path,
                     help="optional complete file oeis-a343087.R1.H2.R1.H1.lean")
    cli.add_argument("--out", type=Path, required=True, help="new build directory")
    args = cli.parse_args()
    if not os.environ.get("LEAN_PATH"):
        cli.error("run from the pinned formal-conjectures checkout under lake env")
    lean = shutil.which("lean")
    if not lean:
        cli.error("Lean is missing from PATH")
    prefix = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
    lean = str(Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean"))
    subprocess.run([lean, "--version"], check=True)
    modules = {
        "OMAStatements/S_oeis_a343087": args.oma / "statements" / "oeis-a343087.lean",
        "OMAReductions/R_oeis_a343087_R1": args.oma / "reductions" / "oeis-a343087.R1.lean",
        "OMAReductions/R_oeis_a343087_R1_H2_R1": args.source / "oeis-a343087.R1.H2.R1.lean",
        "MinimaOfBounded": args.source / "MinimaOfBounded.lean",
        "SharpCostComparison": args.source / "SharpCostComparison.lean",
        "LayeredThreshold": args.source / "LayeredThreshold.lean",
        "CheckCompanions": args.source / "CheckCompanions.lean",
    }
    if args.proof:
        modules["MinimaOfBounded"] = args.proof
    for src in modules.values():
        if not src.is_file():
            cli.error(f"Missing source file {src}")
    dst = args.out.absolute()
    dst.mkdir(parents=True, exist_ok=False)
    dst = dst.resolve(strict=True)
    env = os.environ.copy()
    search = [str(Path(s).resolve()) for s in env["LEAN_PATH"].split(os.pathsep) if s]
    env["LEAN_PATH"] = os.pathsep.join([str(dst), *search])
    for module, src in modules.items():
        relative = f"{module}.lean"
        target = dst / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, target)
        if args.proof and module == "CheckCompanions":
            with target.open("a", encoding="utf-8") as checks:
                checks.write("\n#print axioms OMA.solution\n#print axioms A343Equality.minima_512\n")
        print(f"Checking {relative}", flush=True)
        subprocess.run([lean, "-j1", "-DElab.async=false", "-o", f"{module}.olean",
                        relative], cwd=dst, env=env, check=True)


if __name__ == "__main__":
    main()
