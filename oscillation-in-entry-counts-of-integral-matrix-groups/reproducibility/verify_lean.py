"""Check the conditional theorem using Lean 4.33.1 in the pinned lake environment."""

from hashlib import sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import os
import sys


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: lake env python verify_lean.py OPEN_MATH_AGENTS_CHECKOUT")

    source = Path(sys.argv[1]).resolve() / "statements" / "mo-220093.lean"
    question = source.read_text(encoding="utf-8-sig").encode("utf-8")
    if sha256(question).hexdigest() != "c6a744941119c1f14a737c92769a11d0f4d05ffd7549e3659fd085c7e2ca8894":
        raise SystemExit("The statement differs from the pinned revision. Check the checkout.")

    theorem = Path(__file__).resolve().parents[1] / "lean" / "mo-220093.lean"
    with TemporaryDirectory(prefix="mo220093-") as tmp:
        root = Path(tmp)
        module = root / "OMAStatements" / "S_mo_220093.lean"
        module.parent.mkdir()
        module.write_bytes(question)
        run(["lean", "-R", str(root), "-o", str(module.with_suffix(".olean")),
             str(module)], check=True)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([str(root), env.get("LEAN_PATH", "")])
        report = run(["lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                      str(theorem)], env=env, capture_output=True, encoding="utf-8")
        print(report.stdout, end="")
        print(report.stderr, end="", file=sys.stderr)
        report.check_returncode()
        if "[propext, Classical.choice, Quot.sound]" not in report.stdout:
            raise SystemExit("Unexpected axiom report for the conditional theorem.")


if __name__ == "__main__":
    main()
