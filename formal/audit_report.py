"""Automated Lean 4 proof & axiom audit verifier for PhotonicMesh."""

from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path

FORMAL_DIR = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_source_hygiene() -> int:
    lean_files = sorted((FORMAL_DIR / "PhotonicMesh").glob("*.lean")) + [FORMAL_DIR / "PhotonicMesh.lean"]
    bad = []
    for p in lean_files:
        text = p.read_text()
        for lineno, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("--"):
                continue
            if re.search(r"\b(sorry|admit)\b", stripped):
                bad.append((p.name, lineno, line))
            if re.match(r"^(private\s+)?axiom\b", stripped):
                bad.append((p.name, lineno, line))
    if bad:
        print("FAILED source hygiene check:", bad)
        sys.exit(1)
    print(f"[PASS] Source hygiene: {len(lean_files)} Lean files checked — 0 sorry, 0 admit, 0 custom axioms.")
    return len(lean_files)


def run_axiom_audit() -> int:
    env = os.environ.copy()
    env["PATH"] = f"{Path.home() / '.elan/bin'}:{env.get('PATH', '')}"
    proc = subprocess.run(
        ["lake", "env", "lean", "Audit.lean"],
        cwd=FORMAL_DIR,
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    output = proc.stdout + "\n" + proc.stderr
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    without_axioms = re.findall(r"'([^']+)' does not depend on any axioms", output)
    expected = re.findall(r"^#print axioms (\S+)$", (FORMAL_DIR / "Audit.lean").read_text(), re.M)
    public = []
    sources = sorted((FORMAL_DIR / "PhotonicMesh").glob("*.lean"))
    for source in sources:
        text = source.read_text()
        # These files use a single project namespace, sometimes nested.
        namespace = ".".join(re.findall(r"^namespace (\S+)", text, re.M))
        public.extend(namespace + "." + name for name in re.findall(
            r"^(?:@\[[^\n]*?\] )?(?:theorem|lemma) (\S+)", text, re.M))
    if sorted(public) != sorted(expected):
        sys.exit("Mismatch between public statements and Audit.lean: "
                 + str(set(public).symmetric_difference(expected)))
    scan = re.search(r"Kernel dependency scan: (\d+) modules, (\d+) declarations, (\d+) proof entries", output)
    if not scan or int(scan[1]) != len(sources) + 1:
        sys.exit("Missing or incomplete module dependency scan")
    print("[PASS] " + scan[0])
    audited = [name for name, _ in matches] + without_axioms
    if not expected or sorted(audited) != sorted(set(expected)):
        print("FAILED: audit output does not cover the declarations in Audit.lean:", audited)
        sys.exit(1)
    union_axioms: set[str] = set()
    for thm, ax_str in matches:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        union_axioms |= axs
        disallowed = axs - ALLOWED_AXIOMS
        if disallowed:
            print(f"FAILED: {thm} uses disallowed axioms {disallowed}")
            sys.exit(1)
    print(f"[PASS] Axiom audit: {len(audited)} public statements verified; axiom union = {sorted(union_axioms)}.")
    return len(audited)


if __name__ == "__main__":
    check_source_hygiene()
    run_axiom_audit()
