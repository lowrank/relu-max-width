#!/usr/bin/env python3
"""Generate Solution.lean from Challenge.lean.

The definitions and theorem statements are copied verbatim, so that `lake comparator` sees the
same declarations. Only the module header, the module docstring and the proofs change: each
`sorry` is replaced by the proof from the `ReluMax` development listed in PROOFS.
Run from anywhere: `python3 scripts/gen-solution.py`; `--check` fails if Solution.lean is stale.
"""
import pathlib
import re
import sys

PROOFS = {
    "two_mul_finrank_le": "ReluMax.two_mul_finrank_le V hV",
    "finrank_le_of_maxd_odd": "ReluMax.finrank_le_of_maxd_odd V w hV",
    "mu_maxd_half": "ReluMax.mu_maxd_half hm",
    "mu_max3_max4_eq_one": "ReluMax.mu_max3_max4_eq_one",
    "absRep_of_exact": "ReluMax.Net.absRep_of_exact ⟨A, a, B, b, c, c0⟩ hN",
    "width_lower_half": "ReluMax.Net.width_lower_half ⟨A, a, B, b, c, c0⟩ hN",
    "not_two_branch_max5": "ReluMax.not_two_branch_max5 hA hB hmax",
    "main_lemma": "ReluMax.main_lemma hD hd",
    "finrank_sharp": "ReluMax.finrank_sharp",
    "mu_max1_max2_eq_zero": "⟨ReluMax.absRep_max1, ReluMax.absRep_max2⟩",
    "width_lower_half_local": "ReluMax.Net.width_lower_half_local ⟨A, a, B, b, c, c0⟩ hU ht hN",
    "width_lower_skip": "ReluMax.Net.width_lower_skip ⟨A, a, B, b, c, c0⟩ s l hU ht hN",
    "braid_width": "ReluMax.Braid.braid_width hd A a B b L c c0 s l hA hU ht hN",
    "width_skip_sharp": ("⟨⟨_, _, _, _, _, _, 0, Pi.single 2 1, ReluMax.Net.skip_sharp3⟩,\n"
                         "    ⟨_, _, _, _, _, _, Pi.single 1 1, Pi.single 3 1, ReluMax.Net.skip_sharp4⟩⟩"),
}

DOC = """/-!
# Proofs of the advertised statements

Generated from `Challenge.lean` by `scripts/gen-solution.py`: the definitions and statements are
copied verbatim, and each proof applies the corresponding theorem of the `ReluMax` development.
The `ReluMax` definitions unfold to the ones below, so the proofs typecheck by definitional
unfolding.
-/"""

root = pathlib.Path(__file__).resolve().parents[1]
text = (root / "Challenge.lean").read_text(encoding="utf-8")
text = text.replace("public import Mathlib\n", "public import ReluMax\n", 1)
text = re.sub(r"/-!.*?-/", DOC, text, count=1, flags=re.S)

used = set()
def prove(match):
    name = match.group(1)
    used.add(name)
    body = match.group(0)
    return body.replace("  sorry\n", f"  exact {PROOFS[name]}\n")
text = re.sub(r"^theorem (\w+)\b.*?^  sorry\n", prove, text, flags=re.S | re.M)
if "sorry" in text or used != set(PROOFS):
    sys.exit(f"error: unmatched theorems {sorted(set(PROOFS) ^ used)} or leftover sorry")

target = root / "Solution.lean"
if "--check" in sys.argv[1:]:
    if target.read_text(encoding="utf-8") != text:
        sys.exit("error: Solution.lean is out of date; run python3 scripts/gen-solution.py")
else:
    target.write_text(text, encoding="utf-8")
