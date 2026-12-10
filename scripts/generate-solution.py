#!/usr/bin/env python3
"""Regenerate Solution.lean from Challenge.lean by replacing each `sorry` with a proof.

Run from the repository root: python3 scripts/generate-solution.py
"""
import re, sys
chal = open('Challenge.lean').read()
body = chal[chal.index('namespace Main'):]
proofs = [
 "exact CrawfordSobel.posterior_eq_uniform ht hσ m",
 "exact CrawfordSobel.condExpLoss_eq_normalized_integral ht hσ m a",
 "exact CrawfordSobel.condExpLoss_eq ht hσ m a",
 "exact CrawfordSobel.receiver_bestResponse_iff ht hσ m a",
 "exact CrawfordSobel.cutoff_indifference ht hσ he hi",
 "exact CrawfordSobel.cutoff_recurrence ht hσ he hi",
 "exact CrawfordSobel.cutoffs_eq_csCutoff ht hσ he",
 "exact CrawfordSobel.isEquilibrium_iff ht hσ",
 "exact CrawfordSobel.exists_equilibrium_iff hN hb",
 "exact CrawfordSobel.equilibrium_unique ht hσ he ht' hσ' he'",
 "exact CrawfordSobel.csCutoff_one_eq_zero_of_boundary hN hbd",
 "exact CrawfordSobel.not_exists_equilibrium_of_boundary hN hb hbd",
 "exact CrawfordSobel.exists_babbling hb",
 "exact ⟨CrawfordSobel.exists_equilibrium_of_b_eq_zero hN, CrawfordSobel.csCutoff_b_eq_zero N⟩",
 "exact CrawfordSobel.receiverMSE_eq_sum_cubes ht hσ hy",
 "exact CrawfordSobel.receiverMSE_of_isEquilibrium ht hσ he",
 "exact CrawfordSobel.receiverMSE_lt_of_succ hN ht hσ he ht' hσ' he'",
 "exact ⟨CrawfordSobel.example_cutoffs, CrawfordSobel.example_isCutoffs, fun σ hσ =>\n    ⟨CrawfordSobel.example_isEquilibrium σ hσ, CrawfordSobel.example_receiverMSE σ hσ⟩⟩",
 "exact ⟨CrawfordSobel.exampleLow_isIntervalStrategy,\n    CrawfordSobel.exampleHigh_isIntervalStrategy, CrawfordSobel.example_both_tie_assignments⟩",
 "exact CrawfordSobel.example_no_size_four",
 "exact CrawfordSobel.example_zero_width",
 "exact CrawfordSobel.tiltPrior_zero",
 "exact CrawfordSobel.tiltCentroid_eq_ratio he1 he2 hp hpq hq",
 "exact CrawfordSobel.tilt_receiver_bestResponse_iff he1 he2 ht hσ m a",
 "exact CrawfordSobel.tilt_isEquilibrium_iff he1 he2 ht hσ",
 "exact CrawfordSobel.tilt_exists_of_le he1 he2 hb hbb h",
 "exact CrawfordSobel.tilt_two_cells_iff he1 he2 hb",
 "exact CrawfordSobel.tiltBiasSet_threshold hN he1 he2",
 "exact CrawfordSobel.tiltCriticalBias_zero hN",
 "exact CrawfordSobel.tiltCriticalBias_pos_gt hN he0 he2",
 "exact CrawfordSobel.tiltCriticalBias_neg_lt hN he1 he0",
 "exact CrawfordSobel.tiltCriticalBias_hasDerivAt hN",
]
parts = body.split("  sorry\n")
assert len(parts) == len(proofs) + 1, (len(parts), len(proofs))
out = parts[0]
for p, rest in zip(proofs, parts[1:]):
    out += "  " + p + "\n" + rest
head = '''module

public import CrawfordSobel

/-!
# Proved solution

The statements below are textually identical to those in `Challenge.lean` (this file is
generated from it by replacing each `sorry`); the definitions they mention are the identical
copies in `CrawfordSobel/Defs.lean`. The proofs refer to the
development in `CrawfordSobel/`. Comparator checks that every declaration matches its Challenge
counterpart and uses only the permitted axioms.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

'''
open('Solution.lean','w').write(head + out)
