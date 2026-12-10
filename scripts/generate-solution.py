#!/usr/bin/env python3
"""Regenerate Solution.lean from Challenge.lean by replacing each `sorry` with a proof.

Run from the repository root: python3 scripts/generate-solution.py
"""
import re, sys
chal = open('Challenge.lean').read()
body = chal[chal.index('namespace Main'):]
proofs = [
 "exact CrawfordSobel.tiltBiasSet_threshold hN he1 he2",
 "exact CrawfordSobel.tiltCriticalBias_zero hN",
 "exact CrawfordSobel.tiltCriticalBias_pos_gt hN he0 he2",
 "exact CrawfordSobel.tiltCriticalBias_neg_lt hN he1 he0",
 "exact CrawfordSobel.tiltCriticalBias_hasDerivAt hN",
 "exact CrawfordSobel.tilt_three_cells_at_uniform_critical",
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
