#!/usr/bin/env python3
"""Regenerate Solution.lean from Challenge.lean by replacing each `sorry` with a proof.

Run from the repository root: python3 scripts/generate-solution.py
"""
chal = open('Challenge.lean', encoding='utf-8').read()
body = chal[chal.index('namespace Main'):]
proofs = [
    "exact _root_.CrawfordSobel.GeneralTilt.genCriticalBiasPool_hasDerivAt hh hN",
    "exact _root_.CrawfordSobel.GeneralTilt.genBiasSetPool_eventually_Ico hh hN",
    "exact _root_.CrawfordSobel.GeneralTilt.shiftedLegendre3_fixed_bias_separation",
]
parts = body.split("  sorry\n")
assert len(parts) == len(proofs) + 1, (len(parts), len(proofs))
out = parts[0]
for p, rest in zip(proofs, parts[1:]):
    out += "  " + p + "\n" + rest
head = '''module

public import GeneralTilt.Main

/-!
# Proved solution

The statements below are textually identical to those in `Challenge.lean` (this file is
generated from it by `scripts/generate-solution.py`, replacing each `sorry`). The definitions they
mention are the identical copies in the library: `CrawfordSobel/Defs.lean` (losses),
`GeneralTilt/Sums.lean` (`critCut`), `GeneralTilt/Centroid.lean` (`segMean`, `genCov`),
`GeneralTilt/Bayes.lean` (prior, posterior, equilibrium), `GeneralTilt/Pooling.lean`
(`onPathActions`, `genBiasSetPool`, `genCriticalBiasPool`) and `GeneralTilt/Main.lean`
(`shiftedLegendre3`). Comparator checks that every declaration matches its Challenge counterpart
and uses only the permitted axioms.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

namespace GeneralTilt

open Filter Topology

'''
open('Solution.lean', 'w', encoding='utf-8').write(head + out)
