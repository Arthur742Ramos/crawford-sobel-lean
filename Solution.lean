module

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

namespace Main

variable {N : ℕ} {h : ℝ → ℝ}

/-- **Exact threshold derivative.** For `h` continuous on `[0,1]` and `N ≥ 2`, the critical bias
of size-`N` equilibria (any finite message set, null-measurable message sets) under the prior
`1 + ε h` equals the Crawford–Sobel value `1/(2N(N-1))` at `ε = 0` and is differentiable there with
derivative `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N(N-1))`, where
`d_j = genCov h (critCut N (j-1)) (critCut N j)` (so `d_1 = 0`). -/
theorem genCriticalBiasPool_hasDerivAt (hh : ContinuousOn h (Set.Icc 0 1)) (hN : 2 ≤ N) :
    genCriticalBiasPool N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBiasPool N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  exact _root_.CrawfordSobel.GeneralTilt.genCriticalBiasPool_hasDerivAt hh hN

/-- **Smooth exact existence interval.** For `h ∈ C¹[0,1]` and `N ≥ 2`, for every `ε` near `0` the
set of biases admitting a size-`N` equilibrium is exactly `[0, b̄(ε))`, where
`b̄ = genCriticalBiasPool N h` is positive at `ε` and continuously differentiable at `ε`. -/
theorem genBiasSetPool_eventually_Ico (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hN : 2 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      genBiasSetPool N h ε = Set.Ico 0 (genCriticalBiasPool N h ε) ∧
      0 < genCriticalBiasPool N h ε ∧
      ContDiffAt ℝ 1 (fun e => genCriticalBiasPool N h e) ε := by
  exact _root_.CrawfordSobel.GeneralTilt.genBiasSetPool_eventually_Ico hh hN

/-- **Same mean and variance, opposite fate of three-cell talk at `b = 1/12`.** For every
sufficiently small `ε > 0`, both priors `1 + ε h` and `1 - ε h`, `h = shiftedLegendre3`, are
probability measures on `[0,1]` with positive density there and with the uniform mean `1/2` and
variance `1/12`. Yet at the bias `1/12` (the uniform critical bias for `N = 3`) a size-3
equilibrium exists under `1 + ε h`, and none exists under `1 - ε h`. -/
theorem shiftedLegendre3_fixed_bias_separation :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ g ∈ ({shiftedLegendre3, fun θ => -shiftedLegendre3 θ} : Set (ℝ → ℝ)),
        IsProbabilityMeasure (genPrior g ε) ∧ (∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < genDensity g ε θ) ∧
        ∫ θ, θ ∂(genPrior g ε) = 1 / 2 ∧ ∫ θ, (θ - 1 / 2) ^ 2 ∂(genPrior g ε) = 1 / 12) ∧
      (1 / 12 : ℝ) ∈ genBiasSetPool 3 shiftedLegendre3 ε ∧
      (1 / 12 : ℝ) ∉ genBiasSetPool 3 (fun θ => -shiftedLegendre3 θ) ε := by
  exact _root_.CrawfordSobel.GeneralTilt.shiftedLegendre3_fixed_bias_separation

end Main

end GeneralTilt

end CrawfordSobel
