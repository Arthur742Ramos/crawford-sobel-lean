module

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

namespace Main

variable {N : ℕ}

/-- **Threshold structure.** For `N ≥ 2`, the set of biases admitting a size-`N` tilted
equilibrium is `[0, tiltCriticalBias N e)` or `[0, tiltCriticalBias N e]`. -/
theorem tiltBiasSet_threshold {e : ℝ} (hN : 2 ≤ N) (he1 : -1 < e) (he2 : e < 1) :
    (∀ b, 0 ≤ b → b < tiltCriticalBias N e → b ∈ tiltBiasSet N e) ∧
      ∀ b ∈ tiltBiasSet N e, b ≤ tiltCriticalBias N e := by
  exact CrawfordSobel.tiltBiasSet_threshold hN he1 he2

/-- **Normalisation.** With no tilt the critical bias is the uniform (Crawford–Sobel) one,
`1 / (2 N (N - 1))`. -/
theorem tiltCriticalBias_zero (hN : 2 ≤ N) :
    tiltCriticalBias N 0 = 1 / (2 * N * ((N : ℝ) - 1)) := by
  exact CrawfordSobel.tiltCriticalBias_zero hN

/-- **Sign relative to uniform, upward tilt.** For every `N ≥ 2` and `0 < e < 1`, the critical
bias strictly exceeds the uniform one. (A comparison with `e = 0` only, not monotonicity in `e`.) -/
theorem tiltCriticalBias_pos_gt {e : ℝ} (hN : 2 ≤ N) (he0 : 0 < e) (he2 : e < 1) :
    1 / (2 * N * ((N : ℝ) - 1)) < tiltCriticalBias N e := by
  exact CrawfordSobel.tiltCriticalBias_pos_gt hN he0 he2

/-- **Sign relative to uniform, downward tilt.** For every `N ≥ 2` and `-1 < e < 0`, the critical
bias is strictly below the uniform one. (A comparison with `e = 0` only, not monotonicity in
`e`.) -/
theorem tiltCriticalBias_neg_lt {e : ℝ} (hN : 2 ≤ N) (he1 : -1 < e) (he0 : e < 0) :
    tiltCriticalBias N e < 1 / (2 * N * ((N : ℝ) - 1)) := by
  exact CrawfordSobel.tiltCriticalBias_neg_lt hN he1 he0

/-- **Exact derivative at the uniform prior.** For every `N ≥ 2` the critical bias is
differentiable in the tilt at `e = 0`, with derivative `(N² - N + 1) / (9 N² (N - 1)²)`. -/
theorem tiltCriticalBias_hasDerivAt (hN : 2 ≤ N) :
    HasDerivAt (tiltCriticalBias N)
      (((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2)) 0 := by
  exact CrawfordSobel.tiltCriticalBias_hasDerivAt hN

/-- **Three cells at the fixed bias `1/12`.** At `b = 1/12`, the uniform critical bias for
`N = 3`, a three-cell interval equilibrium exists under the upward tilt `e = 1/2`, but none exists
under the uniform prior `e = 0` or under the downward tilt `e = -1/2`. -/
theorem tilt_three_cells_at_uniform_critical :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (1 / 2) (1 / 12) σ y) ∧
    (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium 0 (1 / 12) σ y) ∧
    (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (-1 / 2) (1 / 12) σ y) := by
  exact CrawfordSobel.tilt_three_cells_at_uniform_critical

end Main

end CrawfordSobel
