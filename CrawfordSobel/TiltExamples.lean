module

public import CrawfordSobel.TiltDerivative
public import CrawfordSobel.Examples

/-!
# Focused checks for the tilted-prior results

Concrete instances of the tilted-prior theorems. They exercise the genuine Bayesian posterior
(`tiltCentroid` is the conditional mean of the density `1 + e (2θ - 1)`), the all-action sender
characterization, the collapsed first cell at the critical bias, and the sign and size of the
comparative static.
-/

@[expose] public section

namespace CrawfordSobel

open Set MeasureTheory

/-- The receiver's action after the whole interval at tilt `1/2` is the posterior mean `7/12`,
computed both in closed form and as the ratio of integrals against the density. -/
example : tiltCentroid (1 / 2) 0 1 = 7 / 12 ∧
    tiltCentroid (1 / 2) 0 1 =
      (∫ θ in (0 : ℝ)..1, θ * tiltDensity (1 / 2) θ) / ∫ θ in (0 : ℝ)..1, tiltDensity (1 / 2) θ :=
  ⟨by norm_num [tiltCentroid],
    tiltCentroid_eq_ratio (by norm_num) (by norm_num) le_rfl zero_lt_one le_rfl⟩

/-- Two cells at tilt `1/2`: an equilibrium exists exactly when `b < 7/24` (uniform: `1/4`). -/
example (b : ℝ) (hb : 0 ≤ b) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
      IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (1 / 2) b σ y) ↔ b < 7 / 24 := by
  rw [tilt_two_cells_iff (by norm_num) (by norm_num) hb]; norm_num

/-- At the critical bias `7/24` there is no equilibrium with positive-length cells ... -/
example : ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
    IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (1 / 2) (7 / 24) σ y := by
  rw [tilt_two_cells_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- ... and the boundary profile is the collapsed one `t = (0, 0, 1)`: the degenerate first cell's
"centroid" is its point `0`, and the sender of type `0` is exactly indifferent. -/
example : tiltCentroid (1 / 2) 0 0 = 0 ∧
    (tiltCentroid (1 / 2) 0 0 + tiltCentroid (1 / 2) 0 1) / 2 - 7 / 24 = 0 := by
  norm_num [tiltCentroid]

/-- Three cells: at the uniform critical bias `1/12` an equilibrium exists under the positive tilt
`e = 1/2` ... -/
example : ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
    IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (1 / 2) (1 / 12) σ y :=
  tilt_pos_exists (N := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- ... but not under the negative tilt `e = -1/2`. -/
example : ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
    IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (-1 / 2) (1 / 12) σ y :=
  tilt_neg_no_equilibrium (N := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Three cells at the fixed bias `1/12`.** At `b = 1/12` (the uniform critical bias for
`N = 3`) a three-cell interval equilibrium exists under the upward tilt `e = 1/2`, but not under
the uniform prior `e = 0` (first cell collapses) nor under the downward tilt `e = -1/2`. -/
theorem tilt_three_cells_at_uniform_critical :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (1 / 2) (1 / 12) σ y) ∧
    (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium 0 (1 / 12) σ y) ∧
    (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (-1 / 2) (1 / 12) σ y) := by
  refine ⟨tilt_pos_exists (N := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ?_,
    tilt_neg_no_equilibrium (N := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  rintro ⟨t, σ, y, ht, hσ, he⟩
  exact example_zero_width.2.2.1 ⟨t, σ, y, ht, hσ, isTiltEquilibrium_zero_iff.mp he⟩

/-- With no tilt the critical bias is the uniform one, `1/12` for three cells. -/
example : tiltCriticalBias 3 0 = 1 / 12 := by
  rw [tiltCriticalBias_zero (by norm_num)]; norm_num

/-- Global signs for three cells. -/
example : 1 / 12 < tiltCriticalBias 3 (1 / 2) ∧ tiltCriticalBias 3 (-(1 / 2)) < 1 / 12 := by
  have h1 := tiltCriticalBias_pos_gt (N := 3) (e := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := tiltCriticalBias_neg_lt (N := 3) (e := -(1 / 2)) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- Derivative at `e = 0`: `1/12` for two cells (matching the exact threshold `1/4 + e/12`). -/
example : HasDerivAt (tiltCriticalBias 2) (1 / 12) 0 := by
  have := tiltCriticalBias_hasDerivAt (N := 2) le_rfl
  norm_num at this
  exact this

/-- Derivative at `e = 0`: `7/324` for three cells. -/
example : HasDerivAt (tiltCriticalBias 3) (7 / 324) 0 := by
  have := tiltCriticalBias_hasDerivAt (N := 3) (by norm_num)
  norm_num at this
  exact this

end CrawfordSobel
