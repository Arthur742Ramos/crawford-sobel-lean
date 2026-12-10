module

public import CrawfordSobel.Cutoffs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The receiver's problem

For an interval strategy with positive-length cells:

* the Bayes posterior after message `m` is the uniform distribution on the cell
  `[t m, t (m+1)]` (`posterior_eq_uniform`);
* the conditional expected loss equals the normalised integral
  `(t (m+1) - t m)⁻¹ * ∫_{t m}^{t (m+1)} (a - θ)² dθ`, which in closed form is
  `(a - midpoint)² + (length)² / 12` (`condExpLoss_eq`);
* hence the unique best response among all real actions is the cell midpoint.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

variable {N : ℕ} {t : ℕ → ℝ}

/-- `∫_p^q (a - θ)² dθ = ((a - p)³ - (a - q)³) / 3`. -/
theorem integral_sq_sub (a p q : ℝ) :
    ∫ θ in p..q, (a - θ) ^ 2 = ((a - p) ^ 3 - (a - q) ^ 3) / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) a, integral_pow]
  push_cast
  ring

/-- **Posterior is uniform on the cell.** For an interval strategy, the Bayes posterior after
message `m` equals Lebesgue measure conditioned on the closed cell `[t m, t (m+1)]`, i.e. the
uniform distribution on that cell. Boundary tie assignments are irrelevant because the
boundary is Lebesgue-null. -/
theorem posterior_eq_uniform {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) :
    posterior σ m = ProbabilityTheory.cond volume (Icc (t m) (t ((m : ℕ) + 1))) := by
  have hae : σ ⁻¹' {m} ∩ Icc (0 : ℝ) 1 =ᵐ[volume] Icc (t m) (t ((m : ℕ) + 1)) := by
    have h1 : σ ⁻¹' {m} ∩ Icc (0 : ℝ) 1 ≤ᵐ[volume] Icc (t m) (t ((m : ℕ) + 1)) :=
      ae_of_all _ fun x hx => hσ.preimage_subset m hx
    have h2 : Ioo (t m) (t ((m : ℕ) + 1)) ≤ᵐ[volume] σ ⁻¹' {m} ∩ Icc (0 : ℝ) 1 :=
      ae_of_all _ fun x hx => hσ.Ioo_subset ht m hx
    have h3 : Icc (t m) (t ((m : ℕ) + 1)) ≤ᵐ[volume] Ioo (t m) (t ((m : ℕ) + 1)) :=
      (Ioo_ae_eq_Icc (μ := volume)).symm.subset
    exact h1.antisymm (h3.trans h2)
  unfold posterior ProbabilityTheory.cond prior
  rw [Measure.restrict_restrict' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc,
    Measure.restrict_congr_set hae, measure_congr hae]

/-- The receiver's conditional expected loss is the normalised integral of the loss over the
cell, under the explicit uniform posterior. -/
theorem condExpLoss_eq_normalized_integral {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    condExpLoss σ m a =
      (t ((m : ℕ) + 1) - t m)⁻¹ * ∫ θ in t m..t ((m : ℕ) + 1), (a - θ) ^ 2 := by
  have hlt := ht.lt_succ m m.isLt
  unfold condExpLoss
  rw [posterior_eq_uniform ht hσ m, ProbabilityTheory.cond, integral_smul_measure,
    Real.volume_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlt.le]
  rfl

/-- Closed form of the receiver's conditional expected loss: squared distance to the cell
midpoint plus the variance `L² / 12` of the uniform distribution on the cell. -/
theorem condExpLoss_eq {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) (a : ℝ) :
    condExpLoss σ m a =
      (a - (t m + t ((m : ℕ) + 1)) / 2) ^ 2 + (t ((m : ℕ) + 1) - t m) ^ 2 / 12 := by
  have hlt := ht.lt_succ m m.isLt
  rw [condExpLoss_eq_normalized_integral ht hσ, integral_sq_sub]
  have hne : t ((m : ℕ) + 1) - t m ≠ 0 := by linarith
  field_simp
  ring

/-- **Unique receiver best response.** After message `m`, an action `a` minimises the
receiver's posterior expected loss over all real actions iff `a` is the cell midpoint. -/
theorem receiver_bestResponse_iff {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    (∀ a' : ℝ, condExpLoss σ m a ≤ condExpLoss σ m a') ↔ a = (t m + t ((m : ℕ) + 1)) / 2 := by
  simp only [condExpLoss_eq ht hσ]
  constructor
  · intro h
    have := h ((t m + t ((m : ℕ) + 1)) / 2)
    nlinarith [sq_nonneg (a - (t m + t ((m : ℕ) + 1)) / 2)]
  · rintro rfl a'
    nlinarith [sq_nonneg (a' - (t m + t ((m : ℕ) + 1)) / 2)]

end CrawfordSobel
