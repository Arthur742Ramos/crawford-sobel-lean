module

public import CrawfordSobel.TiltCentroid
public import CrawfordSobel.Posterior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The receiver's problem under the tilted prior

For an interval strategy with positive-length cells and `|e| < 1`:

* the Bayes posterior after message `m` is the tilted prior conditioned on the closed cell
  (`tiltPosterior_eq_cond_cell`), whatever the tie assignment;
* the conditional expected loss is the normalised integral
  `(∫_cell f)⁻¹ ∫_cell f(θ) (a - θ)² dθ` with `f = tiltDensity e` (`tiltCondExpLoss_eq`);
* it exceeds its value at the centroid by exactly `(a - centroid)²`
  (`tiltCondExpLoss_sub_centroid`), so the unique best response is the centroid
  (`tilt_receiver_bestResponse_iff`), which is the ratio `∫ θ f / ∫ f`
  (`tiltCentroid_eq_ratio`).
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

variable {N : ℕ} {t : ℕ → ℝ} {e : ℝ}

/-- Integral of a cubic polynomial. -/
theorem integral_cubic (c0 c1 c2 c3 p q : ℝ) :
    ∫ θ in p..q, (c0 + (c1 * θ ^ 1 + (c2 * θ ^ 2 + c3 * θ ^ 3))) =
      c0 * (q - p) + c1 * (q ^ 2 - p ^ 2) / 2 + c2 * (q ^ 3 - p ^ 3) / 3 +
        c3 * (q ^ 4 - p ^ 4) / 4 := by
  have hi : ∀ (c : ℝ) (n : ℕ), IntervalIntegrable (fun θ : ℝ => c * θ ^ n) volume p q :=
    fun c n => (by fun_prop : Continuous fun θ : ℝ => c * θ ^ n).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hi c1 1).add ((hi c2 2).add (hi c3 3))),
    intervalIntegral.integral_add (hi c1 1) ((hi c2 2).add (hi c3 3)),
    intervalIntegral.integral_add (hi c2 2) (hi c3 3)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  ring

/-- `∫_p^q f = (q - p) · D(p,q)`. -/
theorem integral_tiltDensity (e p q : ℝ) :
    ∫ θ in p..q, tiltDensity e θ = (q - p) * tiltDen e p q := by
  have : ∀ θ : ℝ, tiltDensity e θ = (1 - e) + (2 * e * θ ^ 1 + (0 * θ ^ 2 + 0 * θ ^ 3)) := by
    intro θ; unfold tiltDensity; ring
  simp_rw [this]
  rw [integral_cubic]; unfold tiltDen; ring

/-- `∫_p^q θ f(θ) dθ = (q - p) · numerator of the centroid`. -/
theorem integral_mul_tiltDensity (e p q : ℝ) :
    ∫ θ in p..q, θ * tiltDensity e θ =
      (q - p) * ((1 - e) * (p + q) / 2 + 2 * e * (p ^ 2 + p * q + q ^ 2) / 3) := by
  have : ∀ θ : ℝ, θ * tiltDensity e θ = 0 + ((1 - e) * θ ^ 1 + (2 * e * θ ^ 2 + 0 * θ ^ 3)) := by
    intro θ; unfold tiltDensity; ring
  simp_rw [this]
  rw [integral_cubic]; ring

/-- Closed form of `∫_p^q f(θ) (a - θ)² dθ`. -/
theorem integral_tiltDensity_mul_sq (e a p q : ℝ) :
    ∫ θ in p..q, tiltDensity e θ * (a - θ) ^ 2 =
      (1 - e) * a ^ 2 * (q - p) + (2 * e * a ^ 2 - 2 * a * (1 - e)) * (q ^ 2 - p ^ 2) / 2 +
        ((1 - e) - 4 * e * a) * (q ^ 3 - p ^ 3) / 3 + 2 * e * (q ^ 4 - p ^ 4) / 4 := by
  have : ∀ θ : ℝ, tiltDensity e θ * (a - θ) ^ 2 = (1 - e) * a ^ 2 +
      ((2 * e * a ^ 2 - 2 * a * (1 - e)) * θ ^ 1 + (((1 - e) - 4 * e * a) * θ ^ 2 +
        2 * e * θ ^ 3)) := by
    intro θ; unfold tiltDensity; ring
  simp_rw [this]
  rw [integral_cubic]

/-- At `e = 0` the tilted prior is the uniform prior. -/
theorem tiltPrior_zero : tiltPrior 0 = prior := by
  unfold tiltPrior prior tiltDensity
  simp only [zero_mul, add_zero, ENNReal.ofReal_one]
  exact withDensity_one

/-- The tilted prior is a probability measure for `|e| ≤ 1`. -/
theorem tiltPrior_univ (he1 : -1 ≤ e) (he2 : e ≤ 1) : tiltPrior e univ = 1 := by
  unfold tiltPrior
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_tiltDensity]
    unfold tiltDen; norm_num
  · exact (by unfold tiltDensity; fun_prop : Continuous (tiltDensity e)).integrableOn_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun θ hθ => ?_)
    show (0 : ℝ) ≤ tiltDensity e θ
    unfold tiltDensity
    rcases le_or_gt 0 e with h | h
    · nlinarith [hθ.1, mul_nonneg h hθ.1]
    · nlinarith [hθ.2, mul_nonneg (neg_nonneg.mpr h.le) (by linarith [hθ.2] : (0 : ℝ) ≤ 1 - θ)]

/-- Integration against the tilted prior restricted to a cell inside `[0,1]`. -/
theorem integral_tiltPrior_restrict (he1 : -1 < e) (he2 : e < 1) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) (L : ℝ → ℝ) :
    ∫ θ, L θ ∂((tiltPrior e).restrict (Icc p q)) = ∫ θ in p..q, tiltDensity e θ * L θ := by
  have hsub : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp hq
  unfold tiltPrior
  rw [restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub]
  have hmeas : Measurable fun θ => ENNReal.ofReal (tiltDensity e θ) :=
    ENNReal.measurable_ofReal.comp
      (by unfold tiltDensity; fun_prop : Continuous (tiltDensity e)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le hpq] at hθ
  have h0 : 0 ≤ tiltDensity e θ :=
    (tiltDensity_pos he1 he2 (hp.trans hθ.1) (hθ.2.trans hq)).le
  simp only [smul_eq_mul, ENNReal.toReal_ofReal h0]

/-- Mass of a cell under the tilted prior. -/
theorem tiltPrior_cell_toReal (he1 : -1 < e) (he2 : e < 1) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ 1) :
    ((tiltPrior e) (Icc p q)).toReal = (q - p) * tiltDen e p q := by
  have := integral_tiltPrior_restrict he1 he2 hp hpq hq (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at this
  rw [this, integral_tiltDensity]

/-- **Posterior under the tilted prior.** For an interval strategy the Bayes posterior after
message `m` is the tilted prior conditioned on the closed cell `[t m, t (m+1)]`. -/
theorem tiltPosterior_eq_cond_cell {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) :
    tiltPosterior e σ m = ProbabilityTheory.cond (tiltPrior e) (Icc (t m) (t ((m : ℕ) + 1))) := by
  set S := σ ⁻¹' {m}
  set C := Icc (t m) (t ((m : ℕ) + 1))
  have hae : S ∩ Icc (0 : ℝ) 1 =ᵐ[volume] C := by
    have h1 : S ∩ Icc (0 : ℝ) 1 ≤ᵐ[volume] C :=
      ae_of_all _ fun x hx => hσ.preimage_subset m hx
    have h2 : Ioo (t m) (t ((m : ℕ) + 1)) ≤ᵐ[volume] S ∩ Icc (0 : ℝ) 1 :=
      ae_of_all _ fun x hx => hσ.Ioo_subset ht m hx
    have h3 : C ≤ᵐ[volume] Ioo (t m) (t ((m : ℕ) + 1)) :=
      (Ioo_ae_eq_Icc (μ := volume)).symm.subset
    exact h1.antisymm (h3.trans h2)
  have hCsub : C ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (ht.nonneg m.isLt.le) (ht.le_one m.isLt)
  have hν : S =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] C := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (hae.mono fun x hx hxI => ?_)
    exact ⟨fun h => hx.mp ⟨h, hxI⟩, fun h => (hx.mpr h).1⟩
  have hμ : S =ᵐ[tiltPrior e] C :=
    hν.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  unfold tiltPosterior ProbabilityTheory.cond
  rw [measure_congr hμ, Measure.restrict_congr_set hμ]

/-- **Conditional expected loss as a normalised integral** under the tilted prior. -/
theorem tiltCondExpLoss_eq {σ : ℝ → Fin N} (he1 : -1 < e) (he2 : e < 1) (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    tiltCondExpLoss e σ m a =
      (∫ θ in t m..t ((m : ℕ) + 1), tiltDensity e θ)⁻¹ *
        ∫ θ in t m..t ((m : ℕ) + 1), tiltDensity e θ * (a - θ) ^ 2 := by
  have hp := ht.nonneg m.isLt.le
  have hq := ht.le_one m.isLt
  have hpq := (ht.lt_succ m m.isLt).le
  unfold tiltCondExpLoss
  rw [tiltPosterior_eq_cond_cell ht hσ, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, tiltPrior_cell_toReal he1 he2 hp hpq hq,
    integral_tiltPrior_restrict he1 he2 hp hpq hq, integral_tiltDensity, smul_eq_mul]
  rfl

/-- The centroid is the ratio of the first moment to the mass. -/
theorem tiltCentroid_eq_ratio (he1 : -1 < e) (he2 : e < 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ 1) :
    tiltCentroid e p q = (∫ θ in p..q, θ * tiltDensity e θ) / ∫ θ in p..q, tiltDensity e θ := by
  have hD := tiltDen_pos he1 he2 hp (by linarith) (by linarith) hq
  rw [integral_mul_tiltDensity, integral_tiltDensity]
  unfold tiltCentroid tiltDen at *
  have hw : q - p ≠ 0 := by linarith
  rw [mul_div_mul_left _ _ hw]

/-- **Loss above the centroid.** The conditional expected loss of `a` exceeds that of the cell
centroid by exactly `(a - centroid)²`. -/
theorem tiltCondExpLoss_sub_centroid {σ : ℝ → Fin N} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    tiltCondExpLoss e σ m a - tiltCondExpLoss e σ m (tiltCentroid e (t m) (t ((m : ℕ) + 1))) =
      (a - tiltCentroid e (t m) (t ((m : ℕ) + 1))) ^ 2 := by
  have hp := ht.nonneg m.isLt.le
  have hq := ht.le_one m.isLt
  have hpq := ht.lt_succ m m.isLt
  set p := t m
  set q := t ((m : ℕ) + 1)
  have hD := tiltDen_pos he1 he2 hp (by linarith) (by linarith) hq
  rw [tiltCondExpLoss_eq he1 he2 ht hσ, tiltCondExpLoss_eq he1 he2 ht hσ,
    integral_tiltDensity, integral_tiltDensity_mul_sq, integral_tiltDensity_mul_sq]
  set c := tiltCentroid e p q
  have hc : c * tiltDen e p q = (1 - e) * (p + q) / 2 + 2 * e * (p ^ 2 + p * q + q ^ 2) / 3 := by
    simp only [c, tiltCentroid]
    exact div_mul_cancel₀ _ hD.ne'
  have hw : q - p ≠ 0 := by linarith
  rw [← mul_sub, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero hw hD.ne')]
  unfold tiltDen at hc ⊢
  linear_combination (2 : ℝ) * (a - c) * (q - p) * hc

/-- **Unique receiver best response under the tilted prior**: the cell centroid. -/
theorem tilt_receiver_bestResponse_iff {σ : ℝ → Fin N} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    (∀ a' : ℝ, tiltCondExpLoss e σ m a ≤ tiltCondExpLoss e σ m a') ↔
      a = tiltCentroid e (t m) (t ((m : ℕ) + 1)) := by
  have key := tiltCondExpLoss_sub_centroid he1 he2 ht hσ m
  constructor
  · intro h
    have h1 := h (tiltCentroid e (t m) (t ((m : ℕ) + 1)))
    have h2 := key a
    nlinarith [sq_nonneg (a - tiltCentroid e (t m) (t ((m : ℕ) + 1)))]
  · rintro rfl a'
    have := key a'
    nlinarith [sq_nonneg (a' - tiltCentroid e (t m) (t ((m : ℕ) + 1)))]

end CrawfordSobel
