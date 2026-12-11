module

public import GeneralTilt.Pooling
public import GeneralTilt.SmoothBayes

/-!
# Null-measurability cannot be dropped from the message-merging reduction

`genBiasSetPool_eq_genBiasSet` (Proposition E) assumes that every message set `σ⁻¹' {m}` is
null-measurable. That assumption matters. Without it, the Bayes posterior
`ProbabilityTheory.cond μ S = (μ S)⁻¹ • μ.restrict S` sees only a measurable hull of `S`.
Two disjoint message sets can then have overlapping hulls, so the posteriors no longer add up
to the prior on the pooled cell. This file gives an explicit counterexample for the uniform prior
and `N = 2`.

* `exists_flip_set`: there is `V ⊆ ℝ` and, arbitrarily close to `0`, translations `w` with
  `x + w ∈ V ↔ x ∉ V` for all `x`. Take `V = {x | ⌊φ x⌋ even}` for a `ℚ`-linear `φ : ℝ → ℚ`
  that vanishes on `ℚ` and is nonzero at `√2`.
* `volume_eq_zero_of_flip` (Steinhaus): a measurable set lying inside `V` or inside `Vᶜ` is null.
  So `V` and `Vᶜ` meet every set of positive measure.
* `pool_counterexample`: with three messages, the sender sends message `0` on `[0, 1/25]`. On
  `(1/25, 1]` the sender sends message `1` on `(1/25, 1/5] ∪ ((13/25, 1] ∩ V)` and message `2` on
  the rest. The posteriors are uniform on `(1/25, 1/5] ∪ (13/25, 1]` and on `(1/5, 1]`, which
  have the same mean `3/5`. So the profile with actions `(1/50, 3/5, 3/5)` is an equilibrium
  with two distinct on-path actions at bias `27/100`.
* `not_mem_genBiasSetPool`: no equilibrium with null-measurable message sets and two on-path
  actions exists at that bias, because the uniform two-cell threshold is `1/4`. Hence
  `genBiasSetPoolAny 2 0 0 ≠ genBiasSetPool 2 0 0`, and some message set of the counterexample is
  not null-measurable (`exists_not_nullMeasurableSet`).
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Filter Topology MeasureTheory
open scoped Pointwise

/-- Biases admitting a size-`N` pure-strategy equilibrium with any finite message set and **no**
measurability requirement on the message sets. -/
def genBiasSetPoolAny (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (M : ℕ) (σ : ℝ → Fin M) (y : Fin M → ℝ),
    IsGenEquilibrium h ε b σ y ∧ (onPathActions h ε σ y).card = N}

theorem genBiasSetPool_subset_any (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) :
    genBiasSetPool N h ε ⊆ genBiasSetPoolAny N h ε := by
  rintro b ⟨hb, M, σ, y, -, heq, hcard⟩
  exact ⟨hb, M, σ, y, heq, hcard⟩

/-! ### A set whose parity flips under small translations -/

/-- There is `V ⊆ ℝ` such that, arbitrarily close to `0`, some translation exchanges `V` and
`Vᶜ`. -/
theorem exists_flip_set :
    ∃ V : Set ℝ, ∀ δ > 0, ∃ w : ℝ, |w| < δ ∧ ∀ x, (x + w ∈ V ↔ x ∉ V) := by
  set p : Submodule ℚ ℝ := Submodule.span ℚ {1}
  have hx : Real.sqrt 2 ∉ p := by
    intro hm
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hm
    apply irrational_sqrt_two
    exact ⟨q, by rw [← hq, Rat.smul_one_eq_cast]⟩
  obtain ⟨f, hf, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hf1 : ∀ q : ℚ, f (q : ℝ) = 0 := by
    intro q
    have hq : (q : ℝ) ∈ p := Submodule.mem_span_singleton.mpr ⟨q, Rat.smul_one_eq_cast ℝ q⟩
    have h2 : f (q : ℝ) ∈ p.map f := Submodule.mem_map_of_mem hq
    rw [hfp] at h2
    exact (Submodule.mem_bot ℚ).mp h2
  set a : ℝ := (f (Real.sqrt 2))⁻¹ • Real.sqrt 2
  have ha : f a = 1 := by
    simp only [a, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hf
  refine ⟨{x | Even ⌊f x⌋}, fun δ hδ => ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - δ < a by linarith)
  refine ⟨a - q, ?_, fun x => ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · have hfx : f (x + (a - q)) = f x + 1 := by rw [map_add, map_sub, ha, hf1, sub_zero]
    simp only [mem_ofPred_eq, hfx, Int.floor_add_one, Int.even_add_one]

/-- **Steinhaus**: a measurable set on which membership in a flip set `V` is constant is null. -/
theorem volume_eq_zero_of_flip {V : Set ℝ}
    (hV : ∀ δ > 0, ∃ w : ℝ, |w| < δ ∧ ∀ x, (x + w ∈ V ↔ x ∉ V))
    {F : Set ℝ} (hF : MeasurableSet F) (hFV : ∀ x ∈ F, ∀ y ∈ F, (x ∈ V ↔ y ∈ V)) :
    volume F = 0 := by
  by_contra hne
  have hS := Measure.sub_mem_nhds_zero_of_addHaar_pos volume F hF (pos_iff_ne_zero.mpr hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨w, hw, hflip⟩ := hV δ hδ
  have hwF : w ∈ F - F := hball (by simpa [Real.dist_eq] using hw)
  obtain ⟨x, hx, y, hy, rfl⟩ := hwF
  have h1 := hflip y
  rw [show y + (x - y) = x by ring] at h1
  have h2 := hFV x hx y hy
  tauto

/-- If every measurable part of `T` missing `S ⊆ T` is null, `S` and `T` have the same
restriction (whether or not `S` is measurable). -/
theorem restrict_eq_of_null_gap {μ : Measure ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hT : MeasurableSet T)
    (hgap : ∀ F, MeasurableSet F → F ⊆ T → (∀ x ∈ F, x ∉ S) → μ F = 0) :
    μ.restrict S = μ.restrict T := by
  ext E hE
  rw [Measure.restrict_apply hE, Measure.restrict_apply hE]
  refine le_antisymm (measure_mono (inter_subset_inter_right _ hST)) ?_
  set G := toMeasurable μ (E ∩ S)
  have hF : μ ((E ∩ T) \ G) = 0 :=
    hgap _ ((hE.inter hT).diff (measurableSet_toMeasurable _ _)) (fun x hx => hx.1.2)
      fun x hx hxS => hx.2 (subset_toMeasurable _ _ ⟨hx.1.1, hxS⟩)
  calc μ (E ∩ T) ≤ μ (G ∪ (E ∩ T) \ G) :=
        measure_mono ((subset_union_right : E ∩ T ⊆ G ∪ (E ∩ T)).trans union_sdiff_self.superset)
    _ ≤ μ G + μ ((E ∩ T) \ G) := measure_union_le _ _
    _ = μ (E ∩ S) := by rw [hF, add_zero, measure_toMeasurable]

/-! ### Uniform posteriors -/

theorem genPrior_zero (h : ℝ → ℝ) : genPrior h 0 = volume.restrict (Icc (0 : ℝ) 1) := by
  unfold genPrior genDensity
  simp only [zero_mul, add_zero, ENNReal.ofReal_one]
  exact withDensity_one

theorem cond_eq_of_restrict_eq {μ ν : Measure ℝ} {S T : Set ℝ} (h : μ.restrict S = ν.restrict T) :
    ProbabilityTheory.cond μ S = ProbabilityTheory.cond ν T := by
  unfold ProbabilityTheory.cond
  rw [← Measure.restrict_apply_univ S, h, Measure.restrict_apply_univ]

theorem integral_cond_volume (T : Set ℝ) (f : ℝ → ℝ) :
    ∫ θ, f θ ∂(ProbabilityTheory.cond volume T) = (volume.real T)⁻¹ * ∫ θ in T, f θ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- Quadratic loss decomposes around the mean of a probability measure. -/
theorem integral_sq_sub_mean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : Integrable (fun θ => θ) ν) (h2 : Integrable (fun θ => θ ^ 2) ν) (a : ℝ) :
    ∫ θ, (a - θ) ^ 2 ∂ν = ∫ θ, (∫ x, x ∂ν - θ) ^ 2 ∂ν + (a - ∫ x, x ∂ν) ^ 2 := by
  have key : ∀ c : ℝ, ∫ θ, (c - θ) ^ 2 ∂ν = c ^ 2 - 2 * c * ∫ x, x ∂ν + ∫ θ, θ ^ 2 ∂ν := by
    intro c
    have hfun : (fun θ : ℝ => (c - θ) ^ 2) = fun θ => (c ^ 2 + (-2 * c) * θ) + θ ^ 2 := by
      ext; ring
    rw [hfun, integral_add (f := fun θ => c ^ 2 + (-2 * c) * θ) (g := fun θ => θ ^ 2)
      ((integrable_const _).add (h1.const_mul _)) h2,
      integral_add (f := fun _ => c ^ 2) (g := fun θ => (-2 * c) * θ)
        (integrable_const _) (h1.const_mul _), integral_const,
      integral_const_mul (-2 * c) fun x : ℝ => x]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [key, key]; ring

/-- On a bounded set of positive measure the receiver's unique best response to the uniform
posterior is its mean. -/
theorem cond_volume_bestResponse {T : Set ℝ} (hTI : T ⊆ Icc 0 1)
    (hpos : volume T ≠ 0) (a : ℝ) :
    ∫ θ, (∫ x, x ∂(ProbabilityTheory.cond volume T) - θ) ^ 2 ∂(ProbabilityTheory.cond volume T) ≤
      ∫ θ, (a - θ) ^ 2 ∂(ProbabilityTheory.cond volume T) := by
  have hfin : volume T ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hTI)
  have := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hpos hfin
  have hint : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f (ProbabilityTheory.cond volume T) := by
    intro f hf
    refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hpos)
    exact (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set hTI
  have := integral_sq_sub_mean (hint _ continuous_id) (hint _ (continuous_pow 2)) a
  rw [this]
  nlinarith [sq_nonneg (a - ∫ x, x ∂(ProbabilityTheory.cond volume T))]

theorem volume_real_Ioc' {p q : ℝ} (hpq : p ≤ q) : volume.real (Ioc p q) = q - p := by
  rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

theorem integral_id_Ioc {p q : ℝ} (hpq : p ≤ q) : ∫ θ in Ioc p q, θ = (q ^ 2 - p ^ 2) / 2 := by
  rw [← intervalIntegral.integral_of_le hpq, integral_id]

/-! ### The counterexample -/

open Classical in
/-- Message `0` on `[0, 1/25]`; message `1` on `(1/25, 1/5] ∪ ((13/25, 1] ∩ V)`; message `2`
otherwise. -/
noncomputable def poolSigma (V : Set ℝ) (θ : ℝ) : Fin 3 :=
  if θ ≤ 1 / 25 then 0
  else if θ ≤ 1 / 5 ∨ (13 / 25 < θ ∧ θ ≤ 1 ∧ θ ∈ V) then 1 else 2

/-- Actions: the first cell's midpoint, then `3/5` for both pooled messages. -/
noncomputable def poolY : Fin 3 → ℝ := ![1 / 50, 3 / 5, 3 / 5]

/-- The measurable cell each message set "looks like" to the posterior. -/
noncomputable def poolHull : Fin 3 → Set ℝ := ![Icc 0 (1 / 25),
  Ioc (1 / 25) (1 / 5) ∪ Ioc (13 / 25) 1, Ioc (1 / 5) 1]

theorem poolHull_zero : poolHull 0 = Icc 0 (1 / 25) := rfl
theorem poolHull_one : poolHull 1 = Ioc (1 / 25) (1 / 5) ∪ Ioc (13 / 25) 1 := rfl
theorem poolHull_two : poolHull 2 = Ioc (1 / 5) 1 := rfl

theorem poolY_zero : poolY 0 = 1 / 50 := rfl
theorem poolY_one : poolY 1 = 3 / 5 := rfl
theorem poolY_two : poolY 2 = 3 / 5 := rfl

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (m : Fin 3) : P m := by
  match m with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

theorem poolHull_measurable : ∀ m, MeasurableSet (poolHull m) :=
  fin3_cases measurableSet_Icc (measurableSet_Ioc.union measurableSet_Ioc) measurableSet_Ioc

theorem poolHull_subset : ∀ m, poolHull m ⊆ Icc 0 1 := by
  refine fin3_cases ?_ ?_ ?_
  · rw [poolHull_zero]; exact Icc_subset_Icc le_rfl (by norm_num)
  · rw [poolHull_one]
    exact union_subset ((Ioc_subset_Icc_self).trans (Icc_subset_Icc (by norm_num) (by norm_num)))
      ((Ioc_subset_Icc_self).trans (Icc_subset_Icc (by norm_num) le_rfl))
  · rw [poolHull_two]
    exact (Ioc_subset_Icc_self).trans (Icc_subset_Icc (by norm_num) le_rfl)

theorem volume_real_Icc' {p q : ℝ} (hpq : p ≤ q) : volume.real (Icc p q) = q - p := by
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

theorem poolHull_mean : ∀ m,
    ∫ θ, θ ∂(ProbabilityTheory.cond volume (poolHull m)) = poolY m := by
  refine fin3_cases ?_ ?_ ?_
  · rw [integral_cond_volume, poolHull_zero, volume_real_Icc' (by norm_num),
      integral_Icc_eq_integral_Ioc, integral_id_Ioc (by norm_num), poolY_zero]
    norm_num
  · rw [integral_cond_volume, poolHull_one,
      measureReal_union (Ioc_disjoint_Ioc_of_le (by norm_num)) measurableSet_Ioc
        measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
      volume_real_Ioc' (by norm_num), volume_real_Ioc' (by norm_num),
      setIntegral_union (f := fun θ : ℝ => θ) (Ioc_disjoint_Ioc_of_le (by norm_num))
        measurableSet_Ioc continuous_id.integrableOn_Ioc continuous_id.integrableOn_Ioc,
      integral_id_Ioc (by norm_num), integral_id_Ioc (by norm_num), poolY_one]
    norm_num
  · rw [integral_cond_volume, poolHull_two, volume_real_Ioc' (by norm_num),
      integral_id_Ioc (by norm_num), poolY_two]
    norm_num

theorem poolHull_volume_ne_zero : ∀ m, volume (poolHull m) ≠ 0 := by
  refine fin3_cases ?_ ?_ ?_
  · rw [poolHull_zero, Real.volume_Icc]; norm_num
  · rw [poolHull_one]
    exact fun h0 => absurd (measure_mono_null subset_union_left h0) (by
      rw [Real.volume_Ioc]; norm_num)
  · rw [poolHull_two, Real.volume_Ioc]; norm_num

section Flip

variable {V : Set ℝ} (hV : ∀ δ > 0, ∃ w : ℝ, |w| < δ ∧ ∀ x, (x + w ∈ V ↔ x ∉ V))
include hV

/-- Each message's prior restriction equals that of its hull. -/
theorem pool_restrict :
    ∀ m, (genPrior (fun _ => 0) 0).restrict (poolSigma V ⁻¹' {m}) =
      volume.restrict (poolHull m) := by
  rw [genPrior_zero]
  have hnull : ∀ F, MeasurableSet F → ((∀ x ∈ F, x ∈ V) ∨ (∀ x ∈ F, x ∉ V)) →
      volume.restrict (Icc (0 : ℝ) 1) F = 0 := by
    intro F hF hFV
    refine nonpos_iff_eq_zero.mp ((Measure.restrict_le_self F).trans_eq ?_)
    exact volume_eq_zero_of_flip hV hF fun x hx y hy => by
        rcases hFV with h | h
        · exact ⟨fun _ => h y hy, fun _ => h x hx⟩
        · exact ⟨fun hxV => absurd hxV (h x hx), fun hyV => absurd hyV (h y hy)⟩
  refine fin3_cases ?_ ?_ ?_
  · -- message `0`: exactly `(-∞, 1/25]`
    have hpre : poolSigma V ⁻¹' {(0 : Fin 3)} = Iic (1 / 25) := by
      ext θ
      simp only [mem_preimage, mem_singleton_iff, mem_Iic, poolSigma]
      split_ifs with h1 h2 <;> simp_all
    rw [hpre, Measure.restrict_restrict measurableSet_Iic, poolHull_zero]
    congr 1
    ext θ
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  · -- message `1`: hull `(1/25, 1/5] ∪ (13/25, 1]`
    have hT := poolHull_measurable 1
    have hsub := poolHull_subset 1
    rw [restrict_eq_of_null_gap (T := poolHull 1) ?_ hT ?_,
      Measure.restrict_restrict hT, inter_eq_left.mpr hsub]
    · intro θ hθ
      simp only [mem_preimage, mem_singleton_iff, poolSigma] at hθ
      rw [poolHull_one]
      simp only [mem_union, mem_Ioc]
      split_ifs at hθ with h1 h2
      · exact absurd hθ (by decide)
      · rcases h2 with h2 | h2
        · exact Or.inl ⟨not_le.mp h1, h2⟩
        · exact Or.inr ⟨h2.1, h2.2.1⟩
      · exact absurd hθ (by decide)
    · intro F hF hFT hFS
      refine hnull F hF (Or.inr fun x hx hxV => hFS x hx ?_)
      have hxT := hFT hx
      rw [poolHull_one] at hxT
      simp only [mem_union, mem_Ioc] at hxT
      simp only [mem_preimage, mem_singleton_iff, poolSigma]
      rcases hxT with h | h
      · simp only [not_le.mpr h.1, h.2, true_or, ↓reduceIte]
      · have hx1 : ¬ x ≤ 1 / 25 := by linarith [h.1]
        simp only [hx1, h.1, h.2, hxV, and_self, or_true, ↓reduceIte]
  · -- message `2`: hull `(1/5, 1]`
    have hS : poolSigma V ⁻¹' {(2 : Fin 3)} ⊆ Ioi (1 / 5) := by
      intro θ hθ
      simp only [mem_preimage, mem_singleton_iff, poolSigma] at hθ
      split_ifs at hθ with h1 h2
      · exact absurd hθ (by decide)
      · exact absurd hθ (by decide)
      · exact not_le.mp fun h => h2 (Or.inl h)
    rw [restrict_eq_of_null_gap hS measurableSet_Ioi ?_,
      Measure.restrict_restrict measurableSet_Ioi]
    · congr 1
      ext θ
      rw [poolHull_two]
      simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
    · intro F hF hFT hFS
      refine hnull F hF (Or.inl fun x hx => ?_)
      have hx5 : (1 : ℝ) / 5 < x := hFT hx
      have hne := hFS x hx
      simp only [mem_preimage, mem_singleton_iff, poolSigma] at hne
      have hx1 : ¬ x ≤ 1 / 25 := by linarith
      have hx2 : ¬ x ≤ 1 / 5 := by linarith
      by_contra hxV
      simp only [hx1, hx2, hxV, and_false, or_false, ↓reduceIte] at hne
      exact hne trivial

theorem pool_posterior (m : Fin 3) :
    genPosterior (fun _ => 0) 0 (poolSigma V) m = ProbabilityTheory.cond volume (poolHull m) :=
  cond_eq_of_restrict_eq (pool_restrict hV m)

theorem pool_isGenEquilibrium :
    IsGenEquilibrium (fun _ => 0) 0 (27 / 100) (poolSigma V) poolY := by
  refine ⟨fun θ hθ m => ?_, fun m a => ?_⟩
  · unfold senderLoss
    unfold poolSigma
    split_ifs with h1 h2 <;> fin_cases m <;> simp [poolY] <;> nlinarith [hθ.1, hθ.2]
  · unfold genCondExpLoss receiverLoss
    rw [pool_posterior hV m]
    have := cond_volume_bestResponse (poolHull_subset m)
      (poolHull_volume_ne_zero m) a
    rw [poolHull_mean] at this
    simpa only [sq_abs, neg_sub, sub_sq'] using
      (show ∫ θ, (poolY m - θ) ^ 2 ∂(ProbabilityTheory.cond volume (poolHull m)) ≤
          ∫ θ, (a - θ) ^ 2 ∂(ProbabilityTheory.cond volume (poolHull m)) from this)

theorem pool_onPathActions :
    (onPathActions (fun _ => 0) 0 (poolSigma V) poolY).card = 2 := by
  classical
  have hpos : ∀ m : Fin 3, 0 < genPrior (fun _ => 0) 0 (poolSigma V ⁻¹' {m}) := by
    intro m
    rw [← Measure.restrict_apply_univ, pool_restrict hV m, Measure.restrict_apply_univ]
    exact pos_iff_ne_zero.mpr (poolHull_volume_ne_zero m)
  have himg : onPathActions (fun _ => 0) 0 (poolSigma V) poolY = {1 / 50, 3 / 5} := by
    unfold onPathActions
    rw [Finset.filter_true_of_mem fun m _ => hpos m]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl⟩; fin_cases m <;> simp [poolY]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [poolY]⟩
      · exact ⟨1, by simp [poolY]⟩
  rw [himg, Finset.card_pair (by norm_num)]

end Flip

/-! ### The comparison -/

/-- Without null-measurability, bias `27/100` admits an equilibrium with two on-path actions. -/
theorem mem_genBiasSetPoolAny : (27 / 100 : ℝ) ∈ genBiasSetPoolAny 2 (fun _ => 0) 0 := by
  obtain ⟨V, hV⟩ := exists_flip_set
  exact ⟨by norm_num, 3, poolSigma V, poolY, pool_isGenEquilibrium hV, pool_onPathActions hV⟩

/-- Under the uniform prior the size-`2` interval bias set is `[0, 1/4)`. -/
theorem genBiasSet_two_uniform : genBiasSet 2 (fun _ => 0) 0 = Ico 0 (1 / 4) := by
  obtain ⟨ε₁, hε₁, _, _, _, _, β, _, hβ0, -, -, hall⟩ :=
    genCriticalBias_C1 (h := fun _ => 0) (N := 2) contDiffOn_const le_rfl
  rw [(hall 0 (by simpa using hε₁)).1, hβ0]
  norm_num

theorem genBiasSetPool_two_uniform : genBiasSetPool 2 (fun _ => 0) 0 = Ico 0 (1 / 4) := by
  rw [genBiasSetPool_eq_genBiasSet (h := fun _ => 0) (ε := 0) continuous_const (H := 0)
    (fun _ _ => by simp) (by simp) (by norm_num), genBiasSet_two_uniform]

theorem not_mem_genBiasSetPool : (27 / 100 : ℝ) ∉ genBiasSetPool 2 (fun _ => 0) 0 := by
  rw [genBiasSetPool_two_uniform]
  rintro ⟨-, h⟩
  norm_num at h

/-- **Null-measurability cannot be dropped**: without it the pooled bias set is strictly larger
than the interval bias set. -/
theorem genBiasSetPoolAny_ne :
    genBiasSetPoolAny 2 (fun _ => 0) 0 ≠ genBiasSetPool 2 (fun _ => 0) 0 := fun h =>
  not_mem_genBiasSetPool (h ▸ mem_genBiasSetPoolAny)

/-- Consequently the counterexample's strategy has a message set that is not null-measurable
(any such strategy must, by Proposition E). -/
theorem exists_not_nullMeasurableSet :
    ∃ (σ : ℝ → Fin 3) (y : Fin 3 → ℝ), IsGenEquilibrium (fun _ => 0) 0 (27 / 100) σ y ∧
      (onPathActions (fun _ => 0) 0 σ y).card = 2 ∧
      ∃ m, ¬ NullMeasurableSet (σ ⁻¹' {m}) (genPrior (fun _ => 0) 0) := by
  obtain ⟨V, hV⟩ := exists_flip_set
  refine ⟨poolSigma V, poolY, pool_isGenEquilibrium hV, pool_onPathActions hV, ?_⟩
  by_contra hall
  simp only [not_exists, not_not] at hall
  exact not_mem_genBiasSetPool
    ⟨by norm_num, 3, poolSigma V, poolY, hall, pool_isGenEquilibrium hV, pool_onPathActions hV⟩

end CrawfordSobel.GeneralTilt
