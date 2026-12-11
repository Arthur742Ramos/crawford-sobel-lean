module

public import GeneralTilt.Abstract
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The posterior mean under `f_ε = 1 + ε h`, extended to coincident endpoints

For a continuous `h`, the posterior mean of `θ` on the cell between `p` and `q` under the density
`1 + ε h` is written with the unit parametrisation `θ = p + u (q - p)`, `u ∈ [0,1]`:

    genCentroid h ε p q = segMean (θ (1 + ε h θ)) p q / segMean (1 + ε h) p q,
    segMean φ p q = ∫₀¹ φ (p + u (q - p)) du.

This is defined (and equal to `p`) at `p = q`, and for `p ≠ q` it equals the Bayesian ratio
`∫_p^q θ f / ∫_p^q f` (`genCentroid_eq_ratio`). Its first-order coefficient is the uniform
within-cell covariance

    genCov h p q = segMean (θ h) p q - (p + q)/2 · segMean h p q
                 = (q - p)⁻¹ ∫_p^q (θ - (p+q)/2) h(θ) dθ    (p ≠ q),   genCov h p p = 0.

`genCentroid_isCentroidFamily`: for every continuous `h` there are `ρ > 0` and `C ≥ 0` such that
`genCentroid h` is a centroid family with coefficient `genCov h` (monotone in both endpoints,
`Y p p = p`, `Y p q < q` for `p < q`, and `|Y - (p+q)/2 - ε genCov| ≤ C ε²` on `[0,1]²`).
`genCentroid_sysCriticalBias_hasDerivAt` then gives the derivative of the indifference-system
critical bias for arbitrary continuous `h`. Zero integral of `h` is not needed here: the posterior
mean does not see the normalisation of the density.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology intervalIntegral

/-- Mean of `φ` along the segment from `p` to `q`, parametrised by `u ∈ [0,1]`. -/
noncomputable def segMean (φ : ℝ → ℝ) (p q : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, φ (p + u * (q - p))

/-- Posterior mean of `θ` on the cell between `p` and `q` under the density `1 + ε h`, defined for
all `p, q` (equal to `p` when `p = q`). -/
noncomputable def genCentroid (h : ℝ → ℝ) (ε p q : ℝ) : ℝ :=
  segMean (fun θ => θ * (1 + ε * h θ)) p q / segMean (fun θ => 1 + ε * h θ) p q

/-- Uniform within-cell covariance of `θ` and `h` on the cell between `p` and `q`. -/
noncomputable def genCov (h : ℝ → ℝ) (p q : ℝ) : ℝ :=
  segMean (fun θ => θ * h θ) p q - (p + q) / 2 * segMean h p q

variable {h : ℝ → ℝ} {φ : ℝ → ℝ}

theorem segMean_self (φ : ℝ → ℝ) (p : ℝ) : segMean φ p p = φ p := by
  simp [segMean]

theorem segMean_eq_div (hpq : p ≠ q) : segMean φ p q = (∫ θ in p..q, φ θ) / (q - p) := by
  have hc : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  unfold segMean
  have : (fun u : ℝ => φ (p + u * (q - p))) = fun u => φ ((q - p) * u + p) := by
    ext u; ring_nf
  rw [this, integral_comp_mul_add (fun θ => φ θ) hc p]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
  field_simp

theorem segMean_id (p q : ℝ) : segMean (fun θ => θ) p q = (p + q) / 2 := by
  unfold segMean
  show ∫ u in (0 : ℝ)..1, (p + u * (q - p)) = (p + q) / 2
  rw [integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [integral_const, sub_zero, smul_eq_mul, one_mul, integral_mul_const, integral_id]
  ring

theorem segMean_add (hφ : Continuous φ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (p q : ℝ) :
    segMean (fun θ => φ θ + ψ θ) p q = segMean φ p q + segMean ψ p q := by
  unfold segMean
  exact integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)

theorem segMean_const_mul (a : ℝ) (φ : ℝ → ℝ) (p q : ℝ) :
    segMean (fun θ => a * φ θ) p q = a * segMean φ p q := by
  unfold segMean; exact integral_const_mul a _

theorem segMean_num (hh : Continuous h) (ε p q : ℝ) :
    segMean (fun θ => θ * (1 + ε * h θ)) p q = (p + q) / 2 + ε * segMean (fun θ => θ * h θ) p q := by
  have : (fun θ => θ * (1 + ε * h θ)) = fun θ => θ + ε * (θ * h θ) := by ext θ; ring
  rw [this, segMean_add (φ := fun θ => θ) continuous_id (ψ := fun θ => ε * (θ * h θ)) (by fun_prop),
    segMean_id, segMean_const_mul]

theorem segMean_den (hh : Continuous h) (ε p q : ℝ) :
    segMean (fun θ => 1 + ε * h θ) p q = 1 + ε * segMean h p q := by
  rw [segMean_add continuous_const (by fun_prop), segMean_const_mul]
  simp [segMean]

theorem continuous_segMean (hφ : Continuous φ) :
    Continuous fun x : ℝ × ℝ => segMean φ x.1 x.2 := by
  unfold segMean
  exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

theorem continuous_genCov (hh : Continuous h) : Continuous (Function.uncurry (genCov h)) := by
  have h1 := continuous_segMean (φ := fun θ => θ * h θ) (by fun_prop)
  have h2 := continuous_segMean hh
  unfold genCov
  exact h1.sub ((by fun_prop : Continuous fun x : ℝ × ℝ => (x.1 + x.2) / 2).mul h2)

theorem genCov_self (p : ℝ) : genCov h p p = 0 := by
  simp [genCov, segMean_self]

/-- For `p ≠ q`, `genCov h p q = (q - p)⁻¹ ∫_p^q (θ - (p+q)/2) h θ dθ`. -/
theorem genCov_eq_integral (hh : Continuous h) (hpq : p ≠ q) :
    genCov h p q = (∫ θ in p..q, (θ - (p + q) / 2) * h θ) / (q - p) := by
  unfold genCov
  rw [segMean_eq_div hpq, segMean_eq_div hpq]
  have : (fun θ => (θ - (p + q) / 2) * h θ) = fun θ => θ * h θ + (-((p + q) / 2)) * h θ := by
    ext θ; ring
  rw [this, integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul]
  ring

/-! ### Bounds -/

theorem segMean_abs_le {B : ℝ} (hB : ∀ θ ∈ Icc (0 : ℝ) 1, |φ θ| ≤ B) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : |segMean φ p q| ≤ B := by
  unfold segMean
  have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun u => φ (p + u * (q - p))) (C := B) fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      have : p + u * (q - p) = (1 - u) * p + u * q := by ring
      refine hB _ ⟨?_, ?_⟩ <;> rw [this] <;> nlinarith [hu.1, hu.2]
  simpa using this

/-- A bound `|h| ≤ H` on `[0,1]` with `H ≥ 0`. -/
theorem exists_bound_h (hh : Continuous h) : ∃ H, 0 ≤ H ∧ ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H := by
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn (s := Icc (0 : ℝ) 1)
  exact ⟨max H 0, le_max_right _ _, fun θ hθ => (hH θ hθ).trans (le_max_left _ _)⟩

/-! ### Ratio form, range and monotonicity -/

section Ratio

variable (h) in
/-- `∫_a^b (1 + ε h)`. -/
noncomputable def massF (ε a b : ℝ) : ℝ := ∫ θ in a..b, (1 + ε * h θ)

variable (h) in
/-- `∫_a^b θ (1 + ε h)`. -/
noncomputable def momM (ε a b : ℝ) : ℝ := ∫ θ in a..b, θ * (1 + ε * h θ)

theorem genCentroid_eq_ratio (hpq : p ≠ q) (ε : ℝ) :
    genCentroid h ε p q = momM h ε p q / massF h ε p q := by
  unfold genCentroid momM massF
  rw [segMean_eq_div hpq, segMean_eq_div hpq]
  have : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  rcases eq_or_ne (∫ θ in p..q, (1 + ε * h θ)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

theorem genCentroid_self (ε p : ℝ) (hp : 1 + ε * h p ≠ 0) : genCentroid h ε p p = p := by
  unfold genCentroid
  rw [segMean_self, segMean_self]
  field_simp

theorem genCentroid_symm (ε p q : ℝ) : genCentroid h ε p q = genCentroid h ε q p := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  rw [genCentroid_eq_ratio hpq, genCentroid_eq_ratio hpq.symm]
  unfold momM massF
  rw [integral_symm q p, integral_symm q p, neg_div_neg_eq]

variable {ε : ℝ}

theorem dens_pos {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H) (hε : |ε| * H < 1) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < 1 + ε * h θ := by
  have : |ε * h θ| ≤ |ε| * H := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hH θ hθ) (abs_nonneg ε)
  linarith [neg_abs_le (ε * h θ)]

variable (hh : Continuous h) {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H) (hε : |ε| * H < 1)
include hh hH hε

theorem massF_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : 0 < massF h ε a b := by
  apply intervalIntegral_pos_of_pos_on (by apply Continuous.intervalIntegrable; fun_prop) _ hab
  intro θ hθ
  exact dens_pos hH hε (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

theorem massF_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : 0 ≤ massF h ε a b := by
  rcases hab.lt_or_eq with hab | rfl
  · exact (massF_pos hh hH hε ha hab hb).le
  · simp [massF]

theorem mul_massF_le_momM {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * massF h ε a b ≤ momM h ε a b := by
  unfold massF momM
  rw [← integral_const_mul]
  apply integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro θ hθ
  have := dens_pos hH hε (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  nlinarith [hθ.1]

theorem momM_le_mul_massF {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    momM h ε a b ≤ b * massF h ε a b := by
  unfold massF momM
  rw [← integral_const_mul]
  apply integral_mono_on hab (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro θ hθ
  have := dens_pos hH hε (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  nlinarith [hθ.2]

theorem momM_lt_mul_massF {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    momM h ε a b < b * massF h ε a b := by
  unfold massF momM
  have i1 : IntervalIntegrable (fun θ => b * (1 + ε * h θ)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have i2 : IntervalIntegrable (fun θ => θ * (1 + ε * h θ)) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [← integral_const_mul, ← sub_pos, ← integral_sub i1 i2]
  apply intervalIntegral_pos_of_pos_on (by apply Continuous.intervalIntegrable; fun_prop) _ hab
  intro θ hθ
  have := dens_pos hH hε (θ := θ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have : 0 < b - θ := by linarith [hθ.2]
  nlinarith

omit hH hε in
theorem massF_add {a b c : ℝ} : massF h ε a c = massF h ε a b + massF h ε b c := by
  unfold massF
  rw [integral_add_adjacent_intervals (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]

omit hH hε in
theorem momM_add {a b c : ℝ} : momM h ε a c = momM h ε a b + momM h ε b c := by
  unfold momM
  rw [integral_add_adjacent_intervals (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]

omit hh in
theorem genCentroid_self' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : genCentroid h ε p p = p :=
  genCentroid_self ε p (dens_pos hH hε ⟨hp0, hp1⟩).ne'

/-- For `a < b` in `[0,1]`: `a ≤ Y(a,b) < b`. -/
theorem genCentroid_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    a ≤ genCentroid h ε a b ∧ genCentroid h ε a b < b := by
  rw [genCentroid_eq_ratio hab.ne]
  have hF := massF_pos hh hH hε ha hab hb
  constructor
  · rw [le_div_iff₀ hF]; exact mul_massF_le_momM hh hH hε ha hab.le hb
  · rw [div_lt_iff₀ hF]; exact momM_lt_mul_massF hh hH hε ha hab hb

/-- Monotonicity in the second endpoint on `[0,1]`, for either order of the endpoints. -/
theorem genCentroid_mono_right {p q q' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq'1 : q' ≤ 1) (hqq : q ≤ q') : genCentroid h ε p q ≤ genCentroid h ε p q' := by
  rcases hqq.lt_or_eq with hqq | rfl
  swap; · exact le_rfl
  rcases le_or_gt p q with hpq | hpq
  · rcases hpq.lt_or_eq with hpq | rfl
    · -- `p < q < q'`
      rw [genCentroid_eq_ratio hpq.ne, genCentroid_eq_ratio (hpq.trans hqq).ne,
        div_le_div_iff₀ (massF_pos hh hH hε hp0 hpq (by linarith))
          (massF_pos hh hH hε hp0 (hpq.trans hqq) hq'1)]
      rw [massF_add hh (a := p) (b := q) (c := q'), momM_add hh (a := p) (b := q) (c := q')]
      have h1 := momM_le_mul_massF hh hH hε hp0 hpq.le (by linarith)
      have h2 := mul_massF_le_momM hh hH hε hq0 hqq.le hq'1
      have h3 := massF_nonneg hh hH hε hp0 hpq.le (by linarith)
      have h4 := massF_nonneg hh hH hε hq0 hqq.le hq'1
      nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_le_mul_of_nonneg_right h2 h3]
    · rw [genCentroid_self' hH hε hp0 hp1]
      exact (genCentroid_mem hh hH hε hp0 hqq hq'1).1
  · rcases le_or_gt q' p with hq'p | hq'p
    · rcases hq'p.lt_or_eq with hq'p | rfl
      · -- `q < q' < p`
        rw [genCentroid_symm, genCentroid_symm (p := p), genCentroid_eq_ratio (hqq.trans hq'p).ne,
          genCentroid_eq_ratio hq'p.ne,
          div_le_div_iff₀ (massF_pos hh hH hε hq0 (hqq.trans hq'p) hp1)
            (massF_pos hh hH hε (by linarith) hq'p hp1)]
        rw [massF_add hh (a := q) (b := q') (c := p), momM_add hh (a := q) (b := q') (c := p)]
        have h1 := momM_le_mul_massF hh hH hε hq0 hqq.le (by linarith)
        have h2 := mul_massF_le_momM hh hH hε (by linarith) hq'p.le hp1
        have h3 := massF_nonneg hh hH hε hq0 hqq.le (by linarith)
        have h4 := massF_nonneg hh hH hε (by linarith) hq'p.le hp1
        nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_le_mul_of_nonneg_right h2 h3]
      · rw [genCentroid_self' hH hε hp0 hp1, genCentroid_symm]
        exact (genCentroid_mem hh hH hε hq0 hpq hp1).2.le
    · -- `q < p < q'`
      rw [genCentroid_symm]
      exact (genCentroid_mem hh hH hε hq0 hpq hp1).2.le.trans
        (genCentroid_mem hh hH hε hp0 hq'p hq'1).1

theorem genCentroid_mono {p q p' q' : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp'1 : p' ≤ 1)
    (hq'1 : q' ≤ 1) (hpp : p ≤ p') (hqq : q ≤ q') :
    genCentroid h ε p q ≤ genCentroid h ε p' q' := by
  calc genCentroid h ε p q ≤ genCentroid h ε p q' :=
        genCentroid_mono_right hh hH hε hp0 (by linarith) hq0 hq'1 hqq
    _ = genCentroid h ε q' p := genCentroid_symm _ _ _
    _ ≤ genCentroid h ε q' p' :=
        genCentroid_mono_right hh hH hε (by linarith) hq'1 hp0 hp'1 hpp
    _ = genCentroid h ε p' q' := genCentroid_symm _ _ _

end Ratio

/-! ### First-order expansion and the centroid family -/

theorem genCentroid_eq_offset (hh : Continuous h) {ε p q : ℝ} (hd : 1 + ε * segMean h p q ≠ 0) :
    genCentroid h ε p q = (p + q) / 2 + ε * genCov h p q / (1 + ε * segMean h p q) := by
  unfold genCentroid genCov
  rw [segMean_num hh, segMean_den hh]
  field_simp
  ring

theorem genCentroid_isCentroidFamily (hh : Continuous h) :
    ∃ ρ C, IsCentroidFamily (genCentroid h) (genCov h) ρ C := by
  obtain ⟨H, hH0, hH⟩ := exists_bound_h hh
  have hθh : ∀ θ ∈ Icc (0 : ℝ) 1, |θ * h θ| ≤ H := fun θ hθ => by
    rw [abs_mul, abs_of_nonneg hθ.1]
    nlinarith [hH θ hθ, abs_nonneg (h θ), hθ.2]
  refine ⟨1 / (2 * (H + 1)), 4 * H ^ 2, ?_⟩
  have hsmall : ∀ ε, |ε| < 1 / (2 * (H + 1)) → |ε| * H ≤ 1 / 2 := fun ε hε => by
    rw [lt_div_iff₀ (by positivity)] at hε
    nlinarith [abs_nonneg ε]
  exact {
    ρ_pos := by positivity
    C_nonneg := by positivity
    mono := fun ε hε _ _ _ _ hp hq hp' hq' hpp hqq =>
      genCentroid_mono hh hH (by linarith [hsmall ε hε]) hp hq hp' hq' hpp hqq
    self := fun ε hε _ hp0 hp1 => genCentroid_self' hH (by linarith [hsmall ε hε]) hp0 hp1
    lt_right := fun ε hε _ _ hp hpq hq =>
      (genCentroid_mem hh hH (by linarith [hsmall ε hε]) hp hpq hq).2
    cont := (continuous_genCov hh).continuousOn
    expand := fun ε hε p q hp0 hp1 hq0 hq1 => by
      have hm := segMean_abs_le hH hp0 hp1 hq0 hq1
      have hA := segMean_abs_le hθh hp0 hp1 hq0 hq1
      have hs := hsmall ε hε
      have hεm : |ε * segMean h p q| ≤ 1 / 2 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hm (abs_nonneg ε)).trans hs
      have hd : 1 / 2 ≤ 1 + ε * segMean h p q := by linarith [neg_abs_le (ε * segMean h p q)]
      have hc : |genCov h p q| ≤ 2 * H := by
        unfold genCov
        have : |(p + q) / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := abs_mul ((p + q) / 2) (segMean h p q)
        have : |(p + q) / 2 * segMean h p q| ≤ H := by
          rw [abs_mul]; nlinarith [abs_nonneg ((p + q) / 2), abs_nonneg (segMean h p q)]
        exact (abs_sub _ _).trans (by linarith)
      rw [genCentroid_eq_offset hh (by linarith)]
      have key : (p + q) / 2 + ε * genCov h p q / (1 + ε * segMean h p q) - (p + q) / 2 -
          ε * genCov h p q = -(ε ^ 2 * (genCov h p q * segMean h p q)) /
            (1 + ε * segMean h p q) := by
        field_simp
        ring
      rw [key, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε),
        abs_of_pos (by linarith : (0 : ℝ) < 1 + ε * segMean h p q), div_le_iff₀ (by linarith),
        abs_mul]
      have : |genCov h p q| * |segMean h p q| ≤ 2 * H * H :=
        mul_le_mul hc hm (abs_nonneg _) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left this (sq_nonneg ε)
      have h2 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 4 * H ^ 2 * ε ^ 2)
      nlinarith }

/-- **Indifference-system critical bias for `f_ε = 1 + ε h`, `h` continuous.** -/
theorem genCentroid_sysCriticalBias_hasDerivAt (hh : Continuous h) {N : ℕ} (hN : 2 ≤ N) :
    sysCriticalBias (genCentroid h) N 0 = critBias N ∧
      HasDerivAt (sysCriticalBias (genCentroid h) N) (candSlope (genCov h) N) 0 := by
  obtain ⟨ρ, C, hY⟩ := genCentroid_isCentroidFamily hh
  exact sysCriticalBias_hasDerivAt hY hN

end CrawfordSobel.GeneralTilt
