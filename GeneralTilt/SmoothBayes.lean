module

public import GeneralTilt.Smooth
public import GeneralTilt.Bayes
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# C¹ refinement for the Bayesian model with prior density `1 + ε h`, `h ∈ C¹[0,1]`

This file is Theorem 2 of `research/GENERAL_TILT_THRESHOLD.md`, machine-checked.

* `exists_contDiff_extension`: a function C¹ on `[0,1]` extends to a C¹ function on `ℝ` (by
  integrating the clamped derivative). The model only uses `h` on `[0,1]`.
* `contDiffAt_genCentroid`: for `g ∈ C¹(ℝ)`, the extended centroid `genCentroid g ε p q` (the
  `u ∈ [0,1]` parametrisation of the cell, valid on the diagonal `p = q`) is jointly C¹ in
  `(ε, p, q)` at every `(0, p, q)`.
* `genCriticalBias_C1`: the main theorem. Near `ε = 0` the set of biases supporting a size-`N`
  interval equilibrium is exactly `[0, B(ε))` with `B` C¹. Near-threshold equilibria form one C¹
  branch parametrised by the first cutoff, along which the bias strictly decreases, with slope
  `-1/(2(N-1))` at `(0,0)`. Also `B'(0)` is the formula of `genCriticalBias_hasDerivAt`.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology MeasureTheory

variable {N : ℕ} {h : ℝ → ℝ}

/-! ### C¹ extension from `[0,1]` -/

theorem exists_contDiff_extension (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ := by
  have hdc : ContinuousOn (derivWithin h (Icc 0 1)) (Icc 0 1) :=
    hh.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  set D : ℝ → ℝ := fun θ => derivWithin h (Icc 0 1) (projIcc 0 1 zero_le_one θ) with hDdef
  have hD : Continuous D :=
    hdc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun θ =>
      (projIcc 0 1 zero_le_one θ).2
  have hder : ∀ θ, HasDerivAt (fun θ => h 0 + ∫ x in (0 : ℝ)..θ, D x) (D θ) θ := fun θ =>
    (hD.integral_hasStrictDerivAt 0 θ).hasDerivAt.const_add _
  refine ⟨fun θ => h 0 + ∫ x in (0 : ℝ)..θ, D x, ?_, fun θ hθ => ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun θ => (hder θ).differentiableAt, ?_⟩
    have : deriv (fun θ => h 0 + ∫ x in (0 : ℝ)..θ, D x) = D := funext fun θ => (hder θ).deriv
    rw [this]
    exact hD
  · have hdiff := hh.differentiableOn one_ne_zero
    have : ∫ x in (0 : ℝ)..θ, D x = h θ - h 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθ.1
      · exact hh.continuousOn.mono (Icc_subset_Icc le_rfl hθ.2)
      · intro x hx
        have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hθ.2⟩
        have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx'.1 hx'.2
        have hdx : DifferentiableAt ℝ h x :=
          (hdiff x (Ioo_subset_Icc_self hx')).differentiableAt hmem
        have : D x = deriv h x := by
          simp only [hDdef, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx')]
          exact derivWithin_of_mem_nhds hmem
        rw [this]
        exact hdx.hasDerivAt
      · exact hD.intervalIntegrable 0 θ
    simp only [this]
    ring

/-! ### Joint smoothness of the extended centroid -/

theorem genCentroid_zero (g : ℝ → ℝ) (p q : ℝ) : genCentroid g 0 p q = (p + q) / 2 := by
  unfold genCentroid
  simp only [zero_mul, add_zero, mul_one]
  rw [segMean_id]
  simp [segMean]

theorem contDiffAt_genCentroid {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (p q : ℝ) :
    ContDiffAt ℝ 1 (fun w : ℝ × ℝ × ℝ => genCentroid g w.1 w.2.1 w.2.2) (0, p, q) := by
  have hnum : ContDiff ℝ 1
      (fun w : ℝ × ℝ × ℝ => segMean (fun θ => θ * (1 + w.1 * g θ)) w.2.1 w.2.2) := by
    unfold segMean
    exact ContDiff.parametric_intervalIntegral (n := 1)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => (x.1.2.1 + x.2 * (x.1.2.2 - x.1.2.1)) *
        (1 + x.1.1 * g (x.1.2.1 + x.2 * (x.1.2.2 - x.1.2.1)))) (by fun_prop)
  have hden : ContDiff ℝ 1 (fun w : ℝ × ℝ × ℝ => segMean (fun θ => 1 + w.1 * g θ) w.2.1 w.2.2) := by
    unfold segMean
    exact ContDiff.parametric_intervalIntegral (n := 1)
      (f := fun x : (ℝ × ℝ × ℝ) × ℝ => 1 + x.1.1 * g (x.1.2.1 + x.2 * (x.1.2.2 - x.1.2.1)))
      (by fun_prop)
  have hne : segMean (fun θ => 1 + (0 : ℝ) * g θ) p q ≠ 0 := by simp [segMean]
  exact hnum.contDiffAt.div hden.contDiffAt hne

/-! ### Congruence -/

theorem isGenEquilibrium_congr {g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) {ε b : ℝ}
    {σ : ℝ → Fin N} {y : Fin N → ℝ} : IsGenEquilibrium g ε b σ y ↔ IsGenEquilibrium h ε b σ y := by
  have e : ∀ m a, genCondExpLoss g ε σ m a = genCondExpLoss h ε σ m a := by
    intro m a; unfold genCondExpLoss genPosterior; rw [genPrior_congr hg]
  constructor <;> rintro ⟨hs, hr⟩ <;> exact ⟨hs, fun m a => by simpa [e] using hr m a⟩

theorem genBiasSet_congr {g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) (ε : ℝ) :
    genBiasSet N g ε = genBiasSet N h ε := by
  unfold genBiasSet
  simp_rw [isGenEquilibrium_congr hg]

/-! ### Main theorem -/

/-- **Theorem 2 (C¹ refinement), Bayesian model.** Let `h ∈ C¹[0,1]` and `N ≥ 2`. There are
`ε₁, δ, δb > 0`, a bias map `β` and a cutoff map `α` such that:

* `β 0 0 = 1/(2N(N-1))`, `∂β/∂s (0,0) = -1/(2(N-1))`, and `ε ↦ β 0 ε` has derivative (★) at `0`;
* for `|ε| < ε₁`:
  * the size-`N` interval-equilibrium bias set is exactly `[0, β 0 ε)`, so the critical bias is
    `β 0 ε` and is C¹ in `ε`;
  * `β` and `α` are jointly C¹ at `(s, ε)` for `|s| < δ`;
  * `s ↦ β s ε` is strictly decreasing on `[0, δ)`;
  * for `0 < s < δ` there is an equilibrium with cutoffs `α s ε`, first cutoff `s` and bias
    `β s ε > 0`;
  * every equilibrium with bias `b ≥ β 0 ε - δb` lies on this branch.
-/
theorem genCriticalBias_C1 (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1)) (hN : 2 ≤ N) :
    ∃ ε₁ > 0, ∃ δ > 0, ∃ δb > 0, ∃ (β : ℝ → ℝ → ℝ) (α : ℝ → ℝ → ℕ → ℝ),
      β 0 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun s => β s 0) (-1 / (2 * ((N : ℝ) - 1))) 0 ∧
      HasDerivAt (fun e => β 0 e)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 ∧
      ∀ ε, |ε| < ε₁ →
        genBiasSet N h ε = Ico 0 (β 0 ε) ∧
        genCriticalBias N h ε = β 0 ε ∧
        ContDiffAt ℝ 1 (fun e => genCriticalBias N h e) ε ∧
        (∀ s, |s| < δ → ContDiffAt ℝ 1 (fun x : ℝ × ℝ => β x.1 x.2) (s, ε) ∧
          ∀ j, ContDiffAt ℝ 1 (fun x : ℝ × ℝ => α x.1 x.2 j) (s, ε)) ∧
        StrictAntiOn (fun s => β s ε) (Ico 0 δ) ∧
        (∀ s, 0 < s → s < δ → IsCutoffs N (α s ε) ∧ α s ε 1 = s ∧ 0 < β s ε ∧
          ∃ (σ : ℝ → Fin N) (y : Fin N → ℝ),
            IsIntervalStrategy (α s ε) σ ∧ IsGenEquilibrium h ε (β s ε) σ y) ∧
        (∀ (b : ℝ) (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ), IsCutoffs N t →
          IsIntervalStrategy t σ → IsGenEquilibrium h ε b σ y → β 0 ε - δb ≤ b →
          0 < t 1 ∧ t 1 < δ ∧ b = β (t 1) ε ∧ ∀ j ≤ N, t j = α (t 1) ε j) := by
  obtain ⟨g, hgC, hg⟩ := exists_contDiff_extension hh
  have hgc : Continuous g := hgC.continuous
  obtain ⟨H, hH0, hH⟩ := exists_bound_h hgc
  obtain ⟨ρ, C, hY⟩ := genCentroid_isCentroidFamily hgc
  obtain ⟨ε₁, hε₁, δ, hδ, δb, hδb, β, α, hβ0, hslope, hall⟩ :=
    sys_C1_threshold hY (genCentroid_zero g) (fun p q _ _ _ _ => contDiffAt_genCentroid hgC p q) hN
  set ε₂ := min ε₁ (1 / (H + 1)) with hε₂
  have hε₂pos : 0 < ε₂ := lt_min hε₁ (by positivity)
  have hsmall : ∀ ε, |ε| < ε₂ → |ε| * H < 1 := fun ε hε => by
    have := hε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg ε]
  -- the bias sets agree with those of the indifference system
  have hset : ∀ ε, |ε| < ε₂ → genBiasSet N h ε = sysBiasSet (genCentroid g) N ε := fun ε hε => by
    rw [← genBiasSet_congr hg, genBiasSet_eq_sysBiasSet hgc hH (hsmall ε hε) (by omega)]
  have hpos : ∀ ε, |ε| < ε₂ → 0 < β 0 ε := fun ε hε => by
    obtain ⟨-, -, hanti, -, hex, -⟩ := hall ε (hε.trans_le (min_le_left _ _))
    obtain ⟨-, -, hp, -⟩ := hex (δ / 2) (by positivity) (by linarith)
    have := hanti ⟨le_rfl, hδ⟩ ⟨by positivity, by linarith⟩ (by positivity : (0 : ℝ) < δ / 2)
    simp only at this
    linarith
  have hcrit : ∀ ε, |ε| < ε₂ → genCriticalBias N h ε = β 0 ε := fun ε hε => by
    obtain ⟨-, -, -, hS, -⟩ := hall ε (hε.trans_le (min_le_left _ _))
    unfold genCriticalBias
    rw [hset ε hε, hS, csSup_Ico (hpos ε hε)]
  have hnear : ∀ ε, |ε| < ε₂ → (fun e => genCriticalBias N h e) =ᶠ[𝓝 ε] fun e => β 0 e := by
    intro ε hε
    have hopen : IsOpen {e : ℝ | |e| < ε₂} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hopen.mem_nhds hε] with e he
    exact hcrit e he
  have hderiv := (genCriticalBias_hasDerivAt_of_continuousOn hh.continuousOn hN).2
  refine ⟨ε₂, hε₂pos, δ, hδ, δb, hδb, β, α, by rw [hβ0]; unfold critBias; ring, hslope,
    hderiv.congr_of_eventuallyEq ?_, fun ε hε => ?_⟩
  · have := hnear 0 (by rw [abs_zero]; exact hε₂pos)
    exact this.symm
  have hε1 : |ε| < ε₁ := hε.trans_le (min_le_left _ _)
  obtain ⟨hB, hCD, hanti, hS, hex, hbr⟩ := hall ε hε1
  have hHε := hsmall ε hε
  refine ⟨by rw [hset ε hε, hS], hcrit ε hε, hB.congr_of_eventuallyEq (hnear ε hε), hCD, hanti,
    fun s hs hsδ => ?_, fun b t σ y ht hσ heq hb => ?_⟩
  · obtain ⟨hcut, h1, hp, hind⟩ := hex s hs hsδ
    refine ⟨hcut, h1, hp, canonicalStrategy N (by omega) (α s ε),
      fun m => genCentroid g ε (α s ε m) (α s ε ((m : ℕ) + 1)),
      canonicalStrategy_isIntervalStrategy (by omega) hcut, ?_⟩
    rw [← isGenEquilibrium_congr hg]
    exact (gen_isEquilibrium_iff hgc hH hHε hcut
      (canonicalStrategy_isIntervalStrategy (by omega) hcut)).mpr ⟨fun _ => rfl, hind⟩
  · rw [← isGenEquilibrium_congr hg] at heq
    exact hbr b t ht ((gen_isEquilibrium_iff hgc hH hHε ht hσ).mp heq).2 hb

end CrawfordSobel.GeneralTilt
