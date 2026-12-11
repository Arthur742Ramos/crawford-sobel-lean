module

public import GeneralTilt.Pooling
public import GeneralTilt.Example

/-!
# The headline results, stated over pooled finite-message equilibria

This file packages the three results exported to Comparator (`Challenge.lean`,
`CrawfordSobel.GeneralTilt.Main`). All three are about `genBiasSetPool`: pure-strategy perfect
Bayesian equilibria with any finite message set `Fin M`, null-measurable message sets, pooling and
off-path messages allowed, and exactly `N` distinct on-path actions.

* `genCriticalBiasPool_hasDerivAt` (in `GeneralTilt.Pooling`): for `h` continuous on `[0,1]`,
  the critical bias is differentiable at `ε = 0` with the covariance formula.
* `genBiasSetPool_eventually_Ico`: for `h ∈ C¹[0,1]`, near `ε = 0` the bias set is exactly
  `[0, b̄(ε))` with `b̄ > 0` and `b̄` C¹.
* `shiftedLegendre3_fixed_bias_separation`: for `N = 3`, `b = 1/12` and every small `ε > 0`, the two priors
  `1 ± ε (20θ³ - 30θ² + 12θ - 1)` are probability densities, positive on `[0,1]`, with the
  uniform mean `1/2` and variance `1/12`; a size-3 equilibrium exists under `+` and none exists
  under `-`.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology MeasureTheory

variable {N : ℕ} {h : ℝ → ℝ}

/-! ### Exact existence interval -/

/-- **Smooth exact existence interval, pooled finite-message equilibria.** For `h ∈ C¹[0,1]` and
`N ≥ 2`, for all `ε` near `0` the set of biases admitting a size-`N` equilibrium is exactly
`[0, b̄(ε))`, where `b̄ = genCriticalBiasPool N h` is positive and C¹ at `ε`. -/
theorem genBiasSetPool_eventually_Ico (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1)) (hN : 2 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      genBiasSetPool N h ε = Ico 0 (genCriticalBiasPool N h ε) ∧
      0 < genCriticalBiasPool N h ε ∧
      ContDiffAt ℝ 1 (fun e => genCriticalBiasPool N h e) ε := by
  obtain ⟨ε₁, hε₁, _δ, _hδ, _δb, _hδb, β, _α, _, _, _, hall⟩ := genCriticalBias_C1 hh hN
  obtain ⟨h0, hd⟩ := genCriticalBiasPool_hasDerivAt hh.continuousOn hN
  have hpos0 : 0 < genCriticalBiasPool N h 0 := by
    rw [h0]
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 0 < 2 * (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
    positivity
  have hposev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < genCriticalBiasPool N h ε :=
    hd.continuousAt.eventually (lt_mem_nhds hpos0)
  have hball : Metric.ball (0 : ℝ) ε₁ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε₁
  filter_upwards [genBiasSetPool_eventually_eq hh.continuousOn (show 1 ≤ N by omega),
    genCriticalBiasPool_contDiffAt hh hN, hposev, hball] with ε hset hcd hpos hεb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hεb
  obtain ⟨hS, hB, -⟩ := hall ε hεb
  have hcrit : genCriticalBiasPool N h ε = β 0 ε := by
    unfold genCriticalBiasPool
    rw [hset, ← hB]
    rfl
  refine ⟨?_, hpos, hcd⟩
  rw [hset, hS, hcrit]

/-! ### Moments of the prior -/

/-- Integrals against `genPrior` are integrals of `f · (1 + ε h)` over `[0,1]`. -/
theorem integral_genPrior (hh : Continuous h) {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H)
    {ε : ℝ} (hε : |ε| * H < 1) (f : ℝ → ℝ) :
    ∫ θ, f θ ∂(genPrior h ε) = ∫ θ in (0 : ℝ)..1, genDensity h ε θ * f θ := by
  have hres : (genPrior h ε).restrict (Icc (0 : ℝ) 1) = genPrior h ε :=
    Measure.restrict_eq_self_of_ae_mem ae_genPrior_mem
  rw [← integral_genPrior_restrict hh hH hε le_rfl zero_le_one le_rfl f, hres]

/-! ### The cubic example -/

/-- Uniform within-cell covariance for a cubic `h = α θ³ + β θ² + γ θ + δ`:
`genCov h p q = (q - p)² (γ + β (p + q) + α (3 (p + q)² / 4 + 3 (q - p)² / 20)) / 12`. -/
theorem genCov_cubic (α β γ δ p q : ℝ) :
    genCov (fun θ => α * θ ^ 3 + β * θ ^ 2 + γ * θ + δ) p q =
      (q - p) ^ 2 * (γ + β * (p + q) + α * (3 * (p + q) ^ 2 / 4 + 3 * (q - p) ^ 2 / 20)) / 12 := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [genCov_self]; ring
  rw [genCov_eq_integral (by fun_prop) hpq]
  set m := (p + q) / 2
  have hG : ∀ x ∈ uIcc p q, HasDerivAt
      (fun θ => α * θ ^ 5 / 5 + (β - α * m) * θ ^ 4 / 4 + (γ - β * m) * θ ^ 3 / 3 +
        (δ - γ * m) * θ ^ 2 / 2 - δ * m * θ)
      ((x - m) * (α * x ^ 3 + β * x ^ 2 + γ * x + δ)) x := by
    intro x _
    have := (((((hasDerivAt_pow 5 x).const_mul α).div_const 5).add
      ((((hasDerivAt_pow 4 x).const_mul (β - α * m)).div_const 4))).add
      ((((hasDerivAt_pow 3 x).const_mul (γ - β * m)).div_const 3))).add
      ((((hasDerivAt_pow 2 x).const_mul (δ - γ * m)).div_const 2))
    have := this.sub ((hasDerivAt_id x).const_mul (δ * m))
    convert this using 1
    · ext θ; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hw : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  field_simp
  simp only [m]
  ring

theorem candSlope_three_cubic (α β γ δ : ℝ) :
    candSlope (genCov fun θ => α * θ ^ 3 + β * θ ^ 2 + γ * θ + δ) 3 =
      ((γ + β / 3 + α / 10) / 36 + (γ + 4 * β / 3 + 7 * α / 5) / 27) / 6 := by
  obtain ⟨h0, h1, h2, h3⟩ := critCut_three
  unfold candSlope slopeSum
  simp only [sum_range_succ, sum_range_zero, genCov_cubic, h0, h1, h2, h3]
  norm_num
  ring

/-- The shifted Legendre polynomial of degree 3, `20θ³ - 30θ² + 12θ - 1`. It is orthogonal on
`[0,1]` to `1`, `θ` and `θ²`. -/
def shiftedLegendre3 (θ : ℝ) : ℝ := 20 * θ ^ 3 - 30 * θ ^ 2 + 12 * θ - 1

theorem continuous_shiftedLegendre3 : Continuous shiftedLegendre3 := by
  unfold shiftedLegendre3; fun_prop

theorem shiftedLegendre3_eq : shiftedLegendre3 =
    fun θ => 20 * θ ^ 3 + (-30) * θ ^ 2 + 12 * θ + (-1) := by
  ext θ; unfold shiftedLegendre3; ring

theorem neg_shiftedLegendre3_eq : (fun θ => -shiftedLegendre3 θ) =
    fun θ => (-20) * θ ^ 3 + 30 * θ ^ 2 + (-12) * θ + 1 := by
  ext θ; unfold shiftedLegendre3; ring

theorem genPrior_neg (g : ℝ → ℝ) (ε : ℝ) : genPrior (fun θ => -g θ) ε = genPrior g (-ε) := by
  unfold genPrior genDensity; simp only [mul_neg, neg_mul]

theorem genDensity_neg (g : ℝ → ℝ) (ε θ : ℝ) :
    genDensity (fun θ => -g θ) ε θ = genDensity g (-ε) θ := by
  unfold genDensity; ring

/-- Mass, mean and second central moment of `1 + ε shiftedLegendre3`: those of the uniform prior,
for every `ε`. -/
theorem shiftedLegendre3_moments (ε : ℝ) :
    (∫ θ in (0 : ℝ)..1, genDensity shiftedLegendre3 ε θ * 1 = 1) ∧
    (∫ θ in (0 : ℝ)..1, genDensity shiftedLegendre3 ε θ * θ = 1 / 2) ∧
    (∫ θ in (0 : ℝ)..1, genDensity shiftedLegendre3 ε θ * (θ - 1 / 2) ^ 2 = 1 / 12) := by
  have hA : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun θ => θ + ε * (5 * θ ^ 4 - 10 * θ ^ 3 + 6 * θ ^ 2 - θ))
      (genDensity shiftedLegendre3 ε x * 1) x := by
    intro x _
    have := (hasDerivAt_id x).add (HasDerivAt.const_mul ε (((((hasDerivAt_pow 4 x).const_mul 5).sub
      ((hasDerivAt_pow 3 x).const_mul 10)).add ((hasDerivAt_pow 2 x).const_mul 6)).sub
      (hasDerivAt_id x)))
    convert this using 1
    · ext θ; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · simp only [genDensity, shiftedLegendre3]; push_cast; ring
  have hB : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun θ => θ ^ 2 / 2 + ε * (4 * θ ^ 5 - 15 * θ ^ 4 / 2 + 4 * θ ^ 3 - θ ^ 2 / 2))
      (genDensity shiftedLegendre3 ε x * x) x := by
    intro x _
    have := ((hasDerivAt_pow 2 x).div_const 2).add (HasDerivAt.const_mul ε
      (((((hasDerivAt_pow 5 x).const_mul 4).sub
        (((hasDerivAt_pow 4 x).const_mul 15).div_const 2)).add
        ((hasDerivAt_pow 3 x).const_mul 4)).sub ((hasDerivAt_pow 2 x).div_const 2)))
    convert this using 1
    simp only [genDensity, shiftedLegendre3]; push_cast; ring
  have hC : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun θ => θ ^ 3 / 3 - θ ^ 2 / 2 + θ / 4 + ε * (10 * θ ^ 6 / 3 - 10 * θ ^ 5 + 47 * θ ^ 4 / 4 -
        41 * θ ^ 3 / 6 + 2 * θ ^ 2 - θ / 4))
      (genDensity shiftedLegendre3 ε x * (x - 1 / 2) ^ 2) x := by
    intro x _
    have h1 := (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_id x).div_const 4)
    have h2 := (((((((hasDerivAt_pow 6 x).const_mul 10).div_const 3).sub
        ((hasDerivAt_pow 5 x).const_mul 10)).add
        (((hasDerivAt_pow 4 x).const_mul 47).div_const 4)).sub
        (((hasDerivAt_pow 3 x).const_mul 41).div_const 6)).add
        ((hasDerivAt_pow 2 x).const_mul 2)).sub ((hasDerivAt_id x).div_const 4)
    convert h1.add (h2.const_mul ε) using 1
    · ext θ; simp
    · simp only [genDensity, shiftedLegendre3]; push_cast; ring
  have hc : Continuous (genDensity shiftedLegendre3 ε) := by
    unfold genDensity shiftedLegendre3; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hA
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hC
      (by apply Continuous.intervalIntegrable; fun_prop)]
    norm_num

/-- For continuous `g` and small `ε`, `1 + ε g` is a positive probability density on `[0,1]`
whenever `∫₀¹ g = 0`. -/
theorem genPrior_admissible_eventually {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∫ θ in (0 : ℝ)..1, g θ = 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ H, (∀ θ ∈ Icc (0 : ℝ) 1, |g θ| ≤ H) ∧ |ε| * H < 1 ∧
      IsProbabilityMeasure (genPrior g ε) ∧ ∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity g ε θ := by
  obtain ⟨H, hH0, hH⟩ := exists_bound_h hg
  have : Metric.ball (0 : ℝ) (1 / (H + 1)) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [this] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hε
  have hε' : |ε| * H < 1 := by nlinarith [abs_nonneg ε]
  exact ⟨H, hH, hε', ⟨genPrior_univ hg hH hε' hint⟩, fun θ hθ => dens_pos hH hε' hθ⟩

/-- Threshold slopes of the cubic example: `+1/54` for `h = shiftedLegendre3` and `-1/54` for
`-h`, with value `1/12` at `ε = 0` (pooled finite-message equilibria). -/
theorem shiftedLegendre3_threshold_derivative :
    genCriticalBiasPool 3 shiftedLegendre3 0 = 1 / 12 ∧
      HasDerivAt (fun ε => genCriticalBiasPool 3 shiftedLegendre3 ε) (1 / 54) 0 ∧
      genCriticalBiasPool 3 (fun θ => -shiftedLegendre3 θ) 0 = 1 / 12 ∧
      HasDerivAt (fun ε => genCriticalBiasPool 3 (fun θ => -shiftedLegendre3 θ) ε) (-1 / 54) 0 := by
  obtain ⟨a1, d1⟩ := genCriticalBiasPool_hasDerivAt (N := 3)
    continuous_shiftedLegendre3.continuousOn (by norm_num)
  obtain ⟨a2, d2⟩ := genCriticalBiasPool_hasDerivAt (N := 3)
    (h := fun θ => -shiftedLegendre3 θ) continuous_shiftedLegendre3.neg.continuousOn (by norm_num)
  rw [← candSlope_eq_oneBased _ (by norm_num)] at d1 d2
  have e1 : candSlope (genCov shiftedLegendre3) 3 = 1 / 54 := by
    rw [shiftedLegendre3_eq, candSlope_three_cubic]; norm_num
  have e2 : candSlope (genCov fun θ => -shiftedLegendre3 θ) 3 = -1 / 54 := by
    rw [neg_shiftedLegendre3_eq, candSlope_three_cubic]; norm_num
  rw [e1] at d1
  rw [e2] at d2
  norm_num at a1 a2
  exact ⟨a1, d1, a2, d2⟩

/-- Admissibility and moments of `1 + ε g`, `g = ± shiftedLegendre3`, for small `|ε|`. -/
theorem shiftedLegendre3_admissible :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ g ∈ ({shiftedLegendre3, fun θ => -shiftedLegendre3 θ} : Set (ℝ → ℝ)),
      IsProbabilityMeasure (genPrior g ε) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity g ε θ) ∧
      ∫ θ, θ ∂(genPrior g ε) = 1 / 2 ∧ ∫ θ, (θ - 1 / 2) ^ 2 ∂(genPrior g ε) = 1 / 12 := by
  have hint : ∫ θ in (0 : ℝ)..1, shiftedLegendre3 θ = 0 := by
    have := (shiftedLegendre3_moments 1).1
    simp only [genDensity, one_mul, mul_one] at this
    rw [intervalIntegral.integral_add (by simp)
      (continuous_shiftedLegendre3.intervalIntegrable _ _)] at this
    simpa using this
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [genPrior_admissible_eventually continuous_shiftedLegendre3 hint,
    hneg.eventually (genPrior_admissible_eventually continuous_shiftedLegendre3 hint)]
    with ε hp hm
  have key : ∀ e, (∃ H, (∀ θ ∈ Icc (0 : ℝ) 1, |shiftedLegendre3 θ| ≤ H) ∧ |e| * H < 1 ∧
      IsProbabilityMeasure (genPrior shiftedLegendre3 e) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity shiftedLegendre3 e θ) →
      IsProbabilityMeasure (genPrior shiftedLegendre3 e) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity shiftedLegendre3 e θ) ∧
      ∫ θ, θ ∂(genPrior shiftedLegendre3 e) = 1 / 2 ∧
      ∫ θ, (θ - 1 / 2) ^ 2 ∂(genPrior shiftedLegendre3 e) = 1 / 12 := by
    rintro e ⟨H, hH, he, hP, hd⟩
    obtain ⟨-, m1, m2⟩ := shiftedLegendre3_moments e
    refine ⟨hP, hd, ?_, ?_⟩
    · rw [integral_genPrior continuous_shiftedLegendre3 hH he, m1]
    · rw [integral_genPrior continuous_shiftedLegendre3 hH he, m2]
  intro g hg
  rcases hg with rfl | hg
  · exact key ε hp
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    simp only [genPrior_neg, genDensity_neg]
    exact key (-ε) hm

/-- **Same mean and variance, opposite fate of three-cell talk at `b = 1/12`.** Let
`h = shiftedLegendre3`, `h θ = 20θ³ - 30θ² + 12θ - 1`. For every sufficiently small `ε > 0`, both
priors `1 + ε h` and `1 - ε h` are probability measures on `[0,1]` with positive density there and
with the uniform mean `1/2` and variance `1/12`; yet at bias `1/12` a size-3 equilibrium (pooled
finite messages) exists under `1 + ε h` and none exists under `1 - ε h`. -/
theorem shiftedLegendre3_fixed_bias_separation :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ g ∈ ({shiftedLegendre3, fun θ => -shiftedLegendre3 θ} : Set (ℝ → ℝ)),
        IsProbabilityMeasure (genPrior g ε) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity g ε θ) ∧
        ∫ θ, θ ∂(genPrior g ε) = 1 / 2 ∧ ∫ θ, (θ - 1 / 2) ^ 2 ∂(genPrior g ε) = 1 / 12) ∧
      (1 / 12 : ℝ) ∈ genBiasSetPool 3 shiftedLegendre3 ε ∧
      (1 / 12 : ℝ) ∉ genBiasSetPool 3 (fun θ => -shiftedLegendre3 θ) ε := by
  obtain ⟨a1, d1, a2, d2⟩ := shiftedLegendre3_threshold_derivative
  have hC : ContDiffOn ℝ 1 shiftedLegendre3 (Icc (0 : ℝ) 1) := by
    unfold shiftedLegendre3; fun_prop
  have hC' : ContDiffOn ℝ 1 (fun θ => -shiftedLegendre3 θ) (Icc (0 : ℝ) 1) := hC.neg
  have s1 := (hasDerivAt_iff_tendsto_slope.mp d1).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 54))
  have s2 := (hasDerivAt_iff_tendsto_slope.mp d2).eventually (gt_mem_nhds (by norm_num : -1 / 54 < (0 : ℝ)))
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hle' : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧
      (∀ g ∈ ({shiftedLegendre3, fun θ => -shiftedLegendre3 θ} : Set (ℝ → ℝ)),
        IsProbabilityMeasure (genPrior g ε) ∧ (∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity g ε θ) ∧
        ∫ θ, θ ∂(genPrior g ε) = 1 / 2 ∧ ∫ θ, (θ - 1 / 2) ^ 2 ∂(genPrior g ε) = 1 / 12) ∧
      (1 / 12 : ℝ) ∈ genBiasSetPool 3 shiftedLegendre3 ε ∧
      (1 / 12 : ℝ) ∉ genBiasSetPool 3 (fun θ => -shiftedLegendre3 θ) ε := by
    filter_upwards [self_mem_nhdsWithin, hle s1, hle s2, hle' shiftedLegendre3_admissible,
      hle' (genBiasSetPool_eventually_Ico hC (N := 3) (by norm_num)),
      hle' (genBiasSetPool_eventually_Ico hC' (N := 3) (by norm_num))]
      with ε hε0 hs1 hs2 hadm hI1 hI2
    have hε0' : (0 : ℝ) < ε := hε0
    rw [slope_def_field, a1, sub_zero] at hs1
    rw [slope_def_field, a2, sub_zero] at hs2
    have hB1 : 1 / 12 < genCriticalBiasPool 3 shiftedLegendre3 ε := by
      have := (lt_div_iff₀ hε0').mp hs1; linarith
    have hB2 : genCriticalBiasPool 3 (fun θ => -shiftedLegendre3 θ) ε < 1 / 12 := by
      have := (div_lt_iff₀ hε0').mp hs2; linarith
    refine ⟨hε0', hadm, ?_, ?_⟩
    · rw [hI1.1]; exact ⟨by norm_num, hB1⟩
    · rw [hI2.1]; exact fun h => absurd h.2 (not_lt.mpr hB2.le)
  obtain ⟨ε₀, hε₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hall
  exact ⟨ε₀, hε₀, fun ε h0 h1 => (hsub ⟨h0, h1⟩).2⟩

end CrawfordSobel.GeneralTilt
