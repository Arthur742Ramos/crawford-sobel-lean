module

public import GeneralTilt.Bayes

/-!
# Three cells, a symmetric quadratic tilt, and equal prior means

`legendre2 θ = 6θ² - 6θ + 1` (the shifted Legendre polynomial of degree 2) has `∫₀¹ h = 0` and
`∫₀¹ θ h = 0`, so the priors `1 + ε h` and `1 - ε h` have the same mean `1/2` for every `ε`
(`legendre2_prior_mean`). Nevertheless the three-cell critical bias moves in opposite directions:

    d b̄₃/dε at 0 = -1/162  for  h = legendre2,       +1/162  for  h = -legendre2

(`legendre2_threshold_derivative`). On the critical cells `[0,0]`, `[0,1/3]`, `[1/3,1]` the
uniform covariances are `d₁ = 0`, `d₂ = -1/27`, `d₃ = 2/27`. So the threshold derivative is not
determined by the prior mean.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology

/-- Uniform within-cell covariance for a quadratic `h = α θ² + β θ + γ`:
`genCov h p q = (q - p)² (β + α (p + q)) / 12` (also at `p = q`). -/
theorem genCov_quad (α β γ p q : ℝ) :
    genCov (fun θ => α * θ ^ 2 + β * θ + γ) p q = (q - p) ^ 2 * (β + α * (p + q)) / 12 := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [genCov_self]; ring
  rw [genCov_eq_integral (by fun_prop) hpq]
  set m := (p + q) / 2
  have hG : ∀ x ∈ uIcc p q, HasDerivAt
      (fun θ => α * θ ^ 4 / 4 + (β - α * m) * θ ^ 3 / 3 + (γ - β * m) * θ ^ 2 / 2 - γ * m * θ)
      ((x - m) * (α * x ^ 2 + β * x + γ)) x := by
    intro x _
    have := ((((hasDerivAt_pow 4 x).const_mul α).div_const 4).add
      ((((hasDerivAt_pow 3 x).const_mul (β - α * m)).div_const 3))).add
      ((((hasDerivAt_pow 2 x).const_mul (γ - β * m)).div_const 2))
    have := this.sub ((hasDerivAt_id x).const_mul (γ * m))
    convert this using 1
    · ext θ; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have hw : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  field_simp
  simp only [m]
  ring

/-- `6θ² - 6θ + 1`. -/
def legendre2 (θ : ℝ) : ℝ := 6 * θ ^ 2 - 6 * θ + 1

theorem legendre2_eq : legendre2 = fun θ => 6 * θ ^ 2 + (-6) * θ + 1 := by
  ext θ; unfold legendre2; ring

theorem neg_legendre2_eq : (fun θ => -legendre2 θ) = fun θ => (-6) * θ ^ 2 + 6 * θ + (-1) := by
  ext θ; unfold legendre2; ring

theorem critCut_three : critCut 3 0 = 0 ∧ critCut 3 1 = 0 ∧ critCut 3 2 = 1 / 3 ∧
    critCut 3 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [critCut]

theorem candSlope_three_quad (α β γ : ℝ) :
    candSlope (genCov fun θ => α * θ ^ 2 + β * θ + γ) 3 = (19 * α + 21 * β) / 1944 := by
  obtain ⟨h0, h1, h2, h3⟩ := critCut_three
  unfold candSlope slopeSum
  simp only [sum_range_succ, sum_range_zero, genCov_quad, h0, h1, h2, h3]
  norm_num
  ring

/-- **Equal prior means.** For every `ε`, the priors `1 + ε h` and `1 - ε h` with `h = legendre2`
both have mean `1/2` (and total mass `1`). -/
theorem legendre2_prior_mean (ε : ℝ) :
    (∫ θ in (0 : ℝ)..1, genDensity legendre2 ε θ = 1) ∧
    (∫ θ in (0 : ℝ)..1, θ * genDensity legendre2 ε θ = 1 / 2) ∧
    (∫ θ in (0 : ℝ)..1, genDensity (fun θ => -legendre2 θ) ε θ = 1) ∧
    (∫ θ in (0 : ℝ)..1, θ * genDensity (fun θ => -legendre2 θ) ε θ = 1 / 2) := by
  have hA : ∀ s : ℝ, ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun θ => θ + s * (2 * θ ^ 3 - 3 * θ ^ 2 + θ)) (genDensity legendre2 s x) x := by
    intro s x _
    have := (hasDerivAt_id x).add (HasDerivAt.const_mul s ((((hasDerivAt_pow 3 x).const_mul 2).sub
      ((hasDerivAt_pow 2 x).const_mul 3)).add (hasDerivAt_id x)))
    convert this using 1
    · ext θ; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
    · simp only [genDensity, legendre2, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl,
        show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      ring
  have hB : ∀ s : ℝ, ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun θ => θ ^ 2 / 2 + s * (3 * θ ^ 4 / 2 - 2 * θ ^ 3 + θ ^ 2 / 2))
      (x * genDensity legendre2 s x) x := by
    intro s x _
    have := ((hasDerivAt_pow 2 x).div_const 2).add (HasDerivAt.const_mul s
      (((((hasDerivAt_pow 4 x).const_mul 3).div_const 2).sub
        ((hasDerivAt_pow 3 x).const_mul 2)).add ((hasDerivAt_pow 2 x).div_const 2)))
    convert this using 1
    · simp only [genDensity, legendre2, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl,
        show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl, pow_one]
      ring
  have hneg : ∀ θ, genDensity (fun θ => -legendre2 θ) ε θ = genDensity legendre2 (-ε) θ := by
    intro θ; simp [genDensity]
  have hc : ∀ s : ℝ, Continuous (genDensity legendre2 s) := fun s => by
    unfold genDensity legendre2; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hA ε) ((hc ε).intervalIntegrable _ _)]
    norm_num
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hB ε)
      ((continuous_id.mul (hc ε)).intervalIntegrable _ _)]
    norm_num
  · simp only [hneg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hA (-ε)) ((hc _).intervalIntegrable _ _)]
    norm_num
  · simp only [hneg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hB (-ε))
      ((continuous_id.mul (hc _)).intervalIntegrable _ _)]
    norm_num

/-- **Opposite threshold slopes at equal means.** For `N = 3`, at the uniform prior the critical
bias is `1/12` and its derivative is `-1/162` under `1 + ε legendre2` and `+1/162` under
`1 - ε legendre2` (i.e. `h = -legendre2`). -/
theorem legendre2_threshold_derivative :
    genCriticalBias 3 legendre2 0 = 1 / 12 ∧
      HasDerivAt (fun ε => genCriticalBias 3 legendre2 ε) (-1 / 162) 0 ∧
      genCriticalBias 3 (fun θ => -legendre2 θ) 0 = 1 / 12 ∧
      HasDerivAt (fun ε => genCriticalBias 3 (fun θ => -legendre2 θ) ε) (1 / 162) 0 := by
  have hc1 : Continuous legendre2 := by unfold legendre2; fun_prop
  have hc2 : Continuous fun θ => -legendre2 θ := by unfold legendre2; fun_prop
  obtain ⟨a1, d1⟩ := genCriticalBias_hasDerivAt hc1 (N := 3) (by norm_num)
  obtain ⟨a2, d2⟩ := genCriticalBias_hasDerivAt hc2 (N := 3) (by norm_num)
  rw [← candSlope_eq_oneBased _ (by norm_num)] at d1 d2
  have e1 : candSlope (genCov legendre2) 3 = -1 / 162 := by
    rw [legendre2_eq, candSlope_three_quad]; norm_num
  have e2 : candSlope (genCov fun θ => -legendre2 θ) 3 = 1 / 162 := by
    rw [neg_legendre2_eq, candSlope_three_quad]; norm_num
  rw [e1] at d1
  rw [e2] at d2
  refine ⟨?_, d1, ?_, d2⟩
  · rw [a1]; norm_num
  · rw [a2]; norm_num

end CrawfordSobel.GeneralTilt
