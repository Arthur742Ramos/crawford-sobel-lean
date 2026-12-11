module

public import GeneralTilt.Abstract
public import CrawfordSobel.TiltDerivative

/-!
# The linear tilt as an instance of the abstract theorem

The closed-form centroid `tiltCentroid` of the linearly tilted prior `1 + e (2θ - 1)` is a centroid
family with first-order coefficient `c(p,q) = (q - p)² / 6`, the uniform within-cell covariance of
`θ` and `h(θ) = 2θ - 1` (`ρ = 1/2`, `C = 1/3`).

* `tiltBiasSet_eq_sysBiasSet`: for `|e| < 1` the Bayesian equilibrium bias set of the existing
  development equals the indifference-system bias set of `tiltCentroid`.
* `tiltCriticalBias_hasDerivAt'`: the derivative `(N² - N + 1)/(9 N² (N - 1)²)` at `e = 0`,
  re-derived from the general formula `candSlope`. This is a second, independent proof of
  `CrawfordSobel.tiltCriticalBias_hasDerivAt` (which squeezes explicit linear-tilt bounds).
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology

/-- First-order coefficient of the linear tilt: `Cov_{U[p,q]}(θ, 2θ - 1) = (q - p)² / 6`. -/
noncomputable def linCov (p q : ℝ) : ℝ := (q - p) ^ 2 / 6

theorem tiltCentroid_isCentroidFamily :
    IsCentroidFamily tiltCentroid linCov (1 / 2) (1 / 3) where
  ρ_pos := by norm_num
  C_nonneg := by norm_num
  mono ε hε _ _ _ _ hp hq hp' hq' hpp hqq := by
    have := abs_lt.mp hε
    exact tiltCentroid_mono (by linarith) (by linarith) hp hq hp' hq' hpp hqq
  self ε hε _ hp0 hp1 := by
    have := abs_lt.mp hε
    exact tiltCentroid_self (by linarith) (by linarith) hp0 hp1
  lt_right ε hε _ _ hp hpq hq := by
    have := abs_lt.mp hε
    exact (tiltCentroid_mem_Ioo (by linarith) (by linarith) hp hq hpq).2
  cont := by unfold linCov; fun_prop
  expand ε hε p q hp0 hp1 hq0 hq1 := by
    have hD := tiltDen_le (e := ε) hp0 hp1 hq0 hq1
    have hDpos : 1 / 2 ≤ tiltDen ε p q := by linarith [hD.2]
    rw [tiltCentroid_eq (by linarith)]
    have key : (p + q) / 2 + ε * (q - p) ^ 2 / (6 * tiltDen ε p q) - (p + q) / 2 -
        ε * linCov p q = ε ^ 2 * ((q - p) ^ 2 * (1 - p - q)) / (6 * tiltDen ε p q) := by
      have hDdef : tiltDen ε p q = 1 - ε + ε * (p + q) := rfl
      have hDne : tiltDen ε p q ≠ 0 := (by linarith : (0 : ℝ) < tiltDen ε p q).ne'
      generalize tiltDen ε p q = D at hDdef hDne ⊢
      unfold linCov
      field_simp
      rw [hDdef]; ring
    rw [key, abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 6 * tiltDen ε p q),
      abs_of_nonneg (sq_nonneg ε), div_le_iff₀ (by linarith)]
    have h1 : |(q - p) ^ 2 * (1 - p - q)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have : (q - p) ^ 2 ≤ 1 := by nlinarith
      have : |1 - p - q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (1 - p - q), sq_nonneg (q - p)]
    nlinarith [sq_nonneg ε]

/-- For `|e| < 1` the Bayesian equilibrium bias set is the indifference-system bias set. -/
theorem tiltBiasSet_eq_sysBiasSet {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he1 : -1 < e) (he2 : e < 1) :
    tiltBiasSet N e = sysBiasSet tiltCentroid N e := by
  ext b
  constructor
  · rintro ⟨hb, t, σ, y, ht, hσ, heq⟩
    refine ⟨hb, t, ht, fun i hi => ?_⟩
    have := tilt_indifference_sum he1 he2 ht hσ heq hi
    unfold cellCentroid at this
    rwa [show i + 1 + 1 = i + 2 by ring] at this
  · rintro ⟨hb, t, ht, hind⟩
    have hσ := canonicalStrategy_isIntervalStrategy hN ht
    refine ⟨hb, t, canonicalStrategy N hN t, fun m => cellCentroid e t m, ht, hσ, ?_⟩
    refine (tilt_isEquilibrium_iff he1 he2 ht hσ).mpr ⟨fun _ => rfl, fun i hi => ?_⟩
    have := hind i hi
    unfold cellCentroid
    rwa [show i + 1 + 1 = i + 2 by ring]

theorem sum_sq_pair (m : ℕ) :
    ∑ i ∈ range m, (((i : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2) = (m : ℝ) * (2 * (m : ℝ) ^ 2 + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem weighted_sum_sq_pair (m : ℕ) :
    ∑ i ∈ range m, ((m : ℝ) - 1 - i) * (((i : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) ^ 2 - m + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : ∑ i ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - 1 - i) * (((i : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2) =
        ∑ i ∈ range m, ((m : ℝ) - 1 - i) * (((i : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2) +
          ∑ i ∈ range m, (((i : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2) := by
      rw [sum_range_succ, ← sum_add_distrib]
      push_cast
      rw [show ((m : ℝ) + 1 - 1 - m) = 0 by ring, zero_mul, add_zero]
      exact sum_congr rfl fun i _ => by ring
    rw [this, ih, sum_sq_pair]
    push_cast
    ring

/-- The general formula evaluated for the linear tilt. -/
theorem candSlope_linCov {N : ℕ} (hN : 2 ≤ N) :
    candSlope linCov N = ((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2) := by
  have hne := N_ne hN
  have hD : ∀ i : ℕ, linCov (critCut N i) (critCut N (i + 1)) =
      8 * critBias N ^ 2 * (i : ℝ) ^ 2 / 3 := by
    intro i
    unfold linCov
    rw [critCut_eq_mul hN, critCut_eq_mul hN]
    push_cast
    ring
  unfold candSlope slopeSum
  have e : ∀ i ∈ range N, ((N : ℝ) - 1 - i) * (linCov (critCut N i) (critCut N (i + 1)) +
      linCov (critCut N (i + 1)) (critCut N (i + 2))) =
      8 * critBias N ^ 2 / 3 * (((N : ℝ) - 1 - i) * (((i : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2)) := by
    intro i _
    rw [hD i, show i + 2 = (i + 1) + 1 by ring, hD (i + 1)]
    push_cast
    ring
  rw [sum_congr rfl e, ← mul_sum, weighted_sum_sq_pair]
  unfold critBias
  field_simp [hne.1, hne.2]
  ring

/-- **Recovery of the linear-tilt derivative from the general theorem.** -/
theorem tiltCriticalBias_hasDerivAt' {N : ℕ} (hN : 2 ≤ N) :
    HasDerivAt (tiltCriticalBias N)
      (((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2)) 0 := by
  have h := (sysCriticalBias_hasDerivAt tiltCentroid_isCentroidFamily hN).2
  rw [candSlope_linCov hN] at h
  refine h.congr_of_eventuallyEq ?_
  have : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [this] with e he
  unfold tiltCriticalBias sysCriticalBias
  rw [tiltBiasSet_eq_sysBiasSet (by omega) he.1 he.2]

end CrawfordSobel.GeneralTilt
