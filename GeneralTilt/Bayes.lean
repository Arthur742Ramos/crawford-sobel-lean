module

public import GeneralTilt.Centroid
public import CrawfordSobel.TiltEquilibrium

/-!
# Bayesian equilibria under `f_ε = 1 + ε h` and the exact threshold derivative

The model is the one of `CrawfordSobel.Defs` with the prior density `1 + ε h` in place of the
linear tilt: quadratic losses, the receiver best-responds among **all** real actions to the Bayes
posterior `ProbabilityTheory.cond (genPrior h ε) (σ⁻¹' {m})`, and **every** type in `[0,1]` weakly
prefers its own message to **every** message. Strategies are ordered interval partitions with `N`
cells of positive length and either tie assignment at a cutoff (`IsCutoffs`, `IsIntervalStrategy`).

* `genBiasSet_eq_sysBiasSet`: for `|ε|` small the equilibrium bias set equals the bias set of the
  indifference system for `genCentroid h`.
* **`genCriticalBias_hasDerivAt`**: for continuous `h` and `N ≥ 2`,
  `genCriticalBias N h 0 = 1/(2N(N-1))` and `ε ↦ genCriticalBias N h ε` has derivative
  `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N (N - 1))` at `0`, where `d_j = genCov h x_{j-1} x_j`
  is the uniform within-cell covariance of `θ` and `h` on the `j`-th critical cell and
  `x_i = i(i-1)/(N(N-1))` (`d_1 = 0` since the first critical cell is degenerate).

Since `genCriticalBias` is a supremum over all equilibria of the class, this is a statement about
every equilibrium, not one branch. Zero integral of `h` makes `genPrior h ε` a probability measure
(`genPrior_univ`) but is not needed for the derivative.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology MeasureTheory

/-- Prior density `1 + ε h θ`. -/
def genDensity (h : ℝ → ℝ) (ε θ : ℝ) : ℝ := 1 + ε * h θ

/-- The prior with density `1 + ε h` on `[0,1]`. -/
noncomputable def genPrior (h : ℝ → ℝ) (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun θ => ENNReal.ofReal (genDensity h ε θ)

/-- Bayes posterior after message `m`. -/
noncomputable def genPosterior {N : ℕ} (h : ℝ → ℝ) (ε : ℝ) (σ : ℝ → Fin N) (m : Fin N) :
    Measure ℝ :=
  ProbabilityTheory.cond (genPrior h ε) (σ ⁻¹' {m})

/-- Receiver's conditional expected loss of action `a` after message `m`. -/
noncomputable def genCondExpLoss {N : ℕ} (h : ℝ → ℝ) (ε : ℝ) (σ : ℝ → Fin N) (m : Fin N)
    (a : ℝ) : ℝ :=
  ∫ θ, receiverLoss θ a ∂(genPosterior h ε σ m)

/-- Pure-strategy perfect Bayesian equilibrium under the prior `1 + ε h`. -/
structure IsGenEquilibrium {N : ℕ} (h : ℝ → ℝ) (ε b : ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ) :
    Prop where
  sender_optimal : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m)
  receiver_optimal : ∀ m : Fin N, ∀ a : ℝ,
    genCondExpLoss h ε σ m (y m) ≤ genCondExpLoss h ε σ m a

/-- Biases `b ≥ 0` admitting a size-`N` interval equilibrium with positive-length cells. -/
def genBiasSet (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
    IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsGenEquilibrium h ε b σ y}

/-- The critical bias for size-`N` communication under the prior `1 + ε h`. -/
noncomputable def genCriticalBias (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : ℝ := sSup (genBiasSet N h ε)

variable {N : ℕ} {t : ℕ → ℝ} {h : ℝ → ℝ} {ε b : ℝ}

section Posterior

variable (hh : Continuous h) {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H) (hε : |ε| * H < 1)
include hh hH hε

theorem integral_genPrior_restrict {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (L : ℝ → ℝ) :
    ∫ θ, L θ ∂((genPrior h ε).restrict (Icc p q)) = ∫ θ in p..q, genDensity h ε θ * L θ := by
  have hsub : Icc p q ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hp hq
  unfold genPrior
  rw [restrict_withDensity measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub]
  have hmeas : Measurable fun θ => ENNReal.ofReal (genDensity h ε θ) :=
    ENNReal.measurable_ofReal.comp
      (by unfold genDensity; fun_prop : Continuous (genDensity h ε)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le hpq] at hθ
  have h0 : 0 ≤ genDensity h ε θ :=
    (dens_pos hH hε (θ := θ) ⟨hp.trans hθ.1, hθ.2.trans hq⟩).le
  simp only [smul_eq_mul, ENNReal.toReal_ofReal h0]

theorem genPrior_cell_toReal {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    ((genPrior h ε) (Icc p q)).toReal = massF h ε p q := by
  have := integral_genPrior_restrict hh hH hε hp hpq hq (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at this
  rw [this]; rfl

omit hh hH hε in
/-- The Bayes posterior after message `m` is the prior conditioned on the closed cell. -/
theorem genPosterior_eq_cond_cell {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) :
    genPosterior h ε σ m = ProbabilityTheory.cond (genPrior h ε) (Icc (t m) (t ((m : ℕ) + 1))) := by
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
  have hν : S =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] C := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (hae.mono fun x hx hxI => ?_)
    exact ⟨fun h => hx.mp ⟨h, hxI⟩, fun h => (hx.mpr h).1⟩
  have hμ : S =ᵐ[genPrior h ε] C :=
    hν.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  unfold genPosterior ProbabilityTheory.cond
  rw [measure_congr hμ, Measure.restrict_congr_set hμ]

theorem genCondExpLoss_eq {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) (a : ℝ) :
    genCondExpLoss h ε σ m a = (massF h ε (t m) (t ((m : ℕ) + 1)))⁻¹ *
      ∫ θ in t m..t ((m : ℕ) + 1), genDensity h ε θ * (a - θ) ^ 2 := by
  have hp := ht.nonneg m.isLt.le
  have hq := ht.le_one m.isLt
  have hpq := (ht.lt_succ m m.isLt).le
  unfold genCondExpLoss
  rw [genPosterior_eq_cond_cell ht hσ, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, genPrior_cell_toReal hh hH hε hp hpq hq,
    integral_genPrior_restrict hh hH hε hp hpq hq, smul_eq_mul]
  rfl

omit hH hε in
theorem integral_loss_expand (p q a : ℝ) :
    ∫ θ in p..q, genDensity h ε θ * (a - θ) ^ 2 =
      a ^ 2 * massF h ε p q - 2 * a * momM h ε p q + ∫ θ in p..q, θ ^ 2 * (1 + ε * h θ) := by
  have : (fun θ => genDensity h ε θ * (a - θ) ^ 2) =
      fun θ => (a ^ 2 * (1 + ε * h θ) + (-2 * a) * (θ * (1 + ε * h θ))) +
        θ ^ 2 * (1 + ε * h θ) := by
    ext θ; unfold genDensity; ring
  rw [this, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold massF momM
  ring

theorem loss_identity {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1) (a : ℝ) :
    (massF h ε p q)⁻¹ * (∫ θ in p..q, genDensity h ε θ * (a - θ) ^ 2) -
      (massF h ε p q)⁻¹ * (∫ θ in p..q, genDensity h ε θ * (genCentroid h ε p q - θ) ^ 2) =
      (a - genCentroid h ε p q) ^ 2 := by
  have hF := massF_pos hh hH hε hp hpq hq
  rw [integral_loss_expand hh, integral_loss_expand hh, genCentroid_eq_ratio hpq.ne]
  generalize massF h ε p q = F at hF ⊢
  generalize momM h ε p q = M
  generalize ∫ θ in p..q, θ ^ 2 * (1 + ε * h θ) = Q
  field_simp
  ring

/-- The conditional expected loss of `a` exceeds that of the centroid by `(a - centroid)²`. -/
theorem genCondExpLoss_sub_centroid {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    genCondExpLoss h ε σ m a - genCondExpLoss h ε σ m (genCentroid h ε (t m) (t ((m : ℕ) + 1))) =
      (a - genCentroid h ε (t m) (t ((m : ℕ) + 1))) ^ 2 := by
  rw [genCondExpLoss_eq hh hH hε ht hσ, genCondExpLoss_eq hh hH hε ht hσ]
  exact loss_identity hh hH hε (ht.nonneg m.isLt.le) (ht.lt_succ m m.isLt) (ht.le_one m.isLt) a

/-- **Unique receiver best response**: the cell centroid. -/
theorem gen_receiver_bestResponse_iff {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    (∀ a' : ℝ, genCondExpLoss h ε σ m a ≤ genCondExpLoss h ε σ m a') ↔
      a = genCentroid h ε (t m) (t ((m : ℕ) + 1)) := by
  have key := genCondExpLoss_sub_centroid hh hH hε ht hσ m
  constructor
  · intro hall
    have h1 := hall (genCentroid h ε (t m) (t ((m : ℕ) + 1)))
    have h2 := key a
    nlinarith [sq_nonneg (a - genCentroid h ε (t m) (t ((m : ℕ) + 1)))]
  · rintro rfl a'
    have := key a'
    nlinarith [sq_nonneg (a' - genCentroid h ε (t m) (t ((m : ℕ) + 1)))]

/-- **Equilibrium characterisation**: centroid actions plus indifference at interior cutoffs. -/
theorem gen_isEquilibrium_iff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) :
    IsGenEquilibrium h ε b σ y ↔
      (∀ m : Fin N, y m = genCentroid h ε (t m) (t ((m : ℕ) + 1))) ∧
        ∀ i, i + 1 < N → genCentroid h ε (t i) (t (i + 1)) +
          genCentroid h ε (t (i + 1)) (t (i + 2)) = 2 * (t (i + 1) + b) := by
  set c : ℕ → ℝ := fun j => genCentroid h ε (t j) (t (j + 1)) with hc
  have hmem : ∀ j, j < N → t j ≤ c j ∧ c j < t (j + 1) := fun j hj =>
    genCentroid_mem hh hH hε (ht.nonneg hj.le) (ht.lt_succ j hj) (ht.le_one hj)
  have hmono : ∀ i k, i ≤ k → k < N → c i ≤ c k := by
    intro i k hik hk
    rcases hik.lt_or_eq with hlt | rfl
    · have h1 := (hmem i (hlt.trans hk)).2
      have h2 := (hmem k hk).1
      have h3 := ht.le_of_le (show i + 1 ≤ k by omega) hk.le
      linarith
    · exact le_rfl
  constructor
  · intro he
    have hy : ∀ m : Fin N, y m = c m := fun m =>
      (gen_receiver_bestResponse_iff hh hH hε ht hσ m (y m)).mp (he.receiver_optimal m)
    refine ⟨hy, fun i hi => ?_⟩
    have hind := cutoff_indifference_of_sender ht hσ he.sender_optimal hi
    rw [hy, hy] at hind
    simp only [senderLoss] at hind
    have h1 := (hmem i (by omega)).2
    have h2 := (hmem (i + 1) hi).1
    have hne : c (i + 1) - c i ≠ 0 := by linarith
    have key : (c (i + 1) - c i) * (c (i + 1) + c i - 2 * (t (i + 1) + b)) = 0 := by
      linear_combination -hind
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hne
    · have : c i + c (i + 1) = 2 * (t (i + 1) + b) := by linarith
      simpa [hc, show i + 1 + 1 = i + 2 by ring] using this
  · rintro ⟨hy, hind⟩
    have hind' : ∀ i, i + 1 < N → c i + c (i + 1) = 2 * (t (i + 1) + b) := fun i hi => by
      have := hind i hi
      simpa [hc, show i + 1 + 1 = i + 2 by ring] using this
    refine ⟨fun θ hθ m => ?_, fun m a => ?_⟩
    · rw [hy, hy]
      exact sender_optimal_of_indifference c hmono hind' (σ θ).isLt m.isLt (hσ θ hθ)
    · exact (gen_receiver_bestResponse_iff hh hH hε ht hσ m (y m)).mpr (hy m) a

/-- For small `|ε|` the equilibrium bias set is the indifference-system bias set. -/
theorem genBiasSet_eq_sysBiasSet (hN : 1 ≤ N) :
    genBiasSet N h ε = sysBiasSet (genCentroid h) N ε := by
  ext b
  constructor
  · rintro ⟨hb, t, σ, y, ht, hσ, heq⟩
    exact ⟨hb, t, ht, ((gen_isEquilibrium_iff hh hH hε ht hσ).mp heq).2⟩
  · rintro ⟨hb, t, ht, hind⟩
    have hσ := canonicalStrategy_isIntervalStrategy hN ht
    exact ⟨hb, t, canonicalStrategy N hN t, fun m => genCentroid h ε (t m) (t ((m : ℕ) + 1)), ht,
      hσ, (gen_isEquilibrium_iff hh hH hε ht hσ).mpr ⟨fun _ => rfl, hind⟩⟩

end Posterior

/-- With `∫₀¹ h = 0` and `|ε| H < 1`, `genPrior h ε` is a probability measure. -/
theorem genPrior_univ (hh : Continuous h) {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H)
    (hε : |ε| * H < 1) (h0 : ∫ θ in (0 : ℝ)..1, h θ = 0) : genPrior h ε univ = 1 := by
  unfold genPrior
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    unfold genDensity
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, h0]
    simp
  · exact (by unfold genDensity; fun_prop : Continuous (genDensity h ε)).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun θ hθ => (dens_pos hH hε hθ).le)

/-- One-based form of the candidate slope: `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N (N - 1))`
with `d_j = c (x_{j-1}) (x_j)`. -/
theorem candSlope_eq_oneBased (c : ℝ → ℝ → ℝ) (hN : 2 ≤ N) :
    candSlope c N = (∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
      (c (critCut N (j - 1)) (critCut N j) + c (critCut N j) (critCut N (j + 1)))) /
        (N * ((N : ℝ) - 1)) := by
  unfold candSlope slopeSum
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ, show n + 1 - 1 = n by omega]
  have hlast : ((n + 1 : ℕ) : ℝ) - 1 - (n : ℕ) = 0 := by push_cast; ring
  rw [hlast, zero_mul, add_zero]
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  refine sum_congr rfl fun i _ => ?_
  rw [show 1 + i - 1 = i by omega, show 1 + i + 1 = i + 2 by omega, show 1 + i = i + 1 by omega]
  push_cast
  ring_nf

/-- **Main theorem.** For every continuous `h` and `N ≥ 2`, the critical bias of size-`N`
interval equilibria under the prior density `1 + ε h` equals `1/(2N(N-1))` at `ε = 0` and is
differentiable there with derivative `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N (N - 1))`,
`d_j = genCov h x_{j-1} x_j` the uniform covariance of `θ` and `h` on the `j`-th critical cell. -/
theorem genCriticalBias_hasDerivAt (hh : Continuous h) (hN : 2 ≤ N) :
    genCriticalBias N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBias N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  obtain ⟨H, hH0, hH⟩ := exists_bound_h hh
  have hev : ∀ ε, |ε| < 1 / (H + 1) → genCriticalBias N h ε = sysCriticalBias (genCentroid h) N ε :=
    fun ε hε => by
      have hε' : |ε| * H < 1 := by
        rw [lt_div_iff₀ (by positivity)] at hε; nlinarith [abs_nonneg ε]
      unfold genCriticalBias sysCriticalBias
      rw [genBiasSet_eq_sysBiasSet hh hH hε' (by omega)]
  obtain ⟨h0, hd⟩ := genCentroid_sysCriticalBias_hasDerivAt hh hN
  rw [← candSlope_eq_oneBased _ hN]
  refine ⟨by rw [hev 0 (by simp; positivity), h0]; rfl, hd.congr_of_eventuallyEq ?_⟩
  have : Metric.ball (0 : ℝ) (1 / (H + 1)) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [this] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
  exact hev ε hε

/-! ### `h` given only on `[0,1]` -/

theorem genPrior_congr {h g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) (ε : ℝ) :
    genPrior g ε = genPrior h ε := by
  unfold genPrior
  refine withDensity_congr_ae ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun θ hθ => ?_))
  simp only [genDensity, hg θ hθ]

theorem genCriticalBias_congr {h g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) (N : ℕ) :
    (fun ε => genCriticalBias N g ε) = fun ε => genCriticalBias N h ε := by
  funext ε
  have e : ∀ (σ : ℝ → Fin N) m a, genCondExpLoss g ε σ m a = genCondExpLoss h ε σ m a := by
    intro σ m a; unfold genCondExpLoss genPosterior; rw [genPrior_congr hg]
  have hiff : ∀ b (σ : ℝ → Fin N) y, IsGenEquilibrium g ε b σ y ↔ IsGenEquilibrium h ε b σ y := by
    intro b σ y
    constructor <;> rintro ⟨hs, hr⟩ <;> exact ⟨hs, fun m a => by simpa [e] using hr m a⟩
  unfold genCriticalBias genBiasSet
  simp_rw [hiff]

theorem segMean_congr {φ ψ : ℝ → ℝ} (hφ : ∀ θ ∈ Icc (0 : ℝ) 1, φ θ = ψ θ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : segMean φ p q = segMean ψ p q := by
  unfold segMean
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have : p + u * (q - p) = (1 - u) * p + u * q := by ring
  exact hφ _ ⟨by rw [this]; nlinarith [hu.1, hu.2], by rw [this]; nlinarith [hu.1, hu.2]⟩

theorem genCov_congr {h g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : genCov g p q = genCov h p q := by
  unfold genCov
  rw [segMean_congr hg hp0 hp1 hq0 hq1,
    segMean_congr (φ := fun θ => θ * g θ) (ψ := fun θ => θ * h θ)
      (fun θ hθ => by rw [hg θ hθ]) hp0 hp1 hq0 hq1]

/-- **Main theorem, `h` continuous on `[0,1]` only** (e.g. `h ∈ C¹[0,1]` with `∫₀¹ h = 0`). The
model only uses `h` on `[0,1]`. -/
theorem genCriticalBias_hasDerivAt_of_continuousOn (hh : ContinuousOn h (Icc 0 1)) (hN : 2 ≤ N) :
    genCriticalBias N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBias N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  set g : ℝ → ℝ := fun θ => h (projIcc 0 1 zero_le_one θ) with hgdef
  have hgc : Continuous g :=
    hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun θ => (projIcc 0 1 zero_le_one θ).2
  have hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ := fun θ hθ => by
    simp only [hgdef, projIcc_of_mem zero_le_one hθ]
  obtain ⟨h0, hd⟩ := genCriticalBias_hasDerivAt hgc hN
  have hfun := genCriticalBias_congr hg N
  have hsum : (∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
      (genCov g (critCut N (j - 1)) (critCut N j) + genCov g (critCut N j) (critCut N (j + 1)))) =
      ∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
      (genCov h (critCut N (j - 1)) (critCut N j) + genCov h (critCut N j) (critCut N (j + 1))) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have m1 := critCut_mem hN (show j - 1 ≤ N by omega)
    have m2 := critCut_mem hN (show j ≤ N by omega)
    have m3 := critCut_mem hN (show j + 1 ≤ N by omega)
    rw [genCov_congr hg m1.1 m1.2 m2.1 m2.2, genCov_congr hg m2.1 m2.2 m3.1 m3.2]
  rw [hsum, hfun] at hd
  refine ⟨?_, hd⟩
  rw [← congrFun hfun 0, h0]

/-- **The requested form.** For `h ∈ C¹[0,1]` with `∫₀¹ h = 0` and `N ≥ 2`: for `ε` near `0` the
prior `1 + ε h` is a probability density on `[0,1]`; the critical bias equals `1/(2N(N-1))` at
`ε = 0`; and its derivative there is `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N(N-1))`. -/
theorem genCriticalBias_hasDerivAt_C1 (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1))
    (hint : ∫ θ in (0 : ℝ)..1, h θ = 0) (hN : 2 ≤ N) :
    (∀ᶠ ε in 𝓝 (0 : ℝ), genPrior h ε univ = 1 ∧ ∀ θ ∈ Icc (0 : ℝ) 1, 0 < genDensity h ε θ) ∧
    genCriticalBias N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBias N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  have hc : ContinuousOn h (Icc 0 1) := hh.continuousOn
  refine ⟨?_, genCriticalBias_hasDerivAt_of_continuousOn hc hN⟩
  set g : ℝ → ℝ := fun θ => h (projIcc 0 1 zero_le_one θ) with hgdef
  have hgc : Continuous g :=
    hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun θ =>
      (projIcc 0 1 zero_le_one θ).2
  have hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ := fun θ hθ => by
    simp only [hgdef, projIcc_of_mem zero_le_one hθ]
  obtain ⟨H, hH0, hH⟩ := exists_bound_h hgc
  have hgint : ∫ θ in (0 : ℝ)..1, g θ = 0 := by
    have : ∫ θ in (0 : ℝ)..1, g θ = ∫ θ in (0 : ℝ)..1, h θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le zero_le_one] at hθ
      exact hg θ hθ
    rw [this, hint]
  have : Metric.ball (0 : ℝ) (1 / (H + 1)) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [this] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hε
  have hε' : |ε| * H < 1 := by nlinarith [abs_nonneg ε]
  refine ⟨?_, fun θ hθ => ?_⟩
  · rw [← genPrior_congr hg]; exact genPrior_univ hgc hH hε' hgint
  · have := dens_pos hH hε' hθ
    unfold genDensity; rwa [← hg θ hθ]

end CrawfordSobel.GeneralTilt
