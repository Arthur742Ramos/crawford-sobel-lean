module

public import GeneralTilt.SmoothBayes
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Every equilibrium of size `N` is an interval equilibrium

Elsewhere the strategy class consists of interval strategies (`IsIntervalStrategy`). Here we drop
that restriction. A *size-`N` equilibrium* is any pure-strategy perfect Bayesian equilibrium
`(σ, y)` under the prior `1 + ε h` (`IsGenEquilibrium`) in which every message `m : Fin N` is sent
with positive prior probability and the `N` induced actions are distinct. No measurability or
monotonicity of `σ` is assumed.

* `isIntervalStrategy_of_equilibrium`: after relabelling messages so that actions increase, every
  such equilibrium is an interval equilibrium with `N` cells of positive length (Crawford–Sobel's
  partition structure, here for the prior `1 + ε h`).
* `genBiasSetAll_eq_genBiasSet`: the two bias sets coincide. Hence Theorem 1
  (`genCriticalBiasAll_hasDerivAt`) and Theorem 2 (`genBiasSetAll_eventually_eq` together with
  `genCriticalBias_C1`, and `genCriticalBiasAll_contDiffAt`) hold for the critical bias over
  **all** pure-strategy size-`N` equilibria.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology MeasureTheory

variable {N : ℕ} {h : ℝ → ℝ} {ε b : ℝ}

/-- Biases admitting a pure-strategy equilibrium with `N` messages, each sent with positive prior
probability and inducing a distinct action. No interval structure is assumed. -/
def genBiasSetAll (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (σ : ℝ → Fin N) (y : Fin N → ℝ), Function.Injective y ∧
    (∀ m, 0 < genPrior h ε (σ ⁻¹' {m})) ∧ IsGenEquilibrium h ε b σ y}

/-- The critical bias over all pure-strategy size-`N` equilibria. -/
noncomputable def genCriticalBiasAll (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : ℝ := sSup (genBiasSetAll N h ε)

/-! ### Relabelling messages -/

theorem isGenEquilibrium_relabel {σ : ℝ → Fin N} {y : Fin N → ℝ} (π : Equiv.Perm (Fin N))
    (he : IsGenEquilibrium h ε b σ y) : IsGenEquilibrium h ε b (π.symm ∘ σ) (y ∘ π) := by
  have hpre : ∀ m, (π.symm ∘ σ) ⁻¹' {m} = σ ⁻¹' {π m} := fun m => by
    ext θ; simp [Equiv.symm_apply_eq]
  refine ⟨fun θ hθ m => ?_, fun m a => ?_⟩
  · simpa using he.sender_optimal θ hθ (π m)
  · have := he.receiver_optimal (π m) a
    unfold genCondExpLoss genPosterior at this ⊢
    rwa [hpre m]

theorem exists_relabel_strictMono {y : Fin N → ℝ} (hy : Function.Injective y) :
    ∃ π : Equiv.Perm (Fin N), StrictMono (y ∘ π) :=
  ⟨Tuple.sort y, (Tuple.monotone_sort y).strictMono_of_injective
    (hy.comp (Tuple.sort y).injective)⟩

/-! ### Null sets of the prior -/

theorem genPrior_ac (h : ℝ → ℝ) (ε : ℝ) : genPrior h ε ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem genPrior_singleton (x : ℝ) : genPrior h ε {x} = 0 :=
  genPrior_ac h ε (Real.volume_singleton)

theorem genPrior_compl : genPrior h ε (Icc (0 : ℝ) 1)ᶜ = 0 := by
  unfold genPrior
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]

/-! ### Sender optimality forces an interval structure -/

/-- Cutoffs read off from increasing actions: midpoints minus the bias, clamped to `[0,1]`. -/
noncomputable def cutsOf (N : ℕ) (y : Fin N → ℝ) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if h : j < N then
    max 0 (min 1 ((y ⟨j - 1, by omega⟩ + y ⟨j, h⟩) / 2 - b)) else 1

theorem sender_lower {σ : ℝ → Fin N} {y : Fin N → ℝ} (hy : StrictMono y)
    (hs : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : cutsOf N y b (σ θ) ≤ θ := by
  unfold cutsOf
  split_ifs with h0 h1
  · exact hθ.1
  · have hk : (σ θ : ℕ) - 1 < N := by omega
    have hlt : y ⟨(σ θ : ℕ) - 1, hk⟩ < y (σ θ) := hy (by rw [Fin.lt_def]; simp; omega)
    have := hs θ hθ ⟨(σ θ : ℕ) - 1, hk⟩
    unfold senderLoss at this
    have hmid : (y ⟨(σ θ : ℕ) - 1, hk⟩ + y (σ θ)) / 2 - b ≤ θ := by nlinarith
    exact max_le hθ.1 ((min_le_right _ _).trans (by convert hmid using 3))
  · exact absurd (σ θ).2 h1

theorem sender_upper {σ : ℝ → Fin N} {y : Fin N → ℝ} (hy : StrictMono y)
    (hs : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : θ ≤ cutsOf N y b ((σ θ : ℕ) + 1) := by
  unfold cutsOf
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  split_ifs with h1
  · have hlt : y (σ θ) < y ⟨(σ θ : ℕ) + 1, h1⟩ := hy (by rw [Fin.lt_def]; simp)
    have := hs θ hθ ⟨(σ θ : ℕ) + 1, h1⟩
    unfold senderLoss at this
    have hmid : θ ≤ (y (σ θ) + y ⟨(σ θ : ℕ) + 1, h1⟩) / 2 - b := by nlinarith
    show θ ≤ max 0 (min 1 ((y (σ θ) + y ⟨(σ θ : ℕ) + 1, h1⟩) / 2 - b))
    exact le_max_of_le_right (le_min hθ.2 hmid)
  · exact hθ.2

/-- **Partition structure.** If the sender's strategy is optimal against actions that increase in
the message label (as in any equilibrium), and every message has positive prior probability, then
the strategy is an interval strategy for cutoffs with `N` cells of positive length. -/
theorem isIntervalStrategy_of_equilibrium (hN : 1 ≤ N) {σ : ℝ → Fin N} {y : Fin N → ℝ}
    (hy : StrictMono y) (hpos : ∀ m, 0 < genPrior h ε (σ ⁻¹' {m}))
    (hs : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m)) :
    IsCutoffs N (cutsOf N y b) ∧ IsIntervalStrategy (cutsOf N y b) σ := by
  have hlow := fun θ hθ => sender_lower hy hs (θ := θ) hθ
  have hup := fun θ hθ => sender_upper hy hs (θ := θ) hθ
  refine ⟨⟨by simp [cutsOf], by simp [cutsOf]; omega, fun j hj => ?_⟩, fun θ hθ => ⟨hlow θ hθ, hup θ hθ⟩⟩
  by_contra hcon
  push Not at hcon
  have hsub : σ ⁻¹' {⟨j, hj⟩} ⊆ {cutsOf N y b j} ∪ (Icc (0 : ℝ) 1)ᶜ := by
    intro θ hθm
    by_cases hθ : θ ∈ Icc (0 : ℝ) 1
    · left
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hθm
      have h1 := hlow θ hθ
      have h2 := hup θ hθ
      rw [hθm] at h1 h2
      simp only [Set.mem_singleton_iff]
      linarith
    · right; exact hθ
  have h0 : genPrior h ε (σ ⁻¹' {⟨j, hj⟩}) = 0 :=
    measure_mono_null hsub (measure_union_null (genPrior_singleton _) genPrior_compl)
  exact (hpos ⟨j, hj⟩).ne' h0

/-! ### The two bias sets coincide -/

section Equal

variable (hh : Continuous h) {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H) (hε : |ε| * H < 1)
include hh hH hε

theorem genPrior_cell_pos {t : ℕ → ℝ} (ht : IsCutoffs N t) {m : ℕ} (hm : m < N) :
    0 < genPrior h ε (Ioo (t m) (t (m + 1))) := by
  have hae : Ioo (t m) (t (m + 1)) =ᵐ[genPrior h ε] Icc (t m) (t (m + 1)) :=
    (genPrior_ac h ε).ae_le Ioo_ae_eq_Icc
  rw [measure_congr hae]
  have := genPrior_cell_toReal hh hH hε (ht.nonneg hm.le) (ht.lt_succ m hm).le (ht.le_one hm)
  have hpos := massF_pos hh hH hε (ht.nonneg hm.le) (ht.lt_succ m hm) (ht.le_one hm)
  rw [← this] at hpos
  exact ENNReal.toReal_pos_iff.mp hpos |>.1

/-- In an interval equilibrium the actions are distinct and every message has positive prior
probability. -/
theorem interval_injective_pos {t : ℕ → ℝ} {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsGenEquilibrium h ε b σ y) :
    Function.Injective y ∧ ∀ m, 0 < genPrior h ε (σ ⁻¹' {m}) := by
  have hy := ((gen_isEquilibrium_iff hh hH hε ht hσ).mp he).1
  have hmem : ∀ j, j < N → t j ≤ genCentroid h ε (t j) (t (j + 1)) ∧
      genCentroid h ε (t j) (t (j + 1)) < t (j + 1) := fun j hj =>
    genCentroid_mem hh hH hε (ht.nonneg hj.le) (ht.lt_succ j hj) (ht.le_one hj)
  have hmono : StrictMono y := by
    intro m m' hmm'
    rw [hy m, hy m']
    have hlt : (m : ℕ) < m' := hmm'
    have h1 := (hmem m m.2).2
    have h2 := (hmem m' m'.2).1
    have h3 := ht.le_of_le (show (m : ℕ) + 1 ≤ m' by omega) m'.2.le
    linarith
  exact ⟨hmono.injective, fun m => (genPrior_cell_pos hh hH hε ht m.2).trans_le
    (measure_mono ((hσ.Ioo_subset ht m).trans inter_subset_left))⟩

theorem genBiasSetAll_eq_genBiasSet (hN : 1 ≤ N) : genBiasSetAll N h ε = genBiasSet N h ε := by
  ext b
  constructor
  · rintro ⟨hb, σ, y, hy, hpos, he⟩
    obtain ⟨π, hπ⟩ := exists_relabel_strictMono hy
    have he' := isGenEquilibrium_relabel π he
    have hpos' : ∀ m, 0 < genPrior h ε ((π.symm ∘ σ) ⁻¹' {m}) := fun m => by
      have : (π.symm ∘ σ) ⁻¹' {m} = σ ⁻¹' {π m} := by ext θ; simp [Equiv.symm_apply_eq]
      rw [this]; exact hpos (π m)
    obtain ⟨ht, hσ⟩ := isIntervalStrategy_of_equilibrium hN hπ hpos' he'.sender_optimal
    exact ⟨hb, _, _, _, ht, hσ, he'⟩
  · rintro ⟨hb, t, σ, y, ht, hσ, he⟩
    obtain ⟨hy, hpos⟩ := interval_injective_pos hh hH hε ht hσ he
    exact ⟨hb, σ, y, hy, hpos, he⟩

end Equal

theorem genBiasSetAll_congr {g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) (ε : ℝ) :
    genBiasSetAll N g ε = genBiasSetAll N h ε := by
  unfold genBiasSetAll
  simp_rw [isGenEquilibrium_congr hg, genPrior_congr hg]

/-- For `h` continuous on `[0,1]`, near `ε = 0` the critical bias over all pure-strategy size-`N`
equilibria equals the interval one. -/
theorem genBiasSetAll_eventually_eq (hh : ContinuousOn h (Icc 0 1)) (hN : 1 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), genBiasSetAll N h ε = genBiasSet N h ε := by
  set g : ℝ → ℝ := fun θ => h (projIcc 0 1 zero_le_one θ) with hgdef
  have hgc : Continuous g :=
    hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun θ =>
      (projIcc 0 1 zero_le_one θ).2
  have hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ := fun θ hθ => by
    simp only [hgdef, projIcc_of_mem zero_le_one hθ]
  obtain ⟨H, hH0, hH⟩ := exists_bound_h hgc
  have : Metric.ball (0 : ℝ) (1 / (H + 1)) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [this] with ε hε
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hε
  have hε' : |ε| * H < 1 := by nlinarith [abs_nonneg ε]
  rw [← genBiasSetAll_congr hg, ← genBiasSet_congr hg,
    genBiasSetAll_eq_genBiasSet hgc hH hε' hN]

theorem genCriticalBiasAll_eventually_eq (hh : ContinuousOn h (Icc 0 1)) (hN : 1 ≤ N) :
    (fun ε => genCriticalBiasAll N h ε) =ᶠ[𝓝 0] fun ε => genCriticalBias N h ε := by
  filter_upwards [genBiasSetAll_eventually_eq hh hN] with ε hε
  unfold genCriticalBiasAll genCriticalBias
  rw [hε]

/-- **Theorem 1 over all pure-strategy equilibria.** -/
theorem genCriticalBiasAll_hasDerivAt (hh : ContinuousOn h (Icc 0 1)) (hN : 2 ≤ N) :
    genCriticalBiasAll N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBiasAll N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  obtain ⟨h0, hd⟩ := genCriticalBias_hasDerivAt_of_continuousOn hh hN
  have he := genCriticalBiasAll_eventually_eq hh (show 1 ≤ N by omega)
  exact ⟨by rw [he.eq_of_nhds, h0], hd.congr_of_eventuallyEq he⟩

/-- **Theorem 2 over all pure-strategy equilibria**: the critical bias is C¹ near `0`. -/
theorem genCriticalBiasAll_contDiffAt (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1)) (hN : 2 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (fun e => genCriticalBiasAll N h e) ε := by
  obtain ⟨ε₁, hε₁, _, _, _, _, _, _, _, _, _, hall⟩ := genCriticalBias_C1 hh hN
  have he := genCriticalBiasAll_eventually_eq hh.continuousOn (show 1 ≤ N by omega)
  have hball : Metric.ball (0 : ℝ) ε₁ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε₁
  filter_upwards [he.eventually_nhds, hball] with ε hεe hεb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hεb
  exact (hall ε hεb).2.2.1.congr_of_eventuallyEq hεe

end CrawfordSobel.GeneralTilt
