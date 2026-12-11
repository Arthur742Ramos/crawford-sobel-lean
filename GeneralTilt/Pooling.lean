module

public import GeneralTilt.AllEquilibria

/-!
# Message merging: equilibria with any finite message set

Crawford–Sobel measure the size of an equilibrium by the number of distinct actions it induces.
Here we allow any finite message set `Fin M` and any pure strategy `σ : ℝ → Fin M`, in which:

* several messages may induce the same action (pooling);
* messages may be off path, i.e. sent with prior probability zero, with arbitrary actions.

A *size-`N` equilibrium* is a pure-strategy perfect Bayesian equilibrium (`IsGenEquilibrium`)
whose on-path actions `onPathActions` (actions of messages with positive prior probability) number
exactly `N`. We assume each message set `σ⁻¹{m}` is null-measurable for the prior. The receiver's
posterior over a pooled action is then the probability-weighted mixture of the posteriors of the
pooled messages.

* `genBiasSetPool_eq_genBiasSet`: merging messages that share an action and discarding off-path
  messages turns every such equilibrium into an interval equilibrium with `N` messages at the same
  bias. Conversely, every interval equilibrium is one of these (with `M = N`).
* `genCriticalBiasPool_hasDerivAt`, `genCriticalBiasPool_contDiffAt`: Theorems 1 and 2 for the
  critical bias over all such equilibria.

**Why null-measurability is assumed.** Merging uses additivity of the prior over the pooled
message sets. For non-measurable sets, the Bayes posterior `ProbabilityTheory.cond` is defined
through measurable hulls and need not be additive, so this argument does not apply. Indeed the
conclusion fails without the assumption (`GeneralTilt.NonMeasurable`, `genBiasSetPoolAny_ne`).
Interval strategies satisfy the assumption automatically (`genBiasSet_subset_pool`).
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology MeasureTheory

variable {N : ℕ} {h : ℝ → ℝ} {ε b : ℝ}

open Classical in
/-- Actions induced by messages sent with positive prior probability. -/
noncomputable def onPathActions {M : ℕ} (h : ℝ → ℝ) (ε : ℝ) (σ : ℝ → Fin M) (y : Fin M → ℝ) :
    Finset ℝ :=
  (Finset.univ.filter fun m => 0 < genPrior h ε (σ ⁻¹' {m})).image y

/-- Biases admitting a size-`N` equilibrium with any finite message set: a pure-strategy
equilibrium with null-measurable message sets and exactly `N` distinct on-path actions. -/
def genBiasSetPool (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (M : ℕ) (σ : ℝ → Fin M) (y : Fin M → ℝ),
    (∀ m, NullMeasurableSet (σ ⁻¹' {m}) (genPrior h ε)) ∧ IsGenEquilibrium h ε b σ y ∧
      (onPathActions h ε σ y).card = N}

/-- The critical bias over all size-`N` equilibria with any finite message set. -/
noncomputable def genCriticalBiasPool (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sSup (genBiasSetPool N h ε)

/-! ### The prior: finiteness, support and integrability -/

theorem genPrior_isFinite (hh : Continuous h) : IsFiniteMeasure (genPrior h ε) := by
  unfold genPrior
  apply isFiniteMeasure_withDensity_ofReal
  exact ((by unfold genDensity; fun_prop : Continuous (genDensity h ε)).integrableOn_Icc).2

theorem ae_genPrior_mem : ∀ᵐ θ ∂(genPrior h ε), θ ∈ Icc (0 : ℝ) 1 := by
  rw [ae_iff]; exact genPrior_compl

theorem integrable_genPrior (hh : Continuous h) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (genPrior h ε) := by
  have := genPrior_isFinite hh (ε := ε)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_genPrior_mem] with θ hθ using hC θ hθ

/-! ### Receiver optimality as a moment condition -/

/-- If action `y m` is optimal after an on-path message `m`, it is the posterior mean:
`∫_{σ⁻¹{m}} (θ - y m) dμ = 0`. -/
theorem receiver_moment (hh : Continuous h) {M : ℕ} {σ : ℝ → Fin M} {y : Fin M → ℝ}
    (he : IsGenEquilibrium h ε b σ y) {m : Fin M} (hm : 0 < genPrior h ε (σ ⁻¹' {m})) :
    ∫ θ in σ ⁻¹' {m}, (θ - y m) ∂(genPrior h ε) = 0 := by
  have := genPrior_isFinite hh (ε := ε)
  set μ := genPrior h ε
  set S := σ ⁻¹' {m}
  set F := μ.real S with hF
  have hFpos : 0 < F := by
    rw [hF, measureReal_def]; exact ENNReal.toReal_pos hm.ne' (measure_ne_top μ S)
  have i1 : IntegrableOn (fun θ : ℝ => θ) S μ := (integrable_genPrior hh continuous_id).integrableOn
  have i2 : IntegrableOn (fun θ : ℝ => θ ^ 2) S μ :=
    (integrable_genPrior hh (continuous_pow 2)).integrableOn
  set M1 := ∫ θ in S, θ ∂μ
  set M2 := ∫ θ in S, θ ^ 2 ∂μ
  have hloss : ∀ a, genCondExpLoss h ε σ m a = F⁻¹ * (a ^ 2 * F - 2 * a * M1 + M2) := by
    intro a
    unfold genCondExpLoss genPosterior receiverLoss
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    congr 1
    have hc : IntegrableOn (fun _ : ℝ => a ^ 2) S μ := (integrable_const _).integrableOn
    have e1 : ∫ θ in S, (a - θ) ^ 2 ∂μ = ∫ θ in S, ((a ^ 2 + (-(2 * a)) * θ) + θ ^ 2) ∂μ := by
      congr 1; ext θ; ring
    have e2 := integral_add (μ := μ.restrict S) (f := fun θ : ℝ => a ^ 2 + (-(2 * a)) * θ)
      (g := fun θ : ℝ => θ ^ 2)
      (integrable_genPrior hh (by fun_prop : Continuous fun θ : ℝ => a ^ 2 + (-(2 * a)) * θ)).integrableOn i2
    have e3 := integral_add (μ := μ.restrict S) (f := fun _ : ℝ => a ^ 2)
      (g := fun θ : ℝ => (-(2 * a)) * θ) hc
      (integrable_genPrior hh (by fun_prop : Continuous fun θ : ℝ => (-(2 * a)) * θ)).integrableOn
    rw [e1, e2, e3, setIntegral_const, integral_const_mul, smul_eq_mul]
    ring
  have hopt := he.receiver_optimal m (M1 / F)
  rw [hloss, hloss] at hopt
  have key : F⁻¹ * ((y m) ^ 2 * F - 2 * (y m) * M1 + M2) -
      F⁻¹ * ((M1 / F) ^ 2 * F - 2 * (M1 / F) * M1 + M2) = (y m - M1 / F) ^ 2 := by
    field_simp; ring
  have hsq : (y m - M1 / F) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hy : y m * F = M1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    field_simp at this; linarith
  rw [integral_sub i1 ((integrable_const _).integrableOn), setIntegral_const, smul_eq_mul]
  rw [← hF]; linarith

/-! ### Merging -/

section Merge

variable (hh : Continuous h) {H : ℝ} (hH : ∀ θ ∈ Icc (0 : ℝ) 1, |h θ| ≤ H) (hε : |ε| * H < 1)
include hh hH hε

/-- **Message merging.** Every size-`N` equilibrium with any finite message set yields an interval
equilibrium with `N` messages at the same bias. -/
theorem genBiasSetPool_subset (hN : 1 ≤ N) : genBiasSetPool N h ε ⊆ genBiasSet N h ε := by
  rintro b ⟨hb, M, σ, y, hmeas, he, hcard⟩
  have := genPrior_isFinite hh (ε := ε)
  set μ := genPrior h ε with hμ
  classical
  set P : Finset (Fin M) := Finset.univ.filter fun m => 0 < μ (σ ⁻¹' {m}) with hP
  set A := onPathActions h ε σ y with hA
  have hAP : A = P.image y := by rw [hA, hP]; unfold onPathActions; congr
  set iso := A.orderIsoOfFin hcard
  set e : Fin N → ℝ := fun k => (iso k : ℝ) with hedef
  have hemono : StrictMono e := fun k k' hkk' => iso.strictMono hkk'
  have heA : ∀ k, ∃ m ∈ P, y m = e k := fun k => by
    have : (iso k : ℝ) ∈ P.image y := hAP ▸ (iso k).2
    exact Finset.mem_image.mp this
  have hmin : ∀ θ, ∃ k : Fin N, ∀ k', senderLoss b θ (e k) ≤ senderLoss b θ (e k') := fun θ => by
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun k => senderLoss b θ (e k))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨k, fun k' => hk k' (Finset.mem_univ _)⟩
  set σ' : ℝ → Fin N := fun θ =>
    if hy : y (σ θ) ∈ A then iso.symm ⟨y (σ θ), hy⟩ else Classical.choose (hmin θ) with hσ'def
  have hσ'A : ∀ θ, y (σ θ) ∈ A → e (σ' θ) = y (σ θ) := by
    intro θ hy
    simp only [hσ'def, hy, ↓reduceDIte, hedef, OrderIso.apply_symm_apply]
  have hsend : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ k, senderLoss b θ (e (σ' θ)) ≤ senderLoss b θ (e k) := by
    intro θ hθ k
    by_cases hy : y (σ θ) ∈ A
    · rw [hσ'A θ hy]
      obtain ⟨m, -, hm⟩ := heA k
      rw [← hm]
      exact he.sender_optimal θ hθ m
    · simp only [hσ'def, hy, ↓reduceDIte]
      exact Classical.choose_spec (hmin θ) k
  have hsub : ∀ k, ∀ m ∈ P, y m = e k → σ ⁻¹' {m} ⊆ σ' ⁻¹' {k} := by
    intro k m hm hmk θ hθ
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hθ ⊢
    have hy : y (σ θ) ∈ A := by rw [hθ, hAP]; exact Finset.mem_image_of_mem y hm
    have := hσ'A θ hy
    rw [hθ, hmk] at this
    exact hemono.injective this
  have hpos' : ∀ k, 0 < μ (σ' ⁻¹' {k}) := fun k => by
    obtain ⟨m, hm, hmk⟩ := heA k
    exact (Finset.mem_filter.mp hm).2.trans_le (measure_mono (hsub k m hm hmk))
  obtain ⟨ht, hσ'⟩ := isIntervalStrategy_of_equilibrium hN hemono hpos' hsend
  set t := cutsOf N e b with htdef
  -- off-path messages are null
  set N0 : Set ℝ := ⋃ m, if 0 < μ (σ ⁻¹' {m}) then ∅ else σ ⁻¹' {m} with hN0
  have hN0null : μ N0 = 0 := by
    refine measure_iUnion_null fun m => ?_
    split_ifs with hm
    · exact measure_empty
    · exact le_antisymm (not_lt.mp hm) bot_le
  -- every action is the centroid of its cell
  have hcent : ∀ k : Fin N, e k = genCentroid h ε (t k) (t ((k : ℕ) + 1)) := by
    intro k
    have hp := ht.nonneg k.isLt.le
    have hq := ht.le_one k.isLt
    have hpq := ht.lt_succ k k.isLt
    set S : Fin M → Set ℝ := fun m => if m ∈ P ∧ y m = e k then σ ⁻¹' {m} else ∅ with hS
    have hSm : ∀ m, NullMeasurableSet (S m) μ := fun m => by
      simp only [hS]; split_ifs
      · exact hmeas m
      · exact nullMeasurableSet_empty
    have hdisj : Pairwise (Function.onFun (AEDisjoint μ) S) := by
      intro m m' hmm'
      apply Disjoint.aedisjoint
      simp only [hS]
      split_ifs
      · exact (Set.disjoint_singleton.mpr hmm').preimage σ
      all_goals simp
    have hint : ∫ θ in ⋃ m, S m, (θ - e k) ∂μ = 0 := by
      rw [integral_iUnion_ae hSm hdisj
        (integrable_genPrior hh (by fun_prop : Continuous fun θ : ℝ => θ - e k)).integrableOn,
        tsum_fintype]
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [hS]
      split_ifs with hc
      · rw [← hc.2]; exact receiver_moment hh he (Finset.mem_filter.mp hc.1).2
      · simp
    have hUC : (⋃ m, S m) =ᵐ[μ] Icc (t k) (t ((k : ℕ) + 1)) := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null ?_ (genPrior_compl (h := h) (ε := ε))
        intro θ ⟨hθU, hθC⟩ hθI
        obtain ⟨m, hθm⟩ := Set.mem_iUnion.mp hθU
        simp only [hS] at hθm
        split_ifs at hθm with hc
        · exact hθC (hσ'.preimage_subset k ⟨hsub k m hc.1 hc.2 hθm, hθI⟩)
        · exact hθm
      · refine measure_mono_null (t := N0 ∪ ({t k} ∪ {t ((k : ℕ) + 1)})) ?_
          (measure_union_null hN0null
            (measure_union_null (genPrior_singleton _) (genPrior_singleton _)))
        intro θ ⟨hθC, hθU⟩
        by_cases he1 : θ = t k
        · exact Or.inr (Or.inl he1)
        by_cases he2 : θ = t ((k : ℕ) + 1)
        · exact Or.inr (Or.inr he2)
        have hIoo : θ ∈ Ioo (t k) (t ((k : ℕ) + 1)) :=
          ⟨lt_of_le_of_ne hθC.1 (Ne.symm he1), lt_of_le_of_ne hθC.2 he2⟩
        have hk := (hσ'.Ioo_subset ht k hIoo).1
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk
        left
        refine Set.mem_iUnion.mpr ⟨σ θ, ?_⟩
        by_cases hpos : 0 < μ (σ ⁻¹' {σ θ})
        · exfalso
          apply hθU
          refine Set.mem_iUnion.mpr ⟨σ θ, ?_⟩
          have hmP : σ θ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          have hy : y (σ θ) ∈ A := by rw [hAP]; exact Finset.mem_image_of_mem y hmP
          have hyk : y (σ θ) = e k := by rw [← hσ'A θ hy, hk]
          simp only [hS, hmP, hyk, and_self, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff]
        · simp only [hpos, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff]
    have hC : ∫ θ in Icc (t k) (t ((k : ℕ) + 1)), (θ - e k) ∂μ = 0 := by
      rw [← setIntegral_congr_set hUC]; exact hint
    rw [hμ, integral_genPrior_restrict hh hH hε hp hpq.le hq] at hC
    have hsplit : ∫ θ in t k..t ((k : ℕ) + 1), genDensity h ε θ * (θ - e k) =
        momM h ε (t k) (t ((k : ℕ) + 1)) - e k * massF h ε (t k) (t ((k : ℕ) + 1)) := by
      unfold momM massF
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [genDensity]; ring
    rw [hsplit] at hC
    have hF := massF_pos hh hH hε hp hpq hq
    rw [genCentroid_eq_ratio hpq.ne, eq_div_iff hF.ne']
    linarith
  exact ⟨hb, t, σ', e, ht, hσ', ⟨hsend, fun k a =>
    ((gen_receiver_bestResponse_iff hh hH hε ht hσ' k (e k)).mpr (hcent k)) a⟩⟩

/-- Every interval equilibrium is a size-`N` equilibrium in the pooled sense (with `M = N`). -/
theorem genBiasSet_subset_pool : genBiasSet N h ε ⊆ genBiasSetPool N h ε := by
  rintro b ⟨hb, t, σ, y, ht, hσ, he⟩
  classical
  obtain ⟨hy, hpos⟩ := interval_injective_pos hh hH hε ht hσ he
  refine ⟨hb, N, σ, y, fun m => ?_, he, ?_⟩
  · have hae : Ioo (t m) (t ((m : ℕ) + 1)) =ᵐ[genPrior h ε] σ ⁻¹' {m} := by
      rw [ae_eq_set]
      constructor
      · simp [Set.sdiff_eq_empty.mpr ((hσ.Ioo_subset ht m).trans inter_subset_left)]
      · refine measure_mono_null (t := (Icc (0 : ℝ) 1)ᶜ ∪ ({t m} ∪ {t ((m : ℕ) + 1)})) ?_
          (measure_union_null genPrior_compl
            (measure_union_null (genPrior_singleton _) (genPrior_singleton _)))
        intro θ ⟨hθσ, hθI⟩
        by_cases h01 : θ ∈ Icc (0 : ℝ) 1
        · have hc := hσ.preimage_subset m ⟨hθσ, h01⟩
          right
          by_contra hne
          simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hne
          exact hθI ⟨lt_of_le_of_ne hc.1 (Ne.symm hne.1), lt_of_le_of_ne hc.2 hne.2⟩
        · exact Or.inl h01
    exact measurableSet_Ioo.nullMeasurableSet.congr hae
  · unfold onPathActions
    rw [Finset.filter_true_of_mem fun m _ => hpos m, Finset.card_image_of_injective _ hy,
      Finset.card_univ, Fintype.card_fin]

theorem genBiasSetPool_eq_genBiasSet (hN : 1 ≤ N) : genBiasSetPool N h ε = genBiasSet N h ε :=
  (genBiasSetPool_subset hh hH hε hN).antisymm (genBiasSet_subset_pool hh hH hε)

end Merge

/-! ### Consequences for the critical bias -/

theorem genBiasSetPool_congr {g : ℝ → ℝ} (hg : ∀ θ ∈ Icc (0 : ℝ) 1, g θ = h θ) (ε : ℝ) :
    genBiasSetPool N g ε = genBiasSetPool N h ε := by
  unfold genBiasSetPool onPathActions
  simp_rw [isGenEquilibrium_congr hg, genPrior_congr hg]

theorem genBiasSetPool_eventually_eq (hh : ContinuousOn h (Icc 0 1)) (hN : 1 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), genBiasSetPool N h ε = genBiasSet N h ε := by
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
  rw [← genBiasSetPool_congr hg, ← genBiasSet_congr hg,
    genBiasSetPool_eq_genBiasSet hgc hH hε' hN]

theorem genCriticalBiasPool_eventually_eq (hh : ContinuousOn h (Icc 0 1)) (hN : 1 ≤ N) :
    (fun ε => genCriticalBiasPool N h ε) =ᶠ[𝓝 0] fun ε => genCriticalBias N h ε := by
  filter_upwards [genBiasSetPool_eventually_eq hh hN] with ε hε
  unfold genCriticalBiasPool genCriticalBias
  rw [hε]

/-- **Theorem 1 over all size-`N` equilibria with any finite message set.** -/
theorem genCriticalBiasPool_hasDerivAt (hh : ContinuousOn h (Icc 0 1)) (hN : 2 ≤ N) :
    genCriticalBiasPool N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBiasPool N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  obtain ⟨h0, hd⟩ := genCriticalBias_hasDerivAt_of_continuousOn hh hN
  have he := genCriticalBiasPool_eventually_eq hh (show 1 ≤ N by omega)
  exact ⟨by rw [he.eq_of_nhds, h0], hd.congr_of_eventuallyEq he⟩

/-- **Theorem 2 over all size-`N` equilibria with any finite message set**: near `0` the bias set
equals the interval one (so it is `[0, B(ε))` as in `genCriticalBias_C1`), and the critical bias is
C¹. -/
theorem genCriticalBiasPool_contDiffAt (hh : ContDiffOn ℝ 1 h (Icc (0 : ℝ) 1)) (hN : 2 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 (fun e => genCriticalBiasPool N h e) ε := by
  obtain ⟨ε₁, hε₁, _, _, _, _, _, _, _, _, _, hall⟩ := genCriticalBias_C1 hh hN
  have he := genCriticalBiasPool_eventually_eq hh.continuousOn (show 1 ≤ N by omega)
  have hball : Metric.ball (0 : ℝ) ε₁ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε₁
  filter_upwards [he.eventually_nhds, hball] with ε hεe hεb
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hεb
  exact (hall ε hεb).2.2.1.congr_of_eventuallyEq hεe

end CrawfordSobel.GeneralTilt
