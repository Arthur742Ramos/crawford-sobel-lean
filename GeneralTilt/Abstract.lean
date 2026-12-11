module

public import GeneralTilt.Sums
public import CrawfordSobel.TiltTarski
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The critical bias of an abstract centroid family: exact derivative at `ε = 0`

`Y ε p q` is a family of "centroids" of the cell between `p` and `q`, indexed by a perturbation
parameter `ε`. The hypotheses `IsCentroidFamily Y c ρ C` say that for `|ε| < ρ`:

* `Y ε` is monotone in both endpoints on `[0,1]²`, `Y ε p p = p`, and `Y ε p q < q` for `p < q`;
* `|Y ε p q - (p + q)/2 - ε c p q| ≤ C ε²` on `[0,1]²`, with `c` continuous on `[0,1]²`.

`sysBiasSet Y N ε` is the set of biases `b ≥ 0` for which the indifference system
`Y(t_i, t_{i+1}) + Y(t_{i+1}, t_{i+2}) = 2 (t_{i+1} + b)` has a solution with `N` cells of positive
length. For the Bayesian model this system is exactly the equilibrium condition (see
`GeneralTilt.Linear` and `GeneralTilt.Bayes`).

**Main theorem** (`sysCriticalBias_hasDerivAt`). For `N ≥ 2`, `ε ↦ sSup (sysBiasSet Y N ε)` has
derivative

    candSlope c N = ∑_{i<N} (N - 1 - i) (D_i + D_{i+1}) / (N (N - 1)),  D_i = c (x_i, x_{i+1}),

at `ε = 0`, where `x_i = i (i - 1)/(N (N - 1))` are the uniform critical cutoffs. With 1-based
cells `j = i + 1` this is `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N (N - 1))`.

The proof is a squeeze, valid for every solution of the system (so no branch selection):

* *upper bound*: the exact identity `1 = N t₁ + 2 b N (N-1) - 2 ∑ (N-1-i)(δ_i + δ_{i+1})` for the
  centroid offsets `δ`, a quantitative localisation of near-critical solutions at `x`, and
  continuity of `c`;
* *lower bound*: the explicit profile `x + ε v`, where `v` solves the linearised system, is
  post-fixed for the monotone best-reply map with a margin, and Knaster–Tarski gives a solution
  (`sys_exists_of_postfixed`).
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology

/-- Hypotheses on a centroid family (see the module docstring). -/
structure IsCentroidFamily (Y : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (ρ C : ℝ) : Prop where
  ρ_pos : 0 < ρ
  C_nonneg : 0 ≤ C
  mono : ∀ ε, |ε| < ρ → ∀ {p q p' q' : ℝ}, 0 ≤ p → 0 ≤ q → p' ≤ 1 → q' ≤ 1 → p ≤ p' → q ≤ q' →
    Y ε p q ≤ Y ε p' q'
  self : ∀ ε, |ε| < ρ → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 → Y ε p p = p
  lt_right : ∀ ε, |ε| < ρ → ∀ {p q : ℝ}, 0 ≤ p → p < q → q ≤ 1 → Y ε p q < q
  cont : ContinuousOn (Function.uncurry c) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  expand : ∀ ε, |ε| < ρ → ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    |Y ε p q - (p + q) / 2 - ε * c p q| ≤ C * ε ^ 2

/-- Biases `b ≥ 0` at which the indifference system has an `N`-cell solution with
positive-length cells. -/
def sysBiasSet (Y : ℝ → ℝ → ℝ → ℝ) (N : ℕ) (ε : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ t : ℕ → ℝ, IsCutoffs N t ∧
    ∀ i, i + 1 < N → Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) = 2 * (t (i + 1) + b)}

/-- The critical bias of the indifference system. -/
noncomputable def sysCriticalBias (Y : ℝ → ℝ → ℝ → ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  sSup (sysBiasSet Y N ε)

/-- `∑_{i<N} (N - 1 - i) (D_i + D_{i+1})`, `D_i = c (x_i, x_{i+1})`. -/
noncomputable def slopeSum (c : ℝ → ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, ((N : ℝ) - 1 - i) *
    (c (critCut N i) (critCut N (i + 1)) + c (critCut N (i + 1)) (critCut N (i + 2)))

/-- The candidate derivative `∑_{i<N} (N - 1 - i) (D_i + D_{i+1}) / (N (N - 1))`. -/
noncomputable def candSlope (c : ℝ → ℝ → ℝ) (N : ℕ) : ℝ := slopeSum c N / (N * ((N : ℝ) - 1))

variable {Y : ℝ → ℝ → ℝ → ℝ} {c : ℝ → ℝ → ℝ} {ρ C : ℝ} {N : ℕ}

/-! ### Existence from a post-fixed profile (Knaster–Tarski) -/

section Tarski

variable (Y) in
/-- Value of the best-reply map at an interior cutoff. -/
noncomputable def sysStep (ε b : ℝ) (x y z : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  clampU ((Y ε x y + Y ε y z) / 2 - b)

variable (Y) in
/-- The best-reply map on cutoff profiles. -/
noncomputable def sysReply (N : ℕ) (ε b : ℝ) (a : ℕ → Icc (0 : ℝ) 1) : ℕ → Icc (0 : ℝ) 1 :=
  fun i => if i = 0 then clampU 0 else if N ≤ i then clampU 1 else
    sysStep Y ε b (a (i - 1)) (a i) (a (i + 1))

theorem IsCentroidFamily.mono' (hY : IsCentroidFamily Y c ρ C) {ε : ℝ} (hε : |ε| < ρ)
    {x y x' y' : Icc (0 : ℝ) 1} (hx : x ≤ x') (hy : y ≤ y') : Y ε x y ≤ Y ε x' y' :=
  hY.mono ε hε x.2.1 y.2.1 x'.2.2 y'.2.2 hx hy

theorem IsCentroidFamily.le_one (hY : IsCentroidFamily Y c ρ C) {ε : ℝ} (hε : |ε| < ρ)
    (x y : Icc (0 : ℝ) 1) : Y ε x y ≤ 1 := by
  have := hY.mono ε hε x.2.1 y.2.1 le_rfl le_rfl x.2.2 y.2.2
  rwa [hY.self ε hε zero_le_one le_rfl] at this

theorem sysReply_mono (hY : IsCentroidFamily Y c ρ C) {ε b : ℝ} (hε : |ε| < ρ) :
    Monotone (sysReply Y N ε b) := by
  intro a a' h i
  unfold sysReply
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · unfold sysStep
    apply clampU_mono
    have h1 := hY.mono' hε (h (i - 1)) (h i)
    have h2 := hY.mono' hε (h i) (h (i + 1))
    linarith

theorem sysReply_zero {ε b : ℝ} (a : ℕ → Icc (0 : ℝ) 1) : sysReply Y N ε b a 0 = clampU 0 := by
  simp only [sysReply, ↓reduceIte]

theorem sysReply_of_ge {ε b : ℝ} (a : ℕ → Icc (0 : ℝ) 1) {i : ℕ} (hi0 : i ≠ 0) (hi : N ≤ i) :
    sysReply Y N ε b a i = clampU 1 := by
  simp only [sysReply, hi0, hi, ↓reduceIte]

theorem sysReply_of_lt {ε b : ℝ} (a : ℕ → Icc (0 : ℝ) 1) {i : ℕ} (hi0 : i ≠ 0) (hi : i < N) :
    sysReply Y N ε b a i = sysStep Y ε b (a (i - 1)) (a i) (a (i + 1)) := by
  simp only [sysReply, hi0, not_le.mpr hi, ↓reduceIte]

/-- **Existence from a post-fixed profile.** If `P` satisfies the indifference inequalities with
bias `b'`, then every `b ∈ [0, b')` admits an `N`-cell solution. -/
theorem sys_exists_of_postfixed (hY : IsCentroidFamily Y c ρ C) {ε b b' : ℝ} (hε : |ε| < ρ)
    (hN : 1 ≤ N) (hb : 0 ≤ b) (hbb : b < b') (P : ℕ → ℝ) (hP0 : P 0 = 0)
    (hPI : ∀ j ≤ N, 0 ≤ P j ∧ P j ≤ 1)
    (hpost : ∀ i, i + 1 < N →
      P (i + 1) ≤ (Y ε (P i) (P (i + 1)) + Y ε (P (i + 1)) (P (i + 2))) / 2 - b') :
    b ∈ sysBiasSet Y N ε := by
  set T : (ℕ → Icc (0 : ℝ) 1) →o (ℕ → Icc (0 : ℝ) 1) := ⟨sysReply Y N ε b, sysReply_mono hY hε⟩
  set Q : ℕ → Icc (0 : ℝ) 1 := fun j => clampU (if j ≤ N then P j else 1) with hQ
  have hQval : ∀ j ≤ N, (Q j : ℝ) = P j := by
    intro j hj
    simp only [hQ, hj, ↓reduceIte]
    exact clampU_of_mem (hPI j hj).1 (hPI j hj).2
  have hQT : Q ≤ T Q := by
    intro j
    show Q j ≤ sysReply Y N ε b Q j
    by_cases h0 : j = 0
    · subst h0
      rw [sysReply_zero, ← Subtype.coe_le_coe, hQval 0 (by omega), hP0,
        clampU_of_mem le_rfl zero_le_one]
    by_cases hNj : N ≤ j
    · rw [sysReply_of_ge Q h0 hNj]; exact le_clampU_one _
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i + 1 < N := by omega
      have hp := hpost i hi
      rw [sysReply_of_lt Q h0 hi, show i + 1 - 1 = i by omega]
      unfold sysStep
      rw [← hQval (i + 1) hi.le, ← hQval i (by omega), ← hQval (i + 2) (by omega)] at hp
      have : (Q (i + 1) : ℝ) ≤ (Y ε (Q i) (Q (i + 1)) + Y ε (Q (i + 1)) (Q (i + 1 + 1))) / 2 - b := by
        rw [show i + 1 + 1 = i + 2 by ring]; linarith
      have := clampU_mono this
      rwa [show clampU (Q (i + 1) : ℝ) = Q (i + 1) by
        apply Subtype.ext; exact clampU_of_mem (Q (i + 1)).2.1 (Q (i + 1)).2.2] at this
  set a := OrderHom.gfp T with ha
  have hfix : T a = a := OrderHom.map_gfp T
  have hQa : Q ≤ a := OrderHom.le_gfp T hQT
  set A : ℕ → ℝ := fun j => (a j : ℝ) with hA
  have hfixj : ∀ j, (a j : ℝ) = (sysReply Y N ε b a j : ℝ) := fun j => by
    rw [show sysReply Y N ε b a = T a from rfl, hfix]
  have hA0 : A 0 = 0 := by
    simp only [hA]; rw [hfixj 0, sysReply_zero, clampU_of_mem le_rfl zero_le_one]
  have hAN : ∀ j, N ≤ j → A j = 1 := by
    intro j hj
    simp only [hA]; rw [hfixj j, sysReply_of_ge a (by omega) hj, clampU_of_mem zero_le_one le_rfl]
  have hA01 : ∀ j, 0 ≤ A j ∧ A j ≤ 1 := fun j => ⟨(a j).2.1, (a j).2.2⟩
  have hint : ∀ i, i + 1 < N →
      A (i + 1) = (Y ε (A i) (A (i + 1)) + Y ε (A (i + 1)) (A (i + 2))) / 2 - b ∧
        P (i + 1) + (b' - b) ≤ A (i + 1) := by
    intro i hi
    have hv : (a (i + 1) : ℝ) = (sysStep Y ε b (a i) (a (i + 1)) (a (i + 2)) : ℝ) := by
      rw [hfixj (i + 1), sysReply_of_lt a (by omega) hi, show i + 1 - 1 = i by omega]
    set v := (Y ε (A i) (A (i + 1)) + Y ε (A (i + 1)) (A (i + 2))) / 2
    have hvQ : (Y ε (Q i) (Q (i + 1)) + Y ε (Q (i + 1)) (Q (i + 2))) / 2 ≤ v := by
      have h1 := hY.mono' hε (hQa i) (hQa (i + 1))
      have h2 := hY.mono' hε (hQa (i + 1)) (hQa (i + 2))
      simp only [v, hA]; linarith
    have hp := hpost i hi
    rw [← hQval (i + 1) hi.le, ← hQval i (by omega), ← hQval (i + 2) (by omega)] at hp
    have hlow : P (i + 1) + (b' - b) ≤ v - b := by
      rw [← hQval (i + 1) hi.le]; linarith
    have hv1 : v - b ≤ 1 := by
      have := hY.le_one hε (a i) (a (i + 1)); have := hY.le_one hε (a (i + 1)) (a (i + 2))
      simp only [v, hA]; linarith
    have hv0 : 0 ≤ v - b := by
      have := (hPI (i + 1) hi.le).1; linarith
    have : A (i + 1) = v - b := by
      simp only [hA]; rw [hv]; unfold sysStep; exact clampU_of_mem hv0 hv1
    exact ⟨this, this ▸ hlow⟩
  -- the greatest fixed point is ordered: compare with its running maximum
  set M : ℕ → Icc (0 : ℝ) 1 := fun j => ⨆ k, ⨆ (_ : k ≤ j), a k with hM
  have hleM : ∀ k j, k ≤ j → a k ≤ M j := fun k j hkj =>
    le_iSup_of_le k (le_iSup_of_le hkj le_rfl)
  have hMT : M ≤ T M := by
    intro j
    refine iSup_le fun k => iSup_le fun hkj => ?_
    show a k ≤ sysReply Y N ε b M j
    rw [← hfix]
    show sysReply Y N ε b a k ≤ sysReply Y N ε b M j
    by_cases hk0 : k = 0
    · subst hk0; rw [sysReply_zero]; exact clampU_zero_le _
    by_cases hNj : N ≤ j
    · rw [sysReply_of_ge M (by omega) hNj]; exact le_clampU_one _
    · rw [sysReply_of_lt a hk0 (by omega), sysReply_of_lt M (by omega) (by omega)]
      unfold sysStep
      apply clampU_mono
      have h1 := hY.mono' hε (hleM (k - 1) (j - 1) (by omega)) (hleM k j hkj)
      have h2 := hY.mono' hε (hleM k j hkj) (hleM (k + 1) (j + 1) (by omega))
      linarith
  have hMa : M ≤ a := OrderHom.le_gfp T hMT
  have hAmono : ∀ k j, k ≤ j → A k ≤ A j := fun k j hkj =>
    Subtype.coe_le_coe.mpr ((hleM k j hkj).trans (hMa j))
  have hstrict : ∀ j, j < N → A j < A (j + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hA0]
      rcases Nat.lt_or_ge 1 N with h | h
      · have := (hint 0 h).2; have := (hPI 1 h.le).1; linarith
      · rw [hAN 1 h]; norm_num
    | succ j ih =>
      intro hj
      have hlt := ih (by omega)
      have hfx := (hint j hj).1
      have hc1 := hY.lt_right ε hε (hA01 j).1 hlt (hA01 (j + 1)).2
      by_contra hcon
      have heq : A (j + 1 + 1) = A (j + 1) :=
        le_antisymm (not_lt.mp hcon) (hAmono _ _ (by omega))
      have hc2 : Y ε (A (j + 1)) (A (j + 2)) = A (j + 1) := by
        rw [show j + 2 = j + 1 + 1 by ring, heq]
        exact hY.self ε hε (hA01 _).1 (hA01 _).2
      rw [hc2] at hfx
      linarith
  refine ⟨hb, A, ⟨hA0, hAN N le_rfl, hstrict⟩, fun i hi => ?_⟩
  have := (hint i hi).1
  linarith

/-- **Downward closedness.** For `|ε| < ρ`, if the system has an `N`-cell solution at `b₁`, it has
one at every `b ∈ [0, b₁)`. -/
theorem sysBiasSet_downward (hY : IsCentroidFamily Y c ρ C) {ε b b₁ : ℝ} (hε : |ε| < ρ)
    (hN : 1 ≤ N) (hb : 0 ≤ b) (hbb : b < b₁) (h₁ : b₁ ∈ sysBiasSet Y N ε) :
    b ∈ sysBiasSet Y N ε := by
  obtain ⟨-, t, ht, hind⟩ := h₁
  exact sys_exists_of_postfixed hY hε hN hb hbb t ht.zero
    (fun j hj => ⟨ht.nonneg hj, ht.le_one hj⟩) fun i hi => by have := hind i hi; linarith

end Tarski

/-! ### The exact identity and the localisation of near-critical solutions -/

/-- Centroid offset of cell `j`: `Y(t_j, t_{j+1}) - (t_j + t_{j+1}) / 2`. -/
noncomputable def offset (Y : ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  Y ε (t j) (t (j + 1)) - (t j + t (j + 1)) / 2

theorem d2_of_ind {ε b : ℝ} {t : ℕ → ℝ} {i : ℕ}
    (h : Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) = 2 * (t (i + 1) + b)) :
    d2 t i = 4 * b - 2 * (offset Y ε t i + offset Y ε t (i + 1)) := by
  unfold d2 offset
  rw [show i + 1 + 1 = i + 2 by ring]
  linarith

/-- **Exact identity.** For every solution of the indifference system,
`1 = N t₁ + 2 b N (N - 1) - 2 ∑_{i<N} (N - 1 - i)(δ_i + δ_{i+1})`. -/
theorem exact_identity {ε b : ℝ} {t : ℕ → ℝ} (ht : IsCutoffs N t)
    (hind : ∀ i, i + 1 < N → Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) = 2 * (t (i + 1) + b)) :
    1 = N * t 1 + 2 * b * (N * ((N : ℝ) - 1)) -
      2 * ∑ i ∈ range N, ((N : ℝ) - 1 - i) * (offset Y ε t i + offset Y ε t (i + 1)) := by
  have h := cut_eq_sum t N
  rw [ht.last, ht.zero] at h
  rw [weighted_sum_congr N (w := fun i => 4 * b - 2 * (offset Y ε t i + offset Y ε t (i + 1)))
    fun i hi => d2_of_ind (hind i hi)] at h
  have e : ∀ i ∈ range N, ((N : ℝ) - 1 - i) * (4 * b - 2 * (offset Y ε t i + offset Y ε t (i + 1)))
      = 4 * b * ((N : ℝ) - 1 - i) -
        2 * (((N : ℝ) - 1 - i) * (offset Y ε t i + offset Y ε t (i + 1))) := fun i _ => by ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_weights] at h
  linarith

theorem IsCentroidFamily.exists_bound (hY : IsCentroidFamily Y c ρ C) :
    ∃ M, 0 ≤ M ∧ ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → |c p q| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hY.cont
  refine ⟨max M 0, le_max_right _ _, fun p q hp0 hp1 hq0 hq1 => ?_⟩
  have := hM (p, q) ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩⟩
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem offset_bound (hY : IsCentroidFamily Y c ρ C) {M : ℝ}
    (hM : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → |c p q| ≤ M) {ε : ℝ} (hε : |ε| < ρ)
    {t : ℕ → ℝ} (ht : IsCutoffs N t) {j : ℕ} (hj : j < N) :
    |offset Y ε t j| ≤ |ε| * M + C * ε ^ 2 := by
  have hj1 : j + 1 ≤ N := hj
  have h1 := hY.expand ε hε (ht.nonneg hj.le) (ht.le_one hj.le) (ht.nonneg hj1) (ht.le_one hj1)
  have h2 : |ε * c (t j) (t (j + 1))| ≤ |ε| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _ _ (ht.nonneg hj.le) (ht.le_one hj.le)
      (ht.nonneg hj1) (ht.le_one hj1)) (abs_nonneg ε)
  have : offset Y ε t j = (Y ε (t j) (t (j + 1)) - (t j + t (j + 1)) / 2 - ε * c (t j) (t (j + 1)))
      + ε * c (t j) (t (j + 1)) := by unfold offset; ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Localisation.** A solution whose bias is at least `b₀ - κ` and whose offsets are at most
`γ` has bias at most `b₀ + γ` and cutoffs within `6 N² (κ + γ)` of the critical ones. -/
theorem localize (hN : 2 ≤ N) {ε b κ γ : ℝ} {t : ℕ → ℝ} (ht : IsCutoffs N t)
    (hind : ∀ i, i + 1 < N → Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) = 2 * (t (i + 1) + b))
    (hδ : ∀ j, j < N → |offset Y ε t j| ≤ γ) (hκ : 0 ≤ κ) (hb : critBias N - κ ≤ b) :
    b < critBias N + γ ∧ ∀ j ≤ N, |t j - critCut N j| ≤ 6 * (N : ℝ) ^ 2 * (κ + γ) := by
  have hK := NN_pos hN
  have hb0 := critBias_mul hN
  have hγ : 0 ≤ γ := (abs_nonneg _).trans (hδ 0 (by omega))
  have hid := exact_identity ht hind
  have hS := abs_weighted_sum_le N (fun i => offset Y ε t i + offset Y ε t (i + 1)) (K := 2 * γ)
    fun i hi => (abs_add_le _ _).trans (by linarith [hδ i (by omega), hδ (i + 1) hi])
  set S := ∑ i ∈ range N, ((N : ℝ) - 1 - i) * (offset Y ε t i + offset Y ε t (i + 1))
  have ht1 : 0 < t 1 := by have := ht.lt_succ 0 (by omega); rwa [ht.zero] at this
  have hN0 : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hSle := (abs_le.mp hS).2
  have hSge := (abs_le.mp hS).1
  have hbU : b < critBias N + γ := by
    by_contra hcon
    push Not at hcon
    have : 2 * (critBias N + γ) * (N * ((N : ℝ) - 1)) ≤ 2 * b * (N * ((N : ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_right _ hK.le; linarith
    nlinarith
  refine ⟨hbU, fun j hj => ?_⟩
  have hNt1 : N * t 1 ≤ 2 * (N * ((N : ℝ) - 1)) * (κ + γ) := by
    have : 2 * (critBias N - κ) * (N * ((N : ℝ) - 1)) ≤ 2 * b * (N * ((N : ℝ) - 1)) := by
      apply mul_le_mul_of_nonneg_right _ hK.le; linarith
    nlinarith
  have htj := cut_eq_sum t j
  have hxj := cut_eq_sum (critCut N) j
  rw [ht.zero, critCut_zero, critCut_one] at *
  have hdiff : t j - critCut N j = j * t 1 +
      ∑ i ∈ range j, ((j : ℝ) - 1 - i) * (d2 t i - 4 * critBias N) := by
    rw [htj, hxj]
    simp only [d2_critCut hN, mul_sub, sum_sub_distrib]
    ring
  have hterm : ∀ i, i + 1 < j → |d2 t i - 4 * critBias N| ≤ 4 * κ + 8 * γ := by
    intro i hi
    rw [d2_of_ind (hind i (by omega))]
    have h1 := abs_le.mp (hδ i (by omega))
    have h2 := abs_le.mp (hδ (i + 1) (by omega))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsum := abs_weighted_sum_le j (fun i => d2 t i - 4 * critBias N) hterm
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hjj : (j : ℝ) * ((j : ℝ) - 1) / 2 ≤ (N : ℝ) ^ 2 / 2 := by nlinarith
  have hjt : (j : ℝ) * t 1 ≤ N * t 1 := mul_le_mul_of_nonneg_right hjN ht1.le
  rw [hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by positivity)]
  have : (4 * κ + 8 * γ) * ((j : ℝ) * ((j : ℝ) - 1) / 2) ≤ (4 * κ + 8 * γ) * ((N : ℝ) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hjj (by positivity)
  nlinarith

/-! ### Upper bound -/

/-- `S(t) = ∑_{i<N} (N-1-i)(c(t_i,t_{i+1}) + c(t_{i+1},t_{i+2}))`; `S(critCut N) = slopeSum`. -/
noncomputable def slopeSumAt (c : ℝ → ℝ → ℝ) (N : ℕ) (t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, ((N : ℝ) - 1 - i) * (c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2)))

/-- Uniform continuity of `c` on `[0,1]²`, in coordinates. -/
theorem IsCentroidFamily.unif (hY : IsCentroidFamily Y c ρ C) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∀ p q p' q', 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ p' → p' ≤ 1 → 0 ≤ q' → q' ≤ 1 →
      |p - p'| < κ → |q - q'| < κ → |c p q - c p' q'| < η := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hY.cont
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨κ, hκ, h⟩ := hu η hη
  refine ⟨κ, hκ, fun p q p' q' hp0 hp1 hq0 hq1 hp0' hp1' hq0' hq1' hp hq => ?_⟩
  have := h (p, q) ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩⟩ (p', q') ⟨⟨hp0', hp1'⟩, ⟨hq0', hq1'⟩⟩
    (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hp hq)
  simpa [Real.dist_eq] using this

/-- **Upper bound.** For every `η > 0` and all small `|ε|`, every bias in the system bias set is
at most `b₀ + ε B' + η |ε|`. -/
theorem upper_bound (hY : IsCentroidFamily Y c ρ C) (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ ρ' > 0, ∀ ε, |ε| < ρ' → ∀ b ∈ sysBiasSet Y N ε,
      b ≤ critBias N + ε * candSlope c N + η * |ε| := by
  obtain ⟨M, hM0, hM⟩ := hY.exists_bound
  obtain ⟨κ, hκ, hunif⟩ := hY.unif (half_pos hη)
  have hK := NN_pos hN
  have hb0 := critBias_mul hN
  set B := candSlope c N
  set L := 6 * (N : ℝ) ^ 2 * (|B| + M + C + 1) with hL
  have hLpos : 0 < L := by
    have : (0 : ℝ) < (N : ℝ) ^ 2 := by have := hK; positivity
    have := abs_nonneg B; have := hY.C_nonneg
    positivity
  refine ⟨min (min ρ 1) (min (κ / L) (η / (2 * (C + 1)))), by
    have := hY.ρ_pos; have := hY.C_nonneg; positivity, fun ε hε b hbS => ?_⟩
  have hερ : |ε| < ρ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
  have hε1 : |ε| < 1 := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
  have hεκ : |ε| < κ / L := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
  have hεC : |ε| < η / (2 * (C + 1)) := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
  have hC0 := hY.C_nonneg
  have hCε : C * |ε| ≤ η / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεC
    nlinarith [abs_nonneg ε]
  have hε2 : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs, sq]
  by_contra hcon
  push Not at hcon
  obtain ⟨-, t, ht, hind⟩ := hbS
  -- localisation
  set γ := |ε| * M + C * ε ^ 2
  have hγ : γ ≤ |ε| * (M + C) := by
    have : C * ε ^ 2 ≤ C * |ε| := by
      rw [hε2]; exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg ε]) hC0
    simp only [γ]; nlinarith
  have hBε : -(|ε| * |B|) ≤ ε * B := by
    have := abs_mul ε B ▸ neg_abs_le (ε * B)
    linarith
  have hloc := localize hN ht hind (fun j hj => offset_bound hY hM hερ ht hj)
    (κ := |ε| * |B|) (by positivity) (by nlinarith [abs_nonneg ε])
  have hclose : ∀ j ≤ N, |t j - critCut N j| < κ := by
    intro j hj
    refine (hloc.2 j hj).trans_lt ?_
    rw [lt_div_iff₀ hLpos] at hεκ
    have : 6 * (N : ℝ) ^ 2 * (|ε| * |B| + γ) ≤ |ε| * L := by
      rw [hL]
      have : (0 : ℝ) ≤ 6 * (N : ℝ) ^ 2 := by positivity
      nlinarith [abs_nonneg ε]
    linarith
  -- each `c` term is close to its critical value
  have hcj : ∀ j, j < N → |c (t j) (t (j + 1)) - c (critCut N j) (critCut N (j + 1))| < η / 2 := by
    intro j hj
    have hx := critCut_mem hN hj.le
    have hx' := critCut_mem hN (show j + 1 ≤ N by omega)
    exact hunif _ _ _ _ (ht.nonneg hj.le) (ht.le_one hj.le) (ht.nonneg (by omega))
      (ht.le_one (by omega)) hx.1 hx.2 hx'.1 hx'.2 (hclose j hj.le) (hclose (j + 1) (by omega))
  -- the exact identity with the expansion of the offsets
  have hid := exact_identity ht hind
  have hrem := abs_weighted_sum_le N (fun i => (offset Y ε t i + offset Y ε t (i + 1)) -
      ε * (c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2)))) (K := 2 * C * ε ^ 2) fun i hi => by
    have h1 := hY.expand ε hερ (ht.nonneg (show i ≤ N by omega)) (ht.le_one (show i ≤ N by omega))
      (ht.nonneg (show i + 1 ≤ N by omega)) (ht.le_one (show i + 1 ≤ N by omega))
    have h2 := hY.expand ε hερ (ht.nonneg (show i + 1 ≤ N by omega))
      (ht.le_one (show i + 1 ≤ N by omega)) (ht.nonneg (show i + 2 ≤ N by omega))
      (ht.le_one (show i + 2 ≤ N by omega))
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    unfold offset
    rw [show i + 1 + 1 = i + 2 by ring, abs_le]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  have hcs := abs_weighted_sum_le N (fun i => (c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2))) -
      (c (critCut N i) (critCut N (i + 1)) + c (critCut N (i + 1)) (critCut N (i + 2))))
      (K := η) fun i hi => by
    have h1 := hcj i (by omega)
    have h2 := hcj (i + 1) hi
    rw [show i + 1 + 1 = i + 2 by ring] at h2
    rw [abs_lt] at h1 h2
    rw [abs_le]; constructor <;> linarith
  -- assemble
  have hsplit : ∑ i ∈ range N, ((N : ℝ) - 1 - i) * (offset Y ε t i + offset Y ε t (i + 1)) =
      ∑ i ∈ range N, ((N : ℝ) - 1 - i) * ((offset Y ε t i + offset Y ε t (i + 1)) -
        ε * (c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2)))) +
      ε * (∑ i ∈ range N, ((N : ℝ) - 1 - i) * ((c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2))) -
        (c (critCut N i) (critCut N (i + 1)) + c (critCut N (i + 1)) (critCut N (i + 2))))) +
      ε * slopeSum c N := by
    unfold slopeSum
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by ring
  have hslope : ε * slopeSum c N = (N * ((N : ℝ) - 1)) * (ε * B) := by
    have hne := N_ne hN
    simp only [B, candSlope]; field_simp [hne.1, hne.2]
  set R := ∑ i ∈ range N, ((N : ℝ) - 1 - i) * ((offset Y ε t i + offset Y ε t (i + 1)) -
        ε * (c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2))))
  set Q := ∑ i ∈ range N, ((N : ℝ) - 1 - i) * ((c (t i) (t (i + 1)) + c (t (i + 1)) (t (i + 2))) -
        (c (critCut N i) (critCut N (i + 1)) + c (critCut N (i + 1)) (critCut N (i + 2))))
  have hQ : ε * Q ≤ |ε| * (η * (N * ((N : ℝ) - 1) / 2)) := by
    have := abs_mul ε Q ▸ le_abs_self (ε * Q)
    exact this.trans (mul_le_mul_of_nonneg_left hcs (abs_nonneg ε))
  have hR := (abs_le.mp hrem).2
  have ht1 : 0 < t 1 := by have := ht.lt_succ 0 (by omega); rwa [ht.zero] at this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `2 b K ≤ 1 + 2 (R + ε Q + ε slopeSum)`
  have key : 2 * b * (N * ((N : ℝ) - 1)) ≤ 2 * (critBias N + ε * B + η * |ε|) * (N * ((N : ℝ) - 1)) := by
    have hCε2 : 2 * C * ε ^ 2 ≤ η * |ε| := by rw [hε2]; nlinarith [abs_nonneg ε]
    have : N * t 1 ≥ 0 := by positivity
    nlinarith
  have := le_of_mul_le_mul_right (by linarith : b * (2 * (N * ((N : ℝ) - 1))) ≤
    (critBias N + ε * B + η * |ε|) * (2 * (N * ((N : ℝ) - 1)))) (by positivity)
  linarith

/-! ### Lower bound -/

/-- Solution of the linearised system: `v₀ = v₁ = 0`, `d2 v i = 4 B - 2 (D_i + D_{i+1})`. -/
noncomputable def linV (D : ℕ → ℝ) (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | (i + 2) => 2 * linV D B (i + 1) - linV D B i + 4 * B - 2 * (D i + D (i + 1))

theorem d2_linV (D : ℕ → ℝ) (B : ℝ) (i : ℕ) :
    d2 (linV D B) i = 4 * B - 2 * (D i + D (i + 1)) := by
  simp only [d2, linV]; ring

/-- The linearised solution closes at `x_N`: `v_N = 0` exactly when `B` is the candidate slope. -/
theorem linV_N (hN : 2 ≤ N) (c : ℝ → ℝ → ℝ) :
    linV (fun i => c (critCut N i) (critCut N (i + 1))) (candSlope c N) N = 0 := by
  have h := cut_eq_sum (linV (fun i => c (critCut N i) (critCut N (i + 1))) (candSlope c N)) N
  simp only [d2_linV] at h
  have e : ∀ i ∈ range N, ((N : ℝ) - 1 - i) * (4 * candSlope c N -
      2 * (c (critCut N i) (critCut N (i + 1)) + c (critCut N (i + 1)) (critCut N (i + 1 + 1)))) =
      4 * candSlope c N * ((N : ℝ) - 1 - i) - 2 * (((N : ℝ) - 1 - i) *
      (c (critCut N i) (critCut N (i + 1)) + c (critCut N (i + 1)) (critCut N (i + 2)))) :=
    fun i _ => by rw [show i + 1 + 1 = i + 2 by ring]; ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_weights] at h
  rw [h]
  simp only [linV, mul_zero, sub_zero, add_zero, zero_add]
  have hne := N_ne hN
  have hcs : candSlope c N * (N * ((N : ℝ) - 1)) = slopeSum c N := by
    unfold candSlope; field_simp [hne.1, hne.2]
  rw [show ∑ i ∈ range N, ((N : ℝ) - 1 - i) * (c (critCut N i) (critCut N (i + 1)) +
    c (critCut N (i + 1)) (critCut N (i + 2))) = slopeSum c N from rfl]
  linear_combination 2 * hcs

/-- **Lower bound.** For every `η > 0` and all small `|ε|`, every `b ∈ [0, b₀ + ε B' - η|ε|)`
admits an `N`-cell solution. -/
theorem lower_bound (hY : IsCentroidFamily Y c ρ C) (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ ρ' > 0, ∀ ε, |ε| < ρ' → ∀ b, 0 ≤ b → b < critBias N + ε * candSlope c N - η * |ε| →
      b ∈ sysBiasSet Y N ε := by
  obtain ⟨κ, hκ, hunif⟩ := hY.unif (half_pos hη)
  set B := candSlope c N
  set D : ℕ → ℝ := fun i => c (critCut N i) (critCut N (i + 1))
  set v := linV D B with hv
  set V := ∑ j ∈ range (N + 1), |v j|
  have hV0 : 0 ≤ V := sum_nonneg fun j _ => abs_nonneg _
  have hvV : ∀ j ≤ N, |v j| ≤ V := fun j hj =>
    single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
  have hb0 := critBias_pos hN
  have hC0 := hY.C_nonneg
  refine ⟨min (min ρ (κ / (V + 1))) (min (4 * critBias N / (V + 1)) (η / (2 * (C + 1)))), by
    have := hY.ρ_pos; positivity, fun ε hε b hb hbt => ?_⟩
  have hερ : |ε| < ρ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
  have hεκ : |ε| < κ / (V + 1) := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
  have hεm : |ε| < 4 * critBias N / (V + 1) :=
    lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
  have hεC : |ε| < η / (2 * (C + 1)) := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
  rw [lt_div_iff₀ (by positivity)] at hεκ hεm hεC
  have hεv : ∀ j ≤ N, |ε * v j| ≤ |ε| * V := fun j hj => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hvV j hj) (abs_nonneg ε)
  have hεV1 : |ε| * V < κ := by nlinarith [abs_nonneg ε]
  have hεV2 : |ε| * V ≤ 4 * critBias N := by nlinarith [abs_nonneg ε]
  have hCε : C * |ε| ≤ η / 2 := by nlinarith [abs_nonneg ε]
  have hε2 : ε ^ 2 = |ε| * |ε| := by rw [← sq_abs, sq]
  set P : ℕ → ℝ := fun j => critCut N j + ε * v j with hP
  have hvN : v N = 0 := linV_N hN c
  have hPI : ∀ j ≤ N, 0 ≤ P j ∧ P j ≤ 1 := by
    intro j hj
    simp only [hP]
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · interval_cases j
      · simp [critCut_zero, hv, linV]
      · simp [critCut_one, hv, linV]
    rcases Nat.lt_or_ge j N with hjN | hjN
    · have hm := critCut_margin hN h2 hjN
      have := abs_le.mp ((hεv j hj).trans hεV2)
      constructor <;> linarith [this.1, this.2]
    · have : j = N := le_antisymm hj hjN
      subst this
      rw [hvN, critCut_N hN]; norm_num
  refine sys_exists_of_postfixed hY hερ (by omega) hb hbt P
    (by simp [hP, critCut_zero, hv, linV]) hPI fun i hi => ?_
  -- close to the critical profile
  have hclose : ∀ j ≤ N, |P j - critCut N j| < κ := fun j hj => by
    simp only [hP, add_sub_cancel_left]; exact (hεv j hj).trans_lt hεV1
  have hcj : ∀ j, j < N → |ε * c (P j) (P (j + 1)) - ε * D j| ≤ |ε| * (η / 2) := by
    intro j hj
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg ε)
    have hx := critCut_mem hN hj.le
    have hx' := critCut_mem hN (show j + 1 ≤ N by omega)
    exact (hunif _ _ _ _ (hPI j hj.le).1 (hPI j hj.le).2 (hPI (j + 1) (by omega)).1
      (hPI (j + 1) (by omega)).2 hx.1 hx.2 hx'.1 hx'.2 (hclose j hj.le)
      (hclose (j + 1) (by omega))).le
  have h1 := abs_le.mp (hY.expand ε hερ (hPI i (by omega)).1 (hPI i (by omega)).2
    (hPI (i + 1) (by omega)).1 (hPI (i + 1) (by omega)).2)
  have h2 := abs_le.mp (hY.expand ε hερ (hPI (i + 1) (by omega)).1 (hPI (i + 1) (by omega)).2
    (hPI (i + 2) (by omega)).1 (hPI (i + 2) (by omega)).2)
  have hc1 := abs_le.mp (hcj i (by omega))
  have hc2 := abs_le.mp (hcj (i + 1) hi)
  rw [show i + 1 + 1 = i + 2 by ring] at hc2
  have hd2 : d2 P i = 4 * critBias N + ε * (4 * B - 2 * (D i + D (i + 1))) := by
    have : d2 P i = d2 (critCut N) i + ε * d2 v i := by simp only [d2, hP]; ring
    rw [this, d2_critCut hN, hv, d2_linV]
  have hCε2 : C * ε ^ 2 ≤ η / 2 * |ε| := by rw [hε2]; nlinarith [abs_nonneg ε]
  unfold d2 at hd2
  nlinarith

/-! ### The derivative -/

theorem bounds (hY : IsCentroidFamily Y c ρ C) (hN : 2 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ ρ' > 0, ∀ ε, |ε| < ρ' →
      |sysCriticalBias Y N ε - critBias N - ε * candSlope c N| ≤ η * |ε| := by
  obtain ⟨ρ₁, hρ₁, hU⟩ := upper_bound hY hN hη
  obtain ⟨ρ₂, hρ₂, hL⟩ := lower_bound hY hN hη
  have hb0 := critBias_pos hN
  set B := candSlope c N
  refine ⟨min (min ρ₁ ρ₂) (critBias N / (|B| + η + 1)), by positivity, fun ε hε => ?_⟩
  have hε₁ : |ε| < ρ₁ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : |ε| < ρ₂ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
  have hε₃ : |ε| < critBias N / (|B| + η + 1) := lt_of_lt_of_le hε (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hε₃
  have hBε : -(|ε| * |B|) ≤ ε * B := by
    have := abs_mul ε B ▸ neg_abs_le (ε * B)
    linarith
  set Lo := critBias N + ε * B - η * |ε|
  have hLo : 0 < Lo := by simp only [Lo]; nlinarith [abs_nonneg ε]
  have hmem : ∀ b, 0 ≤ b → b < Lo → b ∈ sysBiasSet Y N ε := fun b hb hbL => hL ε hε₂ b hb hbL
  have hbdd : BddAbove (sysBiasSet Y N ε) := ⟨_, fun b hb => hU ε hε₁ b hb⟩
  have hne : (sysBiasSet Y N ε).Nonempty := ⟨0, hmem 0 le_rfl hLo⟩
  have hup : sysCriticalBias Y N ε ≤ critBias N + ε * B + η * |ε| :=
    csSup_le hne fun b hb => hU ε hε₁ b hb
  have hlo : Lo ≤ sysCriticalBias Y N ε := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ sysCriticalBias Y N ε := le_csSup hbdd (hmem 0 le_rfl hLo)
    have hm := le_csSup hbdd (hmem ((sysCriticalBias Y N ε + Lo) / 2) (by linarith) (by linarith))
    unfold sysCriticalBias at hcon h0 hm
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- **Main theorem (abstract).** The critical bias of the indifference system is differentiable at
`ε = 0` with derivative `candSlope c N`, and equals the uniform value `b₀` at `ε = 0`. -/
theorem sysCriticalBias_hasDerivAt (hY : IsCentroidFamily Y c ρ C) (hN : 2 ≤ N) :
    sysCriticalBias Y N 0 = critBias N ∧
      HasDerivAt (sysCriticalBias Y N) (candSlope c N) 0 := by
  have h0 : sysCriticalBias Y N 0 = critBias N := by
    obtain ⟨ρ', hρ', h⟩ := bounds hY hN one_pos
    have := h 0 (by simpa using hρ')
    simpa [sub_eq_zero, abs_nonpos_iff] using this
  refine ⟨h0, ?_⟩
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨ρ', hρ', h⟩ := bounds hY hN hη
  rw [Metric.eventually_nhds_iff]
  refine ⟨ρ', hρ', fun ε hε => ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm ε]
  have := h ε hε
  rwa [mul_comm (candSlope c N) ε]

end CrawfordSobel.GeneralTilt
