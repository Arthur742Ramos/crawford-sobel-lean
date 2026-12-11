module

public import GeneralTilt.Abstract
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# C¹ refinement: the implicit-function branch of near-critical solutions

Here `Y` is a centroid family (`IsCentroidFamily`) that is moreover jointly C¹ in `(ε, p, q)` at
every point `(0, p, q)` of `{0} × [0,1]²`, including the diagonal, and equals the midpoint at
`ε = 0`. We apply Mathlib's C¹ implicit function theorem (`ContDiffAt.implicitFunction`) to the
`N - 1` indifference equations. The unknowns are `t₂, …, t_{N-1}, b`, and the parameters are the
first cutoff `s = t₁` and `ε`.

**Main theorem** (`sys_C1_threshold`). For `N ≥ 2` there are `ε₁, δ, δb > 0`, a bias map `β` and
a cutoff map `α` with the following properties for every `|ε| < ε₁`:

* the set of biases supporting an `N`-cell solution is exactly `[0, β 0 ε)`;
* `ε ↦ β 0 ε` is C¹, and `β` is jointly C¹ near the branch;
* `s ↦ β s ε` is strictly decreasing on `[0, δ)`, and `∂β/∂s (0,0) = -1/(2(N-1))`;
* for `0 < s < δ`, `(α s ε, β s ε)` is an `N`-cell solution with first cutoff `s`;
* every solution with bias at least `β 0 ε - δb` lies on this branch, i.e.
  `b = β (t 1) ε` and `t = α (t 1) ε` on `0, …, N`, with `0 < t 1 < δ`.

Near-threshold solutions are localised by the explicit estimate `localize`; no compactness
argument is needed.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Set Finset Filter Topology

/-! ### Coordinates -/

/-- The cutoff profile with first cutoff `s` and unknowns `z`: `t 0 = 0`, `t 1 = s`,
`t i = z (i - 2)` for `2 ≤ i < N`, and `t i = 1` for `i ≥ N`. -/
noncomputable def prof (N : ℕ) (s : ℝ) (z : Fin (N - 1) → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = 1 then s else if h : 2 ≤ i ∧ i < N then z ⟨i - 2, by omega⟩ else 1

/-- The bias coordinate `z (N - 2)` of the unknowns. -/
noncomputable def zb (N : ℕ) (z : Fin (N - 1) → ℝ) : ℝ :=
  if h : N - 2 < N - 1 then z ⟨N - 2, h⟩ else 0

/-- Pack the interior cutoffs `t 2, …, t (N-1)` and the bias `b` into unknowns. -/
noncomputable def pack (N : ℕ) (t : ℕ → ℝ) (b : ℝ) : Fin (N - 1) → ℝ :=
  fun k => if (k : ℕ) + 2 < N then t ((k : ℕ) + 2) else b

/-- The indifference map: component `k` is the `k`-th indifference equation. -/
noncomputable def sysMap (Y : ℝ → ℝ → ℝ → ℝ) (N : ℕ) (v : (ℝ × ℝ) × (Fin (N - 1) → ℝ)) :
    Fin (N - 1) → ℝ :=
  fun k => Y v.1.2 (prof N v.1.1 v.2 k) (prof N v.1.1 v.2 ((k : ℕ) + 1)) +
    Y v.1.2 (prof N v.1.1 v.2 ((k : ℕ) + 1)) (prof N v.1.1 v.2 ((k : ℕ) + 2)) -
      2 * (prof N v.1.1 v.2 ((k : ℕ) + 1) + zb N v.2)

/-- The uniform critical solution in packed coordinates. -/
noncomputable def zstar (N : ℕ) : Fin (N - 1) → ℝ := pack N (critCut N) (critBias N)

variable {N : ℕ}

theorem prof_zero (s : ℝ) (z : Fin (N - 1) → ℝ) : prof N s z 0 = 0 := by simp [prof]

theorem prof_one (s : ℝ) (z : Fin (N - 1) → ℝ) : prof N s z 1 = s := by simp [prof]

theorem prof_of_ge (s : ℝ) (z : Fin (N - 1) → ℝ) {i : ℕ} (hi : N ≤ i) (h2 : 2 ≤ i) :
    prof N s z i = 1 := by
  unfold prof
  simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬(2 ≤ i ∧ i < N) by omega,
    ↓reduceIte, ↓reduceDIte]

theorem prof_of_mid (s : ℝ) (z : Fin (N - 1) → ℝ) {i : ℕ} (h2 : 2 ≤ i) (hi : i < N) :
    prof N s z i = z ⟨i - 2, by omega⟩ := by
  unfold prof
  simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show (2 ≤ i ∧ i < N) from ⟨h2, hi⟩,
    ↓reduceIte, ↓reduceDIte, and_self]

theorem zb_eq (hN : 2 ≤ N) (z : Fin (N - 1) → ℝ) : zb N z = z ⟨N - 2, by omega⟩ := by
  unfold zb; simp only [show N - 2 < N - 1 by omega, ↓reduceDIte]

theorem zb_pack (hN : 2 ≤ N) (t : ℕ → ℝ) (b : ℝ) : zb N (pack N t b) = b := by
  rw [zb_eq hN]; unfold pack; simp only [show ¬(N - 2 + 2 < N) by omega, ↓reduceIte]

/-- `prof` inverts `pack` on `0, …, N`. -/
theorem prof_pack {t : ℕ → ℝ} (h0 : t 0 = 0) (hN1 : t N = 1) (b : ℝ) {i : ℕ}
    (hi : i ≤ N) : prof N (t 1) (pack N t b) i = t i := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i
    · rw [prof_zero, h0]
    · rw [prof_one]
  · rcases Nat.lt_or_ge i N with h' | h'
    · rw [prof_of_mid _ _ h h']; unfold pack; simp only
      simp only [show i - 2 + 2 = i by omega, h', ↓reduceIte]
    · rw [prof_of_ge _ _ h' h, show i = N by omega, hN1]

/-- `pack` inverts `prof`. -/
theorem pack_prof (hN : 2 ≤ N) (s : ℝ) (z : Fin (N - 1) → ℝ) :
    pack N (prof N s z) (zb N z) = z := by
  funext k
  unfold pack
  split_ifs with hk
  · rw [prof_of_mid _ _ (by omega) hk]; congr 1
  · rw [zb_eq hN]; congr 1; ext; simp; have := k.2; omega

theorem prof_zstar (hN : 2 ≤ N) {i : ℕ} (hi : i ≤ N) : prof N 0 (zstar N) i = critCut N i := by
  have := prof_pack (critCut_zero N) (critCut_N hN) (critBias N) hi
  rwa [critCut_one] at this

theorem zb_zstar (hN : 2 ≤ N) : zb N (zstar N) = critBias N := zb_pack hN _ _

/-- The equations of `sysMap` at a packed profile are the indifference equations. -/
theorem sysMap_pack_eq_zero_iff (hN : 2 ≤ N) {Y : ℝ → ℝ → ℝ → ℝ} {ε b : ℝ} {t : ℕ → ℝ}
    (h0 : t 0 = 0) (hN1 : t N = 1) :
    sysMap Y N ((t 1, ε), pack N t b) = 0 ↔
      ∀ i, i + 1 < N → Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) = 2 * (t (i + 1) + b) := by
  constructor
  · intro h i hi
    have := congrFun h ⟨i, by omega⟩
    simp only [sysMap, Pi.zero_apply] at this
    rw [prof_pack h0 hN1 b (by omega), prof_pack h0 hN1 b (by omega),
      prof_pack h0 hN1 b (by omega), zb_pack hN] at this
    linarith
  · intro h
    funext k
    have hk := k.2
    simp only [sysMap, Pi.zero_apply]
    rw [prof_pack h0 hN1 b (by omega), prof_pack h0 hN1 b (by omega),
      prof_pack h0 hN1 b (by omega), zb_pack hN]
    have := h k (by omega)
    linarith

/-- A zero of `sysMap` is a solution of the indifference system for the profile `prof`. -/
theorem ind_of_sysMap (hN : 2 ≤ N) {Y : ℝ → ℝ → ℝ → ℝ} {ε s : ℝ} {z : Fin (N - 1) → ℝ}
    (h : sysMap Y N ((s, ε), z) = 0) :
    ∀ i, i + 1 < N → Y ε (prof N s z i) (prof N s z (i + 1)) +
      Y ε (prof N s z (i + 1)) (prof N s z (i + 2)) = 2 * (prof N s z (i + 1) + zb N z) := by
  have hz := pack_prof hN s z
  have h' : sysMap Y N (((prof N s z) 1, ε), pack N (prof N s z) (zb N z)) = 0 := by
    rw [hz, prof_one]; exact h
  exact (sysMap_pack_eq_zero_iff hN (prof_zero s z) (prof_of_ge s z le_rfl hN)).mp h'

/-! ### Smoothness of the indifference map -/

theorem contDiff_prof (i : ℕ) :
    ContDiff ℝ ⊤ (fun v : (ℝ × ℝ) × (Fin (N - 1) → ℝ) => prof N v.1.1 v.2 i) := by
  unfold prof
  split_ifs with h0 h1 h2
  · exact contDiff_const
  · fun_prop
  · fun_prop
  · exact contDiff_const

theorem contDiff_zb : ContDiff ℝ ⊤ (zb N) := by
  unfold zb
  split_ifs
  · fun_prop
  · exact contDiff_const

variable {Y : ℝ → ℝ → ℝ → ℝ}

theorem contDiffAt_sysMap (hN : 2 ≤ N)
    (hY1 : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ × ℝ => Y w.1 w.2.1 w.2.2) (0, p, q)) :
    ContDiffAt ℝ 1 (sysMap Y N) (((0 : ℝ), (0 : ℝ)), zstar N) := by
  have hY' : ∀ i j, i ≤ N → j ≤ N → ContDiffAt ℝ 1
      (fun v : (ℝ × ℝ) × (Fin (N - 1) → ℝ) => Y v.1.2 (prof N v.1.1 v.2 i) (prof N v.1.1 v.2 j))
      (((0 : ℝ), (0 : ℝ)), zstar N) := by
    intro i j hi hj
    have mi := critCut_mem hN hi
    have mj := critCut_mem hN hj
    have hg := hY1 _ _ mi.1 mi.2 mj.1 mj.2
    have hf : ContDiffAt ℝ 1 (fun v : (ℝ × ℝ) × (Fin (N - 1) → ℝ) =>
        (v.1.2, prof N v.1.1 v.2 i, prof N v.1.1 v.2 j)) (((0 : ℝ), (0 : ℝ)), zstar N) :=
      (contDiffAt_snd.comp _ contDiffAt_fst).prodMk
        (((contDiff_prof i).contDiffAt.of_le le_top).prodMk
          ((contDiff_prof j).contDiffAt.of_le le_top))
    have hpt : (((((0 : ℝ), (0 : ℝ)), zstar N).1.2, prof N (((0 : ℝ), (0 : ℝ)), zstar N).1.1
        (((0 : ℝ), (0 : ℝ)), zstar N).2 i, prof N (((0 : ℝ), (0 : ℝ)), zstar N).1.1
        (((0 : ℝ), (0 : ℝ)), zstar N).2 j)) = ((0 : ℝ), critCut N i, critCut N j) := by
      simp only [prof_zstar hN hi, prof_zstar hN hj]
    rw [← hpt] at hg
    exact ContDiffAt.comp (g := fun w : ℝ × ℝ × ℝ => Y w.1 w.2.1 w.2.2)
      (f := fun v : (ℝ × ℝ) × (Fin (N - 1) → ℝ) => (v.1.2, prof N v.1.1 v.2 i, prof N v.1.1 v.2 j))
      (((0 : ℝ), (0 : ℝ)), zstar N) hg hf
  rw [contDiffAt_pi]
  intro k
  have hk := k.2
  unfold sysMap
  refine ((hY' _ _ (by omega) (by omega)).add (hY' _ _ (by omega) (by omega))).sub ?_
  exact (contDiffAt_const.mul
    (((contDiff_prof _).contDiffAt.of_le le_top).add
      ((contDiff_zb.comp contDiff_snd).contDiffAt.of_le le_top)))

/-! ### The partial derivative in the unknowns is invertible -/

/-- Linear part of `prof` in the unknowns. -/
noncomputable def profL (N : ℕ) (w : Fin (N - 1) → ℝ) (i : ℕ) : ℝ :=
  if h : 2 ≤ i ∧ i < N then w ⟨i - 2, by omega⟩ else 0

theorem prof_add_smul (s : ℝ) (z w : Fin (N - 1) → ℝ) (r : ℝ) (i : ℕ) :
    prof N s (z + r • w) i = prof N s z i + r * profL N w i := by
  unfold prof profL
  split_ifs <;> simp <;> omega

theorem zb_add_smul (z w : Fin (N - 1) → ℝ) (r : ℝ) : zb N (z + r • w) = zb N z + r * zb N w := by
  unfold zb; split_ifs <;> simp

/-- At `ε = 0` the map is affine in the unknowns. -/
theorem sysMap_zero_line (hY0 : ∀ p q, Y 0 p q = (p + q) / 2) (z w : Fin (N - 1) → ℝ) (r : ℝ) :
    sysMap Y N (((0 : ℝ), (0 : ℝ)), z + r • w) =
      sysMap Y N (((0 : ℝ), (0 : ℝ)), z) + r • fun k : Fin (N - 1) =>
        d2 (profL N w) k / 2 - 2 * zb N w := by
  funext k
  simp only [sysMap, hY0, prof_add_smul, zb_add_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d2]
  ring

theorem profL_zero (w : Fin (N - 1) → ℝ) : profL N w 0 = 0 := by simp [profL]
theorem profL_one (w : Fin (N - 1) → ℝ) : profL N w 1 = 0 := by simp [profL]
theorem profL_N (w : Fin (N - 1) → ℝ) : profL N w N = 0 := by simp [profL]

/-- The linearised system has only the trivial solution. -/
theorem lin_injective (hN : 2 ≤ N) (w : Fin (N - 1) → ℝ)
    (h : (fun k : Fin (N - 1) => d2 (profL N w) k / 2 - 2 * zb N w) = 0) : w = 0 := by
  have hd : ∀ i, i + 1 < N → d2 (profL N w) i = 4 * zb N w := fun i hi => by
    have := congrFun h ⟨i, by omega⟩
    simp only [Pi.zero_apply] at this
    linarith
  have hK := NN_pos hN
  have hb : zb N w = 0 := by
    have hc := cut_eq_sum (profL N w) N
    rw [profL_zero, profL_one, profL_N,
      weighted_sum_congr N (w := fun _ => 4 * zb N w) hd, ← Finset.sum_mul, sum_weights] at hc
    have : 4 * zb N w * (N * ((N : ℝ) - 1) / 2) = 0 := by linarith [hc]
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exfalso; linarith
  have hzero : ∀ j ≤ N, profL N w j = 0 := by
    intro j hj
    have hc := cut_eq_sum (profL N w) j
    rw [profL_zero, profL_one,
      weighted_sum_congr j (w := fun _ => 0) (fun i hi => by rw [hd i (by omega), hb]; ring)] at hc
    simpa using hc
  funext k
  have hk := k.2
  by_cases h2 : (k : ℕ) + 2 < N
  · have := hzero ((k : ℕ) + 2) (by omega)
    unfold profL at this
    simp only [show 2 ≤ (k : ℕ) + 2 by omega, h2, and_self, ↓reduceDIte] at this
    simpa using this
  · rw [zb_eq hN] at hb
    have : k = ⟨N - 2, by omega⟩ := by ext; simp; omega
    rw [this, hb]; rfl

theorem isInvertible_partial (hN : 2 ≤ N) (hY0 : ∀ p q, Y 0 p q = (p + q) / 2)
    (hY1 : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ × ℝ => Y w.1 w.2.1 w.2.2) (0, p, q)) :
    (fderiv ℝ (sysMap Y N) (((0 : ℝ), (0 : ℝ)), zstar N) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin (N - 1) → ℝ)).IsInvertible := by
  set u : (ℝ × ℝ) × (Fin (N - 1) → ℝ) := (((0 : ℝ), (0 : ℝ)), zstar N)
  set D := fderiv ℝ (sysMap Y N) u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin (N - 1) → ℝ)
  have hF : HasFDerivAt (sysMap Y N) (fderiv ℝ (sysMap Y N) u) u :=
    ((contDiffAt_sysMap hN hY1).differentiableAt one_ne_zero).hasFDerivAt
  have hD : HasFDerivAt (fun z => sysMap Y N (((0 : ℝ), (0 : ℝ)), z)) D (zstar N) :=
    hF.comp (zstar N) (hasFDerivAt_prodMk_right ((0 : ℝ), (0 : ℝ)) (zstar N))
  have hval : ∀ w, D w = fun k : Fin (N - 1) => d2 (profL N w) k / 2 - 2 * zb N w := by
    intro w
    have h1 : HasDerivAt (fun r : ℝ => zstar N + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (zstar N)
    have hD' : HasFDerivAt (fun z => sysMap Y N (((0 : ℝ), (0 : ℝ)), z)) D
        (zstar N + (0 : ℝ) • w) := by simpa using hD
    have h2 := hD'.comp_hasDerivAt (0 : ℝ) h1
    have h3 : HasDerivAt (fun r : ℝ => sysMap Y N (((0 : ℝ), (0 : ℝ)), zstar N) +
        r • fun k : Fin (N - 1) => d2 (profL N w) k / 2 - 2 * zb N w)
        (fun k : Fin (N - 1) => d2 (profL N w) k / 2 - 2 * zb N w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (fun k : Fin (N - 1) => d2 (profL N w) k / 2 - 2 * zb N w)).const_add
          (sysMap Y N (((0 : ℝ), (0 : ℝ)), zstar N))
    have e : ((fun z => sysMap Y N (((0 : ℝ), (0 : ℝ)), z)) ∘ fun r : ℝ => zstar N + r • w) =
        fun r : ℝ => sysMap Y N (((0 : ℝ), (0 : ℝ)), zstar N) +
          r • fun k : Fin (N - 1) => d2 (profL N w) k / 2 - 2 * zb N w := by
      funext r; exact sysMap_zero_line hY0 _ _ r
    rw [e] at h2
    exact h2.unique h3
  have hinj : Function.Injective D := by
    intro w₁ w₂ hw
    have : D (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    rw [hval] at this
    exact sub_eq_zero.mp (lin_injective hN _ this)
  let e := (LinearEquiv.ofInjectiveEndo (D : (Fin (N - 1) → ℝ) →ₗ[ℝ] (Fin (N - 1) → ℝ))
    hinj).toContinuousLinearEquiv
  exact ⟨e, by ext1 w; rfl⟩

/-! ### Auxiliary estimates -/

theorem sysMap_base (hN : 2 ≤ N) (hY0 : ∀ p q, Y 0 p q = (p + q) / 2) :
    sysMap Y N (((0 : ℝ), (0 : ℝ)), zstar N) = 0 := by
  have h := (sysMap_pack_eq_zero_iff hN (Y := Y) (ε := 0) (b := critBias N) (critCut_zero N)
    (critCut_N hN)).mpr fun i _ => by
      rw [hY0, hY0]
      have := d2_critCut hN i
      unfold d2 at this
      linarith
  rwa [critCut_one] at h

theorem prof_near (hN : 2 ≤ N) (s : ℝ) (z : Fin (N - 1) → ℝ) {i : ℕ} (hi : i ≤ N) :
    |prof N s z i - critCut N i| ≤ max |s| (dist z (zstar N)) := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i
    · simp [prof_zero, critCut_zero]
    · rw [prof_one, critCut_one, sub_zero]; exact le_max_left _ _
  · rcases Nat.lt_or_ge i N with h' | h'
    · rw [← prof_zstar hN hi, prof_of_mid _ _ h h', prof_of_mid _ _ h h', ← Real.dist_eq]
      exact (dist_le_pi_dist z (zstar N) _).trans (le_max_right _ _)
    · rw [← prof_zstar hN hi, prof_of_ge _ _ h' h, prof_of_ge _ _ h' h, sub_self, abs_zero]
      exact (abs_nonneg s).trans (le_max_left _ _)

theorem critCut_gap (hN : 2 ≤ N) {j : ℕ} (hj : 1 ≤ j) :
    2 / (N * ((N : ℝ) - 1)) ≤ critCut N (j + 1) - critCut N j := by
  have hK := NN_pos hN
  have e : critCut N (j + 1) - critCut N j = 2 * j / (N * ((N : ℝ) - 1)) := by
    unfold critCut; push_cast; field_simp; ring
  rw [e]
  apply (div_le_div_iff_of_pos_right hK).mpr
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  linarith

theorem isCutoffs_prof (hN : 2 ≤ N) {s : ℝ} {z : Fin (N - 1) → ℝ} (hs : 0 < s)
    (hsm : s < 1 / (N * ((N : ℝ) - 1))) (hz : dist z (zstar N) < 1 / (N * ((N : ℝ) - 1))) :
    IsCutoffs N (prof N s z) := by
  refine ⟨prof_zero s z, prof_of_ge s z le_rfl hN, fun j hj => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [prof_zero, prof_one]; exact hs
  · have hmax : max |s| (dist z (zstar N)) < 1 / (N * ((N : ℝ) - 1)) :=
      max_lt (by rwa [abs_of_pos hs]) hz
    have h1 := (abs_le.mp ((prof_near hN s z (show j ≤ N by omega)).trans hmax.le))
    have h2 := (abs_le.mp ((prof_near hN s z (show j + 1 ≤ N by omega)).trans hmax.le))
    have hg := critCut_gap hN (show 1 ≤ j by omega)
    have h3 := abs_le.mp ((prof_near hN s z (show j ≤ N by omega)))
    have h4 := abs_le.mp ((prof_near hN s z (show j + 1 ≤ N by omega)))
    have e : 2 / (N * ((N : ℝ) - 1)) = 2 * (1 / (N * ((N : ℝ) - 1))) := by ring
    linarith [h3.1, h4.1, h3.2, h4.2]

theorem abs_zb_sub_le (hN : 2 ≤ N) (z z' : Fin (N - 1) → ℝ) : |zb N z - zb N z'| ≤ dist z z' := by
  rw [zb_eq hN, zb_eq hN, ← Real.dist_eq]; exact dist_le_pi_dist z z' _

theorem dist_pack_lt {t : ℕ → ℝ} {b L r : ℝ}
    (ht : ∀ j ≤ N, |t j - critCut N j| ≤ L) (hb : |b - critBias N| ≤ L) (hL : L < r) :
    dist (pack N t b) (zstar N) < r := by
  have hr : 0 < r := lt_of_le_of_lt ((abs_nonneg _).trans hb) hL
  refine (dist_pi_lt_iff hr).mpr fun k => ?_
  have hk := k.2
  unfold zstar pack
  rw [Real.dist_eq]
  split_ifs with h
  · exact lt_of_le_of_lt (ht _ (by omega)) hL
  · exact lt_of_le_of_lt hb hL

/-! ### The explicit branch at `ε = 0` -/

/-- Bias of the explicit `ε = 0` solution with first cutoff `s`. -/
noncomputable def bexpF (N : ℕ) (s : ℝ) : ℝ := (1 - s * N) / (2 * N * ((N : ℝ) - 1))

/-- Cutoffs of the explicit `ε = 0` solution with first cutoff `s`. -/
noncomputable def texpF (N : ℕ) (s : ℝ) (i : ℕ) : ℝ := s * i + 2 * bexpF N s * (i * ((i : ℝ) - 1))

theorem sysMap_texp (hN : 2 ≤ N) (hY0 : ∀ p q, Y 0 p q = (p + q) / 2) (s : ℝ) :
    sysMap Y N ((s, 0), pack N (texpF N s) (bexpF N s)) = 0 := by
  obtain ⟨hN0, hN1⟩ := N_ne hN
  have h0 : texpF N s 0 = 0 := by simp [texpF]
  have h1 : texpF N s 1 = s := by simp [texpF]
  have hl : texpF N s N = 1 := by unfold texpF bexpF; field_simp; ring
  have := (sysMap_pack_eq_zero_iff hN (Y := Y) (ε := 0) (b := bexpF N s) h0 hl).mpr
    fun i _ => by rw [hY0, hY0]; unfold texpF; push_cast; ring
  rwa [h1] at this

theorem continuous_zexp : Continuous fun s : ℝ => pack N (texpF N s) (bexpF N s) := by
  refine continuous_pi fun k => ?_
  show Continuous fun s : ℝ => if (k : ℕ) + 2 < N then texpF N s ((k : ℕ) + 2) else bexpF N s
  split_ifs
  · unfold texpF bexpF; fun_prop
  · unfold bexpF; fun_prop

theorem zexp_zero (hN : 2 ≤ N) : pack N (texpF N 0) (bexpF N 0) = zstar N := by
  obtain ⟨hN0, hN1⟩ := N_ne hN
  funext k
  unfold zstar pack
  split_ifs
  · unfold texpF bexpF critCut; field_simp; ring
  · unfold bexpF critBias; ring

theorem hasDerivAt_bexpF (hN : 2 ≤ N) : HasDerivAt (bexpF N) (-1 / (2 * ((N : ℝ) - 1))) 0 := by
  obtain ⟨hN0, hN1⟩ := N_ne hN
  have h := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (N : ℝ)).const_sub 1 |>.div_const
    (2 * N * ((N : ℝ) - 1))
  have e : bexpF N = fun x => (1 - x * N) / (2 * N * ((N : ℝ) - 1)) := by funext x; rfl
  rw [e]
  convert h using 1
  field_simp

/-! ### Main theorem -/

/-- **C¹ refinement (abstract).** See the module docstring. -/
theorem sys_C1_threshold {c : ℝ → ℝ → ℝ} {ρ C : ℝ} (hY : IsCentroidFamily Y c ρ C)
    (hY0 : ∀ p q, Y 0 p q = (p + q) / 2)
    (hY1 : ∀ p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      ContDiffAt ℝ 1 (fun w : ℝ × ℝ × ℝ => Y w.1 w.2.1 w.2.2) (0, p, q)) (hN : 2 ≤ N) :
    ∃ ε₁ > 0, ∃ δ > 0, ∃ δb > 0, ∃ (β : ℝ → ℝ → ℝ) (α : ℝ → ℝ → ℕ → ℝ),
      β 0 0 = critBias N ∧
      HasDerivAt (fun s => β s 0) (-1 / (2 * ((N : ℝ) - 1))) 0 ∧
      ∀ ε, |ε| < ε₁ →
        ContDiffAt ℝ 1 (fun e => β 0 e) ε ∧
        (∀ s, |s| < δ → ContDiffAt ℝ 1 (fun x : ℝ × ℝ => β x.1 x.2) (s, ε) ∧
          ∀ j, ContDiffAt ℝ 1 (fun x : ℝ × ℝ => α x.1 x.2 j) (s, ε)) ∧
        StrictAntiOn (fun s => β s ε) (Ico 0 δ) ∧
        sysBiasSet Y N ε = Ico 0 (β 0 ε) ∧
        (∀ s, 0 < s → s < δ → IsCutoffs N (α s ε) ∧ α s ε 1 = s ∧ 0 < β s ε ∧
          ∀ i, i + 1 < N → Y ε (α s ε i) (α s ε (i + 1)) + Y ε (α s ε (i + 1)) (α s ε (i + 2)) =
            2 * (α s ε (i + 1) + β s ε)) ∧
        (∀ (b : ℝ) (t : ℕ → ℝ), IsCutoffs N t →
          (∀ i, i + 1 < N → Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) =
            2 * (t (i + 1) + b)) → β 0 ε - δb ≤ b →
          0 < t 1 ∧ t 1 < δ ∧ b = β (t 1) ε ∧ ∀ j ≤ N, t j = α (t 1) ε j) := by
  have cdf := contDiffAt_sysMap hN hY1
  have hinv := isInvertible_partial hN hY0 hY1
  have pn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hu0 := sysMap_base hN hY0 (Y := Y)
  obtain ⟨ψ, hψ0, hψC, hiff, happ⟩ : ∃ ψ : ℝ × ℝ → (Fin (N - 1) → ℝ),
      ψ ((0 : ℝ), (0 : ℝ)) = zstar N ∧ ContDiffAt ℝ 1 ψ ((0 : ℝ), (0 : ℝ)) ∧
      (∀ᶠ v in 𝓝 (((0 : ℝ), (0 : ℝ)), zstar N), sysMap Y N v = 0 ↔ ψ v.1 = v.2) ∧
      (∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), sysMap Y N (x, ψ x) = 0) := by
    refine ⟨cdf.implicitFunction pn hinv, cdf.implicitFunction_apply_self pn hinv,
      cdf.contDiffAt_implicitFunction pn hinv, ?_, ?_⟩
    · have := cdf.eventually_apply_eq_iff_implicitFunction pn hinv
      rwa [hu0] at this
    · have := cdf.eventually_apply_implicitFunction pn hinv
      rwa [hu0] at this
  -- the bias along the branch
  set βu : ℝ × ℝ → ℝ := fun x => zb N (ψ x) with hβu
  have hβC : ∀ x, ContDiffAt ℝ 1 ψ x → ContDiffAt ℝ 1 βu x := fun x h =>
    (contDiff_zb.contDiffAt.of_le le_top).comp x h
  have hderiv : ∀ x : ℝ × ℝ, ContDiffAt ℝ 1 ψ x →
      HasDerivAt (fun s => βu (s, x.2)) (fderiv ℝ βu x ((1 : ℝ), (0 : ℝ))) x.1 := by
    intro x h
    have hd : HasFDerivAt βu (fderiv ℝ βu x) (x.1, x.2) :=
      ((hβC x h).differentiableAt pn).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => (s, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
      HasDerivAt.prodMk (hasDerivAt_id' (x := x.1)) (hasDerivAt_const x.1 x.2)
    exact hd.comp_hasDerivAt (l := βu) (f := fun s : ℝ => (s, x.2)) x.1 hl
  have hB0 : βu ((0 : ℝ), (0 : ℝ)) = critBias N := by simp only [hβu, hψ0, zb_zstar hN]
  -- the explicit branch at `ε = 0` gives the slope in `s`
  have hlim : Tendsto (fun s : ℝ => ((s, (0 : ℝ)), pack N (texpF N s) (bexpF N s))) (𝓝 0)
      (𝓝 (((0 : ℝ), (0 : ℝ)), zstar N)) := by
    have hc : Continuous fun s : ℝ => ((s, (0 : ℝ)), pack N (texpF N s) (bexpF N s)) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_zexp
    have := hc.tendsto 0
    simpa only [zexp_zero hN] using this
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), βu (s, 0) = bexpF N s := by
    filter_upwards [hlim.eventually hiff] with s hs
    have := hs.mp (sysMap_texp hN hY0 s)
    simp only [hβu]
    rw [this, zb_pack hN]
  have hslope : HasDerivAt (fun s => βu (s, 0)) (-1 / (2 * ((N : ℝ) - 1))) 0 :=
    (hasDerivAt_bexpF hN).congr_of_eventuallyEq hev
  have hfd0 : fderiv ℝ βu ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = -1 / (2 * ((N : ℝ) - 1)) :=
    (hderiv ((0 : ℝ), (0 : ℝ)) hψC).unique hslope
  -- neighbourhood of `(0,0)` where everything is controlled
  have hK := NN_pos hN
  have hb0 := critBias_pos hN
  set m : ℝ := 1 / (N * ((N : ℝ) - 1)) with hm
  have hmpos : 0 < m := by positivity
  set η₀ : ℝ := min (m / 2) (critBias N / 2) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hE : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), sysMap Y N (x, ψ x) = 0 ∧ ContDiffAt ℝ 1 ψ x ∧
      fderiv ℝ βu x ((1 : ℝ), (0 : ℝ)) < 0 ∧ dist (ψ x) (zstar N) < η₀ := by
    have h2 : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), ContDiffAt ℝ 1 ψ x := hψC.eventually (by simp)
    have h3 : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), fderiv ℝ βu x ((1 : ℝ), (0 : ℝ)) < 0 := by
      have hc : ContinuousAt (fun x => fderiv ℝ βu x ((1 : ℝ), (0 : ℝ))) ((0 : ℝ), (0 : ℝ)) :=
        ((hβC _ hψC).continuousAt_fderiv pn).clm_apply continuousAt_const
      have hneg : fderiv ℝ βu ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) < 0 := by
        rw [hfd0]
        have : (0 : ℝ) < 2 * ((N : ℝ) - 1) := by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
        exact div_neg_of_neg_of_pos (by norm_num) this
      exact Filter.Tendsto.eventually hc (gt_mem_nhds hneg)
    have h4 : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), dist (ψ x) (zstar N) < η₀ := by
      have := Filter.Tendsto.eventually hψC.continuousAt (Metric.ball_mem_nhds _ hη₀pos)
      rw [hψ0] at this
      exact this
    filter_upwards [happ, h2, h3, h4] with x a b c d using ⟨a, b, c, d⟩
  obtain ⟨r₂, hr₂, hE'⟩ := Metric.eventually_nhds_iff.mp hE
  obtain ⟨r₀, hr₀, hiff'⟩ := Metric.eventually_nhds_iff.mp hiff
  set δ : ℝ := min r₀ (min r₂ m) with hδ
  have hδpos : 0 < δ := lt_min hr₀ (lt_min hr₂ hmpos)
  have hδr₀ : δ ≤ r₀ := min_le_left _ _
  have hδr₂ : δ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδm : δ ≤ m := (min_le_right _ _).trans (min_le_right _ _)
  set δb : ℝ := δ / (24 * (N : ℝ) ^ 2) with hδb
  have hδbpos : 0 < δb := by positivity
  have hNsq : (1 : ℝ) ≤ 6 * (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  -- smallness of `ε`
  obtain ⟨M, hM0, hM⟩ := hY.exists_bound
  have hBc : ContinuousAt (fun e : ℝ => βu (0, e)) 0 :=
    ContinuousAt.comp (g := βu) (f := fun e : ℝ => ((0 : ℝ), e)) (x := 0) (hβC _ hψC).continuousAt
      (continuous_const.prodMk continuous_id).continuousAt
  have hεev : ∀ᶠ e in 𝓝 (0 : ℝ), |e| < ρ ∧ |e| < r₂ ∧ |e| < r₀ ∧
      6 * (N : ℝ) ^ 2 * (|βu (0, e) - critBias N| + (|e| * M + C * e ^ 2)) < δ / 2 := by
    have t1 : Tendsto (fun e : ℝ => |e|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ))
    have t2 : Tendsto (fun e : ℝ => 6 * (N : ℝ) ^ 2 *
        (|βu (0, e) - critBias N| + (|e| * M + C * e ^ 2))) (𝓝 0) (𝓝 0) := by
      have hc : ContinuousAt (fun e : ℝ => 6 * (N : ℝ) ^ 2 *
          (|βu (0, e) - critBias N| + (|e| * M + C * e ^ 2))) 0 :=
        continuousAt_const.mul (((hBc.sub continuousAt_const).abs).add (by fun_prop))
      have := hc.tendsto
      simpa [hB0] using this
    filter_upwards [t1.eventually (gt_mem_nhds hY.ρ_pos), t1.eventually (gt_mem_nhds hr₂),
      t1.eventually (gt_mem_nhds hr₀), t2.eventually (gt_mem_nhds (half_pos hδpos))]
      with e a b c d using ⟨a, b, c, d⟩
  obtain ⟨ε₁, hε₁, hεall⟩ := Metric.eventually_nhds_iff.mp hεev
  refine ⟨ε₁, hε₁, δ, hδpos, δb, hδbpos, fun s e => βu (s, e), fun s e => prof N s (ψ (s, e)),
    hB0, hslope, fun ε hε => ?_⟩
  obtain ⟨hρ, hr2, hr0, hsmall⟩ := hεall (by rwa [Real.dist_eq, sub_zero])
  have hin : ∀ s, |s| < δ → dist (s, ε) ((0 : ℝ), (0 : ℝ)) < r₂ := fun s hs => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (hs.trans_le hδr₂) hr2
  have h0δ : |(0 : ℝ)| < δ := by rw [abs_zero]; exact hδpos
  -- existence along the branch
  have hexist : ∀ s, 0 < s → s < δ → IsCutoffs N (prof N s (ψ (s, ε))) ∧
      prof N s (ψ (s, ε)) 1 = s ∧ 0 < βu (s, ε) ∧
      ∀ i, i + 1 < N → Y ε (prof N s (ψ (s, ε)) i) (prof N s (ψ (s, ε)) (i + 1)) +
        Y ε (prof N s (ψ (s, ε)) (i + 1)) (prof N s (ψ (s, ε)) (i + 2)) =
          2 * (prof N s (ψ (s, ε)) (i + 1) + βu (s, ε)) := by
    intro s hs hsδ
    obtain ⟨hF, -, -, hd⟩ := hE' (hin s (by rwa [abs_of_pos hs]))
    refine ⟨isCutoffs_prof hN hs (hsδ.trans_le hδm)
      (hd.trans_le ((min_le_left _ _).trans (by linarith))), prof_one _ _, ?_, ind_of_sysMap hN hF⟩
    have h1 := abs_le.mp ((abs_zb_sub_le hN (ψ (s, ε)) (zstar N)).trans
      (hd.le.trans (min_le_right _ _)))
    rw [zb_zstar hN] at h1
    simp only [hβu]
    linarith [h1.1]
  -- strict monotonicity in the first cutoff
  have hanti : StrictAntiOn (fun s => βu (s, ε)) (Ico 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico 0 δ)
    · intro s hs
      have hs' : |s| < δ := by rw [abs_of_nonneg hs.1]; exact hs.2
      obtain ⟨-, hc, -, -⟩ := hE' (hin s hs')
      exact (hderiv (s, ε) hc).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      have hs' : |s| < δ := by rw [abs_of_pos hs.1]; exact hs.2
      obtain ⟨-, hc, hneg, -⟩ := hE' (hin s hs')
      rw [(hderiv (s, ε) hc).deriv]
      exact hneg
  -- every near-threshold solution lies on the branch
  have hbranch : ∀ (b : ℝ) (t : ℕ → ℝ), IsCutoffs N t →
      (∀ i, i + 1 < N → Y ε (t i) (t (i + 1)) + Y ε (t (i + 1)) (t (i + 2)) =
        2 * (t (i + 1) + b)) → βu (0, ε) - δb ≤ b →
      0 < t 1 ∧ t 1 < δ ∧ b = βu (t 1, ε) ∧ ∀ j ≤ N, t j = prof N (t 1) (ψ (t 1, ε)) j := by
    intro b t ht hind hb
    have hκ : 0 ≤ |βu (0, ε) - critBias N| + δb := by positivity
    have hδoff : ∀ j, j < N → |offset Y ε t j| ≤ |ε| * M + C * ε ^ 2 :=
      fun j hj => offset_bound hY hM hρ ht hj
    have hbκ : critBias N - (|βu (0, ε) - critBias N| + δb) ≤ b := by
      have := neg_abs_le (βu (0, ε) - critBias N); linarith
    obtain ⟨hbU, hloc⟩ := localize hN ht hind hδoff hκ hbκ
    have hγ : 0 ≤ |ε| * M + C * ε ^ 2 := by
      have := hY.C_nonneg; positivity
    set L := 6 * (N : ℝ) ^ 2 * ((|βu (0, ε) - critBias N| + δb) + (|ε| * M + C * ε ^ 2)) with hL
    have h6 : 6 * (N : ℝ) ^ 2 * δb = δ / 4 := by
      rw [hδb]; field_simp; ring
    have hLδ : L < δ := by
      have : L = 6 * (N : ℝ) ^ 2 * (|βu (0, ε) - critBias N| + (|ε| * M + C * ε ^ 2)) +
          6 * (N : ℝ) ^ 2 * δb := by rw [hL]; ring
      rw [this, h6]; linarith
    have hκγ : (|βu (0, ε) - critBias N| + δb) + (|ε| * M + C * ε ^ 2) ≤ L := by
      rw [hL]; nlinarith
    have hbd : |b - critBias N| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 := hloc 1 (by omega)
    rw [critCut_one, sub_zero] at ht1
    have ht1pos : 0 < t 1 := by have := ht.lt_succ 0 (by omega); rwa [ht.zero] at this
    have ht1δ : t 1 < δ := lt_of_le_of_lt ((le_abs_self _).trans ht1) hLδ
    have hdist : dist ((t 1, ε), pack N t b) (((0 : ℝ), (0 : ℝ)), zstar N) < r₀ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos ht1pos]
      exact max_lt (max_lt (ht1δ.trans_le hδr₀) hr0)
        (dist_pack_lt hloc hbd (hLδ.trans_le hδr₀))
    have hzero : sysMap Y N ((t 1, ε), pack N t b) = 0 :=
      (sysMap_pack_eq_zero_iff hN ht.zero ht.last).mpr hind
    have hψt : ψ (t 1, ε) = pack N t b := (hiff' hdist).mp hzero
    refine ⟨ht1pos, ht1δ, ?_, fun j hj => ?_⟩
    · simp only [hβu]; rw [hψt, zb_pack hN]
    · rw [hψt, prof_pack ht.zero ht.last b hj]
  refine ⟨?_, fun s hs => ?_, hanti, ?_, hexist, hbranch⟩
  · obtain ⟨-, hc, -, -⟩ := hE' (hin 0 h0δ)
    exact ContDiffAt.comp (g := βu) (f := fun e : ℝ => ((0 : ℝ), e)) ε (hβC _ hc)
      (contDiffAt_const.prodMk contDiffAt_id)
  · obtain ⟨-, hc, -, -⟩ := hE' (hin s hs)
    refine ⟨hβC _ hc, fun j => ?_⟩
    exact ContDiffAt.comp (g := fun v : (ℝ × ℝ) × (Fin (N - 1) → ℝ) => prof N v.1.1 v.2 j)
      (f := fun x : ℝ × ℝ => (x, ψ x)) (s, ε) ((contDiff_prof j).contDiffAt.of_le le_top)
      (contDiffAt_id.prodMk hc)
  · ext b
    constructor
    · rintro ⟨hb0', t, ht, hind⟩
      refine ⟨hb0', ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨hp, hδ', hbeq, -⟩ := hbranch b t ht hind (by linarith)
      have := hanti ⟨le_rfl, hδpos⟩ ⟨hp.le, hδ'⟩ hp
      simp only at this
      linarith
    · rintro ⟨hb0', hbB⟩
      obtain ⟨-, hc0, -, -⟩ := hE' (hin 0 h0δ)
      have hcs : ContinuousAt (fun s => βu (s, ε)) 0 := (hderiv (0, ε) hc0).continuousAt
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), b < βu (s, ε) := Filter.Tendsto.eventually hcs (lt_mem_nhds hbB)
      have hev' : ∀ᶠ s in 𝓝[>] (0 : ℝ), b < βu (s, ε) ∧ s ∈ Ioo 0 δ :=
        (eventually_nhdsWithin_of_eventually_nhds h1).and (Ioo_mem_nhdsGT hδpos)
      obtain ⟨s, hbs, hs⟩ := hev'.exists
      obtain ⟨hcut, -, hpos, hind⟩ := hexist s hs.1 hs.2
      exact sysBiasSet_downward hY hρ (by omega) hb0' hbs ⟨hpos.le, _, hcut, hind⟩

end CrawfordSobel.GeneralTilt
