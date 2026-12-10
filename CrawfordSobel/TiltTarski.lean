module

public import CrawfordSobel.TiltEquilibrium
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Existence of tilted equilibria by Tarski's fixed-point theorem

Cutoff profiles are elements of the complete lattice `ℕ → [0,1]`.  The *best-reply map*
`T_b` fixes coordinate `0` at `0` and coordinates `≥ N` at `1`, and sends interior coordinate `i`
to `clamp((y(a_{i-1}, a_i) + y(a_i, a_{i+1}))/2 - b)`, where `y` is the tilted centroid.
Because the centroid is monotone in both endpoints on `[0,1]²` (`tiltCentroid_mono`), `T_b` is
monotone, so it has a greatest fixed point.

`tilt_exists_of_postfixed`: if a profile `P` (not necessarily ordered, possibly with collapsed
cells) satisfies `P_i ≤ (y(P_{i-1},P_i) + y(P_i,P_{i+1}))/2 - b'` at every interior cutoff, then
for every `0 ≤ b < b'` the greatest fixed point of `T_b` lies above `P + (b' - b)` at interior
coordinates, is strictly increasing (no collapsed cells), and is a genuine size-`N` equilibrium.

`tilt_exists_of_le`: the set of biases supporting a size-`N` tilted equilibrium is downward
closed in `[0, ∞)`.
-/

@[expose] public section

namespace CrawfordSobel

open Set

instance fact_zero_le_one_real : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Clamp a real number into `[0,1]`. -/
noncomputable def clampU (x : ℝ) : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one x

theorem clampU_mono : Monotone clampU := monotone_projIcc zero_le_one

theorem clampU_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (clampU x : ℝ) = x := by
  unfold clampU; rw [projIcc_of_mem zero_le_one ⟨h0, h1⟩]

/-- Value of the best-reply map at an interior cutoff. -/
noncomputable def stepVal (e b : ℝ) (x y z : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  clampU ((tiltCentroid e x y + tiltCentroid e y z) / 2 - b)

theorem stepVal_mono {e b : ℝ} (he1 : -1 < e) (he2 : e < 1) {x y z x' y' z' : Icc (0 : ℝ) 1}
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : stepVal e b x y z ≤ stepVal e b x' y' z' := by
  unfold stepVal
  apply clampU_mono
  have h1 := tiltCentroid_mono he1 he2 x.2.1 y.2.1 x'.2.2 y'.2.2 hx hy
  have h2 := tiltCentroid_mono he1 he2 y.2.1 z.2.1 y'.2.2 z'.2.2 hy hz
  linarith

/-- The best-reply map on cutoff profiles. -/
noncomputable def bestReply (N : ℕ) (e b : ℝ) (a : ℕ → Icc (0 : ℝ) 1) : ℕ → Icc (0 : ℝ) 1 :=
  fun i => if i = 0 then clampU 0 else if N ≤ i then clampU 1 else
    stepVal e b (a (i - 1)) (a i) (a (i + 1))

theorem bestReply_mono {N : ℕ} {e b : ℝ} (he1 : -1 < e) (he2 : e < 1) :
    Monotone (bestReply N e b) := by
  intro a a' h i
  unfold bestReply
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact stepVal_mono he1 he2 (h _) (h _) (h _)

/-- The best-reply map as an order homomorphism. -/
noncomputable def bestReplyHom (N : ℕ) (e b : ℝ) (he1 : -1 < e) (he2 : e < 1) :
    (ℕ → Icc (0 : ℝ) 1) →o (ℕ → Icc (0 : ℝ) 1) :=
  ⟨bestReply N e b, bestReply_mono he1 he2⟩

theorem clampU_zero_le (x : Icc (0 : ℝ) 1) : clampU 0 ≤ x := by
  rw [← Subtype.coe_le_coe, clampU_of_mem le_rfl zero_le_one]; exact x.2.1

theorem le_clampU_one (x : Icc (0 : ℝ) 1) : x ≤ clampU 1 := by
  rw [← Subtype.coe_le_coe, clampU_of_mem zero_le_one le_rfl]; exact x.2.2

theorem bestReply_zero {N : ℕ} {e b : ℝ} (a : ℕ → Icc (0 : ℝ) 1) :
    bestReply N e b a 0 = clampU 0 := by
  simp only [bestReply, ↓reduceIte]

theorem bestReply_of_ge {N : ℕ} {e b : ℝ} (a : ℕ → Icc (0 : ℝ) 1) {i : ℕ} (hi0 : i ≠ 0)
    (hi : N ≤ i) : bestReply N e b a i = clampU 1 := by
  simp only [bestReply, hi0, hi, ↓reduceIte]

theorem bestReply_of_lt {N : ℕ} {e b : ℝ} (a : ℕ → Icc (0 : ℝ) 1) {i : ℕ} (hi0 : i ≠ 0)
    (hi : i < N) : bestReply N e b a i = stepVal e b (a (i - 1)) (a i) (a (i + 1)) := by
  simp only [bestReply, hi0, not_le.mpr hi, ↓reduceIte]

/-- **Existence from a post-fixed profile.** -/
theorem tilt_exists_of_postfixed {N : ℕ} {e b b' : ℝ} (he1 : -1 < e) (he2 : e < 1) (hN : 1 ≤ N)
    (hb : 0 ≤ b) (hbb : b < b') (P : ℕ → ℝ) (hP0 : P 0 = 0)
    (hPI : ∀ j ≤ N, 0 ≤ P j ∧ P j ≤ 1)
    (hpost : ∀ i, i + 1 < N →
      P (i + 1) ≤ (tiltCentroid e (P i) (P (i + 1)) + tiltCentroid e (P (i + 1)) (P (i + 2))) / 2
        - b') :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y ∧
        ∀ i, i + 1 < N → P (i + 1) + (b' - b) ≤ t (i + 1) := by
  set T := bestReplyHom N e b he1 he2
  -- the post-fixed profile as a lattice element
  set Q : ℕ → Icc (0 : ℝ) 1 := fun j => clampU (if j ≤ N then P j else 1) with hQ
  have hQval : ∀ j ≤ N, (Q j : ℝ) = P j := by
    intro j hj
    simp only [hQ, hj, ↓reduceIte]
    exact clampU_of_mem (hPI j hj).1 (hPI j hj).2
  have hcU1 : ∀ x y : Icc (0 : ℝ) 1, tiltCentroid e x y ≤ 1 := fun x y =>
    (tiltCentroid_mem_unit he1 he2 x.2.1 x.2.2 y.2.1 y.2.2).2
  have hQT : Q ≤ T Q := by
    intro j
    show Q j ≤ bestReply N e b Q j
    by_cases h0 : j = 0
    · subst h0
      rw [bestReply_zero, ← Subtype.coe_le_coe, hQval 0 (by omega), hP0,
        clampU_of_mem le_rfl zero_le_one]
    by_cases hNj : N ≤ j
    · rw [bestReply_of_ge Q h0 hNj]; exact le_clampU_one _
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i + 1 < N := by omega
      have hp := hpost i hi
      rw [bestReply_of_lt Q h0 hi, show i + 1 - 1 = i by omega]
      unfold stepVal
      rw [← hQval (i + 1) hi.le, ← hQval i (by omega), ← hQval (i + 2) (by omega)] at hp
      have : (Q (i + 1) : ℝ) ≤ (tiltCentroid e (Q i) (Q (i + 1)) +
          tiltCentroid e (Q (i + 1)) (Q (i + 1 + 1))) / 2 - b := by
        rw [show i + 1 + 1 = i + 2 by ring]; linarith
      have := clampU_mono this
      rwa [show clampU (Q (i + 1) : ℝ) = Q (i + 1) by
        apply Subtype.ext; exact clampU_of_mem (Q (i + 1)).2.1 (Q (i + 1)).2.2] at this
  set a := OrderHom.gfp T with ha
  have hfix : T a = a := OrderHom.map_gfp T
  have hQa : Q ≤ a := OrderHom.le_gfp T hQT
  set A : ℕ → ℝ := fun j => (a j : ℝ) with hA
  have hfixj : ∀ j, (a j : ℝ) = (bestReply N e b a j : ℝ) := fun j => by
    rw [show bestReply N e b a = T a from rfl, hfix]
  have hA0 : A 0 = 0 := by
    simp only [hA]; rw [hfixj 0, bestReply_zero, clampU_of_mem le_rfl zero_le_one]
  have hAN : ∀ j, N ≤ j → A j = 1 := by
    intro j hj
    simp only [hA]; rw [hfixj j, bestReply_of_ge a (by omega) hj, clampU_of_mem zero_le_one le_rfl]
  have hA01 : ∀ j, 0 ≤ A j ∧ A j ≤ 1 := fun j => ⟨(a j).2.1, (a j).2.2⟩
  -- interior coordinates: unclamped fixed-point equation and a positive lower bound
  have hint : ∀ i, i + 1 < N →
      A (i + 1) = (tiltCentroid e (A i) (A (i + 1)) + tiltCentroid e (A (i + 1)) (A (i + 2))) / 2
        - b ∧ P (i + 1) + (b' - b) ≤ A (i + 1) := by
    intro i hi
    have hv : (a (i + 1) : ℝ) = (stepVal e b (a i) (a (i + 1)) (a (i + 2)) : ℝ) := by
      rw [hfixj (i + 1), bestReply_of_lt a (by omega) hi, show i + 1 - 1 = i by omega]
    set v := (tiltCentroid e (A i) (A (i + 1)) + tiltCentroid e (A (i + 1)) (A (i + 2))) / 2
    have hvQ : (tiltCentroid e (Q i) (Q (i + 1)) + tiltCentroid e (Q (i + 1)) (Q (i + 2))) / 2
        ≤ v := by
      have h1 := tiltCentroid_mono he1 he2 (Q i).2.1 (Q (i + 1)).2.1 (a i).2.2 (a (i + 1)).2.2
        (hQa i) (hQa (i + 1))
      have h2 := tiltCentroid_mono he1 he2 (Q (i + 1)).2.1 (Q (i + 2)).2.1 (a (i + 1)).2.2
        (a (i + 2)).2.2 (hQa (i + 1)) (hQa (i + 2))
      simp only [v, hA]; linarith
    have hp := hpost i hi
    rw [← hQval (i + 1) hi.le, ← hQval i (by omega), ← hQval (i + 2) (by omega)] at hp
    have hlow : P (i + 1) + (b' - b) ≤ v - b := by
      rw [← hQval (i + 1) hi.le]; linarith
    have hv1 : v - b ≤ 1 := by
      have := hcU1 (a i) (a (i + 1)); have := hcU1 (a (i + 1)) (a (i + 2))
      simp only [v, hA]; linarith
    have hv0 : 0 ≤ v - b := by
      have := (hPI (i + 1) hi.le).1; linarith
    have : A (i + 1) = v - b := by
      simp only [hA]; rw [hv]; unfold stepVal; exact clampU_of_mem hv0 hv1
    exact ⟨this, this ▸ hlow⟩
  -- the greatest fixed point is ordered: compare with its running maximum
  set M : ℕ → Icc (0 : ℝ) 1 := fun j => ⨆ k, ⨆ (_ : k ≤ j), a k with hM
  have hleM : ∀ k j, k ≤ j → a k ≤ M j := fun k j hkj =>
    le_iSup_of_le k (le_iSup_of_le hkj le_rfl)
  have hMT : M ≤ T M := by
    intro j
    refine iSup_le fun k => iSup_le fun hkj => ?_
    show a k ≤ bestReply N e b M j
    rw [← hfix]
    show bestReply N e b a k ≤ bestReply N e b M j
    by_cases hk0 : k = 0
    · subst hk0; rw [bestReply_zero]; exact clampU_zero_le _
    by_cases hNj : N ≤ j
    · rw [bestReply_of_ge M (by omega) hNj]; exact le_clampU_one _
    · rw [bestReply_of_lt a hk0 (by omega), bestReply_of_lt M (by omega) (by omega)]
      exact stepVal_mono he1 he2 (hleM _ _ (by omega)) (hleM _ _ hkj) (hleM _ _ (by omega))
  have hMa : M ≤ a := OrderHom.le_gfp T hMT
  have hAmono : ∀ k j, k ≤ j → A k ≤ A j := fun k j hkj =>
    Subtype.coe_le_coe.mpr ((hleM k j hkj).trans (hMa j))
  -- strict increase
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
      have hc1 := (tiltCentroid_mem_Ioo he1 he2 (hA01 j).1 (hA01 (j + 1)).2 hlt).2
      by_contra hcon
      have heq : A (j + 1 + 1) = A (j + 1) :=
        le_antisymm (not_lt.mp hcon) (hAmono _ _ (by omega))
      have hc2 : tiltCentroid e (A (j + 1)) (A (j + 2)) = A (j + 1) := by
        rw [show j + 2 = j + 1 + 1 by ring, heq]
        exact tiltCentroid_self he1 he2 (hA01 _).1 (hA01 _).2
      rw [hc2] at hfx
      linarith
  have htc : IsCutoffs N A := ⟨hA0, hAN N le_rfl, hstrict⟩
  have hσ := canonicalStrategy_isIntervalStrategy hN htc
  refine ⟨A, canonicalStrategy N hN A, fun m => cellCentroid e A m, htc, hσ, ?_,
    fun i hi => (hint i hi).2⟩
  refine (tilt_isEquilibrium_iff he1 he2 htc hσ).mpr ⟨fun _ => rfl, fun i hi => ?_⟩
  have := (hint i hi).1
  unfold cellCentroid
  rw [show i + 1 + 1 = i + 2 by ring]
  linarith

/-- **Downward closedness.** Under the tilted prior (`|e| < 1`), if a size-`N` interval
equilibrium exists at bias `b₁`, then one exists at every bias `b ∈ [0, b₁]`. -/
theorem tilt_exists_of_le {N : ℕ} {e b b₁ : ℝ} (he1 : -1 < e) (he2 : e < 1) (hb : 0 ≤ b)
    (hbb : b ≤ b₁)
    (h : ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b₁ σ y) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  rcases hbb.lt_or_eq with hlt | rfl
  · obtain ⟨t, σ, y, ht, hσ, he⟩ := h
    obtain ⟨t', σ', y', h1, h2, h3, -⟩ := tilt_exists_of_postfixed he1 he2 ht.pos_N hb hlt t
      ht.zero (fun j hj => ⟨ht.nonneg hj, ht.le_one hj⟩) fun i hi => by
        have := tilt_indifference_sum he1 he2 ht hσ he hi
        unfold cellCentroid at this
        rw [show i + 1 + 1 = i + 2 by ring] at this
        linarith
    exact ⟨t', σ', y', h1, h2, h3⟩
  · exact h

end CrawfordSobel
