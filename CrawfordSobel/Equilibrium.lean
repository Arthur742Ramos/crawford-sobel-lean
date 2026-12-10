module

public import CrawfordSobel.Posterior

/-!
# Characterisation of interval equilibria

* `cutoff_indifference`: global sender obedience on both sides of an interior cutoff, passed
  to the limit (closure of the open cells), forces exact indifference at the cutoff.
* `cutoff_recurrence`: with midpoint actions, indifference is the second-order recurrence
  `t (i+2) = 2 t (i+1) - t i + 4 b` (Crawford–Sobel (21)).
* `cutoffs_eq_csCutoff`: the recurrence with `t 0 = 0`, `t N = 1` has the unique solution
  `t j = j / N + 2 b j (j - N)` (Crawford–Sobel (22)–(23)).
* `sender_optimal_of_recurrence`: conversely, ordered midpoint actions plus the recurrence make
  every type in every closed cell weakly prefer its own action to **every** other action.
* `isEquilibrium_iff`, `exists_equilibrium_iff`, uniqueness and the boundary/limiting cases.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory Set

variable {N : ℕ} {t : ℕ → ℝ} {b : ℝ}

/-- The cell midpoint `(t j + t (j+1)) / 2`. -/
noncomputable def mid (t : ℕ → ℝ) (j : ℕ) : ℝ := (t j + t (j + 1)) / 2

theorem mid_le_mid (ht : IsCutoffs N t) {i k : ℕ} (hik : i ≤ k) (hk : k < N) :
    mid t i ≤ mid t k := by
  unfold mid
  have h1 := ht.le_of_le hik hk.le
  have h2 := ht.le_of_le (Nat.succ_le_succ hik) hk
  linarith

theorem mid_lt_mid_succ (ht : IsCutoffs N t) {i : ℕ} (hi : i + 1 < N) :
    mid t i < mid t (i + 1) := by
  unfold mid
  have h1 := ht.lt_succ i (by omega)
  have h2 := ht.lt_succ (i + 1) hi
  linarith

/-- If a continuous function is nonnegative on `(a, c)` then it is nonnegative at `c`
(limit from the left). -/
theorem nonneg_of_Ioo_left {f : ℝ → ℝ} (hf : Continuous f) {a c : ℝ} (hac : a < c)
    (h : ∀ x ∈ Ioo a c, 0 ≤ f x) : 0 ≤ f c := by
  have hsub : closure (Ioo a c) ⊆ {x | 0 ≤ f x} :=
    closure_minimal h (isClosed_le continuous_const hf)
  rw [closure_Ioo hac.ne] at hsub
  exact hsub ⟨hac.le, le_rfl⟩

/-- If a continuous function is nonnegative on `(c, d)` then it is nonnegative at `c`
(limit from the right). -/
theorem nonneg_of_Ioo_right {f : ℝ → ℝ} (hf : Continuous f) {c d : ℝ} (hcd : c < d)
    (h : ∀ x ∈ Ioo c d, 0 ≤ f x) : 0 ≤ f c := by
  have hsub : closure (Ioo c d) ⊆ {x | 0 ≤ f x} :=
    closure_minimal h (isClosed_le continuous_const hf)
  rw [closure_Ioo hcd.ne] at hsub
  exact hsub ⟨le_rfl, hcd.le⟩

/-- **Cutoff indifference from global obedience.** In any equilibrium with an interval
strategy, the type sitting exactly at an interior cutoff `t (i+1)` is indifferent between the
actions of the two adjacent cells.  The proof uses only the sender's (global) optimality for
types in the two open adjacent cells and a limit argument; it does not assume indifference. -/
theorem cutoff_indifference {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) {i : ℕ} (hi : i + 1 < N) :
    senderLoss b (t (i + 1)) (y ⟨i, Nat.lt_of_succ_lt hi⟩) = senderLoss b (t (i + 1)) (y ⟨i + 1, hi⟩) := by
  set g : ℝ → ℝ := fun θ =>
    senderLoss b θ (y ⟨i + 1, hi⟩) - senderLoss b θ (y ⟨i, by omega⟩) with hg
  have hgc : Continuous g := by simp only [hg, senderLoss]; fun_prop
  have hlo := ht.lt_succ i (by omega)
  have hhi := ht.lt_succ (i + 1) hi
  -- types just below the cutoff send message `i` and do not gain by sending `i+1`
  have h1 : 0 ≤ g (t (i + 1)) := by
    refine nonneg_of_Ioo_left hgc hlo fun θ hθ => ?_
    have hσθ : σ θ = ⟨i, by omega⟩ := Fin.ext (hσ.val_eq_of_mem_Ioo ht (by omega) hθ)
    have h01 : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨(ht.nonneg (by omega)).trans hθ.1.le, hθ.2.le.trans (ht.le_one (by omega))⟩
    have := he.sender_optimal θ h01 ⟨i + 1, hi⟩
    rw [hσθ] at this
    simp only [hg]; linarith
  -- types just above the cutoff send message `i+1` and do not gain by sending `i`
  have h2 : 0 ≤ -g (t (i + 1)) := by
    refine nonneg_of_Ioo_right (f := fun θ => -g θ) hgc.neg hhi fun θ hθ => ?_
    have hσθ : σ θ = ⟨i + 1, hi⟩ := Fin.ext (hσ.val_eq_of_mem_Ioo ht hi hθ)
    have h01 : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨(ht.nonneg (by omega)).trans hθ.1.le, hθ.2.le.trans (ht.le_one (by omega))⟩
    have := he.sender_optimal θ h01 ⟨i, by omega⟩
    rw [hσθ] at this
    simp only [hg]; linarith
  have : g (t (i + 1)) = 0 := by linarith
  simp only [hg] at this
  linarith

/-- In an equilibrium with an interval strategy, actions are the cell midpoints. -/
theorem eq_mid_of_isEquilibrium {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) (m : Fin N) :
    y m = (t m + t ((m : ℕ) + 1)) / 2 :=
  (receiver_bestResponse_iff ht hσ m (y m)).mp (he.receiver_optimal m)

/-- **Recurrence (Crawford–Sobel (21)).** In an equilibrium with an interval strategy,
`t (i+2) = 2 t (i+1) - t i + 4 b` whenever `i + 2 ≤ N`. -/
theorem cutoff_recurrence {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) {i : ℕ} (hi : i + 2 ≤ N) :
    t (i + 2) = 2 * t (i + 1) - t i + 4 * b := by
  have hind := cutoff_indifference ht hσ he (i := i) (by omega)
  rw [eq_mid_of_isEquilibrium ht hσ he, eq_mid_of_isEquilibrium ht hσ he] at hind
  simp only [senderLoss] at hind
  have hlt := mid_lt_mid_succ ht (i := i) (by omega)
  unfold mid at hlt
  -- `(u - c)² = (v - c)²` with `u ≠ v` forces `u + v = 2 c`
  have hne : (t (i + 1) + t (i + 1 + 1)) / 2 - (t i + t (i + 1)) / 2 ≠ 0 := by linarith
  have key : ((t (i + 1) + t (i + 1 + 1)) / 2 - (t i + t (i + 1)) / 2) *
      ((t (i + 1) + t (i + 1 + 1)) / 2 + (t i + t (i + 1)) / 2 - 2 * (t (i + 1) + b)) = 0 := by
    linear_combination -hind
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hne
  · linarith

/-- The two-step recurrence with `t 0 = 0` gives `t j = j t₁ + 2 j (j - 1) b`. -/
theorem cutoff_eq_of_recurrence (h0 : t 0 = 0)
    (hrec : ∀ i, i + 2 ≤ N → t (i + 2) = 2 * t (i + 1) - t i + 4 * b) :
    ∀ j, j + 1 ≤ N → (t j = j * t 1 + 2 * j * ((j : ℝ) - 1) * b ∧
      t (j + 1) = ((j + 1 : ℕ) : ℝ) * t 1 + 2 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * b) := by
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    rw [hrec j (by omega), h2, h1]
    push_cast
    ring

/-- **Closed form (Crawford–Sobel (23)).** In an equilibrium with an interval strategy the
cutoffs are `t j = j / N + 2 b j (j - N)` for `0 ≤ j ≤ N`. -/
theorem cutoffs_eq_csCutoff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    ∀ j ≤ N, t j = csCutoff N b j := by
  have hN := ht.pos_N
  have hrec : ∀ i, i + 2 ≤ N → t (i + 2) = 2 * t (i + 1) - t i + 4 * b :=
    fun i hi => cutoff_recurrence ht hσ he hi
  have hform := cutoff_eq_of_recurrence ht.zero hrec
  have hj' : ∀ j ≤ N, t j = j * t 1 + 2 * j * ((j : ℝ) - 1) * b := by
    intro j hj
    rcases hj.lt_or_eq with h | h
    · exact (hform j h).1
    · obtain ⟨-, h2⟩ := hform (N - 1) (by omega)
      rw [show N - 1 + 1 = N by omega] at h2
      rw [h]; exact h2
  have h1 : (N : ℝ) * t 1 + 2 * N * ((N : ℝ) - 1) * b = 1 := by
    rw [← hj' N le_rfl]; exact ht.last
  intro j hj
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold csCutoff
  rw [hj' j hj]
  field_simp
  linear_combination (j : ℝ) * h1

/-- The closed-form cutoffs satisfy the recurrence. -/
theorem csCutoff_recurrence (N : ℕ) (b : ℝ) (i : ℕ) :
    csCutoff N b (i + 2) = 2 * csCutoff N b (i + 1) - csCutoff N b i + 4 * b := by
  unfold csCutoff
  push_cast
  ring

/-- **Sender obedience against all deviations.** Given ordered cutoffs satisfying the
recurrence and midpoint actions, a type in the closed cell `j` weakly prefers the action of cell
`j` to the action of every cell `k`. -/
theorem sender_optimal_of_recurrence (ht : IsCutoffs N t)
    (hrec : ∀ i, i + 2 ≤ N → t (i + 2) = 2 * t (i + 1) - t i + 4 * b)
    {j k : ℕ} (hj : j < N) (hk : k < N) {θ : ℝ} (hθ : θ ∈ Icc (t j) (t (j + 1))) :
    senderLoss b θ (mid t j) ≤ senderLoss b θ (mid t k) := by
  -- indifference identity: `mid t i + mid t (i+1) = 2 (t (i+1) + b)`
  have hind : ∀ i, i + 2 ≤ N → mid t i + mid t (i + 1) = 2 * (t (i + 1) + b) := by
    intro i hi
    have := hrec i hi
    unfold mid
    rw [show i + 1 + 1 = i + 2 by ring, this]
    ring
  unfold senderLoss
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · -- deviation upwards
    have hmk : mid t (j + 1) ≤ mid t k := mid_le_mid ht hjk hk
    have hmj : mid t j ≤ mid t (j + 1) := mid_le_mid ht (Nat.le_succ j) (by omega)
    have hI := hind j (by omega)
    have h1 : 0 ≤ mid t k - mid t j := by linarith
    have h2 : 0 ≤ mid t k + mid t j - 2 * θ - 2 * b := by linarith [hθ.2]
    nlinarith [mul_nonneg h1 h2]
  · exact le_rfl
  · -- deviation downwards
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hmk : mid t k ≤ mid t i := mid_le_mid ht (by omega) (by omega)
    have hmj : mid t i ≤ mid t (i + 1) := mid_le_mid ht (Nat.le_succ i) hj
    have hI := hind i (by omega)
    have h1 : 0 ≤ mid t (i + 1) - mid t k := by linarith
    have h2 : 0 ≤ 2 * θ + 2 * b - mid t k - mid t (i + 1) := by linarith [hθ.1]
    nlinarith [mul_nonneg h1 h2]

/-- **Characterisation.** For ordered positive-length cutoffs `t` and any interval strategy `σ`
for them (any boundary tie assignment), `(σ, y)` is an equilibrium iff the cutoffs are the
Crawford–Sobel closed form and the actions are the cell midpoints. -/
theorem isEquilibrium_iff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) :
    IsEquilibrium b σ y ↔
      (∀ j ≤ N, t j = csCutoff N b j) ∧ ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2 := by
  constructor
  · intro he
    exact ⟨cutoffs_eq_csCutoff ht hσ he, eq_mid_of_isEquilibrium ht hσ he⟩
  · rintro ⟨hcs, hy⟩
    have hrec : ∀ i, i + 2 ≤ N → t (i + 2) = 2 * t (i + 1) - t i + 4 * b := by
      intro i hi
      rw [hcs i (by omega), hcs (i + 1) (by omega), hcs (i + 2) hi, csCutoff_recurrence]
    refine ⟨fun θ hθ m => ?_, fun m a => ?_⟩
    · rw [hy, hy]
      exact sender_optimal_of_recurrence ht hrec (σ θ).isLt m.isLt (hσ θ hθ)
    · exact (receiver_bestResponse_iff ht hσ m (y m)).mpr (hy m) a

/-- Under `b ≥ 0`, `1 ≤ N` and `2 b N (N - 1) < 1`, the closed-form cutoffs are ordered with
positive-length cells. -/
theorem isCutoffs_csCutoff (hN : 1 ≤ N) (hb : 0 ≤ b) (hcond : 2 * b * N * ((N : ℝ) - 1) < 1) :
    IsCutoffs N (csCutoff N b) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨by simp [csCutoff], ?_, fun j hj => ?_⟩
  · unfold csCutoff; field_simp; ring
  · have hdiff : csCutoff N b (j + 1) - csCutoff N b j = 1 / N + 2 * b * (2 * j + 1 - N) := by
      unfold csCutoff; push_cast; ring
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : 0 < 1 / (N : ℝ) + 2 * b * (1 - N) := by
      rw [show 1 / (N : ℝ) + 2 * b * (1 - N) = (1 - 2 * b * N * (N - 1)) / N by
        field_simp; ring]
      exact div_pos (by linarith) hNr
    nlinarith [mul_nonneg hb hj0]

open Classical in
/-- A canonical interval strategy (ties at interior cutoffs go to the upper cell). -/
noncomputable def canonicalStrategy (N : ℕ) (hN : 1 ≤ N) (t : ℕ → ℝ) : ℝ → Fin N :=
  fun θ => ⟨Nat.findGreatest (fun j => t j ≤ θ) (N - 1),
    lt_of_le_of_lt (Nat.findGreatest_le _) (by omega)⟩

theorem canonicalStrategy_isIntervalStrategy (hN : 1 ≤ N) (ht : IsCutoffs N t) :
    IsIntervalStrategy t (canonicalStrategy N hN t) := by
  classical
  intro θ hθ
  simp only [canonicalStrategy]
  set k := Nat.findGreatest (fun j => t j ≤ θ) (N - 1) with hk
  refine ⟨?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun j => t j ≤ θ) (Nat.zero_le _) (by rw [ht.zero]; exact hθ.1)
  · have hkle : k ≤ N - 1 := Nat.findGreatest_le _
    rcases (Nat.lt_or_ge (k + 1) N) with h | h
    · have := Nat.findGreatest_is_greatest (P := fun j => t j ≤ θ) (n := N - 1) (k := k + 1)
        (by omega) (by omega)
      exact (not_le.mp this).le
    · rw [show k + 1 = N by omega, ht.last]; exact hθ.2

/-- **Existence.** For `N ≥ 1` and `b ≥ 0`, an equilibrium with an ordered interval partition
into `N` positive-length cells exists iff `2 b N (N - 1) < 1`. -/
theorem exists_equilibrium_iff (hN : 1 ≤ N) (hb : 0 ≤ b) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
        IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y) ↔
      2 * b * N * ((N : ℝ) - 1) < 1 := by
  constructor
  · rintro ⟨t, σ, y, ht, hσ, he⟩
    have hcs := cutoffs_eq_csCutoff ht hσ he
    have h01 := ht.lt_succ 0 (by omega)
    rw [hcs 0 (by omega), hcs 1 hN] at h01
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold csCutoff at h01
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_add, Nat.cast_one,
      mul_one] at h01
    have : 0 < (1 - 2 * b * N * (N - 1)) / N := by
      rw [show (1 - 2 * b * N * (N - 1)) / N = 1 / (N : ℝ) + 2 * b * (1 - N) by
        field_simp; ring]
      linarith
    have := (div_pos_iff_of_pos_right hNr).mp this
    linarith
  · intro hcond
    have ht := isCutoffs_csCutoff hN hb hcond
    refine ⟨csCutoff N b, canonicalStrategy N hN (csCutoff N b),
      fun m => (csCutoff N b m + csCutoff N b ((m : ℕ) + 1)) / 2, ht,
      canonicalStrategy_isIntervalStrategy hN ht, ?_⟩
    exact (isEquilibrium_iff ht (canonicalStrategy_isIntervalStrategy hN ht)).mpr
      ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- **Uniqueness.** Any two equilibria of the same size `N` with interval strategies have the
same cutoffs and the same actions. -/
theorem equilibrium_unique {t t' : ℕ → ℝ} {σ σ' : ℝ → Fin N} {y y' : Fin N → ℝ}
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y)
    (ht' : IsCutoffs N t') (hσ' : IsIntervalStrategy t' σ') (he' : IsEquilibrium b σ' y') :
    (∀ j ≤ N, t j = t' j) ∧ y = y' := by
  have h1 := cutoffs_eq_csCutoff ht hσ he
  have h2 := cutoffs_eq_csCutoff ht' hσ' he'
  have hteq : ∀ j ≤ N, t j = t' j := fun j hj => (h1 j hj).trans (h2 j hj).symm
  refine ⟨hteq, funext fun m => ?_⟩
  rw [eq_mid_of_isEquilibrium ht hσ he, eq_mid_of_isEquilibrium ht' hσ' he',
    hteq m m.isLt.le, hteq ((m : ℕ) + 1) m.isLt]

end CrawfordSobel
