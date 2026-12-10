module

public import CrawfordSobel.Defs
public import Mathlib.Tactic

/-!
# Elementary facts about ordered cutoffs and interval strategies
-/

@[expose] public section

namespace CrawfordSobel

open Set

variable {N : ℕ} {t : ℕ → ℝ}

namespace IsCutoffs

/-- Cutoffs are strictly increasing on `{0, …, N}`. -/
theorem lt_of_lt (ht : IsCutoffs N t) {i k : ℕ} (hik : i < k) (hk : k ≤ N) : t i < t k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
    · exact (ih h (by omega)).trans (ht.lt_succ k (by omega))
    · subst h; exact ht.lt_succ i (by omega)

theorem le_of_le (ht : IsCutoffs N t) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ N) : t i ≤ t k := by
  rcases hik.lt_or_eq with h | h
  · exact (ht.lt_of_lt h hk).le
  · rw [h]

theorem nonneg (ht : IsCutoffs N t) {j : ℕ} (hj : j ≤ N) : 0 ≤ t j := by
  rw [← ht.zero]; exact ht.le_of_le (Nat.zero_le _) hj

theorem le_one (ht : IsCutoffs N t) {j : ℕ} (hj : j ≤ N) : t j ≤ 1 := by
  rw [← ht.last]; exact ht.le_of_le hj le_rfl

theorem pos_N (ht : IsCutoffs N t) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; have := ht.last; rw [ht.zero] at this; norm_num at this
  · exact h

end IsCutoffs

/-- In the open interior of cell `j`, an interval strategy must send message `j`. -/
theorem IsIntervalStrategy.val_eq_of_mem_Ioo {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) {j : ℕ} (hj : j < N) {θ : ℝ}
    (hθ : θ ∈ Ioo (t j) (t (j + 1))) : (σ θ : ℕ) = j := by
  have h01 : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨(ht.nonneg hj.le).trans hθ.1.le, hθ.2.le.trans (ht.le_one (by omega))⟩
  obtain ⟨h1, h2⟩ := hσ θ h01
  have hk := (σ θ).isLt
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := ht.le_of_le (show (σ θ : ℕ) + 1 ≤ j by omega) hj.le
    linarith [hθ.1]
  · have := ht.le_of_le (show j + 1 ≤ (σ θ : ℕ) by omega) hk.le
    linarith [hθ.2]

/-- The message set of an interval strategy is sandwiched between the open and the closed
cell. -/
theorem IsIntervalStrategy.preimage_subset {σ : ℝ → Fin N} (hσ : IsIntervalStrategy t σ)
    (m : Fin N) : σ ⁻¹' {m} ∩ Icc (0 : ℝ) 1 ⊆ Icc (t m) (t (m + 1)) := by
  rintro θ ⟨hm, h01⟩
  simp only [mem_preimage, mem_singleton_iff] at hm
  have := hσ θ h01
  rw [hm] at this
  exact this

theorem IsIntervalStrategy.Ioo_subset {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) :
    Ioo (t m) (t (m + 1)) ⊆ σ ⁻¹' {m} ∩ Icc (0 : ℝ) 1 := by
  intro θ hθ
  refine ⟨?_, (ht.nonneg m.isLt.le).trans hθ.1.le, hθ.2.le.trans (ht.le_one m.isLt)⟩
  simp only [mem_preimage, mem_singleton_iff]
  exact Fin.ext (hσ.val_eq_of_mem_Ioo ht m.isLt hθ)

end CrawfordSobel
