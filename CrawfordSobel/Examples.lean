module

public import CrawfordSobel.Welfare

/-!
# Boundary and limiting cases, and exact rational examples
-/

@[expose] public section

namespace CrawfordSobel

open Set

/-- At the boundary `2 b N (N - 1) = 1` the closed-form first cell has zero width:
`csCutoff N b 1 = 0 = csCutoff N b 0`. -/
theorem csCutoff_one_eq_zero_of_boundary {N : ℕ} {b : ℝ} (hN : 1 ≤ N)
    (hbd : 2 * b * N * ((N : ℝ) - 1) = 1) :
    csCutoff N b 1 = 0 ∧ csCutoff N b 0 = 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine ⟨?_, by simp [csCutoff]⟩
  unfold csCutoff
  field_simp
  push_cast
  linear_combination -hbd

/-- At the boundary `2 b N (N - 1) = 1` there is no size-`N` interval equilibrium with
positive-length cells. -/
theorem not_exists_equilibrium_of_boundary {N : ℕ} {b : ℝ} (hN : 1 ≤ N) (hb : 0 ≤ b)
    (hbd : 2 * b * N * ((N : ℝ) - 1) = 1) :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
        IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y := by
  rw [exists_equilibrium_iff hN hb, hbd]
  exact lt_irrefl 1

/-- The babbling (`N = 1`) equilibrium exists for every `b ≥ 0`. -/
theorem exists_babbling {b : ℝ} (hb : 0 ≤ b) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 1) (y : Fin 1 → ℝ),
      IsCutoffs 1 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y := by
  rw [exists_equilibrium_iff le_rfl hb]
  norm_num

/-- With aligned preferences (`b = 0`) a size-`N` interval equilibrium exists for every finite
`N ≥ 1` (with equal-width cells `t j = j / N`). -/
theorem exists_equilibrium_of_b_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium 0 σ y := by
  rw [exists_equilibrium_iff hN le_rfl]
  norm_num

theorem csCutoff_b_eq_zero (N j : ℕ) : csCutoff N 0 j = (j : ℝ) / N := by
  simp [csCutoff]

/-! ## Exact rational examples -/

/-- Cutoffs of the positive example `b = 1/20`, `N = 3`: `0, 2/15, 7/15, 1`. -/
theorem example_cutoffs :
    csCutoff 3 (1 / 20) 0 = 0 ∧ csCutoff 3 (1 / 20) 1 = 2 / 15 ∧
      csCutoff 3 (1 / 20) 2 = 7 / 15 ∧ csCutoff 3 (1 / 20) 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [csCutoff]

theorem example_isCutoffs : IsCutoffs 3 (csCutoff 3 (1 / 20)) :=
  isCutoffs_csCutoff (by norm_num) (by norm_num) (by norm_num)

/-- For `b = 1/20`, `N = 3`, every interval strategy for the cutoffs `0, 2/15, 7/15, 1`, with
any boundary tie assignment, together with the actions `1/15, 3/10, 11/15`, is an
equilibrium. -/
theorem example_isEquilibrium (σ : ℝ → Fin 3) (hσ : IsIntervalStrategy (csCutoff 3 (1 / 20)) σ) :
    IsEquilibrium (1 / 20) σ ![1 / 15, 3 / 10, 11 / 15] := by
  refine (isEquilibrium_iff example_isCutoffs hσ).mpr ⟨fun _ _ => rfl, fun m => ?_⟩
  fin_cases m <;> norm_num [csCutoff]

theorem exampleLow_isIntervalStrategy : IsIntervalStrategy (csCutoff 3 (1 / 20)) exampleLow := by
  intro θ hθ
  obtain ⟨h0, h1, h2, h3⟩ := example_cutoffs
  unfold exampleLow
  split_ifs with ha hb <;> simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_add, Nat.reduceAdd, h0, h1, h2, h3] <;> constructor <;> linarith [hθ.1, hθ.2]

theorem exampleHigh_isIntervalStrategy :
    IsIntervalStrategy (csCutoff 3 (1 / 20)) exampleHigh := by
  intro θ hθ
  obtain ⟨h0, h1, h2, h3⟩ := example_cutoffs
  unfold exampleHigh
  split_ifs with ha hb <;> simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_add, Nat.reduceAdd, h0, h1, h2, h3] <;> constructor <;> linarith [hθ.1, hθ.2]

/-- Both boundary tie assignments give equilibria: the cutoff type `2/15` sends message `0`
under `exampleLow` and message `1` under `exampleHigh`. -/
theorem example_both_tie_assignments :
    IsEquilibrium (1 / 20) exampleLow ![1 / 15, 3 / 10, 11 / 15] ∧
      IsEquilibrium (1 / 20) exampleHigh ![1 / 15, 3 / 10, 11 / 15] ∧
      exampleLow (2 / 15) = 0 ∧ exampleHigh (2 / 15) = 1 ∧
      exampleLow (7 / 15) = 1 ∧ exampleHigh (7 / 15) = 2 := by
  refine ⟨example_isEquilibrium _ exampleLow_isIntervalStrategy,
    example_isEquilibrium _ exampleHigh_isIntervalStrategy, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [exampleLow, exampleHigh]

/-- Receiver's ex-ante loss in the positive example: `43/2700`
(cell lengths `2/15, 5/15, 8/15`; `(8 + 125 + 512) / 3375 / 12 = 43/2700`). -/
theorem example_receiverMSE (σ : ℝ → Fin 3) (hσ : IsIntervalStrategy (csCutoff 3 (1 / 20)) σ) :
    receiverMSE σ ![1 / 15, 3 / 10, 11 / 15] = 43 / 2700 := by
  rw [receiverMSE_of_isEquilibrium example_isCutoffs hσ (example_isEquilibrium σ hσ)]
  norm_num

/-- For `b = 1/20` there is no size-4 interval equilibrium (`2 · (1/20) · 4 · 3 = 6/5 ≥ 1`). -/
theorem example_no_size_four :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 4) (y : Fin 4 → ℝ),
        IsCutoffs 4 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 20) σ y := by
  rw [exists_equilibrium_iff (by norm_num) (by norm_num)]
  norm_num

/-- Zero-width boundary example: `b = 1/12`, `N = 3` has `2 b N (N-1) = 1`, the closed-form
first cell `[csCutoff 3 (1/12) 0, csCutoff 3 (1/12) 1] = [0, 0]` is degenerate, there is no
size-3 interval equilibrium, while a size-2 equilibrium does exist. -/
theorem example_zero_width :
    csCutoff 3 (1 / 12) 0 = 0 ∧ csCutoff 3 (1 / 12) 1 = 0 ∧
      (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
        IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 12) σ y) ∧
      (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
        IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 12) σ y) := by
  refine ⟨by norm_num [csCutoff], by norm_num [csCutoff], ?_, ?_⟩
  · exact not_exists_equilibrium_of_boundary (by norm_num) (by norm_num) (by norm_num)
  · rw [exists_equilibrium_iff (by norm_num) (by norm_num)]; norm_num

end CrawfordSobel
