module

public import CrawfordSobel

/-!
# Proved solution

The statements below are textually identical to those in `Challenge.lean` (this file is
generated from it by replacing each `sorry`); the definitions they mention are the identical
copies in `CrawfordSobel/Defs.lean`. The proofs refer to the
development in `CrawfordSobel/`. Comparator checks that every declaration matches its Challenge
counterpart and uses only the permitted axioms.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

namespace Main

variable {N : ℕ} {t : ℕ → ℝ} {b : ℝ}

/-! ## The receiver: Bayes posterior and best response -/

/-- **Posterior is uniform on the cell.** For an interval strategy, the Bayes posterior after
message `m` is Lebesgue measure conditioned on the cell `[t m, t (m+1)]`, i.e. the uniform
distribution on the cell, whatever the tie assignment at the cutoffs. -/
theorem posterior_eq_uniform {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) :
    posterior σ m = ProbabilityTheory.cond volume (Icc (t m) (t ((m : ℕ) + 1))) := by
  exact CrawfordSobel.posterior_eq_uniform ht hσ m

/-- The receiver's conditional expected loss is the normalised integral of the loss over the
cell: `(t (m+1) - t m)⁻¹ ∫_{t m}^{t (m+1)} (a - θ)² dθ`. -/
theorem condExpLoss_eq_normalized_integral {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    condExpLoss σ m a =
      (t ((m : ℕ) + 1) - t m)⁻¹ * ∫ θ in t m..t ((m : ℕ) + 1), (a - θ) ^ 2 := by
  exact CrawfordSobel.condExpLoss_eq_normalized_integral ht hσ m a

/-- Closed form of the receiver's conditional expected loss: squared distance to the cell
midpoint plus the variance `L² / 12` of the uniform distribution on a cell of length `L`. -/
theorem condExpLoss_eq {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) (a : ℝ) :
    condExpLoss σ m a =
      (a - (t m + t ((m : ℕ) + 1)) / 2) ^ 2 + (t ((m : ℕ) + 1) - t m) ^ 2 / 12 := by
  exact CrawfordSobel.condExpLoss_eq ht hσ m a

/-- **Unique receiver best response.** After message `m`, an action minimises the receiver's
posterior expected loss among all real actions iff it is the cell midpoint. -/
theorem receiver_bestResponse_iff {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    (∀ a' : ℝ, condExpLoss σ m a ≤ condExpLoss σ m a') ↔ a = (t m + t ((m : ℕ) + 1)) / 2 := by
  exact CrawfordSobel.receiver_bestResponse_iff ht hσ m a

/-! ## Necessary conditions derived from global obedience -/

/-- **Cutoff indifference.** In any equilibrium with an interval strategy, the type at an
interior cutoff `t (i+1)` is indifferent between the actions of the two adjacent cells. -/
theorem cutoff_indifference {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) {i : ℕ} (hi : i + 1 < N) :
    senderLoss b (t (i + 1)) (y ⟨i, Nat.lt_of_succ_lt hi⟩) = senderLoss b (t (i + 1)) (y ⟨i + 1, hi⟩) := by
  exact CrawfordSobel.cutoff_indifference ht hσ he hi

/-- **Recurrence (Crawford–Sobel (21)).** In any equilibrium with an interval strategy,
`t (i+2) = 2 t (i+1) - t i + 4 b` for `i + 2 ≤ N`. -/
theorem cutoff_recurrence {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) {i : ℕ} (hi : i + 2 ≤ N) :
    t (i + 2) = 2 * t (i + 1) - t i + 4 * b := by
  exact CrawfordSobel.cutoff_recurrence ht hσ he hi

/-- **Closed form (Crawford–Sobel (23)).** In any equilibrium with an interval strategy,
`t j = j / N + 2 b j (j - N)` for `0 ≤ j ≤ N`. -/
theorem cutoffs_eq_csCutoff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    ∀ j ≤ N, t j = csCutoff N b j := by
  exact CrawfordSobel.cutoffs_eq_csCutoff ht hσ he

/-! ## Characterisation, existence and uniqueness -/

/-- **Characterisation.** For ordered positive-length cutoffs `t` and *any* interval strategy
`σ` for them (any boundary tie assignment), `(σ, y)` is an equilibrium iff the cutoffs are the
closed form `j / N + 2 b j (j - N)` and every action is the corresponding cell midpoint. -/
theorem isEquilibrium_iff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) :
    IsEquilibrium b σ y ↔
      (∀ j ≤ N, t j = csCutoff N b j) ∧ ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2 := by
  exact CrawfordSobel.isEquilibrium_iff ht hσ

/-- **Existence.** For `N ≥ 1` and `b ≥ 0`, an equilibrium with an ordered interval partition
into `N` positive-length cells exists iff `2 b N (N - 1) < 1`. -/
theorem exists_equilibrium_iff (hN : 1 ≤ N) (hb : 0 ≤ b) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
        IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y) ↔
      2 * b * N * ((N : ℝ) - 1) < 1 := by
  exact CrawfordSobel.exists_equilibrium_iff hN hb

/-- **Uniqueness.** Two size-`N` interval equilibria (same `b`) have the same cutoffs on
`{0, …, N}` and the same actions. -/
theorem equilibrium_unique {t t' : ℕ → ℝ} {σ σ' : ℝ → Fin N} {y y' : Fin N → ℝ}
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y)
    (ht' : IsCutoffs N t') (hσ' : IsIntervalStrategy t' σ') (he' : IsEquilibrium b σ' y') :
    (∀ j ≤ N, t j = t' j) ∧ y = y' := by
  exact CrawfordSobel.equilibrium_unique ht hσ he ht' hσ' he'

/-- **Boundary.** If `2 b N (N - 1) = 1`, the closed-form first cell `[t 0, t 1]` has zero
width. -/
theorem csCutoff_one_eq_zero_of_boundary (hN : 1 ≤ N) (hbd : 2 * b * N * ((N : ℝ) - 1) = 1) :
    csCutoff N b 1 = 0 ∧ csCutoff N b 0 = 0 := by
  exact CrawfordSobel.csCutoff_one_eq_zero_of_boundary hN hbd

/-- **Boundary.** If `b ≥ 0` and `2 b N (N - 1) = 1`, there is no size-`N` interval
equilibrium with positive-length cells. -/
theorem not_exists_equilibrium_of_boundary (hN : 1 ≤ N) (hb : 0 ≤ b)
    (hbd : 2 * b * N * ((N : ℝ) - 1) = 1) :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
        IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y := by
  exact CrawfordSobel.not_exists_equilibrium_of_boundary hN hb hbd

/-- **Babbling.** The `N = 1` (uninformative) equilibrium exists for every `b ≥ 0`. -/
theorem exists_babbling (hb : 0 ≤ b) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 1) (y : Fin 1 → ℝ),
      IsCutoffs 1 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y := by
  exact CrawfordSobel.exists_babbling hb

/-- **Aligned preferences.** For `b = 0`, a size-`N` interval equilibrium exists for every
finite `N ≥ 1`; its cutoffs are `j / N`. (Nothing is claimed about fully revealing play.) -/
theorem exists_equilibrium_of_b_eq_zero (hN : 1 ≤ N) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium 0 σ y) ∧
      ∀ j : ℕ, csCutoff N 0 j = (j : ℝ) / N := by
  exact ⟨CrawfordSobel.exists_equilibrium_of_b_eq_zero hN, CrawfordSobel.csCutoff_b_eq_zero N⟩

/-! ## Ex-ante receiver welfare -/

/-- **Ex-ante MSE from uniform integrals.** For any interval strategy with midpoint actions,
the receiver's ex-ante expected loss is `∑_{j<N} (t (j+1) - t j)³ / 12`. -/
theorem receiverMSE_eq_sum_cubes {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (hy : ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2) :
    receiverMSE σ y = ∑ j ∈ Finset.range N, (t (j + 1) - t j) ^ 3 / 12 := by
  exact CrawfordSobel.receiverMSE_eq_sum_cubes ht hσ hy

/-- **Exact equilibrium MSE (Crawford–Sobel (25)).** In any size-`N` interval equilibrium the
receiver's ex-ante expected loss is `(1 / N² + 4 b² (N² - 1)) / 12`. -/
theorem receiverMSE_of_isEquilibrium {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    receiverMSE σ y = (1 / (N : ℝ) ^ 2 + 4 * b ^ 2 * ((N : ℝ) ^ 2 - 1)) / 12 := by
  exact CrawfordSobel.receiverMSE_of_isEquilibrium ht hσ he

/-- **Strict welfare improvement.** If, for the same `b`, a size-`N` and a size-`N+1` interval
equilibrium exist (`N ≥ 1`), the receiver's ex-ante expected loss is strictly lower in the
size-`N+1` equilibrium. -/
theorem receiverMSE_lt_of_succ (hN : 1 ≤ N) {t t' : ℕ → ℝ} {σ : ℝ → Fin N} {y : Fin N → ℝ}
    {σ' : ℝ → Fin (N + 1)} {y' : Fin (N + 1) → ℝ}
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y)
    (ht' : IsCutoffs (N + 1) t') (hσ' : IsIntervalStrategy t' σ') (he' : IsEquilibrium b σ' y') :
    receiverMSE σ' y' < receiverMSE σ y := by
  exact CrawfordSobel.receiverMSE_lt_of_succ hN ht hσ he ht' hσ' he'

/-! ## Exact rational examples -/

/-- Positive example `b = 1/20`, `N = 3` (`2 b N (N-1) = 3/5 < 1`): cutoffs `0, 2/15, 7/15, 1`,
and *every* interval strategy for them, with actions `1/15, 3/10, 11/15`, is an equilibrium. -/
theorem example_isEquilibrium :
    (csCutoff 3 (1 / 20) 0 = 0 ∧ csCutoff 3 (1 / 20) 1 = 2 / 15 ∧
      csCutoff 3 (1 / 20) 2 = 7 / 15 ∧ csCutoff 3 (1 / 20) 3 = 1) ∧
    IsCutoffs 3 (csCutoff 3 (1 / 20)) ∧
    ∀ σ : ℝ → Fin 3, IsIntervalStrategy (csCutoff 3 (1 / 20)) σ →
      IsEquilibrium (1 / 20) σ ![1 / 15, 3 / 10, 11 / 15] ∧
        receiverMSE σ ![1 / 15, 3 / 10, 11 / 15] = 43 / 2700 := by
  exact ⟨CrawfordSobel.example_cutoffs, CrawfordSobel.example_isCutoffs, fun σ hσ =>
    ⟨CrawfordSobel.example_isEquilibrium σ hσ, CrawfordSobel.example_receiverMSE σ hσ⟩⟩

/-- Both boundary tie assignments are valid in the positive example: the cutoff types
`2/15` and `7/15` send the lower message under `exampleLow` and the upper message under
`exampleHigh`, and both are equilibria. -/
theorem example_both_tie_assignments :
    IsIntervalStrategy (csCutoff 3 (1 / 20)) exampleLow ∧
      IsIntervalStrategy (csCutoff 3 (1 / 20)) exampleHigh ∧
      IsEquilibrium (1 / 20) exampleLow ![1 / 15, 3 / 10, 11 / 15] ∧
      IsEquilibrium (1 / 20) exampleHigh ![1 / 15, 3 / 10, 11 / 15] ∧
      exampleLow (2 / 15) = 0 ∧ exampleHigh (2 / 15) = 1 ∧
      exampleLow (7 / 15) = 1 ∧ exampleHigh (7 / 15) = 2 := by
  exact ⟨CrawfordSobel.exampleLow_isIntervalStrategy,
    CrawfordSobel.exampleHigh_isIntervalStrategy, CrawfordSobel.example_both_tie_assignments⟩

/-- For `b = 1/20` there is no size-4 interval equilibrium (`2 · (1/20) · 4 · 3 = 6/5 ≥ 1`). -/
theorem example_no_size_four :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 4) (y : Fin 4 → ℝ),
        IsCutoffs 4 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 20) σ y := by
  exact CrawfordSobel.example_no_size_four

/-- Zero-width boundary example `b = 1/12`, `N = 3` (`2 b N (N-1) = 1`): the closed-form first
cell is `[0, 0]`, no size-3 interval equilibrium exists, but a size-2 one does. -/
theorem example_zero_width :
    csCutoff 3 (1 / 12) 0 = 0 ∧ csCutoff 3 (1 / 12) 1 = 0 ∧
      (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
        IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 12) σ y) ∧
      (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
        IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 12) σ y) := by
  exact CrawfordSobel.example_zero_width

end Main

end CrawfordSobel
