module

public import CrawfordSobel.Equilibrium

/-!
# Ex-ante receiver welfare

* `receiverMSE_eq_sum_cubes`: for any interval strategy with midpoint actions, the receiver's
  ex-ante mean squared error is `∑ⱼ (t (j+1) - t j)³ / 12`, computed from the uniform integrals
  over the cells.
* `receiverMSE_of_isEquilibrium`: in the size-`N` equilibrium it equals
  `(1 / N² + 4 b² (N² - 1)) / 12` (Crawford–Sobel (25): `1/(12N²) + b²(N²-1)/3`).
* `receiverMSE_lt_of_succ`: whenever a size-`N+1` equilibrium exists, it gives the receiver a
  strictly lower ex-ante loss than the size-`N` equilibrium.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory Set

variable {N : ℕ} {t : ℕ → ℝ} {b : ℝ}

/-- On cell `k` the induced loss coincides a.e. with `(mid t k - θ)²`. -/
theorem ae_loss_eq_on_cell {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (hy : ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2)
    {k : ℕ} (hk : k < N) :
    ∀ᵐ θ ∂volume, θ ∈ Ioc (t k) (t (k + 1)) →
      receiverLoss θ (y (σ θ)) = (mid t k - θ) ^ 2 := by
  filter_upwards [(Set.countable_singleton (t (k + 1))).ae_notMem volume] with θ hne hθ
  have hθ' : θ ∈ Ioo (t k) (t (k + 1)) :=
    ⟨hθ.1, lt_of_le_of_ne hθ.2 (by simpa using hne)⟩
  have hval := hσ.val_eq_of_mem_Ioo ht hk hθ'
  rw [receiverLoss, hy, hval, mid]

theorem intervalIntegrable_loss {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (hy : ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2)
    {k : ℕ} (hk : k < N) :
    IntervalIntegrable (fun θ => receiverLoss θ (y (σ θ))) volume (t k) (t (k + 1)) := by
  have hle := (ht.lt_succ k hk).le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hg : IntegrableOn (fun θ : ℝ => (mid t k - θ) ^ 2) (Ioc (t k) (t (k + 1))) volume :=
    (by fun_prop : Continuous fun θ : ℝ => (mid t k - θ) ^ 2).integrableOn_Ioc
  refine hg.congr_fun_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ae_loss_eq_on_cell ht hσ hy hk] with θ h hθ
  exact (h hθ).symm

/-- **Ex-ante MSE as a sum of cubes.** For any interval strategy with midpoint actions, the
receiver's ex-ante expected loss under the uniform prior is `∑ⱼ Lⱼ³ / 12`, `Lⱼ` the cell
lengths. -/
theorem receiverMSE_eq_sum_cubes {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (hy : ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2) :
    receiverMSE σ y = ∑ j ∈ Finset.range N, (t (j + 1) - t j) ^ 3 / 12 := by
  unfold receiverMSE prior
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [show (0 : ℝ) = t 0 from ht.zero.symm, show (1 : ℝ) = t N from ht.last.symm,
    ← intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := N)
      (fun k hk => intervalIntegrable_loss ht hσ hy hk)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < N := Finset.mem_range.mp hk
  have hle := (ht.lt_succ k hk').le
  rw [intervalIntegral.integral_congr_ae (g := fun θ => (mid t k - θ) ^ 2), integral_sq_sub]
  · unfold mid; ring
  · rw [uIoc_of_le hle]; exact ae_loss_eq_on_cell ht hσ hy hk'

/-- `∑_{j<n} (A + B j)³` in closed form. -/
theorem sum_cube_affine (A B : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (A + B * j) ^ 3 =
      n * A ^ 3 + 3 * A ^ 2 * B * (n * (n - 1) / 2) +
        3 * A * B ^ 2 * ((n - 1) * n * (2 * n - 1) / 6) + B ^ 3 * (n * (n - 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `∑_{j<N} (1/N + 2b(2j+1-N))³ = 1/N² + 4b²(N²-1)`. -/
theorem sum_cubes_csCutoff (hN : 1 ≤ N) (b : ℝ) :
    ∑ j ∈ Finset.range N, (csCutoff N b (j + 1) - csCutoff N b j) ^ 3 =
      1 / (N : ℝ) ^ 2 + 4 * b ^ 2 * ((N : ℝ) ^ 2 - 1) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hw : ∀ j : ℕ, csCutoff N b (j + 1) - csCutoff N b j =
      (1 / N + 2 * b * (1 - N)) + 4 * b * j := by
    intro j; unfold csCutoff; push_cast; ring
  simp only [hw]
  rw [sum_cube_affine]
  field_simp
  ring

/-- **Exact equilibrium MSE (Crawford–Sobel (25)).** In any size-`N` equilibrium with an
interval strategy, the receiver's ex-ante expected loss is `(1 / N² + 4 b² (N² - 1)) / 12`. -/
theorem receiverMSE_of_isEquilibrium {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    receiverMSE σ y = (1 / (N : ℝ) ^ 2 + 4 * b ^ 2 * ((N : ℝ) ^ 2 - 1)) / 12 := by
  have hN : 1 ≤ N := ht.pos_N
  obtain ⟨hcs, hy⟩ := (isEquilibrium_iff ht hσ).mp he
  rw [receiverMSE_eq_sum_cubes ht hσ hy, ← Finset.sum_div, ← sum_cubes_csCutoff hN b]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [hcs j hj'.le, hcs (j + 1) hj']

/-- If a size-`N+1` equilibrium exists then `(2 b N (N+1))² < 1`. -/
theorem sq_lt_one_of_succ {t : ℕ → ℝ} {σ : ℝ → Fin (N + 1)} {y : Fin (N + 1) → ℝ}
    (ht : IsCutoffs (N + 1) t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    (2 * b * N * (N + 1)) ^ 2 < 1 := by
  have hcs := cutoffs_eq_csCutoff ht hσ he
  have hfirst := ht.lt_succ 0 (by omega)
  have hlast := ht.lt_succ N (by omega)
  rw [hcs 0 (by omega), hcs 1 (by omega)] at hfirst
  rw [hcs N (by omega), hcs (N + 1) le_rfl] at hlast
  have hNr : (0 : ℝ) < N + 1 := by positivity
  unfold csCutoff at hfirst hlast
  push_cast at hfirst hlast
  have h1 : 0 < 1 - 2 * b * N * (N + 1) := by
    have : 0 < (1 - 2 * b * N * (N + 1)) / (N + 1) := by
      rw [show (1 - 2 * b * N * (N + 1)) / (N + 1) = 1 / ((N : ℝ) + 1) + 2 * b * 1 * (1 - (N + 1))
        by field_simp; ring]
      linarith [zero_div ((N : ℝ) + 1)]
    exact (div_pos_iff_of_pos_right hNr).mp this
  have h2 : 0 < 1 + 2 * b * N * (N + 1) := by
    have : 0 < (1 + 2 * b * N * (N + 1)) / (N + 1) := by
      rw [show (1 + 2 * b * N * (N + 1)) / (N + 1) =
          ((N : ℝ) + 1) / (N + 1) + 2 * b * (N + 1) * ((N + 1) - (N + 1)) -
            ((N : ℝ) / (N + 1) + 2 * b * N * (N - (N + 1))) by field_simp; ring]
      linarith
    exact (div_pos_iff_of_pos_right hNr).mp this
  nlinarith [mul_pos h1 h2]

/-- **Strict receiver welfare improvement.** If size-`N` and size-`N+1` equilibria both exist
(same bias `b`), the size-`N+1` equilibrium gives the receiver a strictly lower ex-ante
expected loss. -/
theorem receiverMSE_lt_of_succ (hN : 1 ≤ N) {t t' : ℕ → ℝ} {σ : ℝ → Fin N} {y : Fin N → ℝ}
    {σ' : ℝ → Fin (N + 1)} {y' : Fin (N + 1) → ℝ}
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y)
    (ht' : IsCutoffs (N + 1) t') (hσ' : IsIntervalStrategy t' σ') (he' : IsEquilibrium b σ' y') :
    receiverMSE σ' y' < receiverMSE σ y := by
  rw [receiverMSE_of_isEquilibrium ht hσ he, receiverMSE_of_isEquilibrium ht' hσ' he']
  have hsq := sq_lt_one_of_succ ht' hσ' he'
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have key : (1 / (N : ℝ) ^ 2 + 4 * b ^ 2 * ((N : ℝ) ^ 2 - 1)) -
      (1 / (((N + 1 : ℕ) : ℝ)) ^ 2 + 4 * b ^ 2 * ((((N + 1 : ℕ) : ℝ)) ^ 2 - 1)) =
      (2 * N + 1) * (1 - (2 * b * N * (N + 1)) ^ 2) / ((N : ℝ) ^ 2 * (N + 1) ^ 2) := by
    push_cast
    field_simp
    ring
  have hpos : 0 < (2 * N + 1) * (1 - (2 * b * N * (N + 1)) ^ 2) / ((N : ℝ) ^ 2 * (N + 1) ^ 2) := by
    apply div_pos
    · apply mul_pos <;> linarith
    · positivity
  linarith

end CrawfordSobel
