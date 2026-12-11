module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Finite-difference identities for cutoff profiles

For a sequence `t : ℕ → ℝ` write `d2 t i = t (i+2) - 2 t (i+1) + t i` for its second difference.

* `cut_eq_sum`: `t m = t 0 + m (t 1 - t 0) + ∑_{i<m} (m - 1 - i) d2 t i` (discrete Taylor formula).
* `sum_weights`: `∑_{i<m} (m - 1 - i) = m (m - 1) / 2`.
* `abs_weighted_sum_le`: a weighted bound in which the vanishing last weight is not needed.
* `critCut N j = j (j - 1) / (N (N - 1))`, the uniform critical cutoffs, with `d2 = 4 b₀`,
  `b₀ = 1 / (2 N (N - 1))`.
-/

@[expose] public section

namespace CrawfordSobel.GeneralTilt

open Finset

/-- Second difference of a sequence at `i`: `t (i+2) - 2 t (i+1) + t i`. -/
def d2 (t : ℕ → ℝ) (i : ℕ) : ℝ := t (i + 2) - 2 * t (i + 1) + t i

theorem firstDiff_eq_sum (t : ℕ → ℝ) (m : ℕ) :
    t (m + 1) - t m = (t 1 - t 0) + ∑ i ∈ range m, d2 t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    unfold d2
    ring

/-- **Discrete Taylor formula.** -/
theorem cut_eq_sum (t : ℕ → ℝ) (m : ℕ) :
    t m = t 0 + m * (t 1 - t 0) + ∑ i ∈ range m, ((m : ℝ) - 1 - i) * d2 t i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := firstDiff_eq_sum t m
    have h2 : ∑ i ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - 1 - i) * d2 t i =
        ∑ i ∈ range m, ((m : ℝ) - 1 - i) * d2 t i + ∑ i ∈ range m, d2 t i := by
      rw [sum_range_succ, ← sum_add_distrib]
      push_cast
      have : ((m : ℝ) + 1 - 1 - m) * d2 t m = 0 := by ring
      rw [this, add_zero]
      refine sum_congr rfl fun i _ => by ring
    rw [h2]
    push_cast
    linarith

/-- `∑_{i<m} (m - 1 - i) = m (m - 1) / 2`. -/
theorem sum_weights (m : ℕ) : ∑ i ∈ range m, ((m : ℝ) - 1 - i) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : ∑ i ∈ range (m + 1), (((m + 1 : ℕ) : ℝ) - 1 - i) =
        ∑ i ∈ range m, ((m : ℝ) - 1 - i) + m := by
      rw [sum_range_succ]
      push_cast
      have h : ∑ i ∈ range m, ((m : ℝ) + 1 - 1 - i) = ∑ i ∈ range m, (((m : ℝ) - 1 - i) + 1) :=
        sum_congr rfl fun i _ => by ring
      rw [h, sum_add_distrib]
      simp
    rw [this, ih]
    push_cast
    ring

theorem weight_nonneg {m i : ℕ} (hi : i ∈ range m) : 0 ≤ (m : ℝ) - 1 - i := by
  have : i + 1 ≤ m := mem_range.mp hi
  have : ((i : ℝ) + 1) ≤ m := by exact_mod_cast this
  linarith

/-- A weighted sum with weights `m - 1 - i` is bounded by `K m (m - 1) / 2` as soon as every
term with nonzero weight is bounded by `K`. -/
theorem abs_weighted_sum_le (m : ℕ) (z : ℕ → ℝ) {K : ℝ} (hz : ∀ i, i + 1 < m → |z i| ≤ K) :
    |∑ i ∈ range m, ((m : ℝ) - 1 - i) * z i| ≤ K * (m * (m - 1) / 2) := by
  rw [← sum_weights, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (weight_nonneg hi)]
  rcases Nat.lt_or_ge (i + 1) m with h | h
  · rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (hz i h) (weight_nonneg hi)
  · have hi' : i + 1 = m := le_antisymm (mem_range.mp hi) h
    have : (m : ℝ) - 1 - i = 0 := by
      rw [← hi']; push_cast; ring
    rw [this]; simp

/-- Weighted sums agree when the summands agree at every index with nonzero weight. -/
theorem weighted_sum_congr (m : ℕ) {z w : ℕ → ℝ} (h : ∀ i, i + 1 < m → z i = w i) :
    ∑ i ∈ range m, ((m : ℝ) - 1 - i) * z i = ∑ i ∈ range m, ((m : ℝ) - 1 - i) * w i := by
  refine sum_congr rfl fun i hi => ?_
  rcases Nat.lt_or_ge (i + 1) m with h' | h'
  · rw [h i h']
  · have hi' : i + 1 = m := le_antisymm (mem_range.mp hi) h'
    have : (m : ℝ) - 1 - i = 0 := by
      rw [← hi']; push_cast; ring
    rw [this]; simp

/-- The uniform critical bias `b₀ = 1 / (2 N (N - 1))`. -/
noncomputable def critBias (N : ℕ) : ℝ := 1 / (2 * N * ((N : ℝ) - 1))

/-- The uniform critical cutoffs `x_j = j (j - 1) / (N (N - 1))` (cell `0` collapsed). -/
noncomputable def critCut (N : ℕ) (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) - 1) / (N * ((N : ℝ) - 1))

theorem NN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < (N : ℝ) * ((N : ℝ) - 1) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

theorem critBias_pos {N : ℕ} (hN : 2 ≤ N) : 0 < critBias N := by
  unfold critBias
  have := NN_pos hN
  apply div_pos one_pos
  nlinarith

theorem N_ne {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) ≠ 0 ∧ (N : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  constructor <;> intro h <;> linarith

theorem critBias_mul {N : ℕ} (hN : 2 ≤ N) : 2 * critBias N * (N * ((N : ℝ) - 1)) = 1 := by
  unfold critBias
  have := N_ne hN
  field_simp [this.1, this.2]

theorem critCut_zero (N : ℕ) : critCut N 0 = 0 := by simp [critCut]

theorem critCut_one (N : ℕ) : critCut N 1 = 0 := by simp [critCut]

theorem critCut_N {N : ℕ} (hN : 2 ≤ N) : critCut N N = 1 := by
  unfold critCut
  exact div_self (NN_pos hN).ne'

theorem d2_critCut {N : ℕ} (hN : 2 ≤ N) (i : ℕ) : d2 (critCut N) i = 4 * critBias N := by
  unfold d2 critCut critBias
  have := N_ne hN
  push_cast
  field_simp [this.1, this.2]
  ring

theorem critCut_eq_mul {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    critCut N j = 2 * critBias N * ((j : ℝ) * ((j : ℝ) - 1)) := by
  unfold critCut critBias
  have := N_ne hN
  field_simp [this.1, this.2]

theorem critCut_mono {N : ℕ} {i j : ℕ} (hN : 2 ≤ N) (hij : i ≤ j) : critCut N i ≤ critCut N j := by
  rw [critCut_eq_mul hN, critCut_eq_mul hN]
  have hb := critBias_pos hN
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [Nat.cast_zero, zero_mul, mul_zero]
    have : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
    positivity
  · have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith

theorem critCut_mem {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj : j ≤ N) :
    0 ≤ critCut N j ∧ critCut N j ≤ 1 := by
  constructor
  · rw [← critCut_zero N]; exact critCut_mono hN (Nat.zero_le j)
  · rw [← critCut_N hN]; exact critCut_mono hN hj

/-- Interior critical cutoffs keep a margin `4 b₀` from both ends. -/
theorem critCut_margin {N : ℕ} (hN : 2 ≤ N) {j : ℕ} (hj2 : 2 ≤ j) (hjN : j + 1 ≤ N) :
    4 * critBias N ≤ critCut N j ∧ critCut N j ≤ 1 - 4 * critBias N := by
  have hb := critBias_pos hN
  have h2 : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have h3 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have h1 := critBias_mul hN
  rw [critCut_eq_mul hN]
  have hjj : (2 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) := by nlinarith
  constructor
  · nlinarith
  · -- `1 - x_j = 2 b₀ (N(N-1) - j(j-1))` and `N(N-1) - j(j-1) ≥ 2j ≥ 4`
    have : (j : ℝ) * ((j : ℝ) - 1) + 2 ≤ N * ((N : ℝ) - 1) := by nlinarith
    nlinarith

end CrawfordSobel.GeneralTilt
