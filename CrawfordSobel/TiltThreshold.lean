module

public import CrawfordSobel.TiltTarski
public import CrawfordSobel.Welfare

/-!
# The critical bias under the linear tilt: global comparative statics

Write `b₀ = 1 / (2 N (N - 1))` for the uniform critical bias.

* `isTiltEquilibrium_zero_iff`: at `e = 0` the tilted model is the uniform model.
* `tilt_bias_lt_of_equilibrium`: a priori, every size-`N` tilted equilibrium has `2 b (N-1) < 1`.
* `tilt_neg_necessary`: for `-1 < e ≤ 0`, every size-`N` equilibrium (`b ≥ 0`) satisfies
  `2 b N (N - 1) + 8 (-e) N (N-1) (N² - N + 1) b² / (9 (1 - e)) < 1`; in particular
  (`tilt_neg_no_equilibrium`) for `e < 0` no size-`N` equilibrium exists at any `b ≥ b₀`.
* `tilt_pos_exists`: for `0 < e < 1`, a size-`N` equilibrium exists at every
  `0 ≤ b < b₀ + 4 e b₀² / (3 (1 + e))`, in particular at `b₀` itself.
* `tilt_two_cells_iff`: exact `N = 2` threshold `b < 1/4 + e/12` (`= E[θ]/2`).
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory Set

variable {N : ℕ} {t : ℕ → ℝ} {b e : ℝ}

/-- At `e = 0` the tilted equilibrium notion is the uniform one. -/
theorem isTiltEquilibrium_zero_iff {σ : ℝ → Fin N} {y : Fin N → ℝ} :
    IsTiltEquilibrium 0 b σ y ↔ IsEquilibrium b σ y := by
  have hpost : ∀ m, tiltPosterior 0 σ m = posterior σ m := fun m => by
    unfold tiltPosterior posterior; rw [tiltPrior_zero]
  have hloss : ∀ m a, tiltCondExpLoss 0 σ m a = condExpLoss σ m a := fun m a => by
    unfold tiltCondExpLoss condExpLoss; rw [hpost]
  constructor
  · intro h; exact ⟨h.sender_optimal, fun m a => by rw [← hloss, ← hloss]; exact h.receiver_optimal m a⟩
  · intro h; exact ⟨h.sender_optimal, fun m a => by rw [hloss, hloss]; exact h.receiver_optimal m a⟩

/-- **A priori bound.** In any size-`N` tilted equilibrium, every cell other than the first is
wider than `2 b`; hence `2 b (N - 1) < 1`. -/
theorem tilt_width_gt {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsTiltEquilibrium e b σ y)
    {i : ℕ} (hi : i + 2 ≤ N) : 2 * b < t (i + 2) - t (i + 1) := by
  have h := tilt_indifference_sum he1 he2 ht hσ he (i := i) (by omega)
  have h1 := (cellCentroid_mem_Ioo he1 he2 ht (j := i) (by omega)).2
  have h2 := (cellCentroid_mem_Ioo he1 he2 ht (j := i + 1) (by omega)).2
  rw [show i + 1 + 1 = i + 2 by ring] at h2
  linarith

theorem tilt_bias_lt_of_equilibrium {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsTiltEquilibrium e b σ y) :
    2 * b * ((N : ℝ) - 1) < 1 := by
  have hN := ht.pos_N
  have key : ∀ j, j + 1 ≤ N → t 1 + 2 * b * (j : ℝ) ≤ t (j + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := tilt_width_gt he1 he2 ht hσ he (i := j) (by omega)
      have := ih (by omega)
      push_cast
      rw [show j + 1 + 1 = j + 2 by ring]
      linarith
  have h := key (N - 1) (by omega)
  rw [show N - 1 + 1 = N by omega, ht.last, Nat.cast_sub (by omega)] at h
  have := ht.lt_succ 0 (by omega)
  rw [ht.zero] at this
  push_cast at h
  linarith

/-- Strict positivity of cell widths and bounds for the centroid denominator in a partition. -/
theorem cell_den_bounds (ht : IsCutoffs N t) {j : ℕ} (hj : j < N) :
    tiltDen e (t j) (t (j + 1)) ≤ 1 + |e| ∧ 1 - |e| ≤ tiltDen e (t j) (t (j + 1)) :=
  tiltDen_le (ht.nonneg hj.le) (ht.le_one (by omega)) (ht.nonneg (by omega)) (ht.le_one hj)

/-- For `e ≤ 0`, `-2 δ_j ≥ (-e) / (3 (1 - e)) · w_j²`. -/
theorem neg_two_cellDelta_ge (he1 : -1 < e) (he0 : e ≤ 0) (ht : IsCutoffs N t) {j : ℕ}
    (hj : j < N) :
    (-e) / (3 * (1 - e)) * (t (j + 1) - t j) ^ 2 ≤ -2 * cellDelta e t j := by
  have hD := tiltDen_pos he1 (by linarith) (ht.nonneg hj.le) (ht.le_one (by omega))
    (ht.nonneg (by omega)) (ht.le_one hj)
  have hDle := (cell_den_bounds (e := e) ht hj).1
  rw [abs_of_nonpos he0] at hDle
  unfold cellDelta
  have hw := sq_nonneg (t (j + 1) - t j)
  rw [show -2 * (e * (t (j + 1) - t j) ^ 2 / (6 * tiltDen e (t j) (t (j + 1)))) =
      (-e) * (t (j + 1) - t j) ^ 2 / (3 * tiltDen e (t j) (t (j + 1))) by ring,
    div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (mul_nonneg (by linarith) hw) (by positivity) (by linarith)

/-- **Necessary condition under a negative tilt.** -/
theorem tilt_neg_necessary {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he0 : e ≤ 0)
    (hb : 0 ≤ b) (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (he : IsTiltEquilibrium e b σ y) :
    2 * b * N * ((N : ℝ) - 1) +
      8 * (-e) * N * ((N : ℝ) - 1) * ((N : ℝ) ^ 2 - N + 1) / (9 * (1 - e)) * b ^ 2 < 1 := by
  have hN := ht.pos_N
  set c := (-e) / (3 * (1 - e)) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  set w0 := t 1 - t 0
  have hw0 : 0 < w0 := by have := ht.lt_succ 0 hN; simp only [w0]; linarith
  -- widths
  have hW : ∀ j, j < N → w0 + 4 * b * j + 16 * c * b ^ 2 * ((j : ℝ) * (2 * j ^ 2 + 1) / 3)
      ≤ t (j + 1) - t j := by
    intro j
    induction j with
    | zero => intro _; simp [w0]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hrec := tilt_width_recurrence he1 (by linarith) ht hσ he (i := j) (by omega)
      have hd1 := neg_two_cellDelta_ge he1 he0 ht (j := j) (by omega)
      have hd2 := neg_two_cellDelta_ge he1 he0 ht (j := j + 1) hj
      rw [show j + 1 + 1 = j + 2 by ring] at hd2
      have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hC : 0 ≤ (j : ℝ) * (2 * j ^ 2 + 1) / 3 := by positivity
      have hwj : 4 * b * j ≤ t (j + 1) - t j := by nlinarith [mul_nonneg hc0 (sq_nonneg b)]
      have hwj1 : 4 * b * (j + 1) ≤ t (j + 2) - t (j + 1) := by
        nlinarith [mul_nonneg hc0 (sq_nonneg (t (j + 1) - t j)),
          mul_nonneg hc0 (sq_nonneg (t (j + 2) - t (j + 1)))]
      have hsq1 : (4 * b * j) ^ 2 ≤ (t (j + 1) - t j) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hwj 2
      have hsq2 : (4 * b * (j + 1)) ^ 2 ≤ (t (j + 2) - t (j + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hwj1 2
      push_cast
      rw [show j + 1 + 1 = j + 2 by ring]
      nlinarith [mul_le_mul_of_nonneg_left hsq1 hc0, mul_le_mul_of_nonneg_left hsq2 hc0]
  -- cutoffs
  have hT : ∀ j, j ≤ N → (j : ℝ) * w0 + 2 * b * j * (j - 1) +
      16 * c * b ^ 2 * ((j : ℝ) * (j - 1) * (j ^ 2 - j + 1) / 6) ≤ t j := by
    intro j
    induction j with
    | zero => intro _; simp [ht.zero]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hW j (by omega)
      push_cast
      nlinarith
  have hfin := hT N le_rfl
  rw [ht.last] at hfin
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : 16 * c * b ^ 2 * ((N : ℝ) * (N - 1) * (N ^ 2 - N + 1) / 6) =
      8 * (-e) * N * ((N : ℝ) - 1) * ((N : ℝ) ^ 2 - N + 1) / (9 * (1 - e)) * b ^ 2 := by
    rw [hc]; field_simp; ring
  nlinarith [mul_pos (by linarith : (0 : ℝ) < N) hw0]

/-- **Negative tilt lowers the critical bias.** For `-1 < e < 0` and `N ≥ 2` there is no size-`N`
interval equilibrium at any bias `b ≥ 1 / (2 N (N - 1))`. -/
theorem tilt_neg_no_equilibrium (hN : 2 ≤ N) (he1 : -1 < e) (he0 : e < 0)
    (hb : 1 / (2 * N * ((N : ℝ) - 1)) ≤ b) :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  rintro ⟨t, σ, y, ht, hσ, he⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 2 * (N : ℝ) * (N - 1) := by nlinarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h := tilt_neg_necessary he1 he0.le hb0.le ht hσ he
  have h1 : 1 ≤ 2 * b * N * ((N : ℝ) - 1) := by
    rw [div_le_iff₀ hpos] at hb; linarith
  have h2 : 0 < 8 * (-e) * N * ((N : ℝ) - 1) * ((N : ℝ) ^ 2 - N + 1) / (9 * (1 - e)) * b ^ 2 := by
    have hq : 0 < (N : ℝ) ^ 2 - N + 1 := by nlinarith
    have hN1 : 0 < (N : ℝ) - 1 := by linarith
    have hne : 0 < -e := by linarith
    have hK : 0 < 8 * (-e) * N * ((N : ℝ) - 1) * ((N : ℝ) ^ 2 - N + 1) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hne) (by linarith)) hN1) hq
    exact mul_pos (div_pos hK (by linarith)) (by positivity)
  linarith

/-- The uniform critical partition `P_j = j (j - 1) / (N (N - 1))` (first cell collapsed). -/
noncomputable def uniformCriticalCutoff (N : ℕ) (j : ℕ) : ℝ :=
  (j : ℝ) * (j - 1) / (N * ((N : ℝ) - 1))

/-- For `e ≥ 0`, `2 δ ≥ e / (3 (1 + e)) · w²` for a cell inside `[0,1]`. -/
theorem two_delta_ge (he0 : 0 ≤ e) (he2 : e < 1) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    e / (3 * (1 + e)) * (q - p) ^ 2 ≤ 2 * (e * (q - p) ^ 2 / (6 * tiltDen e p q)) := by
  have hD := tiltDen_pos (by linarith) he2 hp0 hp1 hq0 hq1
  have hDle := (tiltDen_le (e := e) hp0 hp1 hq0 hq1).1
  rw [abs_of_nonneg he0] at hDle
  rw [show 2 * (e * (q - p) ^ 2 / (6 * tiltDen e p q)) = e * (q - p) ^ 2 / (3 * tiltDen e p q) by
    ring, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg he0 (sq_nonneg _)) (by positivity) (by linarith)

/-- **Positive tilt raises the critical bias.** For `0 < e < 1` and `N ≥ 2`, a size-`N` interval
equilibrium exists at every bias `0 ≤ b < b₀ + 4 e b₀² / (3 (1 + e))`, `b₀ = 1/(2N(N-1))`; in
particular at the uniform critical bias `b₀`, where the uniform prior admits none. -/
theorem tilt_pos_exists (hN : 2 ≤ N) (he0 : 0 < e) (he2 : e < 1) (hb : 0 ≤ b)
    (hbb : b < 1 / (2 * N * ((N : ℝ) - 1)) +
      4 * e * (1 / (2 * N * ((N : ℝ) - 1))) ^ 2 / (3 * (1 + e))) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNN : 0 < (N : ℝ) * (N - 1) := by nlinarith
  set b₀ := 1 / (2 * N * ((N : ℝ) - 1)) with hb₀
  set P := uniformCriticalCutoff N
  have hPj : ∀ j, P j = 2 * b₀ * j * (j - 1) := fun j => by
    simp only [P, uniformCriticalCutoff, hb₀]; field_simp
  have hP01 : ∀ j ≤ N, 0 ≤ P j ∧ P j ≤ 1 := by
    intro j hj
    have hjr : (j : ℝ) ≤ N := by exact_mod_cast hj
    simp only [P, uniformCriticalCutoff]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    constructor
    · apply div_nonneg (by nlinarith) hNN.le
    · rw [div_le_one hNN]; nlinarith
  obtain ⟨t, σ, y, h1, h2, h3, -⟩ := tilt_exists_of_postfixed (by linarith) he2 (by omega) hb hbb P
    (by simp [P, uniformCriticalCutoff]) hP01 fun i hi => by
      have hi1 := hP01 i (by omega)
      have hi2 := hP01 (i + 1) (by omega)
      have hi3 := hP01 (i + 2) (by omega)
      have hD1 := tiltDen_pos (e := e) (by linarith) he2 hi1.1 hi1.2 hi2.1 hi2.2
      have hD2 := tiltDen_pos (e := e) (by linarith) he2 hi2.1 hi2.2 hi3.1 hi3.2
      rw [tiltCentroid_eq hD1.ne', tiltCentroid_eq hD2.ne']
      have hd1 : 0 ≤ e * (P (i + 1) - P i) ^ 2 / (6 * tiltDen e (P i) (P (i + 1))) :=
        div_nonneg (mul_nonneg he0.le (sq_nonneg _)) (by linarith)
      have hd2 := two_delta_ge he0.le he2 hi2.1 hi2.2 hi3.1 hi3.2
      have hw : P (i + 2) - P (i + 1) = 4 * b₀ * (i + 1) := by
        rw [hPj, hPj]; push_cast; ring
      have hw2 : (4 * b₀) ^ 2 ≤ (P (i + 2) - P (i + 1)) ^ 2 := by
        rw [hw]
        have : 0 ≤ b₀ := by rw [hb₀]; exact div_nonneg zero_le_one (by nlinarith)
        have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        nlinarith [mul_nonneg (mul_nonneg this this) hi0]
      have hcoef : 0 ≤ e / (3 * (1 + e)) := div_nonneg he0.le (by linarith)
      have hmid : P (i + 1) = ((P i + P (i + 1)) / 2 + (P (i + 1) + P (i + 2)) / 2) / 2 - b₀ := by
        rw [hPj, hPj, hPj]; push_cast; ring
      have key : 4 * e * b₀ ^ 2 / (3 * (1 + e)) ≤
          e / (3 * (1 + e)) * (P (i + 2) - P (i + 1)) ^ 2 / 4 := by
        rw [show 4 * e * b₀ ^ 2 / (3 * (1 + e)) = e / (3 * (1 + e)) * (4 * b₀) ^ 2 / 4 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw2 hcoef) (by norm_num)
      linarith
  exact ⟨t, σ, y, h1, h2, h3⟩

/-- **Exact two-cell threshold.** For `|e| < 1` and `b ≥ 0`, a two-cell interval equilibrium
exists under the tilted prior iff `b < 1/4 + e/12`, i.e. iff `2 b` is below the prior mean
`1/2 + e/6`. -/
theorem tilt_two_cells_iff (he1 : -1 < e) (he2 : e < 1) (hb : 0 ≤ b) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
      IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y) ↔
      b < 1 / 4 + e / 12 := by
  constructor
  · rintro ⟨t, σ, y, ht, hσ, he⟩
    have h := tilt_indifference_sum he1 he2 ht hσ he (i := 0) (by norm_num)
    unfold cellCentroid at h
    rw [ht.zero, show (0 : ℕ) + 1 = 1 by rfl, show 1 + 1 = 2 by rfl, ht.last] at h
    set a := t 1
    have ha0 : 0 < a := by have := ht.lt_succ 0 (by norm_num); rw [ht.zero] at this; exact this
    have ha1 : a < 1 := by have := ht.lt_succ 1 (by norm_num); rw [ht.last] at this; exact this
    have hD1 : 0 < 1 - e + e * a := by
      have := tiltDen_pos he1 he2 le_rfl zero_le_one ha0.le ha1.le; unfold tiltDen at this
      linarith
    have hD2 : 0 < 1 + e * a := by
      have := tiltDen_pos he1 he2 ha0.le ha1.le zero_le_one le_rfl; unfold tiltDen at this
      linarith
    have hD0 : tiltDen e 0 a = 1 - e + e * a := by unfold tiltDen; ring
    have hDa : tiltDen e a 1 = 1 + e * a := by unfold tiltDen; ring
    have e1 : tiltCentroid e 0 a = a / 2 + e * a ^ 2 / (6 * (1 - e + e * a)) := by
      rw [tiltCentroid_eq (hD0 ▸ hD1.ne'), hD0]; ring
    have e2 : tiltCentroid e a 1 = (a + 1) / 2 + e * (1 - a) ^ 2 / (6 * (1 + e * a)) := by
      rw [tiltCentroid_eq (hDa ▸ hD2.ne'), hDa]
    rw [e1, e2] at h
    -- the polynomial gap
    have hgap : e * a ^ 2 / (6 * (1 - e + e * a)) + e * (1 - a) ^ 2 / (6 * (1 + e * a)) <
        a + e / 6 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_lt_iff₀ (by positivity)]
      have hu : 0 < 1 - e := by linarith
      have hv : 0 < 1 + e := by linarith
      nlinarith [mul_pos ha0 (mul_pos hu hv), mul_pos (mul_pos ha0 ha0) (mul_pos hu hv),
        mul_pos ha0 (sub_pos.mpr ha1), mul_pos (mul_pos ha0 (sub_pos.mpr ha1)) hu,
        mul_pos (mul_pos ha0 (sub_pos.mpr ha1)) hv, mul_pos (mul_pos ha0 ha0) hu,
        mul_pos (mul_pos ha0 ha0) hv, mul_pos (mul_pos ha0 hu) hu, mul_pos (mul_pos ha0 hv) hv,
        mul_pos (mul_pos (mul_pos ha0 hu) hv) (sub_pos.mpr ha1)]
    linarith
  · intro hlt
    obtain ⟨t, σ, y, h1, h2, h3, -⟩ := tilt_exists_of_postfixed (N := 2) he1 he2 (by norm_num) hb
      hlt (fun j => if j < 2 then 0 else 1) (by simp)
      (fun j _ => by split_ifs <;> norm_num) fun i hi => by
        obtain rfl : i = 0 := by omega
        simp only [show (0 : ℕ) < 2 by norm_num, show (0 + 1 : ℕ) < 2 by norm_num,
          show ¬ ((0 + 2 : ℕ) < 2) by norm_num, ↓reduceIte]
        rw [tiltCentroid_self he1 he2 le_rfl zero_le_one]
        unfold tiltCentroid
        norm_num
        linarith
    exact ⟨t, σ, y, h1, h2, h3⟩

end CrawfordSobel
