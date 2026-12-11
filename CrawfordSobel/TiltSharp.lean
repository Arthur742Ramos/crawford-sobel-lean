module

public import CrawfordSobel.TiltThreshold
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Sharp first-order comparative statics of the critical bias

Write `n = N ≥ 2`, `b₀ = 1/(2n(n-1))` (uniform critical bias) and
`τ = 2(n² - n + 1)/(9 n (n - 1))`, so that `b₀ τ = (n² - n + 1)/(9 n² (n-1)²)`.

Four explicit nonasymptotic bounds on the set of biases supporting a size-`N` equilibrium
under the tilted prior `1 + e (2θ - 1)`:

* `tilt_pos_exists_sharp` (`0 < e ≤ 1/2`): existence for all `b < b₀ (1 + e τ (1 - 32e/27)²/(1+e))`;
* `tilt_pos_necessary_sharp` (`0 < e ≤ 1/(2N)`): every equilibrium has
  `b ≤ b₀ (1 + K (1 + 2 K n)²)`, `K = e τ / (1 - e)`;
* `tilt_neg_exists_sharp` (`-1/10 ≤ e < 0`): existence for all
  `b < b₀ (1 - |e| τ (1 + 2|e|)² / (1 - |e|))`;
* `tilt_neg_necessary` (previous file) for `e < 0`.

All four agree to first order, which yields `tiltCriticalBias_hasDerivAt`:
`d/de tiltCriticalBias N e |_{e=0} = (N² - N + 1) / (9 N² (N - 1)²)`.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory Set Filter Topology

variable {N : ℕ} {t : ℕ → ℝ} {b e : ℝ}

/-- Offset of the centroid of `[p,q]` from the midpoint. -/
noncomputable def tiltDelta (e p q : ℝ) : ℝ := e * (q - p) ^ 2 / (6 * tiltDen e p q)

/-- Existence from a candidate profile with explicit second differences. -/
theorem tilt_exists_of_candidate {β : ℝ} (he1 : -1 < e) (he2 : e < 1) (hN : 1 ≤ N) (hb : 0 ≤ b)
    (hbb : b < β) (P : ℕ → ℝ) (hP0 : P 0 = 0) (hP01 : ∀ j ≤ N, 0 ≤ P j ∧ P j ≤ 1)
    (hpost : ∀ i, i + 1 < N →
      β ≤ ((P (i + 2) - P (i + 1)) - (P (i + 1) - P i)) / 4 +
        (tiltDelta e (P i) (P (i + 1)) + tiltDelta e (P (i + 1)) (P (i + 2))) / 2) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  obtain ⟨t, σ, y, h1, h2, h3, -⟩ := tilt_exists_of_postfixed he1 he2 hN hb hbb P hP0 hP01
    fun i hi => by
      have hi1 := hP01 i (by omega)
      have hi2 := hP01 (i + 1) (by omega)
      have hi3 := hP01 (i + 2) (by omega)
      have hD1 := tiltDen_pos he1 he2 hi1.1 hi1.2 hi2.1 hi2.2
      have hD2 := tiltDen_pos he1 he2 hi2.1 hi2.2 hi3.1 hi3.2
      rw [tiltCentroid_eq hD1.ne', tiltCentroid_eq hD2.ne']
      have := hpost i hi
      unfold tiltDelta at this
      linarith
  exact ⟨t, σ, y, h1, h2, h3⟩

/-- `2 j² + 1 ≤ 2 n²` for `j + 1 ≤ N`. -/
theorem two_sq_add_one_le {j : ℕ} (hj : j + 1 ≤ N) : 2 * (j : ℝ) ^ 2 + 1 ≤ 2 * (N : ℝ) ^ 2 := by
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- `τ_N ≤ 1/3` for `N ≥ 2`. -/
theorem tau_le (hN : (2 : ℝ) ≤ N) :
    2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1)) ≤ 1 / 3 := by
  have h : 0 < 9 * (N : ℝ) * (N - 1) := by nlinarith
  rw [div_le_iff₀ h]; nlinarith

theorem tau_pos (hN : (2 : ℝ) ≤ N) : 0 < 2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1)) := by
  have h : 0 < 9 * (N : ℝ) * (N - 1) := by nlinarith
  exact div_pos (by nlinarith) h

/-- Candidate cutoffs `2 β j (j-1) + γ j (j-1)(j² - j + 1)/6`. -/
noncomputable def candCut (β γ : ℝ) (j : ℕ) : ℝ :=
  2 * β * j * ((j : ℝ) - 1) + γ * ((j : ℝ) * (j - 1) * (j ^ 2 - j + 1) / 6)

/-- Candidate widths `4 β j + γ j (2 j² + 1)/3`. -/
noncomputable def candWidth (β γ : ℝ) (j : ℕ) : ℝ := 4 * β * j + γ * ((j : ℝ) * (2 * j ^ 2 + 1) / 3)

theorem candCut_succ (β γ : ℝ) (j : ℕ) : candCut β γ (j + 1) - candCut β γ j = candWidth β γ j := by
  unfold candCut candWidth; push_cast; ring

theorem candCut_zero (β γ : ℝ) : candCut β γ 0 = 0 := by simp [candCut]

theorem candWidth_diff (β γ : ℝ) (i : ℕ) :
    candWidth β γ (i + 1) - candWidth β γ i = 4 * β + γ * ((i : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2) := by
  unfold candWidth; push_cast; ring

/-- Nonnegative widths make the candidate profile lie in `[0, P_N]`. -/
theorem candCut_mem {β γ : ℝ} (hu : ∀ j : ℕ, j + 1 ≤ N → 0 ≤ candWidth β γ j) :
    ∀ j, j ≤ N → 0 ≤ candCut β γ j ∧ candCut β γ j ≤ candCut β γ N := by
  have h0 : ∀ j, j ≤ N → 0 ≤ candCut β γ j := by
    intro j; induction j with
    | zero => intro _; simp [candCut_zero]
    | succ j ih =>
      intro hj; have := candCut_succ β γ j; have := hu j hj; have := ih (by omega); linarith
  have h1 : ∀ k, ∀ j, j + k = N → candCut β γ j ≤ candCut β γ N := by
    intro k; induction k with
    | zero => intro j hj; rw [show j = N by omega]
    | succ k ih =>
      intro j hj; have := candCut_succ β γ j; have := hu j (by omega)
      have := ih (j + 1) (by omega); linarith
  exact fun j hj => ⟨h0 j hj, h1 (N - j) j (by omega)⟩

/-- Existence from the positive-tilt candidate (abstract parameters). -/
theorem tilt_exists_of_pos_profile {β γ ρ : ℝ} (he0 : 0 < e) (he2 : e < 1) (hN : 2 ≤ N)
    (hb : 0 ≤ b) (hbb : b < β) (hβ : 0 < β) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : γ * (3 * (1 + e)) = 16 * e * β ^ 2 * (1 - ρ) ^ 2)
    (hcap : γ * (2 * (N : ℝ) ^ 2) ≤ 12 * β * ρ) (hend : candCut β (-γ) N ≤ 1) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  have hu_ge : ∀ j : ℕ, j + 1 ≤ N → 4 * β * j * (1 - ρ) ≤ candWidth β (-γ) j := by
    intro j hj
    have h2 := two_sq_add_one_le hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : γ * (2 * j ^ 2 + 1) ≤ 12 * β * ρ :=
      (mul_le_mul_of_nonneg_left h2 hγ0).trans hcap
    unfold candWidth
    nlinarith [mul_le_mul_of_nonneg_left this hj0]
  have hρ' : 0 ≤ 1 - ρ := by linarith
  have hu0 : ∀ j : ℕ, j + 1 ≤ N → 0 ≤ candWidth β (-γ) j := fun j hj =>
    le_trans (by positivity) (hu_ge j hj)
  have hmem := candCut_mem hu0
  refine tilt_exists_of_candidate (β := β) (by linarith) he2 (by omega) hb hbb (candCut β (-γ))
    (candCut_zero _ _) (fun j hj => ⟨(hmem j hj).1, (hmem j hj).2.trans hend⟩) fun i hi => ?_
  have hδ : ∀ j : ℕ, j + 1 ≤ N →
      γ * (j : ℝ) ^ 2 / 2 ≤ tiltDelta e (candCut β (-γ) j) (candCut β (-γ) (j + 1)) := by
    intro j hj
    have hj1 := hmem j (by omega)
    have hj2 := hmem (j + 1) hj
    have h2d := two_delta_ge he0.le he2 hj1.1 (hj1.2.trans hend) hj2.1 (hj2.2.trans hend)
    rw [candCut_succ] at h2d
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hρ' : 0 ≤ 1 - ρ := by linarith
    have hl0 : 0 ≤ 4 * β * j * (1 - ρ) := by positivity
    have hsq := pow_le_pow_left₀ hl0 (hu_ge j hj) 2
    have hcoef : 0 ≤ e / (3 * (1 + e)) := div_nonneg he0.le (by linarith)
    have : γ * (j : ℝ) ^ 2 = e / (3 * (1 + e)) * (4 * β * j * (1 - ρ)) ^ 2 := by
      field_simp; linear_combination (j : ℝ) ^ 2 * hγ
    unfold tiltDelta
    rw [candCut_succ]
    linarith [mul_le_mul_of_nonneg_left hsq hcoef]
  have h1 := hδ i (by omega)
  have h2 := hδ (i + 1) (by omega)
  rw [show i + 2 = i + 1 + 1 by ring, candCut_succ, candCut_succ, candWidth_diff]
  push_cast at h2
  nlinarith


/-- `(16/3) b₀² S_N = τ`: the key identity linking the candidate's end point to `τ`. -/
theorem end_identity {n β lam : ℝ} (hn : 2 ≤ n) (hβ : β = 1 / (2 * n * (n - 1)) * (1 + lam)) :
    16 * β ^ 2 * (n * (n - 1) * (n ^ 2 - n + 1) / 6) / 3 =
      2 * (n ^ 2 - n + 1) / (9 * n * (n - 1)) * (1 + lam) ^ 2 := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  subst hβ; field_simp; ring

/-- **Sharp existence bound under a positive tilt.** For `0 < e ≤ 1/2` and `N ≥ 2`, a size-`N`
equilibrium exists at every `0 ≤ b < b₀ (1 + e τ (1 - 32 e / 27)² / (1 + e))`. -/
theorem tilt_pos_exists_sharp (hN : 2 ≤ N) (he0 : 0 < e) (he : e ≤ 1 / 2) (hb : 0 ≤ b)
    (hbb : b < 1 / (2 * N * ((N : ℝ) - 1)) *
      (1 + e * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) *
        (1 - 32 * e / 27) ^ 2 / (1 + e))) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ1 := tau_le hn
  have hτ0 := tau_pos hn
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = N := ⟨_, rfl⟩
  rw [← hn_def] at hbb hn hτ1 hτ0
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 2 * (n ^ 2 - n + 1) / (9 * n * (n - 1)) := ⟨_, rfl⟩
  rw [← hτ] at hbb hτ1 hτ0
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = e * τ * (1 - 32 * e / 27) ^ 2 / (1 + e) := ⟨_, rfl⟩
  rw [← hlam] at hbb
  have hρb : 0 ≤ 1 - 32 * e / 27 := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 / 6 := by
    rw [hlam, div_le_iff₀ (by linarith)]
    have : (1 - 32 * e / 27) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg he0.le hτ0.le)]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (2 * n * (n - 1)) * (1 + lam) := ⟨_, rfl⟩
  rw [← hβ] at hbb
  have hnn : 0 < 2 * n * (n - 1) := by nlinarith
  have hβ0 : 0 < β := by rw [hβ]; exact mul_pos (div_pos one_pos hnn) (by linarith)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 8 * e * β * n ^ 2 / 9 := ⟨_, rfl⟩
  have hρρb : ρ ≤ 32 * e / 27 := by
    have h9 : ρ * (9 * (n - 1)) = 4 * e * (1 + lam) * n := by
      rw [hρ, hβ]; field_simp [(by linarith : n - 1 ≠ 0), (by linarith : n ≠ 0)]; ring
    have h9p : 0 < 9 * (n - 1) := by linarith
    have : ρ = 4 * e * (1 + lam) * n / (9 * (n - 1)) := by rw [eq_div_iff h9p.ne']; exact h9
    rw [this, div_le_iff₀ h9p]
    have hl6 : 0 ≤ 1 / 6 - lam := by linarith
    nlinarith [mul_nonneg he0.le (by linarith : (0 : ℝ) ≤ n - 2),
      mul_nonneg (mul_nonneg he0.le hl6) (by linarith : (0 : ℝ) ≤ n)]
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 16 * e * β ^ 2 * (1 - ρ) ^ 2 / (3 * (1 + e)) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hγe : γ * (3 * (1 + e)) = 16 * e * β ^ 2 * (1 - ρ) ^ 2 := by
    rw [hγ]; field_simp
  have hγle : γ ≤ 16 * e * β ^ 2 / 3 := by
    have h1 : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
    have h16 : 0 ≤ 16 * e * β ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h16, mul_nonneg h16 he0.le]
  have hcap : γ * (2 * n ^ 2) ≤ 12 * β * ρ := by
    rw [hρ]; nlinarith [mul_le_mul_of_nonneg_right hγle (by positivity : (0 : ℝ) ≤ 2 * n ^ 2)]
  have hend : candCut β (-γ) N ≤ 1 := by
    unfold candCut
    rw [← hn_def]
    have hid := end_identity hn hβ
    rw [← hτ] at hid
    have h2 : 2 * β * n * (n - 1) = 1 + lam := by
      rw [hβ]; field_simp [(by linarith : n - 1 ≠ 0), (by linarith : n ≠ 0)]
    have hγS : γ * (n * (n - 1) * (n ^ 2 - n + 1) / 6) * (1 + e) =
        e * (1 - ρ) ^ 2 * (τ * (1 + lam) ^ 2) := by
      rw [← hid]; linear_combination (n * (n - 1) * (n ^ 2 - n + 1) / 6 / 3) * hγe
    have hl : lam * (1 + e) ≤ e * (1 - ρ) ^ 2 * (τ * (1 + lam) ^ 2) := by
      have hlam' : lam * (1 + e) = e * τ * (1 - 32 * e / 27) ^ 2 := by
        rw [hlam, div_mul_cancel₀ _ (by linarith)]
      rw [hlam']
      have h1 : (1 - 32 * e / 27) ^ 2 ≤ (1 - ρ) ^ 2 := pow_le_pow_left₀ hρb (by linarith) 2
      have h2 : (1 - ρ) ^ 2 ≤ (1 - ρ) ^ 2 * (1 + lam) ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))
      exact (mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg he0.le hτ0.le)).trans_eq
        (by ring)
    have hS : lam ≤ γ * (n * (n - 1) * (n ^ 2 - n + 1) / 6) := by
      have h1e : 0 < 1 + e := by linarith
      exact le_of_mul_le_mul_right (hl.trans_eq hγS.symm) h1e
    have : 2 * β * n * (n - 1) + -γ * (n * (n - 1) * (n ^ 2 - n + 1) / 6) =
        (1 + lam) - γ * (n * (n - 1) * (n ^ 2 - n + 1) / 6) := by rw [h2]; ring
    rw [this]; linarith
  exact tilt_exists_of_pos_profile he0 (by linarith) hN hb hbb hβ0 hρ1 hγ0 hγe
    (hn_def ▸ hcap) hend

/-- For `-1 < e ≤ 0`, `-2 δ ≤ (-e) / (3 (1 + e)) · w²` for a cell inside `[0,1]`. -/
theorem neg_two_delta_le (he1 : -1 < e) (he0 : e ≤ 0) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    -2 * (e * (q - p) ^ 2 / (6 * tiltDen e p q)) ≤ (-e) / (3 * (1 + e)) * (q - p) ^ 2 := by
  have hD := tiltDen_pos he1 (by linarith) hp0 hp1 hq0 hq1
  have hDle := (tiltDen_le (e := e) hp0 hp1 hq0 hq1).2
  rw [abs_of_nonpos he0] at hDle
  rw [show -2 * (e * (q - p) ^ 2 / (6 * tiltDen e p q)) = (-e) * (q - p) ^ 2 / (3 * tiltDen e p q)
    by ring, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    (by linarith)

/-- Existence from the negative-tilt candidate (abstract parameters). -/
theorem tilt_exists_of_neg_profile {β γ ρ : ℝ} (he1 : -1 < e) (he0 : e < 0) (hN : 2 ≤ N)
    (hb : 0 ≤ b) (hbb : b < β) (hβ : 0 < β) (hγ0 : 0 ≤ γ)
    (hγ : γ * (3 * (1 + e)) = 16 * (-e) * β ^ 2 * (1 + ρ) ^ 2)
    (hcap : γ * (2 * (N : ℝ) ^ 2) ≤ 12 * β * ρ) (hend : candCut β γ N ≤ 1) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  have hu_le : ∀ j : ℕ, j + 1 ≤ N → candWidth β γ j ≤ 4 * β * j * (1 + ρ) := by
    intro j hj
    have h2 := two_sq_add_one_le hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : γ * (2 * j ^ 2 + 1) ≤ 12 * β * ρ :=
      (mul_le_mul_of_nonneg_left h2 hγ0).trans hcap
    unfold candWidth
    nlinarith [mul_le_mul_of_nonneg_left this hj0]
  have hu0 : ∀ j : ℕ, j + 1 ≤ N → 0 ≤ candWidth β γ j := fun j _ => by
    unfold candWidth; have := Nat.cast_nonneg (α := ℝ) j; positivity
  have hmem := candCut_mem hu0
  refine tilt_exists_of_candidate (β := β) he1 (by linarith) (by omega) hb hbb (candCut β γ)
    (candCut_zero _ _) (fun j hj => ⟨(hmem j hj).1, (hmem j hj).2.trans hend⟩) fun i hi => ?_
  have hδ : ∀ j : ℕ, j + 1 ≤ N →
      -(γ * (j : ℝ) ^ 2 / 2) ≤ tiltDelta e (candCut β γ j) (candCut β γ (j + 1)) := by
    intro j hj
    have hj1 := hmem j (by omega)
    have hj2 := hmem (j + 1) hj
    have h2d := neg_two_delta_le he1 he0.le hj1.1 (hj1.2.trans hend) hj2.1 (hj2.2.trans hend)
    rw [candCut_succ] at h2d
    have hsq := pow_le_pow_left₀ (hu0 j hj) (hu_le j hj) 2
    have hcoef : 0 ≤ (-e) / (3 * (1 + e)) := div_nonneg (by linarith) (by linarith)
    have : γ * (j : ℝ) ^ 2 = (-e) / (3 * (1 + e)) * (4 * β * j * (1 + ρ)) ^ 2 := by
      have : (1 + e) ≠ 0 := by linarith
      field_simp; linear_combination (j : ℝ) ^ 2 * hγ
    unfold tiltDelta
    rw [candCut_succ]
    linarith [mul_le_mul_of_nonneg_left hsq hcoef]
  have h1 := hδ i (by omega)
  have h2 := hδ (i + 1) (by omega)
  rw [show i + 2 = i + 1 + 1 by ring, candCut_succ, candCut_succ, candWidth_diff]
  push_cast at h2
  nlinarith

/-- **Sharp existence bound under a negative tilt.** For `-1/10 ≤ e < 0` and `N ≥ 2`, a size-`N`
equilibrium exists at every `0 ≤ b < b₀ (1 - |e| τ (1 + 2|e|)² / (1 - |e|))`. -/
theorem tilt_neg_exists_sharp (hN : 2 ≤ N) (he1 : -1 / 10 ≤ e) (he0 : e < 0) (hb : 0 ≤ b)
    (hbb : b < 1 / (2 * N * ((N : ℝ) - 1)) *
      (1 - (-e) * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) *
        (1 + 2 * (-e)) ^ 2 / (1 + e))) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ1 := tau_le hn
  have hτ0 := tau_pos hn
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = N := ⟨_, rfl⟩
  rw [← hn_def] at hbb hn hτ1 hτ0
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 2 * (n ^ 2 - n + 1) / (9 * n * (n - 1)) := ⟨_, rfl⟩
  rw [← hτ] at hbb hτ1 hτ0
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = -e := ⟨_, rfl⟩
  have he' : e = -ε := by linarith
  rw [← hε] at hbb
  subst he'
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 / 10 := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ε * τ * (1 + 2 * ε) ^ 2 / (1 + -ε) := ⟨_, rfl⟩
  rw [← hlam] at hbb
  have h1e : 0 < 1 + -ε := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 / 2 := by
    rw [hlam, div_le_iff₀ h1e]
    have : (1 + 2 * ε) ^ 2 ≤ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hε0.le hτ0.le)]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (2 * n * (n - 1)) * (1 - lam) := ⟨_, rfl⟩
  rw [← hβ] at hbb
  have hnn : 0 < 2 * n * (n - 1) := by nlinarith
  have hβ0 : 0 < β := by rw [hβ]; exact mul_pos (div_pos one_pos hnn) (by linarith)
  have hβn2 : β * n ^ 2 ≤ 1 := by
    have : β ≤ 1 / (2 * n * (n - 1)) := by
      rw [hβ]; exact mul_le_of_le_one_right (div_pos one_pos hnn).le (by linarith)
    have h' : 1 / (2 * n * (n - 1)) * n ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hnn]; nlinarith
    exact (mul_le_mul_of_nonneg_right this (sq_nonneg n)).trans h'
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 16 * ε * β ^ 2 * (1 + 2 * ε) ^ 2 / (3 * (1 + -ε)) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hγe : γ * (3 * (1 + -ε)) = 16 * (- -ε) * β ^ 2 * (1 + 2 * ε) ^ 2 := by
    rw [hγ, neg_neg]; field_simp
  have hcap : γ * (2 * n ^ 2) ≤ 12 * β * (2 * ε) := by
    -- 32 ε β² (1+2ε)² n² ≤ 72 β ε (1 - ε)
    have h1 : γ * (2 * n ^ 2) * (3 * (1 + -ε)) = 32 * ε * β * (1 + 2 * ε) ^ 2 * (β * n ^ 2) := by
      rw [show γ * (2 * n ^ 2) * (3 * (1 + -ε)) = γ * (3 * (1 + -ε)) * (2 * n ^ 2) by ring, hγe]
      ring
    have h2 : (1 + 2 * ε) ^ 2 * (β * n ^ 2) ≤ 2 := by
      have : (1 + 2 * ε) ^ 2 ≤ 2 := by nlinarith
      nlinarith [mul_le_mul this hβn2 (by positivity) (by norm_num)]
    have h3 : γ * (2 * n ^ 2) * (3 * (1 + -ε)) ≤ 12 * β * (2 * ε) * (3 * (1 + -ε)) := by
      rw [h1]
      have hk : 0 ≤ 32 * ε * β := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h2 hk]
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hend : candCut β γ N ≤ 1 := by
    unfold candCut
    rw [← hn_def]
    have hid := end_identity (β := β) (lam := -lam) hn (by rw [hβ]; ring)
    rw [← hτ] at hid
    have h2 : 2 * β * n * (n - 1) = 1 - lam := by
      rw [hβ]; field_simp [(by linarith : n - 1 ≠ 0), (by linarith : n ≠ 0)]
    have hγS : γ * (n * (n - 1) * (n ^ 2 - n + 1) / 6) * (1 + -ε) =
        ε * (1 + 2 * ε) ^ 2 * (τ * (1 + -lam) ^ 2) := by
      rw [← hid]; linear_combination (n * (n - 1) * (n ^ 2 - n + 1) / 6 / 3) * hγe
    have hl : ε * (1 + 2 * ε) ^ 2 * (τ * (1 + -lam) ^ 2) ≤ lam * (1 + -ε) := by
      have hlam' : lam * (1 + -ε) = ε * τ * (1 + 2 * ε) ^ 2 := by
        rw [hlam, div_mul_cancel₀ _ h1e.ne']
      rw [hlam']
      have h1 : (1 + -lam) ^ 2 ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ ε * (1 + 2 * ε) ^ 2 * τ)
      linarith
    have hS : γ * (n * (n - 1) * (n ^ 2 - n + 1) / 6) ≤ lam :=
      le_of_mul_le_mul_right (hγS.trans_le hl) h1e
    linarith
  exact tilt_exists_of_neg_profile (ρ := 2 * ε) (by linarith) (by linarith) hN hb hbb hβ0
    hγ0 (by rw [hγe]) (hn_def ▸ hcap) hend

/-- For `0 ≤ e < 1`, `0 ≤ δ_j` and `2 δ_j ≤ e / (3 (1 - e)) · w_j²` in a partition. -/
theorem cellDelta_bounds_pos (he0 : 0 ≤ e) (he2 : e < 1) (ht : IsCutoffs N t) {j : ℕ}
    (hj : j < N) :
    0 ≤ cellDelta e t j ∧ 2 * cellDelta e t j ≤ e / (3 * (1 - e)) * (t (j + 1) - t j) ^ 2 := by
  have hD := tiltDen_pos (e := e) (by linarith) he2 (ht.nonneg hj.le) (ht.le_one (by omega))
    (ht.nonneg (by omega)) (ht.le_one hj)
  have hDle := (cell_den_bounds (e := e) ht hj).2
  rw [abs_of_nonneg he0] at hDle
  unfold cellDelta
  refine ⟨div_nonneg (mul_nonneg he0 (sq_nonneg _)) (by linarith), ?_⟩
  rw [show 2 * (e * (t (j + 1) - t j) ^ 2 / (6 * tiltDen e (t j) (t (j + 1)))) =
      e * (t (j + 1) - t j) ^ 2 / (3 * tiltDen e (t j) (t (j + 1))) by ring, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg he0 (sq_nonneg _)) (by linarith) (by linarith)

/-- Solving the quadratic necessary inequality `B - K B² ≤ 1` with the a priori bound `B ≤ n`. -/
theorem pos_upper_of_main {n b e : ℝ} (hn : 2 ≤ n) (he0 : 0 < e) (he : e * (2 * n) ≤ 1)
    (hb : 0 ≤ b) (hbn : 2 * b * (n - 1) ≤ 1)
    (hmain : 2 * b * n * (n - 1) -
      e / (3 * (1 - e)) * (16 * b ^ 2 * (n * (n - 1) * (n ^ 2 - n + 1) / 6)) ≤ 1) :
    b ≤ 1 / (2 * n * (n - 1)) *
      (1 + e * (2 * (n ^ 2 - n + 1) / (9 * n * (n - 1))) / (1 - e) *
        (1 + 2 * (e * (2 * (n ^ 2 - n + 1) / (9 * n * (n - 1))) / (1 - e)) * n) ^ 2) := by
  have he1 : e ≤ 1 / 4 := by nlinarith
  have hτ1 : 2 * (n ^ 2 - n + 1) / (9 * n * (n - 1)) ≤ 1 / 3 := by
    have h : 0 < 9 * n * (n - 1) := by nlinarith
    rw [div_le_iff₀ h]; nlinarith
  have hτ0 : 0 < 2 * (n ^ 2 - n + 1) / (9 * n * (n - 1)) := by
    have h : 0 < 9 * n * (n - 1) := by nlinarith
    exact div_pos (by nlinarith) h
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 2 * (n ^ 2 - n + 1) / (9 * n * (n - 1)) := ⟨_, rfl⟩
  rw [← hτ] at hτ1 hτ0 ⊢
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = e * τ / (1 - e) := ⟨_, rfl⟩
  rw [← hK]
  have hnn : 0 < 2 * n * (n - 1) := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * b * n * (n - 1) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; have : 0 ≤ n - 1 := by linarith
                         positivity
  have hBn : B ≤ n := by rw [hB]; nlinarith
  have hKB : e / (3 * (1 - e)) * (16 * b ^ 2 * (n * (n - 1) * (n ^ 2 - n + 1) / 6)) =
      K * B ^ 2 := by
    rw [hK, hB, hτ]; field_simp [(by linarith : n - 1 ≠ 0), (by linarith : n ≠ 0),
      (by linarith : (1 : ℝ) - e ≠ 0)]; ring
  rw [hKB, ← hB] at hmain
  have hK0 : 0 ≤ K := by rw [hK]; exact div_nonneg (by positivity) (by linarith)
  have hKn : K * n ≤ 1 / 2 := by
    rw [hK, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hτ1 (by positivity : (0 : ℝ) ≤ e * n)]
  have h1 : B - 1 ≤ K * n * B := by
    have := mul_le_mul_of_nonneg_left hBn (mul_nonneg hK0 hB0)
    nlinarith
  have hKn0 : 0 ≤ K * n := mul_nonneg hK0 (by linarith)
  have hx1 : B - 1 ≤ 2 * (K * n) := by
    rcases le_or_gt B 1 with h | h
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (by linarith : (0 : ℝ) ≤ 1 / 2 - K * n)]
  have hBsq : B ^ 2 ≤ (1 + 2 * K * n) ^ 2 := pow_le_pow_left₀ hB0 (by linarith) 2
  have hfinal : B ≤ 1 + K * (1 + 2 * K * n) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hBsq hK0]
  rw [hB] at hfinal
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hnn]
  nlinarith

/-- **Sharp necessary bound under a positive tilt.** For `N ≥ 2` and `0 < e ≤ 1/(2N)`, every
size-`N` equilibrium has `b ≤ b₀ (1 + K (1 + 2 K N)²)` with `K = e τ / (1 - e)`. -/
theorem tilt_pos_necessary_sharp {σ : ℝ → Fin N} {y : Fin N → ℝ} (hN : 2 ≤ N) (he0 : 0 < e)
    (he : e ≤ 1 / (2 * N)) (hb : 0 ≤ b) (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (heq : IsTiltEquilibrium e b σ y) :
    b ≤ 1 / (2 * N * ((N : ℝ) - 1)) *
      (1 + e * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) / (1 - e) *
        (1 + 2 * (e * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) / (1 - e)) * N) ^ 2) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he2 : e ≤ 1 / 4 := he.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have he1 : e < 1 := by linarith
  have hprior := tilt_bias_lt_of_equilibrium (by linarith) he1 ht hσ heq
  set c := e / (3 * (1 - e)) with hc
  have hc0 : 0 ≤ c := div_nonneg he0.le (by linarith)
  set w0 := t 1 - t 0 with hw0
  have hw0p : 0 < w0 := by have := ht.lt_succ 0 (by omega); simp only [hw0]; linarith
  have hw01 : w0 ≤ 1 := by
    have := ht.le_one (j := 1) (by omega); have := ht.zero; simp only [hw0]; linarith
  -- (a) upper bound on widths
  have hup : ∀ j, j < N → t (j + 1) - t j ≤ w0 + 4 * b * j := by
    intro j; induction j with
    | zero => intro _; simp [hw0]
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have hrec := tilt_width_recurrence (by linarith) he1 ht hσ heq (i := j) (by omega)
      have := (cellDelta_bounds_pos he0.le he1 ht (j := j) (by omega)).1
      have := (cellDelta_bounds_pos he0.le he1 ht (j := j + 1) hj).1
      push_cast; rw [show j + 1 + 1 = j + 2 by ring]; linarith
  -- (b) lower bound on widths
  have hlow : ∀ j, j < N → w0 + 4 * b * j -
      c * (2 * j * w0 ^ 2 + 8 * b * w0 * j ^ 2 + 16 * b ^ 2 * ((j : ℝ) * (2 * j ^ 2 + 1) / 3))
      ≤ t (j + 1) - t j := by
    intro j; induction j with
    | zero => intro _; simp [hw0]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hrec := tilt_width_recurrence (by linarith) he1 ht hσ heq (i := j) (by omega)
      have hd1 := (cellDelta_bounds_pos he0.le he1 ht (j := j) (by omega)).2
      have hd2 := (cellDelta_bounds_pos he0.le he1 ht (j := j + 1) hj).2
      rw [show j + 1 + 1 = j + 2 by ring] at hd2
      have hu1 := hup j (by omega)
      have hu2 := hup (j + 1) hj
      rw [show j + 1 + 1 = j + 2 by ring] at hu2
      have hp1 : 0 ≤ t (j + 1) - t j := by have := ht.lt_succ j (by omega); linarith
      have hp2 : 0 ≤ t (j + 2) - t (j + 1) := by have := ht.lt_succ (j + 1) hj; linarith
      have hs1 := pow_le_pow_left₀ hp1 hu1 2
      have hs2 := pow_le_pow_left₀ hp2 hu2 2
      push_cast at hs2 ⊢
      rw [show j + 1 + 1 = j + 2 by ring]
      nlinarith [mul_le_mul_of_nonneg_left hs1 hc0, mul_le_mul_of_nonneg_left hs2 hc0]
  -- (c) cutoffs
  have hT : ∀ j, j ≤ N → (j : ℝ) * w0 + 2 * b * j * (j - 1) -
      c * (w0 ^ 2 * j * (j - 1) + 4 / 3 * b * w0 * j * (j - 1) * (2 * j - 1) +
        16 * b ^ 2 * ((j : ℝ) * (j - 1) * (j ^ 2 - j + 1) / 6)) ≤ t j := by
    intro j; induction j with
    | zero => intro _; simp [ht.zero]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hlow j (by omega)
      push_cast
      nlinarith
  have hfin := hT N le_rfl
  rw [ht.last] at hfin
  obtain ⟨n, hn_def⟩ : ∃ n : ℝ, n = N := ⟨_, rfl⟩
  rw [← hn_def] at hfin hn hprior he ⊢
  -- (e) absorb the `w0` terms
  have hbn : 2 * b * (n - 1) ≤ 1 := hprior.le
  have hcn : c * (7 * n - 5) ≤ 3 := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : e * (2 * n) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at he
    nlinarith
  have habs : c * (w0 ^ 2 * n * (n - 1) + 4 / 3 * b * w0 * n * (n - 1) * (2 * n - 1)) ≤ n * w0 := by
    have h1 : w0 ^ 2 * n * (n - 1) ≤ w0 * n * (n - 1) := by
      have : 0 ≤ n * (n - 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hw01 (mul_nonneg hw0p.le this)]
    have h2 : 4 / 3 * b * w0 * n * (n - 1) * (2 * n - 1) ≤ 2 / 3 * w0 * n * (2 * n - 1) := by
      have : 0 ≤ w0 * n * (2 * n - 1) := by
        have : 0 ≤ 2 * n - 1 := by linarith
        positivity
      nlinarith [mul_le_mul_of_nonneg_right hbn this]
    have h3 : c * (w0 * n * (n - 1) + 2 / 3 * w0 * n * (2 * n - 1)) ≤ n * w0 := by
      have : c * (w0 * n * (n - 1) + 2 / 3 * w0 * n * (2 * n - 1)) =
          (c * (7 * n - 5)) * (w0 * n) / 3 := by ring
      rw [this]
      have : 0 ≤ w0 * n := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hcn this]
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0).trans h3
  have hmain : 2 * b * n * (n - 1) - c * (16 * b ^ 2 * (n * (n - 1) * (n ^ 2 - n + 1) / 6)) ≤ 1 := by
    have hsplit : c * (w0 ^ 2 * n * (n - 1) + 4 / 3 * b * w0 * n * (n - 1) * (2 * n - 1) +
        16 * b ^ 2 * (n * (n - 1) * (n ^ 2 - n + 1) / 6)) =
        c * (w0 ^ 2 * n * (n - 1) + 4 / 3 * b * w0 * n * (n - 1) * (2 * n - 1)) +
          c * (16 * b ^ 2 * (n * (n - 1) * (n ^ 2 - n + 1) / 6)) := by ring
    linarith
  exact pos_upper_of_main hn he0 (by rwa [le_div_iff₀ (by linarith)] at he) hb hbn hmain

end CrawfordSobel
