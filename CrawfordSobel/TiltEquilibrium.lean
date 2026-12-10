module

public import CrawfordSobel.TiltPosterior
public import CrawfordSobel.Equilibrium

/-!
# Interval equilibria under the tilted prior

* `tilt_cutoff_indifference`: global sender obedience forces indifference at every interior
  cutoff (the same limit argument as in the uniform case).
* `tilt_eq_centroid`: receiver optimality forces the cell centroids.
* `sender_optimal_of_indifference`: conversely, any *monotone* action profile satisfying the
  indifference identities `c i + c (i+1) = 2 (t (i+1) + b)` deters every deviation of every type.
* `tilt_isEquilibrium_iff`: characterisation for `|e| < 1`.
* `tilt_width_recurrence`: the exact boundary recurrence
  `w_{i+1} - w_i = 4 b - 2 (δ_i + δ_{i+1})`, `δ_j = e w_j² / (6 D_j)`.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory Set

variable {N : ℕ} {t : ℕ → ℝ} {b e : ℝ}

/-- Centroid of cell `j` for the cutoffs `t`. -/
noncomputable def cellCentroid (e : ℝ) (t : ℕ → ℝ) (j : ℕ) : ℝ := tiltCentroid e (t j) (t (j + 1))

/-- Offset of the centroid of cell `j` from its midpoint. -/
noncomputable def cellDelta (e : ℝ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  e * (t (j + 1) - t j) ^ 2 / (6 * tiltDen e (t j) (t (j + 1)))

theorem cellCentroid_eq (he1 : -1 < e) (he2 : e < 1) (ht : IsCutoffs N t) {j : ℕ} (hj : j < N) :
    cellCentroid e t j = (t j + t (j + 1)) / 2 + cellDelta e t j :=
  tiltCentroid_eq (tiltDen_pos he1 he2 (ht.nonneg hj.le) (ht.le_one (by omega))
    (ht.nonneg (by omega)) (ht.le_one hj)).ne'

theorem cellCentroid_mem_Ioo (he1 : -1 < e) (he2 : e < 1) (ht : IsCutoffs N t) {j : ℕ}
    (hj : j < N) : t j < cellCentroid e t j ∧ cellCentroid e t j < t (j + 1) :=
  tiltCentroid_mem_Ioo he1 he2 (ht.nonneg hj.le) (ht.le_one hj) (ht.lt_succ j hj)

theorem cellCentroid_mono (he1 : -1 < e) (he2 : e < 1) (ht : IsCutoffs N t) {i k : ℕ}
    (hik : i ≤ k) (hk : k < N) : cellCentroid e t i ≤ cellCentroid e t k := by
  rcases hik.lt_or_eq with h | rfl
  · have h1 := (cellCentroid_mem_Ioo he1 he2 ht (hik.trans_lt hk)).2
    have h2 := (cellCentroid_mem_Ioo he1 he2 ht hk).1
    have h3 := ht.le_of_le (show i + 1 ≤ k by omega) hk.le
    linarith
  · exact le_rfl

/-- **Cutoff indifference from global obedience** (any prior; only sender optimality is used). -/
theorem cutoff_indifference_of_sender {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ)
    (hs : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m))
    {i : ℕ} (hi : i + 1 < N) :
    senderLoss b (t (i + 1)) (y ⟨i, Nat.lt_of_succ_lt hi⟩) =
      senderLoss b (t (i + 1)) (y ⟨i + 1, hi⟩) := by
  set g : ℝ → ℝ := fun θ =>
    senderLoss b θ (y ⟨i + 1, hi⟩) - senderLoss b θ (y ⟨i, by omega⟩) with hg
  have hgc : Continuous g := by simp only [hg, senderLoss]; fun_prop
  have hlo := ht.lt_succ i (by omega)
  have hhi := ht.lt_succ (i + 1) hi
  have h1 : 0 ≤ g (t (i + 1)) := by
    refine nonneg_of_Ioo_left hgc hlo fun θ hθ => ?_
    have hσθ : σ θ = ⟨i, by omega⟩ := Fin.ext (hσ.val_eq_of_mem_Ioo ht (by omega) hθ)
    have h01 : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨(ht.nonneg (by omega)).trans hθ.1.le, hθ.2.le.trans (ht.le_one (by omega))⟩
    have := hs θ h01 ⟨i + 1, hi⟩
    rw [hσθ] at this
    simp only [hg]; linarith
  have h2 : 0 ≤ -g (t (i + 1)) := by
    refine nonneg_of_Ioo_right (f := fun θ => -g θ) hgc.neg hhi fun θ hθ => ?_
    have hσθ : σ θ = ⟨i + 1, hi⟩ := Fin.ext (hσ.val_eq_of_mem_Ioo ht hi hθ)
    have h01 : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨(ht.nonneg (by omega)).trans hθ.1.le, hθ.2.le.trans (ht.le_one (by omega))⟩
    have := hs θ h01 ⟨i, by omega⟩
    rw [hσθ] at this
    simp only [hg]; linarith
  have : g (t (i + 1)) = 0 := by linarith
  simp only [hg] at this
  linarith

theorem tilt_cutoff_indifference {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsTiltEquilibrium e b σ y) {i : ℕ} (hi : i + 1 < N) :
    senderLoss b (t (i + 1)) (y ⟨i, Nat.lt_of_succ_lt hi⟩) =
      senderLoss b (t (i + 1)) (y ⟨i + 1, hi⟩) :=
  cutoff_indifference_of_sender ht hσ he.sender_optimal hi

/-- In a tilted equilibrium the actions are the cell centroids. -/
theorem tilt_eq_centroid {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsTiltEquilibrium e b σ y)
    (m : Fin N) : y m = cellCentroid e t m :=
  (tilt_receiver_bestResponse_iff he1 he2 ht hσ m (y m)).mp (he.receiver_optimal m)

/-- Indifference in centroid form: `c_i + c_{i+1} = 2 (t_{i+1} + b)`. -/
theorem tilt_indifference_sum {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsTiltEquilibrium e b σ y)
    {i : ℕ} (hi : i + 1 < N) :
    cellCentroid e t i + cellCentroid e t (i + 1) = 2 * (t (i + 1) + b) := by
  have hind := tilt_cutoff_indifference ht hσ he hi
  rw [tilt_eq_centroid he1 he2 ht hσ he, tilt_eq_centroid he1 he2 ht hσ he] at hind
  simp only [senderLoss] at hind
  have h1 := (cellCentroid_mem_Ioo he1 he2 ht (j := i) (by omega)).2
  have h2 := (cellCentroid_mem_Ioo he1 he2 ht hi).1
  have hne : cellCentroid e t (i + 1) - cellCentroid e t i ≠ 0 := by
    linarith
  have key : (cellCentroid e t (i + 1) - cellCentroid e t i) *
      (cellCentroid e t (i + 1) + cellCentroid e t i - 2 * (t (i + 1) + b)) = 0 := by
    linear_combination -hind
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hne
  · linarith

/-- **Sender obedience against all deviations**, for any monotone action profile satisfying the
indifference identities. -/
theorem sender_optimal_of_indifference (c : ℕ → ℝ)
    (hmono : ∀ i k, i ≤ k → k < N → c i ≤ c k)
    (hind : ∀ i, i + 1 < N → c i + c (i + 1) = 2 * (t (i + 1) + b))
    {j k : ℕ} (hj : j < N) (hk : k < N) {θ : ℝ} (hθ : θ ∈ Icc (t j) (t (j + 1))) :
    senderLoss b θ (c j) ≤ senderLoss b θ (c k) := by
  unfold senderLoss
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · have hmk := hmono (j + 1) k hjk hk
    have hmj := hmono j (j + 1) (Nat.le_succ j) (by omega)
    have hI := hind j (by omega)
    have h1 : 0 ≤ c k - c j := by linarith
    have h2 : 0 ≤ c k + c j - 2 * θ - 2 * b := by linarith [hθ.2]
    nlinarith [mul_nonneg h1 h2]
  · exact le_rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hmk := hmono k i (by omega) (by omega)
    have hmj := hmono i (i + 1) (Nat.le_succ i) hj
    have hI := hind i (by omega)
    have h1 : 0 ≤ c (i + 1) - c k := by linarith
    have h2 : 0 ≤ 2 * θ + 2 * b - c k - c (i + 1) := by linarith [hθ.1]
    nlinarith [mul_nonneg h1 h2]

/-- **Characterisation under the tilted prior.** For `|e| < 1`, ordered positive-length cutoffs
and any interval strategy, `(σ, y)` is an equilibrium iff every action is the cell centroid and
the centroids satisfy the indifference identities at every interior cutoff. -/
theorem tilt_isEquilibrium_iff {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) :
    IsTiltEquilibrium e b σ y ↔
      (∀ m : Fin N, y m = cellCentroid e t m) ∧
        ∀ i, i + 1 < N → cellCentroid e t i + cellCentroid e t (i + 1) = 2 * (t (i + 1) + b) := by
  constructor
  · intro he
    exact ⟨tilt_eq_centroid he1 he2 ht hσ he, fun i hi => tilt_indifference_sum he1 he2 ht hσ he hi⟩
  · rintro ⟨hy, hind⟩
    refine ⟨fun θ hθ m => ?_, fun m a => ?_⟩
    · rw [hy, hy]
      exact sender_optimal_of_indifference (cellCentroid e t)
        (fun i k hik hk => cellCentroid_mono he1 he2 ht hik hk) hind (σ θ).isLt m.isLt (hσ θ hθ)
    · exact (tilt_receiver_bestResponse_iff he1 he2 ht hσ m (y m)).mpr (hy m) a

/-- **Exact boundary recurrence.** In a tilted equilibrium, the cell widths satisfy
`w_{i+1} - w_i = 4 b - 2 (δ_i + δ_{i+1})` where `δ_j = e w_j² / (6 D_j)` is the offset of the
centroid of cell `j` from its midpoint. -/
theorem tilt_width_recurrence {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsTiltEquilibrium e b σ y)
    {i : ℕ} (hi : i + 2 ≤ N) :
    (t (i + 2) - t (i + 1)) - (t (i + 1) - t i) =
      4 * b - 2 * (cellDelta e t i + cellDelta e t (i + 1)) := by
  have h := tilt_indifference_sum he1 he2 ht hσ he (i := i) (by omega)
  rw [cellCentroid_eq he1 he2 ht (by omega), cellCentroid_eq he1 he2 ht (by omega)] at h
  rw [show i + 2 = i + 1 + 1 by ring]
  linarith

end CrawfordSobel
