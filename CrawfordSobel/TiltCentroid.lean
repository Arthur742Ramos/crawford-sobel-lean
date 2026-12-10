module

public import CrawfordSobel.Defs
public import Mathlib.Tactic

/-!
# Algebra of the tilted centroid

For `|e| < 1` and `p, q ∈ [0,1]`:

* the denominator `1 - e + e (p + q)` is positive (`tiltDen_pos`);
* `tiltCentroid e p q = (p + q)/2 + e (q - p)² / (6 (1 - e + e (p + q)))` (`tiltCentroid_eq`),
  i.e. the centroid offset from the midpoint is `δ = e w² / (6 (1 + e (2·mid - 1)))`;
* the centroid of a nondegenerate cell lies strictly inside it, and the centroid of a
  degenerate cell is the point (`tiltCentroid_self`);
* the centroid is monotone in each endpoint on `[0,1]²`, whatever their order
  (`tiltCentroid_mono_right`, `tiltCentroid_mono_left`).  The key identity is
  `y(p,r) - y(p,q) = (r - q) (f p f q + f p f r + f q f r) / (6 D(p,q) D(p,r))`.
-/

@[expose] public section

namespace CrawfordSobel

variable {e p q r : ℝ}

/-- The centroid denominator. -/
def tiltDen (e p q : ℝ) : ℝ := 1 - e + e * (p + q)

theorem tiltDen_pos (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : 0 < tiltDen e p q := by
  unfold tiltDen
  rcases le_or_gt 0 e with h | h
  · nlinarith [mul_nonneg h (add_nonneg hp0 hq0)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr h.le) (by linarith : (0 : ℝ) ≤ 2 - (p + q))]

theorem tiltDensity_pos (he1 : -1 < e) (he2 : e < 1) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 < tiltDensity e θ := by
  have := tiltDen_pos he1 he2 h0 h1 h0 h1
  unfold tiltDen at this; unfold tiltDensity; linarith

/-- Lower and upper bounds for the denominator: `1 - |e| ≤ D ≤ 1 + |e|`. -/
theorem tiltDen_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    tiltDen e p q ≤ 1 + |e| ∧ 1 - |e| ≤ tiltDen e p q := by
  unfold tiltDen
  have hs : |e * (p + q - 1)| ≤ |e| := by
    rw [abs_mul]
    have : |p + q - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg e]
  have := abs_le.mp hs
  constructor <;> nlinarith [this.1, this.2]

theorem tiltCentroid_eq (hD : tiltDen e p q ≠ 0) :
    tiltCentroid e p q = (p + q) / 2 + e * (q - p) ^ 2 / (6 * tiltDen e p q) := by
  unfold tiltCentroid
  unfold tiltDen at hD ⊢
  field_simp
  ring

theorem tiltCentroid_self (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tiltCentroid e p p = p := by
  have hD := (tiltDen_pos he1 he2 hp0 hp1 hp0 hp1).ne'
  rw [tiltCentroid_eq hD]
  simp

theorem tiltCentroid_comm (e p q : ℝ) : tiltCentroid e p q = tiltCentroid e q p := by
  unfold tiltCentroid; ring_nf

/-- Strictly inside a nondegenerate cell. -/
theorem tiltCentroid_mem_Ioo (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hpq : p < q) : p < tiltCentroid e p q ∧ tiltCentroid e p q < q := by
  have hp1 : p ≤ 1 := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hD := tiltDen_pos he1 he2 hp0 hp1 hq0 hq1
  rw [tiltCentroid_eq hD.ne']
  have hw : 0 < q - p := by linarith
  have hk1 : 0 < 3 * (1 - e) + 2 * e * p + 4 * e * q := by
    rcases le_or_gt 0 e with h | h
    · nlinarith [mul_nonneg h hp0, mul_nonneg h hq0]
    · nlinarith [mul_nonneg (neg_nonneg.mpr h.le) (by linarith : (0 : ℝ) ≤ 1 - p),
        mul_nonneg (neg_nonneg.mpr h.le) (by linarith : (0 : ℝ) ≤ 1 - q)]
  have hk2 : 0 < 3 * (1 - e) + 4 * e * p + 2 * e * q := by
    rcases le_or_gt 0 e with h | h
    · nlinarith [mul_nonneg h hp0, mul_nonneg h hq0]
    · nlinarith [mul_nonneg (neg_nonneg.mpr h.le) (by linarith : (0 : ℝ) ≤ 1 - p),
        mul_nonneg (neg_nonneg.mpr h.le) (by linarith : (0 : ℝ) ≤ 1 - q)]
  have hD' := hD.ne'
  unfold tiltDen at hD hD' ⊢
  have hu : e * (q - p) ^ 2 / (6 * (1 - e + e * (p + q))) * (6 * (1 - e + e * (p + q))) =
      e * (q - p) ^ 2 := div_mul_cancel₀ _ (by positivity)
  constructor
  · rw [← sub_pos]
    have : (p + q) / 2 + e * (q - p) ^ 2 / (6 * (1 - e + e * (p + q))) - p =
        (q - p) * (3 * (1 - e) + 2 * e * p + 4 * e * q) / (6 * (1 - e + e * (p + q))) := by
      rw [eq_div_iff (by positivity)]; linear_combination hu
    rw [this]; positivity
  · rw [← sub_pos]
    have : q - ((p + q) / 2 + e * (q - p) ^ 2 / (6 * (1 - e + e * (p + q)))) =
        (q - p) * (3 * (1 - e) + 4 * e * p + 2 * e * q) / (6 * (1 - e + e * (p + q))) := by
      rw [eq_div_iff (by positivity)]; linear_combination -hu
    rw [this]; positivity

theorem tiltCentroid_mem_Icc (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hpq : p ≤ q) : p ≤ tiltCentroid e p q ∧ tiltCentroid e p q ≤ q := by
  rcases hpq.lt_or_eq with h | rfl
  · exact ⟨(tiltCentroid_mem_Ioo he1 he2 hp0 hq1 h).1.le,
      (tiltCentroid_mem_Ioo he1 he2 hp0 hq1 h).2.le⟩
  · rw [tiltCentroid_self he1 he2 hp0 hq1]; exact ⟨le_rfl, le_rfl⟩

/-- The centroid of an interval inside `[0,1]` lies in `[0,1]`. -/
theorem tiltCentroid_mem_unit (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ tiltCentroid e p q ∧ tiltCentroid e p q ≤ 1 := by
  rcases le_total p q with h | h
  · have := tiltCentroid_mem_Icc he1 he2 hp0 hq1 h
    exact ⟨hp0.trans this.1, this.2.trans hq1⟩
  · rw [tiltCentroid_comm]
    have := tiltCentroid_mem_Icc he1 he2 hq0 hp1 h
    exact ⟨hq0.trans this.1, this.2.trans hp1⟩

/-- The secant identity behind monotonicity. -/
theorem tiltCentroid_sub (hDq : tiltDen e p q ≠ 0) (hDr : tiltDen e p r ≠ 0) :
    tiltCentroid e p r - tiltCentroid e p q =
      (r - q) * (tiltDensity e p * tiltDensity e q + tiltDensity e p * tiltDensity e r +
        tiltDensity e q * tiltDensity e r) / (6 * (tiltDen e p q * tiltDen e p r)) := by
  unfold tiltCentroid tiltDensity
  unfold tiltDen at hDq hDr ⊢
  field_simp
  ring

/-- **Monotonicity in the second endpoint** (for any order of the endpoints in `[0,1]`). -/
theorem tiltCentroid_mono_right (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hr1 : r ≤ 1) (hqr : q ≤ r) : tiltCentroid e p q ≤ tiltCentroid e p r := by
  have hq1 : q ≤ 1 := hqr.trans hr1
  have hr0 : 0 ≤ r := hq0.trans hqr
  have hDq := tiltDen_pos he1 he2 hp0 hp1 hq0 hq1
  have hDr := tiltDen_pos he1 he2 hp0 hp1 hr0 hr1
  have fp := tiltDensity_pos he1 he2 hp0 hp1
  have fq := tiltDensity_pos he1 he2 hq0 hq1
  have fr := tiltDensity_pos he1 he2 hr0 hr1
  rw [← sub_nonneg, tiltCentroid_sub hDq.ne' hDr.ne']
  have : 0 ≤ r - q := by linarith
  positivity

/-- **Monotonicity in the first endpoint.** -/
theorem tiltCentroid_mono_left (he1 : -1 < e) (he2 : e < 1) (hp0 : 0 ≤ p) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hpq : p ≤ q) : tiltCentroid e p r ≤ tiltCentroid e q r := by
  rw [tiltCentroid_comm e p r, tiltCentroid_comm e q r]
  exact tiltCentroid_mono_right he1 he2 hr0 hr1 hp0 hq1 hpq

/-- Joint monotonicity on `[0,1]²`. -/
theorem tiltCentroid_mono (he1 : -1 < e) (he2 : e < 1) {p' q' : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp'1 : p' ≤ 1) (hq'1 : q' ≤ 1) (hpp : p ≤ p') (hqq : q ≤ q') :
    tiltCentroid e p q ≤ tiltCentroid e p' q' :=
  (tiltCentroid_mono_left he1 he2 hp0 hp'1 hq0 (hqq.trans hq'1) hpp).trans
    (tiltCentroid_mono_right he1 he2 (hp0.trans hpp) hp'1 hq0 hq'1 hqq)

end CrawfordSobel
