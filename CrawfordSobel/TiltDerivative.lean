module

public import CrawfordSobel.TiltSharp

/-!
# The critical bias as a function of the tilt

`tiltCriticalBias N e = sSup (tiltBiasSet N e)`.

* `tiltBiasSet_threshold`: the bias set is an interval: every `0 ≤ b < b̄(e)` supports a size-`N`
  equilibrium and every supported bias is `≤ b̄(e)`.
* `tiltCriticalBias_zero`: `b̄(0) = 1/(2N(N-1))`.
* `tiltCriticalBias_pos_gt`, `tiltCriticalBias_neg_lt`: for every `e ∈ (0,1)`, `b̄(e) > b̄(0)`; for
  every `e ∈ (-1,0)`, `b̄(e) < b̄(0)`.
* `tiltCriticalBias_hasDerivAt`: `b̄` is differentiable at `0` with derivative
  `(N² - N + 1) / (9 N² (N - 1)²)`.
-/

@[expose] public section

namespace CrawfordSobel

open Set Filter Topology

variable {N : ℕ} {e : ℝ}

theorem tiltBiasSet_le (he1 : -1 < e) (he2 : e < 1) {b : ℝ}
    (hb : b ∈ tiltBiasSet N e) : 2 * b * ((N : ℝ) - 1) < 1 := by
  obtain ⟨-, t, σ, y, ht, hσ, heq⟩ := hb
  exact tilt_bias_lt_of_equilibrium he1 he2 ht hσ heq

theorem tiltBiasSet_bddAbove (hN : 2 ≤ N) (he1 : -1 < e) (he2 : e < 1) :
    BddAbove (tiltBiasSet N e) := by
  have hn : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨1, fun b hb => ?_⟩
  have h := tiltBiasSet_le he1 he2 hb
  rcases le_or_gt b 0 with h0 | h0
  · linarith
  · nlinarith

/-- Existence on `[0, L)` bounds the critical bias from below. -/
theorem le_tiltCriticalBias (hN : 2 ≤ N) (he1 : -1 < e) (he2 : e < 1) {L : ℝ} (hL : 0 < L)
    (h : ∀ b, 0 ≤ b → b < L → b ∈ tiltBiasSet N e) : L ≤ tiltCriticalBias N e := by
  have hbdd := tiltBiasSet_bddAbove hN he1 he2
  have h0 : (0 : ℝ) ≤ tiltCriticalBias N e := le_csSup hbdd (h 0 le_rfl hL)
  by_contra hlt
  rw [not_le] at hlt
  have hmem := h ((tiltCriticalBias N e + L) / 2) (by linarith) (by linarith)
  have : (tiltCriticalBias N e + L) / 2 ≤ tiltCriticalBias N e := le_csSup hbdd hmem
  linarith

/-- A bound on every supported bias bounds the critical bias from above. -/
theorem tiltCriticalBias_le {U : ℝ} (hU : 0 ≤ U) (h : ∀ b ∈ tiltBiasSet N e, b ≤ U) :
    tiltCriticalBias N e ≤ U := by
  rcases (tiltBiasSet N e).eq_empty_or_nonempty with he | he
  · unfold tiltCriticalBias; rw [he, Real.sSup_empty]; exact hU
  · exact csSup_le he h

/-- **Threshold structure.** Under the tilted prior the set of biases supporting a size-`N`
equilibrium is `[0, b̄)` or `[0, b̄]` with `b̄ = tiltCriticalBias N e`. -/
theorem tiltBiasSet_threshold (hN : 2 ≤ N) (he1 : -1 < e) (he2 : e < 1) :
    (∀ b, 0 ≤ b → b < tiltCriticalBias N e → b ∈ tiltBiasSet N e) ∧
      ∀ b ∈ tiltBiasSet N e, b ≤ tiltCriticalBias N e := by
  have hbdd := tiltBiasSet_bddAbove (N := N) hN he1 he2
  refine ⟨fun b hb hlt => ?_, fun b hb => le_csSup hbdd hb⟩
  have hne : (tiltBiasSet N e).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    unfold tiltCriticalBias at hlt; rw [hne, Real.sSup_empty] at hlt; linarith
  obtain ⟨b₁, hb₁, hlt₁⟩ := exists_lt_of_lt_csSup hne hlt
  exact ⟨hb, tilt_exists_of_le he1 he2 hb hlt₁.le hb₁.2⟩

theorem two_n_pos (hN : 2 ≤ N) : 0 < 2 * (N : ℝ) * ((N : ℝ) - 1) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith

/-- At `e = 0` the critical bias is the uniform one, `1/(2N(N-1))`. -/
theorem tiltCriticalBias_zero (hN : 2 ≤ N) :
    tiltCriticalBias N 0 = 1 / (2 * N * ((N : ℝ) - 1)) := by
  have hp := two_n_pos hN
  apply le_antisymm
  · apply tiltCriticalBias_le (by positivity)
    rintro b ⟨hb, t, σ, y, ht, hσ, heq⟩
    have := tilt_neg_necessary (by norm_num) le_rfl hb ht hσ heq
    rw [le_div_iff₀ hp]; simp at this; linarith
  · apply le_tiltCriticalBias hN (by norm_num) (by norm_num) (by positivity)
    intro b hb hlt
    refine ⟨hb, ?_⟩
    have hc : 2 * b * N * ((N : ℝ) - 1) < 1 := by rw [lt_div_iff₀ hp] at hlt; linarith
    obtain ⟨t, σ, y, ht, hσ, heq⟩ := (exists_equilibrium_iff (by omega) hb).mpr hc
    exact ⟨t, σ, y, ht, hσ, isTiltEquilibrium_zero_iff.mpr heq⟩

/-- **Global sign, positive tilt.** For every `e ∈ (0,1)` the critical bias strictly exceeds the
uniform one. -/
theorem tiltCriticalBias_pos_gt (hN : 2 ≤ N) (he0 : 0 < e) (he2 : e < 1) :
    1 / (2 * N * ((N : ℝ) - 1)) < tiltCriticalBias N e := by
  have hp := two_n_pos hN
  have hb0 : 0 < 1 / (2 * N * ((N : ℝ) - 1)) := by positivity
  have hmar : 0 < 4 * e * (1 / (2 * N * ((N : ℝ) - 1))) ^ 2 / (3 * (1 + e)) := by positivity
  have := le_tiltCriticalBias hN (by linarith) he2 (by linarith) fun b hb hlt =>
    ⟨hb, tilt_pos_exists hN he0 he2 hb hlt⟩
  linarith

/-- Solving `B + κ B² < 1`. -/
theorem neg_upper_of_main {n b ε : ℝ} (hn : 2 ≤ n) (hε : 0 ≤ ε) (_hb : 0 ≤ b)
    (h : 2 * b * n * (n - 1) + 8 * ε * n * (n - 1) * (n ^ 2 - n + 1) / (9 * (1 + ε)) * b ^ 2 < 1) :
    b ≤ 1 / (2 * n * (n - 1)) *
      ((1 + ε * (2 * (n ^ 2 - n + 1) / (9 * n * (n - 1))) / (1 + ε)) /
        (1 + 2 * (ε * (2 * (n ^ 2 - n + 1) / (9 * n * (n - 1))) / (1 + ε)))) := by
  have hnn : 0 < 2 * n * (n - 1) := by nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ε * (2 * (n ^ 2 - n + 1) / (9 * n * (n - 1))) / (1 + ε) :=
    ⟨_, rfl⟩
  rw [← hκ]
  have hκ0 : 0 ≤ κ := by
    rw [hκ]; have : 0 < 9 * n * (n - 1) := by nlinarith
    have : 0 < n ^ 2 - n + 1 := by nlinarith
    positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * b * n * (n - 1) := ⟨_, rfl⟩
  have hKB : 8 * ε * n * (n - 1) * (n ^ 2 - n + 1) / (9 * (1 + ε)) * b ^ 2 = κ * B ^ 2 := by
    rw [hκ, hB]; field_simp [(by linarith : n - 1 ≠ 0), (by linarith : n ≠ 0),
      (by linarith : (1 : ℝ) + ε ≠ 0)]; ring
  rw [hKB, ← hB] at h
  have h2 : B * (1 + 2 * κ) ≤ 1 + κ := by nlinarith [mul_nonneg hκ0 (sq_nonneg (B - 1))]
  have hB' : B ≤ (1 + κ) / (1 + 2 * κ) := by rw [le_div_iff₀ (by linarith)]; exact h2
  rw [hB] at hB'
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hnn]
  linarith

/-- **Global sign, negative tilt.** For every `e ∈ (-1,0)` the critical bias is strictly below the
uniform one. -/
theorem tiltCriticalBias_neg_lt (hN : 2 ≤ N) (he1 : -1 < e) (he0 : e < 0) :
    tiltCriticalBias N e < 1 / (2 * N * ((N : ℝ) - 1)) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := two_n_pos hN
  set κ := (-e) * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) / (1 + -e) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; have : 0 < 9 * (N : ℝ) * (N - 1) := by nlinarith
    have : 0 < (N : ℝ) ^ 2 - N + 1 := by nlinarith
    have : 0 < -e := by linarith
    positivity
  have hlt : (1 + κ) / (1 + 2 * κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hU : 1 / (2 * N * ((N : ℝ) - 1)) * ((1 + κ) / (1 + 2 * κ)) <
      1 / (2 * N * ((N : ℝ) - 1)) := by
    have : 0 < 1 / (2 * N * ((N : ℝ) - 1)) := by positivity
    nlinarith
  refine lt_of_le_of_lt (tiltCriticalBias_le (by positivity) fun b hb => ?_) hU
  obtain ⟨hb0, t, σ, y, ht, hσ, heq⟩ := hb
  have h := tilt_neg_necessary he1 he0.le hb0 ht hσ heq
  have := neg_upper_of_main hn (ε := -e) (by linarith) hb0
    (by rw [show (1 : ℝ) + -e = 1 - e by ring]; exact h)
  rw [hκ]; exact this

/-- Bounds on the difference quotient of the critical bias for small positive tilts. -/
theorem slope_bounds_pos (hN : 2 ≤ N) {h : ℝ} (h0 : 0 < h) (hh : h ≤ 1 / (2 * N)) :
    1 / (2 * N * ((N : ℝ) - 1)) * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) *
        (1 - 32 * h / 27) ^ 2 / (1 + h) ≤
      h⁻¹ * (tiltCriticalBias N h - 1 / (2 * N * ((N : ℝ) - 1))) ∧
    h⁻¹ * (tiltCriticalBias N h - 1 / (2 * N * ((N : ℝ) - 1))) ≤
      1 / (2 * N * ((N : ℝ) - 1)) * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) *
        (1 + 2 * (h * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) / (1 - h)) * N) ^ 2 /
          (1 - h) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := two_n_pos hN
  have hh4 : h ≤ 1 / 4 := hh.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hτ0 := tau_pos hn
  set b₀ := 1 / (2 * N * ((N : ℝ) - 1)) with hb₀
  set τ := 2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1)) with hτ
  have hb0 : 0 < b₀ := by positivity
  constructor
  · have hL := le_tiltCriticalBias (L := b₀ * (1 + h * τ * (1 - 32 * h / 27) ^ 2 / (1 + h))) hN
      (by linarith) (by linarith) (by positivity) fun b hb hlt =>
        ⟨hb, tilt_pos_exists_sharp hN h0 (by linarith) hb hlt⟩
    have hkey : h⁻¹ * (b₀ * (1 + h * τ * (1 - 32 * h / 27) ^ 2 / (1 + h)) - b₀) =
        b₀ * τ * (1 - 32 * h / 27) ^ 2 / (1 + h) := by
      field_simp
      ring
    rw [← hkey]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h0.le)
  · set K := h * τ / (1 - h) with hK
    have hU := tiltCriticalBias_le (e := h) (N := N) (U := b₀ * (1 + K * (1 + 2 * K * N) ^ 2))
      (by have : 0 ≤ K := by rw [hK]; exact div_nonneg (by positivity) (by linarith)
          positivity) fun b ⟨hb, t, σ, y, ht, hσ, heq⟩ =>
        tilt_pos_necessary_sharp hN h0 hh hb ht hσ heq
    have hkey : h⁻¹ * (b₀ * (1 + K * (1 + 2 * K * N) ^ 2) - b₀) =
        b₀ * τ * (1 + 2 * K * N) ^ 2 / (1 - h) := by
      rw [hK]; field_simp [(by linarith : (1 : ℝ) - h ≠ 0)]; ring
    rw [show 2 * (h * τ / (1 - h)) * (N : ℝ) = 2 * K * N by rw [hK], ← hkey]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h0.le)

/-- Bounds on the difference quotient of the critical bias for small negative tilts. -/
theorem slope_bounds_neg (hN : 2 ≤ N) {h : ℝ} (h0 : h < 0) (hh : -1 / 10 ≤ h) :
    1 / (2 * N * ((N : ℝ) - 1)) * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) /
        (1 - h - 2 * h * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1)))) ≤
      h⁻¹ * (tiltCriticalBias N h - 1 / (2 * N * ((N : ℝ) - 1))) ∧
    h⁻¹ * (tiltCriticalBias N h - 1 / (2 * N * ((N : ℝ) - 1))) ≤
      1 / (2 * N * ((N : ℝ) - 1)) * (2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1))) *
        (1 - 2 * h) ^ 2 / (1 + h) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := two_n_pos hN
  have hτ0 := tau_pos hn
  set b₀ := 1 / (2 * N * ((N : ℝ) - 1)) with hb₀
  set τ := 2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1)) with hτ
  have hb0 : 0 < b₀ := by positivity
  have hinv : h⁻¹ < 0 := inv_lt_zero.mpr h0
  constructor
  · set κ := (-h) * τ / (1 + -h) with hκ
    have hκ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by nlinarith) (by linarith)
    have hU := tiltCriticalBias_le (e := h) (N := N) (U := b₀ * ((1 + κ) / (1 + 2 * κ)))
      (by positivity) fun b ⟨hb, t, σ, y, ht, hσ, heq⟩ => by
        have hm := tilt_neg_necessary (by linarith) h0.le hb ht hσ heq
        have := neg_upper_of_main hn (ε := -h) (by linarith) hb
          (by rw [show (1 : ℝ) + -h = 1 - h by ring]; exact hm)
        rw [hκ]; exact this
    have h3 : (1 : ℝ) - h - 2 * h * τ ≠ 0 := by nlinarith
    have h2 : 1 + 2 * κ ≠ 0 := by linarith
    have hk' : κ * (1 - h) = -h * τ := by
      rw [hκ, show (1 : ℝ) + -h = 1 - h by ring]; exact div_mul_cancel₀ _ (by linarith)
    have e1 : (1 + κ) / (1 + 2 * κ) = (1 - h - h * τ) / (1 - h - 2 * h * τ) := by
      rw [div_eq_div_iff h2 h3]; linear_combination (-1 : ℝ) * hk'
    have hd : (1 - h - h * τ) / (1 - h - 2 * h * τ) * (1 - h - 2 * h * τ) = 1 - h - h * τ :=
      div_mul_cancel₀ _ h3
    have hhi : h⁻¹ * h = 1 := inv_mul_cancel₀ h0.ne
    have hkey : h⁻¹ * (b₀ * ((1 + κ) / (1 + 2 * κ)) - b₀) = b₀ * τ / (1 - h - 2 * h * τ) := by
      rw [e1, eq_div_iff h3]
      linear_combination (h⁻¹ * b₀) * hd + b₀ * τ * hhi
    rw [← hkey]
    exact mul_le_mul_of_nonpos_left (by linarith) hinv.le
  · have hL := le_tiltCriticalBias (L := b₀ * (1 - (-h) * τ * (1 + 2 * (-h)) ^ 2 / (1 + h))) hN
      (by linarith) (by linarith) (by
        have : (-h) * τ * (1 + 2 * (-h)) ^ 2 / (1 + h) < 1 := by
          rw [div_lt_one (by linarith)]
          have : τ ≤ 1 / 3 := tau_le hn
          nlinarith [mul_le_mul_of_nonneg_left this (by nlinarith : (0 : ℝ) ≤ (-h) * (1 + 2 * (-h)) ^ 2)]
        have : 0 < 1 - (-h) * τ * (1 + 2 * (-h)) ^ 2 / (1 + h) := by linarith
        positivity) fun b hb hlt =>
        ⟨hb, tilt_neg_exists_sharp hN hh h0 hb hlt⟩
    have hkey : h⁻¹ * (b₀ * (1 - (-h) * τ * (1 + 2 * (-h)) ^ 2 / (1 + h)) - b₀) =
        b₀ * τ * (1 - 2 * h) ^ 2 / (1 + h) := by
      have : (1 : ℝ) + h ≠ 0 := by linarith
      have h4 : h ≠ 0 := h0.ne
      field_simp
      ring
    rw [← hkey]
    exact mul_le_mul_of_nonpos_left (by linarith) hinv.le

/-- **Sharp first-order comparative static of the critical bias.** Under the linearly tilted prior
`1 + e (2θ - 1)`, the critical bias for size-`N` communication (`N ≥ 2`) is differentiable at
`e = 0` with derivative `(N² - N + 1) / (9 N² (N - 1)²)`. -/
theorem tiltCriticalBias_hasDerivAt (hN : 2 ≤ N) :
    HasDerivAt (tiltCriticalBias N)
      (((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2)) 0 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set b₀ := 1 / (2 * N * ((N : ℝ) - 1)) with hb₀
  set τ := 2 * ((N : ℝ) ^ 2 - N + 1) / (9 * N * ((N : ℝ) - 1)) with hτ
  have hs : ((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2) = b₀ * τ := by
    rw [hb₀, hτ]; field_simp [(by linarith : (N : ℝ) - 1 ≠ 0), (by linarith : (N : ℝ) ≠ 0)]
  rw [hs, hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, smul_eq_mul]
  rw [tiltCriticalBias_zero hN]
  set s := b₀ * τ
  set L : ℝ → ℝ := fun h => min (s * (1 - 32 * h / 27) ^ 2 / (1 + h)) (s / (1 - h - 2 * h * τ))
  set U : ℝ → ℝ := fun h => max (s * (1 + 2 * (h * τ / (1 - h)) * N) ^ 2 / (1 - h))
    (s * (1 - 2 * h) ^ 2 / (1 + h))
  have hLc : Tendsto L (𝓝[≠] 0) (𝓝 s) := by
    have h1 : ContinuousAt (fun h : ℝ => s * (1 - 32 * h / 27) ^ 2 / (1 + h)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 : ContinuousAt (fun h : ℝ => s / (1 - h - 2 * h * τ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := Filter.Tendsto.min (ContinuousAt.tendsto h1) (ContinuousAt.tendsto h2)
    simp only [mul_zero, zero_mul, zero_div, sub_zero, add_zero, one_pow, mul_one, div_one,
      min_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hUc : Tendsto U (𝓝[≠] 0) (𝓝 s) := by
    have h1 : ContinuousAt (fun h : ℝ => s * (1 + 2 * (h * τ / (1 - h)) * N) ^ 2 / (1 - h)) 0 := by
      refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
      refine continuousAt_const.mul (ContinuousAt.pow ?_ 2)
      refine continuousAt_const.add (ContinuousAt.mul (continuousAt_const.mul ?_) continuousAt_const)
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h2 : ContinuousAt (fun h : ℝ => s * (1 - 2 * h) ^ 2 / (1 + h)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := Filter.Tendsto.max (ContinuousAt.tendsto h1) (ContinuousAt.tendsto h2)
    simp only [mul_zero, sub_zero, add_zero, one_pow, mul_one, div_one, max_self, zero_mul]
      at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      L h ≤ h⁻¹ * (tiltCriticalBias N h - b₀) ∧ h⁻¹ * (tiltCriticalBias N h - b₀) ≤ U h := by
    have hδ : (0 : ℝ) < 1 / (10 * N) := by positivity
    have hmem : Ioo (-(1 / (10 * (N : ℝ)))) (1 / (10 * N)) ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) hδ)
    filter_upwards [hmem, self_mem_nhdsWithin] with h hI hne
    have hne' : h ≠ 0 := hne
    have hsmall : 1 / (10 * (N : ℝ)) ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rcases lt_or_gt_of_ne hne' with hneg | hpos
    · have hb := slope_bounds_neg hN hneg (by linarith [hI.1])
      exact ⟨(min_le_right _ _).trans hb.1, hb.2.trans (le_max_right _ _)⟩
    · have hle : h ≤ 1 / (2 * N) := by
        have : 1 / (10 * (N : ℝ)) ≤ 1 / (2 * N) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        linarith [hI.2]
      have hb := slope_bounds_pos hN hpos hle
      exact ⟨(min_le_left _ _).trans hb.1, hb.2.trans (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLc hUc (hev.mono fun _ h => h.1)
    (hev.mono fun _ h => h.2)

end CrawfordSobel
