module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Prior skew and the existence of `N`-cell cheap talk (Crawford–Sobel, linear tilt)

**Result.** In the quadratic Crawford–Sobel game with upward sender bias `b ≥ 0`, replace the
uniform prior by the linearly tilted density `1 + e (2θ - 1)` on `[0,1]`, `|e| < 1`. Let
`tiltCriticalBias N e` be the supremum of the biases at which a size-`N` interval equilibrium with
positive-length cells exists. For every `N ≥ 2`:

* the existence set is `[0, b̄)` or `[0, b̄]` (`tiltBiasSet_threshold`);
* at `e = 0` it is the Crawford–Sobel value `1 / (2N(N-1))` (`tiltCriticalBias_zero`);
* for every `e ∈ (0,1)` it is strictly above, and for every `e ∈ (-1,0)` strictly below, that value
  (`tiltCriticalBias_pos_gt`, `tiltCriticalBias_neg_lt`). These compare each tilt with the uniform
  prior only; nothing is stated about two nonzero tilts;
* `e ↦ tiltCriticalBias N e` is differentiable at `0` with derivative
  `(N² - N + 1) / (9 N² (N - 1)²)` (`tiltCriticalBias_hasDerivAt`);
* for `N = 3` at the fixed bias `1/12`, three-cell talk exists at `e = 1/2` but not at `e = 0` or
  `e = -1/2` (`tilt_three_cells_at_uniform_critical`).

**Model.** The sender observes `θ` and sends `m ∈ Fin N`; the receiver picks `a ∈ ℝ`. Losses are
`(a - θ)²` (receiver) and `(a - (θ + b))²` (sender). Only pure sender strategies that are ordered
interval partitions of `[0,1]` into `N` cells of positive length are considered (`IsCutoffs`,
`IsIntervalStrategy`; either tie assignment at a cutoff). Equilibrium (`IsTiltEquilibrium`) is the
genuine condition: the receiver's action minimises expected loss among **all** real actions under
the Bayes posterior `ProbabilityTheory.cond (tiltPrior e) (σ⁻¹' {m})`, and every type in `[0,1]`
weakly prefers its own message to **every** message. Because `tiltCriticalBias` is a supremum over
all such equilibria, the statements are about every equilibrium of this class, not one branch.

The declarations in `CrawfordSobel.Main` are the statements checked by Comparator.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

/-- Sender's loss (negative von Neumann–Morgenstern utility) from action `a` in state `θ`
when the bias is `b`: `(a - (θ + b))²`. -/
def senderLoss (b θ a : ℝ) : ℝ := (a - (θ + b)) ^ 2

/-- Receiver's loss (negative utility) from action `a` in state `θ`: `(a - θ)²`. -/
def receiverLoss (θ a : ℝ) : ℝ := (a - θ) ^ 2

/-- `t 0 = 0 < t 1 < ⋯ < t N = 1`: cutoffs of an ordered partition of `[0,1]` into `N`
cells `[t j, t (j+1)]`, `j < N`, each of positive length.  (Values `t j` for `j > N` are
irrelevant.) -/
structure IsCutoffs (N : ℕ) (t : ℕ → ℝ) : Prop where
  zero : t 0 = 0
  last : t N = 1
  lt_succ : ∀ j < N, t j < t (j + 1)

/-- `σ` is an interval (partition) strategy for the cutoffs `t`: every state `θ ∈ [0,1]`
sends the index `j` of a closed cell `[t j, t (j+1)]` containing it.  At an interior cutoff
`θ = t j` either adjacent message is allowed, so every boundary tie assignment is covered. -/
def IsIntervalStrategy {N : ℕ} (t : ℕ → ℝ) (σ : ℝ → Fin N) : Prop :=
  ∀ θ ∈ Icc (0 : ℝ) 1, t (σ θ : ℕ) ≤ θ ∧ θ ≤ t ((σ θ : ℕ) + 1)

/-- Linearly tilted prior density on `[0,1]`: `1 + e (2θ - 1)`.  It integrates to `1` on
`[0,1]` and is strictly positive there when `|e| < 1`; `e = 0` is the uniform prior. -/
def tiltDensity (e θ : ℝ) : ℝ := 1 + e * (2 * θ - 1)

/-- The tilted common prior: Lebesgue measure on `[0,1]` with density `tiltDensity e`. -/
noncomputable def tiltPrior (e : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun θ => ENNReal.ofReal (tiltDensity e θ)

/-- Bayes posterior after message `m` under the tilted prior: the prior conditioned on
`σ⁻¹ {m}`. -/
noncomputable def tiltPosterior {N : ℕ} (e : ℝ) (σ : ℝ → Fin N) (m : Fin N) : Measure ℝ :=
  ProbabilityTheory.cond (tiltPrior e) (σ ⁻¹' {m})

/-- Receiver's conditional expected loss of action `a` after message `m` under the tilted
prior. -/
noncomputable def tiltCondExpLoss {N : ℕ} (e : ℝ) (σ : ℝ → Fin N) (m : Fin N) (a : ℝ) : ℝ :=
  ∫ θ, receiverLoss θ a ∂(tiltPosterior e σ m)

/-- Pure-strategy (perfect Bayesian) equilibrium of the cheap-talk game with the tilted prior:
global sender optimality against every message for every type in `[0,1]`, and receiver
optimality among all real actions under the Bayes posterior. -/
structure IsTiltEquilibrium {N : ℕ} (e b : ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ) : Prop where
  sender_optimal : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m)
  receiver_optimal : ∀ m : Fin N, ∀ a : ℝ, tiltCondExpLoss e σ m (y m) ≤ tiltCondExpLoss e σ m a

/-- The set of biases `b ≥ 0` for which a size-`N` interval equilibrium with positive-length
cells exists under the tilted prior. -/
def tiltBiasSet (N : ℕ) (e : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
    IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y}

/-- The critical bias for size-`N` communication under the tilted prior: the supremum of
`tiltBiasSet N e`. -/
noncomputable def tiltCriticalBias (N : ℕ) (e : ℝ) : ℝ := sSup (tiltBiasSet N e)

namespace Main

variable {N : ℕ}

/-- **Threshold structure.** For `N ≥ 2`, the set of biases admitting a size-`N` tilted
equilibrium is `[0, tiltCriticalBias N e)` or `[0, tiltCriticalBias N e]`. -/
theorem tiltBiasSet_threshold {e : ℝ} (hN : 2 ≤ N) (he1 : -1 < e) (he2 : e < 1) :
    (∀ b, 0 ≤ b → b < tiltCriticalBias N e → b ∈ tiltBiasSet N e) ∧
      ∀ b ∈ tiltBiasSet N e, b ≤ tiltCriticalBias N e := by
  sorry

/-- **Normalisation.** With no tilt the critical bias is the uniform (Crawford–Sobel) one,
`1 / (2 N (N - 1))`. -/
theorem tiltCriticalBias_zero (hN : 2 ≤ N) :
    tiltCriticalBias N 0 = 1 / (2 * N * ((N : ℝ) - 1)) := by
  sorry

/-- **Sign relative to uniform, upward tilt.** For every `N ≥ 2` and `0 < e < 1`, the critical
bias strictly exceeds the uniform one. (A comparison with `e = 0` only, not monotonicity in `e`.) -/
theorem tiltCriticalBias_pos_gt {e : ℝ} (hN : 2 ≤ N) (he0 : 0 < e) (he2 : e < 1) :
    1 / (2 * N * ((N : ℝ) - 1)) < tiltCriticalBias N e := by
  sorry

/-- **Sign relative to uniform, downward tilt.** For every `N ≥ 2` and `-1 < e < 0`, the critical
bias is strictly below the uniform one. (A comparison with `e = 0` only, not monotonicity in
`e`.) -/
theorem tiltCriticalBias_neg_lt {e : ℝ} (hN : 2 ≤ N) (he1 : -1 < e) (he0 : e < 0) :
    tiltCriticalBias N e < 1 / (2 * N * ((N : ℝ) - 1)) := by
  sorry

/-- **Exact derivative at the uniform prior.** For every `N ≥ 2` the critical bias is
differentiable in the tilt at `e = 0`, with derivative `(N² - N + 1) / (9 N² (N - 1)²)`. -/
theorem tiltCriticalBias_hasDerivAt (hN : 2 ≤ N) :
    HasDerivAt (tiltCriticalBias N)
      (((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2)) 0 := by
  sorry

/-- **Three cells at the fixed bias `1/12`.** At `b = 1/12`, the uniform critical bias for
`N = 3`, a three-cell interval equilibrium exists under the upward tilt `e = 1/2`, but none exists
under the uniform prior `e = 0` or under the downward tilt `e = -1/2`. -/
theorem tilt_three_cells_at_uniform_critical :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (1 / 2) (1 / 12) σ y) ∧
    (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium 0 (1 / 12) σ y) ∧
    (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
      IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium (-1 / 2) (1 / 12) σ y) := by
  sorry

end Main

end CrawfordSobel
