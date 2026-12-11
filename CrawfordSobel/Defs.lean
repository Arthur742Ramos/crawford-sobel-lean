module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Definitions for the Crawford–Sobel model (uniform and linearly tilted priors)

The two loss functions `senderLoss` and `receiverLoss` are repeated verbatim in `Challenge.lean`;
Comparator checks that the two copies agree. The remaining definitions (cutoffs, interval
strategies and the linearly tilted prior) belong to the supporting library and are not on the
current Comparator surface.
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

/-! ## Definitions used only by the library (not by the Comparator surface)

These come after the Challenge definitions so that the Challenge definitions above are an exact
prefix of this file (Lean names auxiliary proofs by first use). -/

/-- The common prior: the state `θ` is uniformly distributed on `[0,1]`, i.e. Lebesgue
measure restricted to `[0,1]` (a probability measure). -/
noncomputable def prior : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Bayes posterior over the state after message `m`, when the sender uses the pure
strategy `σ`: the prior conditioned on the event `σ⁻¹ {m}`. -/
noncomputable def posterior {N : ℕ} (σ : ℝ → Fin N) (m : Fin N) : Measure ℝ :=
  ProbabilityTheory.cond prior (σ ⁻¹' {m})

/-- Receiver's conditional expected loss of action `a` after message `m`, computed under
the Bayes posterior `posterior σ m`. -/
noncomputable def condExpLoss {N : ℕ} (σ : ℝ → Fin N) (m : Fin N) (a : ℝ) : ℝ :=
  ∫ θ, receiverLoss θ a ∂(posterior σ m)

/-- Pure-strategy (perfect Bayesian) equilibrium of the cheap-talk game with message set
`Fin N`, sender strategy `σ : ℝ → Fin N` and receiver action rule `y : Fin N → ℝ`:
* every sender type `θ ∈ [0,1]` weakly prefers the action induced by its own message to
  the action induced by **every** message `m`;
* after every message `m`, `y m` minimises the receiver's expected loss under the Bayes
  posterior, among **all** real actions. -/
structure IsEquilibrium {N : ℕ} (b : ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ) : Prop where
  sender_optimal : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m)
  receiver_optimal : ∀ m : Fin N, ∀ a : ℝ, condExpLoss σ m (y m) ≤ condExpLoss σ m a

/-- The Crawford–Sobel closed-form cutoffs `t j = j / N + 2 b j (j - N)`
(equation (23) of Crawford–Sobel 1982). -/
noncomputable def csCutoff (N : ℕ) (b : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / N + 2 * b * j * ((j : ℝ) - N)

/-- Receiver's ex-ante expected loss (mean squared error of the action as an estimate of
the state) under the uniform prior, when the sender uses `σ` and the receiver uses `y`. -/
noncomputable def receiverMSE {N : ℕ} (σ : ℝ → Fin N) (y : Fin N → ℝ) : ℝ :=
  ∫ θ, receiverLoss θ (y (σ θ)) ∂prior

/-- Example strategy for `b = 1/20`, `N = 3` (cutoffs `0, 2/15, 7/15, 1`): ties at both
interior cutoffs are sent to the lower cell. -/
noncomputable def exampleLow (θ : ℝ) : Fin 3 :=
  if θ ≤ 2 / 15 then 0 else if θ ≤ 7 / 15 then 1 else 2

/-- Example strategy for `b = 1/20`, `N = 3` (cutoffs `0, 2/15, 7/15, 1`): ties at both
interior cutoffs are sent to the upper cell. -/
noncomputable def exampleHigh (θ : ℝ) : Fin 3 :=
  if θ < 2 / 15 then 0 else if θ < 7 / 15 then 1 else 2

/-- Closed form of the posterior mean of the tilted prior on the interval between `p` and `q`
(proved equal to `∫ θ f / ∫ f` in `tiltCentroid_eq_ratio`); at `p = q` it equals `p`. -/
noncomputable def tiltCentroid (e p q : ℝ) : ℝ :=
  ((1 - e) * (p + q) / 2 + 2 * e * (p ^ 2 + p * q + q ^ 2) / 3) / (1 - e + e * (p + q))

end CrawfordSobel
