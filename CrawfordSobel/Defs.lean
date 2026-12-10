module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for the uniform–quadratic Crawford–Sobel model

These definitions are repeated verbatim in `Challenge.lean`; Comparator checks
that the two copies agree.  See `Challenge.lean` for the full documentation.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

/-- The common prior: the state `θ` is uniformly distributed on `[0,1]`, i.e. Lebesgue
measure restricted to `[0,1]` (a probability measure). -/
noncomputable def prior : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Sender's loss (negative von Neumann–Morgenstern utility) from action `a` in state `θ`
when the bias is `b`: `(a - (θ + b))²`. -/
def senderLoss (b θ a : ℝ) : ℝ := (a - (θ + b)) ^ 2

/-- Receiver's loss (negative utility) from action `a` in state `θ`: `(a - θ)²`. -/
def receiverLoss (θ a : ℝ) : ℝ := (a - θ) ^ 2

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

end CrawfordSobel
