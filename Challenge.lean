module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Crawford–Sobel (1982): uniform–quadratic example and a linearly tilted prior

Source: Vincent P. Crawford and Joel Sobel, *Strategic Information Transmission*,
Econometrica 50(6) (1982), 1431–1451, Section 4 "An Example", pp. 1440–1442,
equations (20)–(25).

**Model.** The state `θ` is uniform on `[0,1]`. The sender observes `θ` and sends a message
`m ∈ Fin N`; the receiver then chooses an action `a ∈ ℝ`. The receiver's loss is `(a - θ)²`,
the sender's loss is `(a - (θ + b))²`, with bias `b` (the advertised existence results assume
`b ≥ 0`).

**Scope.** Only pure-strategy equilibria whose sender strategy is an *ordered interval
partition* of `[0,1]` into `N` cells of positive length are studied: `IsCutoffs N t` says
`0 = t 0 < t 1 < ⋯ < t N = 1`, and `IsIntervalStrategy t σ` says every type `θ ∈ [0,1]` sends
the index of a closed cell `[t j, t (j+1)]` containing it, so either tie assignment at an
interior cutoff is allowed. Equilibrium (`IsEquilibrium`) is the genuine pure-strategy Bayesian
equilibrium condition: global sender optimality against *every* message for *every* type in
`[0,1]`, and receiver optimality against *every* real action under the Bayes posterior
`prior[|σ⁻¹ {m}]`. Nothing here is claimed about general priors or utilities, mixed
strategies, non-interval strategies, or the general Crawford–Sobel theorem. For `b = 0` the
results only concern finite-`N` interval equilibria; they do not rule out a fully revealing
equilibrium (which is outside the finite-message model).

**Beyond the uniform benchmark.** The last block of statements replaces the uniform prior by the
linearly tilted density `1 + e (2θ - 1)` (`|e| < 1`), keeping the genuine Bayes posterior and
all-action sender optimality. It characterises equilibria, gives the exact two-cell threshold,
proves that the equilibrium bias set is an initial segment with supremum `tiltCriticalBias N e`,
proves the global sign of `tiltCriticalBias N e - 1/(2N(N-1))` for every `N ≥ 2`, and proves that
`e ↦ tiltCriticalBias N e` is differentiable at `0` with derivative
`(N² - N + 1) / (9 N² (N - 1)²)`. Because `tiltCriticalBias` is a supremum over *all* size-`N`
interval equilibria, this derivative statement leaves no room for other equilibrium branches.

The declarations below `CrawfordSobel.Main` are the statements checked by Comparator.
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

/-! ## Linearly tilted prior (beyond the uniform benchmark) -/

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

/-- Closed form of the posterior mean of the tilted prior on the interval between `p` and `q`
(proved equal to `∫ θ f / ∫ f` in `tiltCentroid_eq_ratio`); at `p = q` it equals `p`. -/
noncomputable def tiltCentroid (e p q : ℝ) : ℝ :=
  ((1 - e) * (p + q) / 2 + 2 * e * (p ^ 2 + p * q + q ^ 2) / 3) / (1 - e + e * (p + q))

/-- The set of biases `b ≥ 0` for which a size-`N` interval equilibrium with positive-length
cells exists under the tilted prior. -/
def tiltBiasSet (N : ℕ) (e : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
    IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y}

/-- The critical bias for size-`N` communication under the tilted prior: the supremum of
`tiltBiasSet N e`. -/
noncomputable def tiltCriticalBias (N : ℕ) (e : ℝ) : ℝ := sSup (tiltBiasSet N e)

namespace Main

variable {N : ℕ} {t : ℕ → ℝ} {b : ℝ}

/-! ## The receiver: Bayes posterior and best response -/

/-- **Posterior is uniform on the cell.** For an interval strategy, the Bayes posterior after
message `m` is Lebesgue measure conditioned on the cell `[t m, t (m+1)]`, i.e. the uniform
distribution on the cell, whatever the tie assignment at the cutoffs. -/
theorem posterior_eq_uniform {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) :
    posterior σ m = ProbabilityTheory.cond volume (Icc (t m) (t ((m : ℕ) + 1))) := by
  sorry

/-- The receiver's conditional expected loss is the normalised integral of the loss over the
cell: `(t (m+1) - t m)⁻¹ ∫_{t m}^{t (m+1)} (a - θ)² dθ`. -/
theorem condExpLoss_eq_normalized_integral {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    condExpLoss σ m a =
      (t ((m : ℕ) + 1) - t m)⁻¹ * ∫ θ in t m..t ((m : ℕ) + 1), (a - θ) ^ 2 := by
  sorry

/-- Closed form of the receiver's conditional expected loss: squared distance to the cell
midpoint plus the variance `L² / 12` of the uniform distribution on a cell of length `L`. -/
theorem condExpLoss_eq {σ : ℝ → Fin N} (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ)
    (m : Fin N) (a : ℝ) :
    condExpLoss σ m a =
      (a - (t m + t ((m : ℕ) + 1)) / 2) ^ 2 + (t ((m : ℕ) + 1) - t m) ^ 2 / 12 := by
  sorry

/-- **Unique receiver best response.** After message `m`, an action minimises the receiver's
posterior expected loss among all real actions iff it is the cell midpoint. -/
theorem receiver_bestResponse_iff {σ : ℝ → Fin N} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    (∀ a' : ℝ, condExpLoss σ m a ≤ condExpLoss σ m a') ↔ a = (t m + t ((m : ℕ) + 1)) / 2 := by
  sorry

/-! ## Necessary conditions derived from global obedience -/

/-- **Cutoff indifference.** In any equilibrium with an interval strategy, the type at an
interior cutoff `t (i+1)` is indifferent between the actions of the two adjacent cells. -/
theorem cutoff_indifference {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) {i : ℕ} (hi : i + 1 < N) :
    senderLoss b (t (i + 1)) (y ⟨i, Nat.lt_of_succ_lt hi⟩) = senderLoss b (t (i + 1)) (y ⟨i + 1, hi⟩) := by
  sorry

/-- **Recurrence (Crawford–Sobel (21)).** In any equilibrium with an interval strategy,
`t (i+2) = 2 t (i+1) - t i + 4 b` for `i + 2 ≤ N`. -/
theorem cutoff_recurrence {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) {i : ℕ} (hi : i + 2 ≤ N) :
    t (i + 2) = 2 * t (i + 1) - t i + 4 * b := by
  sorry

/-- **Closed form (Crawford–Sobel (23)).** In any equilibrium with an interval strategy,
`t j = j / N + 2 b j (j - N)` for `0 ≤ j ≤ N`. -/
theorem cutoffs_eq_csCutoff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    ∀ j ≤ N, t j = csCutoff N b j := by
  sorry

/-! ## Characterisation, existence and uniqueness -/

/-- **Characterisation.** For ordered positive-length cutoffs `t` and *any* interval strategy
`σ` for them (any boundary tie assignment), `(σ, y)` is an equilibrium iff the cutoffs are the
closed form `j / N + 2 b j (j - N)` and every action is the corresponding cell midpoint. -/
theorem isEquilibrium_iff {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) :
    IsEquilibrium b σ y ↔
      (∀ j ≤ N, t j = csCutoff N b j) ∧ ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2 := by
  sorry

/-- **Existence.** For `N ≥ 1` and `b ≥ 0`, an equilibrium with an ordered interval partition
into `N` positive-length cells exists iff `2 b N (N - 1) < 1`. -/
theorem exists_equilibrium_iff (hN : 1 ≤ N) (hb : 0 ≤ b) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
        IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y) ↔
      2 * b * N * ((N : ℝ) - 1) < 1 := by
  sorry

/-- **Uniqueness.** Two size-`N` interval equilibria (same `b`) have the same cutoffs on
`{0, …, N}` and the same actions. -/
theorem equilibrium_unique {t t' : ℕ → ℝ} {σ σ' : ℝ → Fin N} {y y' : Fin N → ℝ}
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y)
    (ht' : IsCutoffs N t') (hσ' : IsIntervalStrategy t' σ') (he' : IsEquilibrium b σ' y') :
    (∀ j ≤ N, t j = t' j) ∧ y = y' := by
  sorry

/-- **Boundary.** If `2 b N (N - 1) = 1`, the closed-form first cell `[t 0, t 1]` has zero
width. -/
theorem csCutoff_one_eq_zero_of_boundary (hN : 1 ≤ N) (hbd : 2 * b * N * ((N : ℝ) - 1) = 1) :
    csCutoff N b 1 = 0 ∧ csCutoff N b 0 = 0 := by
  sorry

/-- **Boundary.** If `b ≥ 0` and `2 b N (N - 1) = 1`, there is no size-`N` interval
equilibrium with positive-length cells. -/
theorem not_exists_equilibrium_of_boundary (hN : 1 ≤ N) (hb : 0 ≤ b)
    (hbd : 2 * b * N * ((N : ℝ) - 1) = 1) :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
        IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y := by
  sorry

/-- **Babbling.** The `N = 1` (uninformative) equilibrium exists for every `b ≥ 0`. -/
theorem exists_babbling (hb : 0 ≤ b) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 1) (y : Fin 1 → ℝ),
      IsCutoffs 1 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium b σ y := by
  sorry

/-- **Aligned preferences.** For `b = 0`, a size-`N` interval equilibrium exists for every
finite `N ≥ 1`; its cutoffs are `j / N`. (Nothing is claimed about fully revealing play.) -/
theorem exists_equilibrium_of_b_eq_zero (hN : 1 ≤ N) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium 0 σ y) ∧
      ∀ j : ℕ, csCutoff N 0 j = (j : ℝ) / N := by
  sorry

/-! ## Ex-ante receiver welfare -/

/-- **Ex-ante MSE from uniform integrals.** For any interval strategy with midpoint actions,
the receiver's ex-ante expected loss is `∑_{j<N} (t (j+1) - t j)³ / 12`. -/
theorem receiverMSE_eq_sum_cubes {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (hy : ∀ m : Fin N, y m = (t m + t ((m : ℕ) + 1)) / 2) :
    receiverMSE σ y = ∑ j ∈ Finset.range N, (t (j + 1) - t j) ^ 3 / 12 := by
  sorry

/-- **Exact equilibrium MSE (Crawford–Sobel (25)).** In any size-`N` interval equilibrium the
receiver's ex-ante expected loss is `(1 / N² + 4 b² (N² - 1)) / 12`. -/
theorem receiverMSE_of_isEquilibrium {σ : ℝ → Fin N} {y : Fin N → ℝ} (ht : IsCutoffs N t)
    (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y) :
    receiverMSE σ y = (1 / (N : ℝ) ^ 2 + 4 * b ^ 2 * ((N : ℝ) ^ 2 - 1)) / 12 := by
  sorry

/-- **Strict welfare improvement.** If, for the same `b`, a size-`N` and a size-`N+1` interval
equilibrium exist (`N ≥ 1`), the receiver's ex-ante expected loss is strictly lower in the
size-`N+1` equilibrium. -/
theorem receiverMSE_lt_of_succ (hN : 1 ≤ N) {t t' : ℕ → ℝ} {σ : ℝ → Fin N} {y : Fin N → ℝ}
    {σ' : ℝ → Fin (N + 1)} {y' : Fin (N + 1) → ℝ}
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (he : IsEquilibrium b σ y)
    (ht' : IsCutoffs (N + 1) t') (hσ' : IsIntervalStrategy t' σ') (he' : IsEquilibrium b σ' y') :
    receiverMSE σ' y' < receiverMSE σ y := by
  sorry

/-! ## Exact rational examples -/

/-- Positive example `b = 1/20`, `N = 3` (`2 b N (N-1) = 3/5 < 1`): cutoffs `0, 2/15, 7/15, 1`,
and *every* interval strategy for them, with actions `1/15, 3/10, 11/15`, is an equilibrium. -/
theorem example_isEquilibrium :
    (csCutoff 3 (1 / 20) 0 = 0 ∧ csCutoff 3 (1 / 20) 1 = 2 / 15 ∧
      csCutoff 3 (1 / 20) 2 = 7 / 15 ∧ csCutoff 3 (1 / 20) 3 = 1) ∧
    IsCutoffs 3 (csCutoff 3 (1 / 20)) ∧
    ∀ σ : ℝ → Fin 3, IsIntervalStrategy (csCutoff 3 (1 / 20)) σ →
      IsEquilibrium (1 / 20) σ ![1 / 15, 3 / 10, 11 / 15] ∧
        receiverMSE σ ![1 / 15, 3 / 10, 11 / 15] = 43 / 2700 := by
  sorry

/-- Both boundary tie assignments are valid in the positive example: the cutoff types
`2/15` and `7/15` send the lower message under `exampleLow` and the upper message under
`exampleHigh`, and both are equilibria. -/
theorem example_both_tie_assignments :
    IsIntervalStrategy (csCutoff 3 (1 / 20)) exampleLow ∧
      IsIntervalStrategy (csCutoff 3 (1 / 20)) exampleHigh ∧
      IsEquilibrium (1 / 20) exampleLow ![1 / 15, 3 / 10, 11 / 15] ∧
      IsEquilibrium (1 / 20) exampleHigh ![1 / 15, 3 / 10, 11 / 15] ∧
      exampleLow (2 / 15) = 0 ∧ exampleHigh (2 / 15) = 1 ∧
      exampleLow (7 / 15) = 1 ∧ exampleHigh (7 / 15) = 2 := by
  sorry

/-- For `b = 1/20` there is no size-4 interval equilibrium (`2 · (1/20) · 4 · 3 = 6/5 ≥ 1`). -/
theorem example_no_size_four :
    ¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 4) (y : Fin 4 → ℝ),
        IsCutoffs 4 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 20) σ y := by
  sorry

/-- Zero-width boundary example `b = 1/12`, `N = 3` (`2 b N (N-1) = 1`): the closed-form first
cell is `[0, 0]`, no size-3 interval equilibrium exists, but a size-2 one does. -/
theorem example_zero_width :
    csCutoff 3 (1 / 12) 0 = 0 ∧ csCutoff 3 (1 / 12) 1 = 0 ∧
      (¬ ∃ (t : ℕ → ℝ) (σ : ℝ → Fin 3) (y : Fin 3 → ℝ),
        IsCutoffs 3 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 12) σ y) ∧
      (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
        IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsEquilibrium (1 / 12) σ y) := by
  sorry


/-! ## Beyond the uniform benchmark: the linearly tilted prior `1 + e (2θ - 1)`

Everything below uses a genuine non-uniform prior (Lebesgue measure on `[0,1]` with density
`1 + e (2θ - 1)`, `|e| < 1`), the genuine Bayes posterior, receiver optimality over all real
actions and sender optimality against every message for every type. -/

/-- With no tilt the tilted prior is the uniform prior. -/
theorem tiltPrior_zero : tiltPrior 0 = prior := by
  sorry

/-- The closed-form `tiltCentroid` is the posterior mean `∫ θ f / ∫ f` of the tilted density on a
nondegenerate interval in `[0,1]`. -/
theorem tiltCentroid_eq_ratio {e p q : ℝ} (he1 : -1 < e) (he2 : e < 1) (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ 1) :
    tiltCentroid e p q = (∫ θ in p..q, θ * tiltDensity e θ) / ∫ θ in p..q, tiltDensity e θ := by
  sorry

/-- **Unique receiver best response under the tilted prior.** After message `m` of an interval
strategy, an action minimises the receiver's Bayes-posterior expected loss among all real actions
iff it is the posterior mean of the cell. -/
theorem tilt_receiver_bestResponse_iff {e : ℝ} {σ : ℝ → Fin N} (he1 : -1 < e) (he2 : e < 1)
    (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) (m : Fin N) (a : ℝ) :
    (∀ a' : ℝ, tiltCondExpLoss e σ m a ≤ tiltCondExpLoss e σ m a') ↔
      a = tiltCentroid e (t m) (t ((m : ℕ) + 1)) := by
  sorry

/-- **Characterisation under the tilted prior.** For any interval strategy (any tie assignment),
`(σ, y)` is an equilibrium iff every action is its cell's posterior mean and every interior cutoff
type is indifferent between the two adjacent actions. -/
theorem tilt_isEquilibrium_iff {e : ℝ} {σ : ℝ → Fin N} {y : Fin N → ℝ} (he1 : -1 < e)
    (he2 : e < 1) (ht : IsCutoffs N t) (hσ : IsIntervalStrategy t σ) :
    IsTiltEquilibrium e b σ y ↔
      (∀ m : Fin N, y m = tiltCentroid e (t m) (t ((m : ℕ) + 1))) ∧
        ∀ i, i + 1 < N →
          tiltCentroid e (t i) (t (i + 1)) + tiltCentroid e (t (i + 1)) (t (i + 2)) =
            2 * (t (i + 1) + b) := by
  sorry

/-- **Downward closedness in the bias**: if a size-`N` tilted equilibrium exists at bias `b₁`,
one exists at every `b ∈ [0, b₁]`. (Proved by a monotone best-reply / Knaster–Tarski argument
that does not invoke Crawford–Sobel's condition (M); (M) does hold for this log-concave prior, so
this is a remark about the proof, not a generalisation.) -/
theorem tilt_exists_of_le {e b₁ : ℝ} (he1 : -1 < e) (he2 : e < 1) (hb : 0 ≤ b) (hbb : b ≤ b₁)
    (h : ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b₁ σ y) :
    ∃ (t : ℕ → ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ),
      IsCutoffs N t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y := by
  sorry

/-- **Two cells, exact.** Under the tilted prior a size-2 interval equilibrium exists iff
`b < 1/4 + e/12`. -/
theorem tilt_two_cells_iff {e : ℝ} (he1 : -1 < e) (he2 : e < 1) (hb : 0 ≤ b) :
    (∃ (t : ℕ → ℝ) (σ : ℝ → Fin 2) (y : Fin 2 → ℝ),
      IsCutoffs 2 t ∧ IsIntervalStrategy t σ ∧ IsTiltEquilibrium e b σ y) ↔
      b < 1 / 4 + e / 12 := by
  sorry

/-- **Threshold structure.** For `N ≥ 2`, the set of biases admitting a size-`N` tilted
equilibrium is `[0, tiltCriticalBias N e)` or `[0, tiltCriticalBias N e]`. -/
theorem tiltBiasSet_threshold {e : ℝ} (hN : 2 ≤ N) (he1 : -1 < e) (he2 : e < 1) :
    (∀ b, 0 ≤ b → b < tiltCriticalBias N e → b ∈ tiltBiasSet N e) ∧
      ∀ b ∈ tiltBiasSet N e, b ≤ tiltCriticalBias N e := by
  sorry

/-- With no tilt the critical bias is the uniform one, `1 / (2 N (N - 1))`. -/
theorem tiltCriticalBias_zero (hN : 2 ≤ N) :
    tiltCriticalBias N 0 = 1 / (2 * N * ((N : ℝ) - 1)) := by
  sorry

/-- **Global sign, upward tilt.** For every `N ≥ 2` and `0 < e < 1`, the critical bias strictly
exceeds the uniform one. -/
theorem tiltCriticalBias_pos_gt {e : ℝ} (hN : 2 ≤ N) (he0 : 0 < e) (he2 : e < 1) :
    1 / (2 * N * ((N : ℝ) - 1)) < tiltCriticalBias N e := by
  sorry

/-- **Global sign, downward tilt.** For every `N ≥ 2` and `-1 < e < 0`, the critical bias is
strictly below the uniform one. -/
theorem tiltCriticalBias_neg_lt {e : ℝ} (hN : 2 ≤ N) (he1 : -1 < e) (he0 : e < 0) :
    tiltCriticalBias N e < 1 / (2 * N * ((N : ℝ) - 1)) := by
  sorry

/-- **Sharp first-order comparative static.** For every `N ≥ 2` the critical bias is
differentiable in the tilt at `e = 0`, with derivative `(N² - N + 1) / (9 N² (N - 1)²)`. -/
theorem tiltCriticalBias_hasDerivAt (hN : 2 ≤ N) :
    HasDerivAt (tiltCriticalBias N)
      (((N : ℝ) ^ 2 - N + 1) / (9 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2)) 0 := by
  sorry

end Main

end CrawfordSobel
