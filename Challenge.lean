module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The Crawford–Sobel critical bias under general prior perturbations

**Model.** Quadratic Crawford–Sobel cheap talk on `[0,1]`. The sender observes `θ`, has upward
bias `b ≥ 0` and loss `(a - (θ + b))²`; the receiver has loss `(a - θ)²` and chooses any real
action `a`. The prior is `genPrior h ε`: Lebesgue measure on `[0,1]` with density
`1 + ε h θ` (`genDensity`), for a perturbation direction `h : ℝ → ℝ` and size `ε : ℝ`.

**Equilibria.** A *size-`N` equilibrium* (`genBiasSetPool`) is a pure-strategy perfect Bayesian
equilibrium (`IsGenEquilibrium`) with any finite message set `Fin M`, whose message sets
`σ⁻¹{m}` are null-measurable for the prior, and which induces exactly `N` distinct on-path actions
(`onPathActions`: actions after messages with positive prior probability). Several messages may
share an action, and off-path messages are allowed. Equilibrium means:

* **receiver best response:** after every message `m`, `y m` minimises the expected loss among
  **all** real actions under the Bayes posterior `ProbabilityTheory.cond (genPrior h ε) (σ⁻¹' {m})`
  (`genCondExpLoss`); after an off-path message this posterior is the zero measure, so the off-path
  action is unrestricted;
* **sender optimality:** every type `θ ∈ [0,1]` weakly prefers its own message to **every** message
  `m : Fin M`, on or off path (genuine deviations, not only local indifference conditions).

Only pure strategies are considered; mixed sender strategies are not modelled.

**Normalisation.** `genPrior h ε` has total mass `1 + ε ∫₀¹ h`. The theorems on the critical bias
do not assume `∫₀¹ h = 0`: Bayes conditioning (`ProbabilityTheory.cond`) is invariant under
rescaling the prior, so the equilibrium set is unchanged by normalising. When `∫₀¹ h = 0` and `ε` is
small, `genPrior h ε` is a probability measure with positive density on `[0,1]`; the example
theorem states this explicitly.

**Critical bias.** `genCriticalBiasPool N h ε = sSup (genBiasSetPool N h ε)`. The uniform critical
cutoffs are `critCut N j = j (j - 1) / (N (N - 1))`, and `genCov h p q` is the uniform within-cell
covariance of `θ` and `h` on the cell between `p` and `q` (`0` when `p = q`).

**Statements checked by Comparator** (`CrawfordSobel.GeneralTilt.Main`):

* `genCriticalBiasPool_hasDerivAt`: for `h` continuous on `[0,1]` and `N ≥ 2`, the critical bias is
  `1/(2N(N-1))` at `ε = 0` and differentiable there with derivative
  `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N(N-1))`, `d_j = genCov h (critCut N (j-1)) (critCut N j)`;
* `genBiasSetPool_eventually_Ico`: for `h ∈ C¹[0,1]` and `N ≥ 2`, for all `ε` near `0` the bias set
  is exactly `[0, b̄(ε))` with `b̄(ε) > 0` and `b̄` C¹ at `ε`;
* `shiftedLegendre3_fixed_bias_separation`: for `N = 3`, `b = 1/12` and all small `ε > 0`, the
  priors `1 ± ε (20θ³ - 30θ² + 12θ - 1)` are positive probability densities on `[0,1]` with the
  uniform mean `1/2` and variance `1/12`, yet a size-3 equilibrium exists under `+` and none exists
  under `-`.
-/

@[expose] public section

namespace CrawfordSobel

open MeasureTheory ProbabilityTheory Set

/-- Sender's loss (negative von Neumann–Morgenstern utility) from action `a` in state `θ`
when the bias is `b`: `(a - (θ + b))²`. -/
def senderLoss (b θ a : ℝ) : ℝ := (a - (θ + b)) ^ 2

/-- Receiver's loss (negative utility) from action `a` in state `θ`: `(a - θ)²`. -/
def receiverLoss (θ a : ℝ) : ℝ := (a - θ) ^ 2

namespace GeneralTilt

open Filter Topology

/-- The uniform critical cutoffs `x_j = j (j - 1) / (N (N - 1))` (cell `0` collapsed). -/
noncomputable def critCut (N : ℕ) (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) - 1) / (N * ((N : ℝ) - 1))

/-- Mean of `φ` along the segment from `p` to `q`, parametrised by `u ∈ [0,1]`. -/
noncomputable def segMean (φ : ℝ → ℝ) (p q : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, φ (p + u * (q - p))

/-- Uniform within-cell covariance of `θ` and `h` on the cell between `p` and `q`. -/
noncomputable def genCov (h : ℝ → ℝ) (p q : ℝ) : ℝ :=
  segMean (fun θ => θ * h θ) p q - (p + q) / 2 * segMean h p q

/-- Prior density `1 + ε h θ`. -/
def genDensity (h : ℝ → ℝ) (ε θ : ℝ) : ℝ := 1 + ε * h θ

/-- The prior with density `1 + ε h` on `[0,1]`. -/
noncomputable def genPrior (h : ℝ → ℝ) (ε : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun θ => ENNReal.ofReal (genDensity h ε θ)

/-- Bayes posterior after message `m`. -/
noncomputable def genPosterior {N : ℕ} (h : ℝ → ℝ) (ε : ℝ) (σ : ℝ → Fin N) (m : Fin N) :
    Measure ℝ :=
  ProbabilityTheory.cond (genPrior h ε) (σ ⁻¹' {m})

/-- Receiver's conditional expected loss of action `a` after message `m`. -/
noncomputable def genCondExpLoss {N : ℕ} (h : ℝ → ℝ) (ε : ℝ) (σ : ℝ → Fin N) (m : Fin N)
    (a : ℝ) : ℝ :=
  ∫ θ, receiverLoss θ a ∂(genPosterior h ε σ m)

/-- Pure-strategy perfect Bayesian equilibrium under the prior `1 + ε h`. -/
structure IsGenEquilibrium {N : ℕ} (h : ℝ → ℝ) (ε b : ℝ) (σ : ℝ → Fin N) (y : Fin N → ℝ) :
    Prop where
  sender_optimal : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : Fin N, senderLoss b θ (y (σ θ)) ≤ senderLoss b θ (y m)
  receiver_optimal : ∀ m : Fin N, ∀ a : ℝ,
    genCondExpLoss h ε σ m (y m) ≤ genCondExpLoss h ε σ m a

open Classical in
/-- Actions induced by messages sent with positive prior probability. -/
noncomputable def onPathActions {M : ℕ} (h : ℝ → ℝ) (ε : ℝ) (σ : ℝ → Fin M) (y : Fin M → ℝ) :
    Finset ℝ :=
  (Finset.univ.filter fun m => 0 < genPrior h ε (σ ⁻¹' {m})).image y

/-- Biases admitting a size-`N` equilibrium with any finite message set: a pure-strategy
equilibrium with null-measurable message sets and exactly `N` distinct on-path actions. -/
def genBiasSetPool (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ ∃ (M : ℕ) (σ : ℝ → Fin M) (y : Fin M → ℝ),
    (∀ m, NullMeasurableSet (σ ⁻¹' {m}) (genPrior h ε)) ∧ IsGenEquilibrium h ε b σ y ∧
      (onPathActions h ε σ y).card = N}

/-- The critical bias over all size-`N` equilibria with any finite message set. -/
noncomputable def genCriticalBiasPool (N : ℕ) (h : ℝ → ℝ) (ε : ℝ) : ℝ :=
  sSup (genBiasSetPool N h ε)

/-- The shifted Legendre polynomial of degree 3, `20θ³ - 30θ² + 12θ - 1`. It is orthogonal on
`[0,1]` to `1`, `θ` and `θ²`. -/
def shiftedLegendre3 (θ : ℝ) : ℝ := 20 * θ ^ 3 - 30 * θ ^ 2 + 12 * θ - 1

namespace Main

variable {N : ℕ} {h : ℝ → ℝ}

/-- **Exact threshold derivative.** For `h` continuous on `[0,1]` and `N ≥ 2`, the critical bias
of size-`N` equilibria (any finite message set, null-measurable message sets) under the prior
`1 + ε h` equals the Crawford–Sobel value `1/(2N(N-1))` at `ε = 0` and is differentiable there with
derivative `∑_{j=1}^{N-1} (N - j)(d_j + d_{j+1}) / (N(N-1))`, where
`d_j = genCov h (critCut N (j-1)) (critCut N j)` (so `d_1 = 0`). -/
theorem genCriticalBiasPool_hasDerivAt (hh : ContinuousOn h (Set.Icc 0 1)) (hN : 2 ≤ N) :
    genCriticalBiasPool N h 0 = 1 / (2 * N * ((N : ℝ) - 1)) ∧
      HasDerivAt (fun ε => genCriticalBiasPool N h ε)
        ((∑ j ∈ Finset.Icc 1 (N - 1), ((N : ℝ) - j) *
          (genCov h (critCut N (j - 1)) (critCut N j) +
            genCov h (critCut N j) (critCut N (j + 1)))) / (N * ((N : ℝ) - 1))) 0 := by
  sorry

/-- **Smooth exact existence interval.** For `h ∈ C¹[0,1]` and `N ≥ 2`, for every `ε` near `0` the
set of biases admitting a size-`N` equilibrium is exactly `[0, b̄(ε))`, where
`b̄ = genCriticalBiasPool N h` is positive at `ε` and continuously differentiable at `ε`. -/
theorem genBiasSetPool_eventually_Ico (hh : ContDiffOn ℝ 1 h (Set.Icc (0 : ℝ) 1)) (hN : 2 ≤ N) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      genBiasSetPool N h ε = Set.Ico 0 (genCriticalBiasPool N h ε) ∧
      0 < genCriticalBiasPool N h ε ∧
      ContDiffAt ℝ 1 (fun e => genCriticalBiasPool N h e) ε := by
  sorry

/-- **Same mean and variance, opposite fate of three-cell talk at `b = 1/12`.** For every
sufficiently small `ε > 0`, both priors `1 + ε h` and `1 - ε h`, `h = shiftedLegendre3`, are
probability measures on `[0,1]` with positive density there and with the uniform mean `1/2` and
variance `1/12`. Yet at the bias `1/12` (the uniform critical bias for `N = 3`) a size-3
equilibrium exists under `1 + ε h`, and none exists under `1 - ε h`. -/
theorem shiftedLegendre3_fixed_bias_separation :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      (∀ g ∈ ({shiftedLegendre3, fun θ => -shiftedLegendre3 θ} : Set (ℝ → ℝ)),
        IsProbabilityMeasure (genPrior g ε) ∧ (∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < genDensity g ε θ) ∧
        ∫ θ, θ ∂(genPrior g ε) = 1 / 2 ∧ ∫ θ, (θ - 1 / 2) ^ 2 ∂(genPrior g ε) = 1 / 12) ∧
      (1 / 12 : ℝ) ∈ genBiasSetPool 3 shiftedLegendre3 ε ∧
      (1 / 12 : ℝ) ∉ genBiasSetPool 3 (fun θ => -shiftedLegendre3 θ) ε := by
  sorry

end Main

end GeneralTilt

end CrawfordSobel
