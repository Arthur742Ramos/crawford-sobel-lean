# crawford-sobel-lean: the Crawford–Sobel critical bias under general prior perturbations

A machine-checked (Lean 4 / Mathlib) research note on one question about the quadratic
Crawford–Sobel cheap-talk game:

> When the uniform prior over the sender's state is perturbed in an arbitrary direction, how does
> the largest conflict of interest compatible with `N`-action communication move?

## The results

The sender observes `θ ∈ [0,1]` and has upward bias `b ≥ 0`. Losses are `(a − θ)²` for the
receiver and `(a − θ − b)²` for the sender. The prior has density

    f_ε(θ) = 1 + ε h(θ)   on [0,1],

for a perturbation direction `h` and size `ε`. Let `b̄_N(ε)` be the **critical bias**: the
supremum of the biases `b ≥ 0` at which a size-`N` equilibrium exists (the equilibrium notion is
below). Write `x_i = i(i − 1)/(N(N − 1))` for the uniform critical cutoffs and
`d_j = Cov_{U[x_{j−1}, x_j]}(θ, h(θ))` for the uniform within-cell covariance of `θ` and `h` on the
`j`-th critical cell (`d_1 = 0`, since that cell is degenerate).

1. **Exact threshold derivative** (`h` continuous on `[0,1]`, `N ≥ 2`).

       b̄_N(0) = 1/(2N(N − 1)),      b̄_N'(0) = Σ_{j=1}^{N−1} (N − j)(d_j + d_{j+1}) / (N(N − 1)).

   So to first order only the within-cell slopes of `h` on the uniform critical partition matter,
   with heavier weight on low cells. The linear tilt `h = 2θ − 1` gives the earlier closed form
   `(N² − N + 1)/(9N²(N − 1)²)`.
2. **Smooth exact existence interval** (`h ∈ C¹[0,1]`, `N ≥ 2`). For every `ε` near `0` the set of
   biases admitting a size-`N` equilibrium is exactly `[0, b̄_N(ε))`, with `b̄_N(ε) > 0` and `b̄_N`
   continuously differentiable. In particular the threshold is attained by no equilibrium.
3. **Same mean and variance, opposite fate at a fixed bias** (`N = 3`, `b = 1/12`). Let
   `h(θ) = 20θ³ − 30θ² + 12θ − 1`, the shifted Legendre polynomial of degree 3. For every
   sufficiently small `ε > 0`, the priors `1 + εh` and `1 − εh` are both probability densities,
   positive on `[0,1]`, with the uniform mean `1/2` and variance `1/12`. Yet at bias `1/12` (the
   uniform three-cell threshold) a size-3 equilibrium exists under `1 + εh` and none exists under
   `1 − εh`. The slopes are `b̄_3'(0) = ±1/54`. On the critical cells `[0,0]`, `[0,1/3]`, `[1/3,1]`
   the covariances for `+h` are `0`, `1/27`, `0`.

### Equilibrium notion

A **size-`N` equilibrium** is a pure-strategy perfect Bayesian equilibrium with any finite message
set `Fin M` that induces exactly `N` distinct on-path actions:

* **Receiver:** after every message `m`, the action `y m` minimises expected loss among **all** real
  actions under the Bayes posterior `ProbabilityTheory.cond (genPrior h ε) (σ⁻¹' {m})`. After an
  off-path message (prior probability zero) the posterior is the zero measure, so the off-path
  action is unrestricted. This only enlarges the equilibrium set.
* **Sender:** every type `θ ∈ [0,1]` weakly prefers its own message to **every** message, on or off
  path. These are genuine global deviations, not just local indifference conditions.
* **Messages:** several messages may share an action (pooling), and off-path messages are allowed.
  The message sets `σ⁻¹{m}` must be null-measurable for the prior.
* **Size:** the number of distinct actions after messages with positive prior probability, as in
  Crawford–Sobel.
* **No mixing:** mixed sender strategies are not modelled.

**Density normalisation.** `genPrior h ε` is Lebesgue measure on `[0,1]` with density `1 + εh`, so
its total mass is `1 + ε∫₀¹h`. Results 1 and 2 do not assume `∫₀¹ h = 0`. Bayes conditioning is
invariant under rescaling the prior, so normalising does not change any equilibrium. When
`∫₀¹ h = 0` and `|ε|` is small, `f_ε` is a positive probability density. Result 3 states this
explicitly for both of its priors.

**Why null-measurability.** Without it the reduction to interval equilibria fails. Under the
uniform prior with `N = 2`, a Steinhaus-type non-measurable message set gives an equilibrium with
two on-path actions at bias `27/100`, above the interval threshold `1/4`
(`CrawfordSobel.GeneralTilt.genBiasSetPoolAny_ne`, library only). This explains the scope of the
results. It is not one of the results.

### Proof roadmap

The full argument is in [`research/GENERAL_TILT_THRESHOLD.md`](research/GENERAL_TILT_THRESHOLD.md).

1. **Receiver and sender on intervals.** On an interval cell the Bayes posterior has density
   `f_ε` restricted to the cell, so the receiver's unique best response is the centroid. Centroids
   are monotone in the endpoints, so indifference at every interior cutoff is equivalent to global
   sender optimality (`gen_isEquilibrium_iff`).
2. **All pure equilibria are interval equilibria** (`isIntervalStrategy_of_equilibrium`): once the
   `N` actions are ordered, each type's best action is determined by midpoints between actions.
3. **Message merging** (`genBiasSetPool_eq_genBiasSet`). With null-measurable message sets the
   receiver's moment conditions add across messages that share an action, and off-path messages
   can be dropped. So every size-`N` equilibrium merges into an `N`-cell interval equilibrium at
   the same bias, and conversely.
4. **Derivative by squeezing.** An exact identity for every equilibrium, a localisation near the
   uniform critical profile, and Knaster–Tarski existence from a linearised post-fixed profile
   bound `b̄_N(ε)` above and below to first order (`genCriticalBias_hasDerivAt`).
5. **C¹ branch.** Mathlib's C¹ implicit function theorem, with the first cutoff as a parameter,
   gives one C¹ branch of near-threshold equilibria along which the bias strictly decreases. Hence
   the bias set is exactly `[0, B(ε))` with `B` C¹ (`genCriticalBias_C1`).
6. **Example.** Explicit covariances for cubic `h` give the slopes `±1/54`. Combined with step 5 and
   `b̄_3(0) = 1/12`, this gives existence at `b = 1/12` for small `ε > 0` under `+h` and nonexistence
   under `−h`. Polynomial integrals give the moments.

## What Comparator checks

[`Challenge.lean`](Challenge.lean) holds the complete statement surface. It imports only Mathlib
and contains every definition the statements use, with docstrings: the losses, `critCut`,
`segMean`, `genCov`, `genDensity`, `genPrior`, `genPosterior`, `genCondExpLoss`,
`IsGenEquilibrium`, `onPathActions`, `genBiasSetPool`, `genCriticalBiasPool` and `shiftedLegendre3`.
It also contains three theorems in `CrawfordSobel.GeneralTilt.Main`, each with a deliberate `sorry`.
[`Solution.lean`](Solution.lean) is generated from it by
[`scripts/generate-solution.py`](scripts/generate-solution.py), replacing each `sorry` with one
call into the library [`GeneralTilt/Main.lean`](GeneralTilt/Main.lean). Solution imports only
`GeneralTilt.Main` and its dependencies.

| `CrawfordSobel.GeneralTilt.Main.…` | Statement |
|---|---|
| `genCriticalBiasPool_hasDerivAt` | `ContinuousOn h (Icc 0 1)`, `2 ≤ N` ⇒ `genCriticalBiasPool N h 0 = 1/(2N(N − 1))` and `HasDerivAt (genCriticalBiasPool N h) (Σ_{j ∈ [1, N−1]} (N − j)(genCov h x_{j−1} x_j + genCov h x_j x_{j+1}) / (N(N − 1))) 0`. |
| `genBiasSetPool_eventually_Ico` | `ContDiffOn ℝ 1 h (Icc 0 1)`, `2 ≤ N` ⇒ `∀ᶠ ε in 𝓝 0, genBiasSetPool N h ε = Ico 0 (genCriticalBiasPool N h ε) ∧ 0 < genCriticalBiasPool N h ε ∧ ContDiffAt ℝ 1 (genCriticalBiasPool N h) ε`. |
| `shiftedLegendre3_fixed_bias_separation` | `∃ ε₀ > 0, ∀ ε ∈ (0, ε₀)`: for `g = ±shiftedLegendre3`, `genPrior g ε` is a probability measure with density `> 0` on `[0,1]`, mean `1/2` and variance `1/12`; and `1/12 ∈ genBiasSetPool 3 shiftedLegendre3 ε`, `1/12 ∉ genBiasSetPool 3 (−shiftedLegendre3) ε`. |

`comparator.json` lists exactly these three theorems, no compared definitions, and permitted
axioms `propext`, `Quot.sound` and `Classical.choice`.

## Relation to the literature (not a priority claim)

The model is that of Crawford and Sobel (1982), Section 4. At `ε = 0` the value `b̄_N(0)` recovers
their bound `2bN(N − 1) < 1`. Known results that this note does **not** claim:

* **Cutoff comparison given existence.** Szalay (2012), *Strategic information transmission and
  stochastic orders*, SFB/TR 15 DP 386, Theorem 2. For two log-concave densities with a strictly
  increasing likelihood ratio and a positive bias, the cutoffs and actions are higher under the
  higher density, *provided each game has an equilibrium inducing `N` actions*. That theorem
  compares cutoffs **conditional on existence**. It does not say where existence stops, and its
  hypotheses exclude non-monotone perturbations such as `±(20θ³ − 30θ² + 12θ − 1)`.
* **Log-concave priors and the number of bins.** Kazıklı, Sarıtaş, Gezici, Linder and Yüksel
  (arXiv:2012.08265) give uniqueness and bounds on the number of bins for log-concave priors.
  Szalay (2012), Theorem 1 gives uniqueness. The two-cell threshold `b < E[θ]/2`
  (`1/4 + e/12` for the linear tilt, library only) is folklore.
* **Downward closedness in `b`** follows from Crawford–Sobel's condition (M), which holds for this
  prior. The Knaster–Tarski proof here is a different route, not a generalisation.

* **Existence transfer under MLR shifts.** Chen and Gordon, *Information transmission in nested
  sender–receiver games* (HAL hal-00973071, 2014; reported as *Economic Theory* 58(3), 2015),
  Theorem 1(i), stated without condition (M). If the receiver's prior MLR-dominates, existence of
  an `N`-cell equilibrium transfers, so the maximal size can only rise. For nondecreasing `h`
  this gives the **weak** sign `b̄_N(ε) ≥ b̄_N(0)` for `ε > 0`, consistent with result 1, where
  nondecreasing `h` makes every `d_j ≥ 0`. It says nothing about magnitudes or non-monotone `h`.

In the sources we checked we did not find a first-order formula for the `N`-cell existence
threshold under a prior perturbation, the exact smooth existence interval for this equilibrium
notion, or an example of priors with equal mean and variance and opposite threshold slopes. This
reports a limited search. This repository does not claim priority for any of these results.

## Library (machine-checked, outside the Comparator surface)

`lake build` compiles all of the following, but Comparator does not check it.

* **General perturbations, more statements** (`GeneralTilt/`):
  * the interval-equilibrium versions `genCriticalBias_hasDerivAt`,
    `genCriticalBias_hasDerivAt_of_continuousOn` and `genCriticalBias_hasDerivAt_C1`;
  * the full C¹ branch theorem `genCriticalBias_C1`, including the slope `−1/(2(N−1))` of the
    bias along the branch;
  * the all-pure-equilibria reduction `genBiasSetAll_eq_genBiasSet` and message merging
    `genBiasSetPool_eq_genBiasSet`;
  * the linear tilt recovered from the general formula, `tiltCriticalBias_hasDerivAt'`;
  * the equal-mean quadratic example `legendre2_threshold_derivative` (`N = 3`,
    `h = ±(6θ² − 6θ + 1)`, slopes `∓1/162`);
  * the measurability counterexample `genBiasSetPoolAny_ne` and `exists_not_nullMeasurableSet`.
* **Linear tilt, earlier release** (`CrawfordSobel/Tilt*.lean`). For `h = 2θ − 1` (`|e| < 1`), the
  earlier release of this repository compared these six theorems: the threshold structure
  `tiltBiasSet_threshold`, `tiltCriticalBias_zero`, the strict global signs
  `tiltCriticalBias_pos_gt` and `tiltCriticalBias_neg_lt`, the derivative
  `tiltCriticalBias_hasDerivAt`, and the `N = 3` separation `tilt_three_cells_at_uniform_critical`.
  They are unchanged and remain machine-checked here under the `CrawfordSobel.` prefix. See
  [`research/TILT_COMPARATIVE_STATICS.md`](research/TILT_COMPARATIVE_STATICS.md).
* **Uniform benchmark (Crawford–Sobel Section 4):** the posterior is uniform on each cell; the
  closed-form cutoffs `t_j = j/N + 2bj(j − N)` are necessary and sufficient; existence iff
  `2bN(N − 1) < 1`; uniqueness of cutoffs and actions; the welfare formula (25); and the paper's
  `b = 1/20` example (`Cutoffs`, `Posterior`, `Equilibrium`, `Welfare`, `Examples`).

Numerical cross-checks are in
[`research/general_tilt_threshold_check.py`](research/general_tilt_threshold_check.py) (needs
`sympy` and `mpmath`; not machine-checked).

## Repository layout

* `Challenge.lean`: definitions and the three compared statements. It imports only Mathlib.
* `Solution.lean`: the same statements with proofs, generated from `Challenge.lean`.
* `GeneralTilt/`, `GeneralTilt.lean`: the general-perturbation development.
  `GeneralTilt/Main.lean` proves the three compared statements. The Challenge definitions are
  verbatim copies of library definitions in `GeneralTilt/Sums.lean`, `Centroid.lean`, `Bayes.lean`,
  `Pooling.lean` and `Main.lean`.
* `CrawfordSobel/`, `CrawfordSobel.lean`: the uniform benchmark and the linear-tilt development.
  `CrawfordSobel/Defs.lean` holds the two loss functions shared with `Challenge.lean`.
* `research/`: the labelled research notes and numerical scripts (scripts are not machine-checked).
* `formalization.yaml`: metadata (v0.4), including sources, scope, divergences and alignment.
* `LICENSE`: Apache-2.0. Cited papers keep their own copyright.
* `scripts/`, `test/`, `Gemfile*`, `docbuild/`: checks and the documentation build, adapted from
  the [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) at commit
  `2891de4c48955af824969a263d31b25e7a9a1406`.
* `.github/workflows/ci.yml`: build, documentation (both libraries), metadata/licence and
  `lake comparator` jobs.
* `.github/workflows/palomar-preflight.yml`: Palomar's reusable workflow
  `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml` in `mode: full` on the exact
  pull-request head, pinned to `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. It is a mechanical
  preflight only: it holds no credentials and submits nothing.

## Pins

* Lean `leanprover/lean4:v4.36.0`.
* Mathlib tag `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
* doc-gen4 tag `v4.36.0` (in `docbuild/`).
* All dependency revisions are recorded in `lake-manifest.json` and `docbuild/lake-manifest.json`.

## Checking locally

```text
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh        # needs bwrap; uses the toolchain's NanoDa and con-ron
(cd docbuild && lake build CrawfordSobel:docs GeneralTilt:docs)
```

`lake build` reports exactly three `declaration uses 'sorry'` warnings, all in `Challenge.lean`.
These are the intended statement holes. The development and `Solution.lean` contain no `sorry`,
`admit`, custom axioms, `unsafe` or `implemented_by`. `#print axioms` on each compared theorem in
`Solution` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Status

`lake build` passes, and `lake comparator` is accepted by the Lean kernel, NanoDa and con-ron. A
passing check shows only that Lean accepts the recorded proofs of the recorded statements using the
permitted axioms. It does not establish that the definitions model the intended game. The
statements were audited by the authoring agent and have not had an independent human review.
