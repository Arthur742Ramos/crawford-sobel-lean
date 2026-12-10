# crawford-sobel-lean: prior skew and the existence of cheap-talk equilibria

A machine-checked (Lean 4 / Mathlib) research note on one question about the quadratic
Crawford–Sobel cheap-talk game:

> When the prior over the sender's state is skewed away from uniform, does an `N`-cell
> equilibrium survive larger or smaller conflicts of interest?

## The result

The sender observes `θ ∈ [0,1]` and has upward bias `b ≥ 0`. The losses are `(a − θ)²` for the
receiver and `(a − θ − b)²` for the sender. The uniform prior is replaced by the linearly tilted
density

    f_e(θ) = 1 + e(2θ − 1),   −1 < e < 1,

which puts more weight on high states when `e > 0` and on low states when `e < 0`. Let
`b̄_N(e)` be the **critical bias**: the supremum of the biases `b ≥ 0` at which an equilibrium
with `N` positive-length interval cells exists. For every `N ≥ 2` the following are proved.

1. **Derivative at the uniform prior (exact).**

       d b̄_N / de |_{e=0} = (N² − N + 1) / (9 N² (N − 1)²).

   The values are `1/12`, `7/324`, `13/1296` and `7/1200` for `N = 2, 3, 4, 5`. Relative to
   `b̄_N(0)` the elasticity is `2(N² − N + 1)/(9N(N − 1))`, which falls from `1/3` at `N = 2`
   toward `2/9`.
2. **Global sign relative to uniform.** `b̄_N(e) > b̄_N(0)` for **every** `e ∈ (0,1)`, and
   `b̄_N(e) < b̄_N(0)` for **every** `e ∈ (−1,0)`. Each tilt is compared with the uniform prior
   only. Nothing is proved about two nonzero tilts, and strict monotonicity of `e ↦ b̄_N(e)` is
   **not** claimed. The exception is `N = 2`, where the library's exact threshold
   `tilt_two_cells_iff` (`b < 1/4 + e/12`) makes it immediate.
3. **Threshold and normalisation.** The set of biases supporting an `N`-cell equilibrium is
   `[0, b̄_N(e))` or `[0, b̄_N(e)]`, and `b̄_N(0) = 1/(2N(N − 1))`, the Crawford–Sobel bound.
4. **A concrete separation, `N = 3`.** At the fixed bias `b = 1/12` (the uniform critical bias for
   three cells), a three-cell equilibrium exists when `e = +1/2` but not when `e = 0` or
   `e = −1/2`.

### Economic meaning

An upward-biased sender is easier to accommodate when the prior also leans upward. Inside each
cell, the receiver's posterior mean then sits above the cell's midpoint, in the direction the
sender wants to push. In the uniform game each cell must be `4b` wider than the one before it
for the boundary types to be indifferent. Under an upward tilt the required growth is smaller,
so an `N`-cell partition still fits into `[0,1]` at somewhat larger biases. A downward tilt works
against the sender's bias and has the opposite effect. To first order a tilt `e` moves the
critical bias by roughly `2e/9` to `e/3` of its uniform value. For example, `e = 0.1` raises
`b̄_3` from `1/12 ≈ 0.0833` by about `0.0022` (first order only).

### Theorem and proof roadmap

The equilibrium notion is the genuine one. The receiver's action after message `m` minimises
expected loss over **all** real actions under the Bayes posterior
`ProbabilityTheory.cond (tiltPrior e) (σ⁻¹' {m})`, and **every** type in `[0,1]` weakly prefers
its own message to **every** message. Sender strategies are ordered interval partitions with `N`
cells of positive length, with either tie assignment at a cutoff. Because `b̄_N(e)` is a supremum
over all such equilibria, the statements cover every equilibrium in the class, not one branch.

1. **Receiver.** On an interval cell the Bayes posterior is the tilted density restricted to the
   cell, so the unique best response is the cell centroid `y(p,q) = ∫θf/∫f`.
2. **Sender.** Centroids are jointly increasing in the cell endpoints. Hence indifference of every
   interior cutoff type is equivalent to global sender optimality.
3. **Downward closedness and threshold.** The best-reply map on cutoff profiles is monotone, and
   Knaster–Tarski gives a fixed point above any post-fixed profile. So existence at `b₁` gives
   existence at every `b ∈ [0, b₁]`, and the bias set is an interval with supremum `b̄_N(e)`.
4. **Existence (lower bounds on `b̄`).** Explicit post-fixed cutoff profiles give existence
   beyond `b̄_N(0)` for every `e ∈ (0,1)`. The profiles are the collapsed uniform partition
   `j(j − 1)/(N(N − 1))` with a quartic correction in `j`. For small `|e|` of either sign they give existence up to a bound that is
   first-order sharp.
5. **Nonexistence (upper bounds on `b̄`).** Each equilibrium satisfies the width recurrence
   `w_{i+1} − w_i = 4b − 2(δ_i + δ_{i+1})`, where `δ_i` is the offset of the cell centroid from
   its midpoint. Two-sided bounds on `δ_i` then give, for every equilibrium,
   `2bN(N−1) + 8|e|N(N−1)(N²−N+1)b²/(9(1−e)) < 1` when `e ≤ 0`, and a matching first-order-sharp
   bound for small `e > 0`.
6. **Squeeze.** On each side of `e = 0` the difference quotient `(b̄_N(e) − b̄_N(0))/e` lies between
   an existence bound and a nonexistence bound. All four bounds are continuous at `0` with
   common value `(N² − N + 1)/(9N²(N − 1)²)`, which gives the derivative. Steps 4 and 5 with
   strict margins give the global signs.

## What Comparator checks

[`Challenge.lean`](Challenge.lean) holds the complete statement surface: every definition the
statements use (losses, cutoffs, interval strategies, tilted prior, Bayes posterior, equilibrium,
bias set, critical bias), with docstrings, and six theorems in `CrawfordSobel.Main`, each with a
deliberate `sorry`. [`Solution.lean`](Solution.lean) is generated from it by
[`scripts/generate-solution.py`](scripts/generate-solution.py), replacing each `sorry` with one
call into the library.

| `CrawfordSobel.Main.…` | Statement |
|---|---|
| `tiltBiasSet_threshold` | For `N ≥ 2`, `\|e\| < 1`: every `0 ≤ b < b̄_N(e)` supports an equilibrium, and every supported `b` is `≤ b̄_N(e)`. |
| `tiltCriticalBias_zero` | `b̄_N(0) = 1/(2N(N − 1))`. |
| `tiltCriticalBias_pos_gt` | `0 < e < 1` ⇒ `1/(2N(N − 1)) < b̄_N(e)`. |
| `tiltCriticalBias_neg_lt` | `−1 < e < 0` ⇒ `b̄_N(e) < 1/(2N(N − 1))`. |
| `tiltCriticalBias_hasDerivAt` | `HasDerivAt (tiltCriticalBias N) ((N² − N + 1)/(9N²(N − 1)²)) 0`. |
| `tilt_three_cells_at_uniform_critical` | `N = 3`, `b = 1/12`: an equilibrium exists at `e = 1/2`, none exists at `e = 0` or `e = −1/2`. |

`comparator.json` lists exactly these six theorems, no compared definitions, and permitted axioms
`propext`, `Quot.sound` and `Classical.choice`.

## Relation to the literature (not a priority claim)

The model is that of Crawford and Sobel (1982), Section 4; at `e = 0` the normalisation recovers
their bound `2bN(N − 1) < 1`. Known results that this note does **not** claim:

* **Cutoff comparison given existence.** Szalay (2012), *Strategic information transmission and
  stochastic orders*, SFB/TR 15 DP 386, Theorem 2. For two log-concave densities with a strictly
  increasing likelihood ratio and a positive bias, the cutoffs and actions are higher under the
  higher density, *provided each game has an equilibrium inducing `N` actions*. The tilt family
  is MLR-ordered in `e` and log-concave, so that theorem compares cutoffs **conditional on
  existence**. It does not say where existence stops.
* **Log-concave priors and the number of bins.** Kazıklı, Sarıtaş, Gezici, Linder and Yüksel
  (arXiv:2012.08265) give uniqueness and bounds on the number of bins for log-concave priors.
  Szalay (2012), Theorem 1 gives uniqueness. The two-cell threshold `b < E[θ]/2`
  (`1/4 + e/12` here) is folklore.
* **Downward closedness in `b`** follows from Crawford–Sobel's condition (M), which holds for this
  prior. The Knaster–Tarski proof here is a different route, not a generalisation.

In the sources we checked we did not find the exact derivative of the critical bias in the prior
skew or the global sign statement for `N ≥ 3`. The sign might well follow from Szalay-type
monotone comparative statics together with a careful existence argument. This repository does not
claim priority for either result.

## Separate, not machine-checked: general tilts

[`research/TILT_COMPARATIVE_STATICS.md`](research/TILT_COMPARATIVE_STATICS.md) records a
**conjectured** first-order formula for general smooth tilts `1 + e·g`, with numerical evidence from
[`research/tilt_critical_bias_check.py`](research/tilt_critical_bias_check.py). It is not proved,
not checked in Lean, and not a contribution of this package.

## Library (machine-checked, outside the Comparator surface)

The development in [`CrawfordSobel/`](CrawfordSobel) also proves, among other results:

* **Uniform benchmark (Crawford–Sobel Section 4):** the posterior is uniform on each cell; the
  closed-form cutoffs `t_j = j/N + 2bj(j − N)` are necessary and sufficient; existence iff
  `2bN(N − 1) < 1`; uniqueness of cutoffs and actions; the welfare formula (25); and the paper's
  `b = 1/20` example (`Cutoffs`, `Posterior`, `Equilibrium`, `Welfare`, `Examples`).
* **Tilted prior:** `tiltPrior 0 = prior`, the centroid best response `tilt_receiver_bestResponse_iff`,
  the characterisation `tilt_isEquilibrium_iff`, downward closedness `tilt_exists_of_le`, the exact
  two-cell threshold `tilt_two_cells_iff`, the explicit bounds `tilt_pos_exists_sharp`,
  `tilt_neg_exists_sharp`, `tilt_neg_necessary`, `tilt_pos_necessary_sharp`, and the slope
  squeeze `slope_bounds_pos`, `slope_bounds_neg` (`Tilt*.lean`).

These are compiled by `lake build`, but Comparator does not check them.

## Repository layout

* `Challenge.lean`: definitions and the six compared statements. It imports only Mathlib.
* `Solution.lean`: the same statements with proofs, generated from `Challenge.lean`.
* `CrawfordSobel/`: the development. The first block of `Defs.lean` is the Challenge definitions,
  verbatim and in the same order; the definitions used only by the library follow it.
* `research/`: the labelled research note and numerical script (not machine-checked).
* `formalization.yaml`: metadata (v0.4), including sources, scope, divergences and alignment.
* `LICENSE`: Apache-2.0. Cited papers keep their own copyright.
* `scripts/`, `test/`, `Gemfile*`, `docbuild/`: checks and the documentation build, adapted from
  the [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) at commit
  `2891de4c48955af824969a263d31b25e7a9a1406`.
* `.github/workflows/ci.yml`: build, documentation, metadata/licence and `lake comparator` jobs.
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
(cd docbuild && lake build CrawfordSobel:docs)
```

`lake build` reports exactly six `declaration uses 'sorry'` warnings, all in `Challenge.lean`.
These are the intended statement holes. The development and `Solution.lean` contain no `sorry`,
`admit`, custom axioms, `unsafe` or `implemented_by`. `#print axioms` on each compared theorem in
`Solution` shows only `propext`, `Classical.choice` and `Quot.sound`.

## Status

`lake build` passes, and `lake comparator` is accepted by the Lean kernel, NanoDa and con-ron. A
passing check shows only that Lean accepts the recorded proofs of the recorded statements using the
permitted axioms. It does not establish that the definitions model the intended game. The
statements were audited by the authoring agent and have not had an independent human review.
