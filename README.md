# crawford-sobel-lean

A Lean 4 / Mathlib formalization of the uniform–quadratic example in

> Vincent P. Crawford and Joel Sobel, *Strategic Information Transmission*,
> Econometrica 50(6) (1982), 1431–1451, Section 4 "An Example", pp. 1440–1442,
> equations (20)–(25), and the continuation of the example for `b = 1/20` on
> pp. 1443–1444. doi:10.2307/1913390.

The state `θ` is uniform on `[0,1]`. The sender sees `θ` and sends a message
`m ∈ Fin N`, and the receiver then picks an action `a ∈ ℝ`. The receiver's loss is
`(a − θ)²` and the sender's is `(a − θ − b)²`.

## Scope

The formalization covers pure-strategy equilibria whose sender strategy is an
**ordered interval partition** of `[0,1]` into `N` cells of **positive length**:

* `IsCutoffs N t` means `0 = t 0 < t 1 < ⋯ < t N = 1`.
* `IsIntervalStrategy t σ` means every type `θ ∈ [0,1]` sends the index of a closed
  cell `[t j, t (j+1)]` that contains it. A type sitting exactly on an interior
  cutoff may send either adjacent message, so every boundary tie assignment is
  included.
* `IsEquilibrium b σ y` is the actual equilibrium condition, not a reduced form:
  * **sender:** every type `θ ∈ [0,1]` weakly prefers `y (σ θ)` to `y m` for
    every message `m`;
  * **receiver:** after every message `m`, `y m` minimizes expected loss over all
    real actions. The expectation is taken under the Bayes posterior
    `ProbabilityTheory.cond prior (σ ⁻¹' {m})`, where `prior` is Lebesgue measure
    restricted to `[0,1]`.

The project does not cover general priors or utilities, mixed strategies,
non-interval strategies, the general Crawford–Sobel theorems (Theorems 1–5),
sender welfare, or comparative statics beyond the example. Any claim about
arbitrary equilibria would be outside this scope. For `b = 0` the results concern
only finite-`N` interval equilibria. They do **not** rule out a fully revealing
equilibrium, which lies outside the finite-message model.

## Main results

All statements are in [`Challenge.lean`](Challenge.lean), namespace
`CrawfordSobel.Main`, and are proved in [`Solution.lean`](Solution.lean).
Unless marked otherwise, the hypotheses are `ht : IsCutoffs N t` and
`hσ : IsIntervalStrategy t σ`.

| Lean declaration | Statement | Source |
|---|---|---|
| `posterior_eq_uniform` | The Bayes posterior after `m` is `cond volume (Icc (t m) (t (m+1)))`, i.e. uniform on the cell, whatever the tie assignment. | p. 1440 (implicit in `y(a_{i−1},a_i)`) |
| `condExpLoss_eq_normalized_integral` | The conditional expected loss is `(t(m+1) − t m)⁻¹ ∫_{t m}^{t(m+1)} (a − θ)² dθ`. | p. 1440 |
| `condExpLoss_eq` | It equals `(a − midpoint)² + L²/12`. | p. 1440 |
| `receiver_bestResponse_iff` | `a` is a best response among **all** reals iff `a` is the cell midpoint. | p. 1440 |
| `cutoff_indifference` | In equilibrium, the type at an interior cutoff is indifferent between the two adjacent actions. This is derived from global obedience, not assumed. | (20), p. 1441 |
| `cutoff_recurrence` | In equilibrium, `t(i+2) = 2 t(i+1) − t i + 4b`. | (21), p. 1441 |
| `cutoffs_eq_csCutoff` | In equilibrium, `t j = j/N + 2bj(j − N)` for `0 ≤ j ≤ N`. | (22)–(23), pp. 1441–1442 |
| `isEquilibrium_iff` | `IsEquilibrium b σ y` holds iff the cutoffs have this closed form and `y` gives the midpoints. Sufficiency checks **every** deviation for **every** type and any tie assignment. | pp. 1440–1442 |
| `exists_equilibrium_iff` | For `N ≥ 1` and `b ≥ 0`, a size-`N` interval equilibrium exists iff `2bN(N − 1) < 1`. | definition of `N(b)`, p. 1441 |
| `equilibrium_unique` | For fixed `N` and `b`, two size-`N` interval equilibria have the same cutoffs on `{0, …, N}` and the same receiver actions. The sender strategy itself is not unique: a type on an interior cutoff may send either adjacent message. | made explicit here |
| `csCutoff_one_eq_zero_of_boundary`, `not_exists_equilibrium_of_boundary` | If `2bN(N − 1) = 1`, the closed-form first cell has zero width and no size-`N` equilibrium exists. | strict inequality, p. 1441 |
| `exists_babbling` | The `N = 1` equilibrium exists for every `b ≥ 0`. | p. 1441 |
| `exists_equilibrium_of_b_eq_zero` | For `b = 0`, every finite `N ≥ 1` occurs, with cutoffs `j/N`. | p. 1441 |
| `receiverMSE_eq_sum_cubes` | With midpoint actions, the ex-ante receiver MSE is `∑_j L_j³ / 12`, computed from integrals over the cells. | (25), first step, p. 1442 |
| `receiverMSE_of_isEquilibrium` | In equilibrium, the MSE is `(1/N² + 4b²(N² − 1))/12`. | (25), p. 1442 |
| `receiverMSE_lt_of_succ` | If size-`N` and size-`N+1` equilibria both exist, the `N+1` one has strictly lower receiver MSE. | **algebraic consequence** of (25) |
| `example_isEquilibrium` | For `b = 1/20` and `N = 3`, the cutoffs are `0, 2/15, 7/15, 1`. Every interval strategy for them, together with the actions `1/15, 3/10, 11/15`, is an equilibrium with MSE `43/2700`. | p. 1443 (the paper's example: `b = 1/20`, `N(b) = 3`, these cutoffs; the actions match the sender payoffs given there). The exact MSE value is our own calculation from (25). |
| `example_both_tie_assignments` | `exampleLow` sends both cutoff types to the lower cell and `exampleHigh` to the upper cell. Both are equilibria. | p. 1443 example; the two explicit tie choices are our addition |
| `example_no_size_four` | For `b = 1/20`, no size-4 equilibrium exists. | p. 1443 (`N(b) = 3` for `b = 1/20`) |
| `example_zero_width` | For `b = 1/12` and `N = 3` (the boundary), the first cell is `[0,0]` and no size-3 equilibrium exists, but a size-2 one does. | additional illustration, not in the source |

The characterization (`isEquilibrium_iff`, `cutoffs_eq_csCutoff`, …) and the
welfare theorems hold for every real `b`. Existence, the boundary results and
babbling assume `b ≥ 0`. The paper assumes `b > 0`.

**About the welfare comparison.** Equation (25) gives
`σ² = 1/(12N²) + b²(N² − 1)/3`, which equals `(1/N² + 4b²(N² − 1))/12`. The paper
then remarks that the size-`N(b)` equilibrium minimizes `σ²`.
`receiverMSE_lt_of_succ` is our own adjacent-size statement and follows
algebraically from (25). Write `f(N) = (1/N² + 4b²(N² − 1))/12` for the
equilibrium receiver MSE (the value in `receiverMSE_of_isEquilibrium`). Then

`f(N) − f(N+1) = (2N+1)(1 − (2bN(N+1))²) / (12 N²(N+1)²)`,

which is positive because an `N+1` equilibrium forces `|2bN(N+1)| < 1`.

## Proof map

Each step below is a named, machine-checked declaration in `CrawfordSobel/`.

1. **Posterior.** `IsIntervalStrategy.preimage_subset` and
   `IsIntervalStrategy.Ioo_subset` place the message set between the open and
   the closed cell, so it is a.e. equal to the cell. From this,
   `posterior_eq_uniform` follows. `integral_sq_sub` evaluates
   `∫_p^q (a − θ)² dθ`, and `condExpLoss_eq` and `receiver_bestResponse_iff`
   follow from it ([`Posterior.lean`](CrawfordSobel/Posterior.lean)).
2. **Indifference.** In `cutoff_indifference`, types in the open cells on
   either side of a cutoff send their own message
   (`IsIntervalStrategy.val_eq_of_mem_Ioo`). Global optimality then gives
   opposite weak inequalities for the continuous function
   `g θ = loss(y_{i+1}) − loss(y_i)`. These pass to the cutoff via closures
   (`nonneg_of_Ioo_left`, `nonneg_of_Ioo_right`), so `g = 0` there
   ([`Equilibrium.lean`](CrawfordSobel/Equilibrium.lean)).
3. **Recurrence and closed form.** In `cutoff_recurrence`, midpoint actions
   (`eq_mid_of_isEquilibrium`) are strictly increasing (`mid_lt_mid_succ`), so
   indifference forces `y_i + y_{i+1} = 2(t_{i+1} + b)`.
   `cutoff_eq_of_recurrence` solves the recurrence, and `t N = 1` then yields
   `cutoffs_eq_csCutoff`.
4. **Sufficiency.** `sender_optimal_of_recurrence` handles a deviation from cell
   `j` to any cell `k`. Write the loss difference as
   `(y_k − y_j)(y_k + y_j − 2θ − 2b)`. Both factors have the same sign because
   the midpoints are monotone (`mid_le_mid`) and the indifference identity holds
   at the nearer cutoff. `isEquilibrium_iff` combines this with the receiver
   step.
5. **Existence.** `isCutoffs_csCutoff` shows the closed form has positive cells
   when `b ≥ 0` and `2bN(N − 1) < 1`. `canonicalStrategy` (built with
   `Nat.findGreatest`) supplies an interval strategy. Conversely, the first cell
   of an equilibrium must have positive width. Together these give
   `exists_equilibrium_iff`.
6. **Welfare.** `receiverMSE_eq_sum_cubes` splits `∫_0^1` at the cutoffs
   (`intervalIntegral.sum_integral_adjacent_intervals`). It replaces the induced
   loss on each cell a.e. by `(mid − θ)²` (`ae_loss_eq_on_cell`,
   `intervalIntegrable_loss`). `sum_cube_affine` and `sum_cubes_csCutoff` give
   the exact formula. `sq_lt_one_of_succ` and `receiverMSE_lt_of_succ` give the
   strict improvement ([`Welfare.lean`](CrawfordSobel/Welfare.lean)).

## Repository layout

* `Challenge.lean`: the statement surface a reader audits. It contains the
  definitions with docstrings and 21 theorems, each with a deliberate `sorry`.
  It imports only Mathlib.
* `Solution.lean`: the same statements with proofs. It is generated from
  `Challenge.lean` by replacing each `sorry` with a call into the development.
* `CrawfordSobel/`: the development. `Defs.lean` holds the definitions, copied
  verbatim into the Challenge and with the same imports. The other modules are
  `Cutoffs`, `Posterior`, `Equilibrium`, `Welfare` and `Examples`.
* `comparator.json`: the 21 compared theorems, no compared definitions, and
  permitted axioms `propext`, `Quot.sound`, `Classical.choice`.
* `formalization.yaml`: metadata (v0.4), including the source relationship,
  the scope and divergences, and the declaration-to-source alignment.
* `LICENSE`: Apache-2.0. The cited paper keeps its own copyright.
* `scripts/`, `test/`, `Gemfile*`, `docbuild/`: checks and the documentation
  build, adapted from the
  [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) at commit
  `2891de4c48955af824969a263d31b25e7a9a1406`.
* `.github/workflows/ci.yml`: build, documentation, metadata/licence and
  `lake comparator` jobs (template-derived, actions pinned by commit).
* `.github/workflows/palomar-preflight.yml`: calls Palomar's official reusable
  workflow `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml`.
  It runs with `mode: full` on the exact pull-request head commit, with the
  workflow reference and `pipeline_commit` both pinned to
  `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. This is a mechanical preflight
  only. It holds no credentials and submits nothing.

## Pins

* Lean `leanprover/lean4:v4.36.0`, which is in Palomar's support window.
* Mathlib tag `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), whose
  `lean-toolchain` is the same `v4.36.0`.
* doc-gen4 tag `v4.36.0` (in `docbuild/`).
* All dependency revisions are recorded in `lake-manifest.json` and
  `docbuild/lake-manifest.json`.

## Checking locally

```text
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh        # needs bwrap; uses the toolchain's NanoDa and con-ron
(cd docbuild && lake build CrawfordSobel:docs)
```

`lake build` reports exactly 21 `declaration uses 'sorry'` warnings, all in
`Challenge.lean`. These are the intended statement holes. The development and
`Solution.lean` contain no `sorry`, `admit`, custom axioms, `unsafe` or
`implemented_by`. `#print axioms` on every compared theorem in `Solution` shows
only `propext`, `Classical.choice` and `Quot.sound`.

## Status

This repository is machine-checked: `lake build` passes, and `lake comparator`
is accepted by the Lean kernel, NanoDa and con-ron. A passing check shows only
that Lean accepts the project and that the recorded proofs establish the
recorded statements using the permitted axioms. It does not establish fidelity
to the source. The statement-to-source correspondence above was audited by the
authoring agent and has not yet had an independent human review.
