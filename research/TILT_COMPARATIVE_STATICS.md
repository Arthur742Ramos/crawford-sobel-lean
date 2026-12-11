# Research notes: the critical bias under a tilted prior

> **Status label.** These are *research notes*. Sections marked **[Lean]** describe statements that
> are machine-checked in this repository: `lake build`, `#print axioms` (only `propext`,
> `Classical.choice`, `Quot.sound`) and `lake comparator` with the Lean kernel, NanoDa and con-ron.
> Sections marked **[paper]** or **[numerics]** are *not* machine-checked. Novelty statements
> report what a literature search did and did not find; they are not a priority claim.

## 1. Question

In the uniform–quadratic Crawford–Sobel (CS) game, a size-`N` interval equilibrium exists iff
`b < b₀(N) := 1/(2N(N−1))`. At `b = b₀` the first cell collapses. The question is how this
critical bias moves when the prior is perturbed away from uniform.

Model **[Lean]**:

* prior density `f_e(θ) = 1 + e(2θ − 1)` on `[0,1]`, `|e| < 1` (`tiltDensity`, `tiltPrior`);
* quadratic losses with bias `b`;
* the Bayes posterior is `ProbabilityTheory.cond` of the weighted measure;
* receiver optimality is over **all** real actions;
* sender optimality is against **every** message for **every** type;
* strategies are interval partitions with `N` positive-length cells and any tie assignment.

`tiltCriticalBias N e` is the supremum of the set of `b ≥ 0` for which such an equilibrium
exists. It is therefore a statement about *all* equilibria of this class, not about one branch.

## 2. What is proved in Lean

These six statements formed the Comparator surface (`Challenge.lean`, namespace
`CrawfordSobel.Main`) of the earlier linear-tilt release of this repository. In the current version
the Comparator surface is the general-perturbation package (see the README and
`GENERAL_TILT_THRESHOLD.md`); the six theorems below remain machine-checked in the library under
the names `CrawfordSobel.tiltBiasSet_threshold`, `CrawfordSobel.tiltCriticalBias_zero`, and so on:

| Declaration | Content |
|---|---|
| `tiltBiasSet_threshold` | The bias set is `[0, b̄)` or `[0, b̄]`. |
| `tiltCriticalBias_zero` | `b̄_N(0) = 1/(2N(N−1))`. |
| `tiltCriticalBias_pos_gt` / `_neg_lt` | For every `N ≥ 2` and every `e ∈ (0,1)` (resp. `(−1,0)`), `b̄_N(e) > b₀` (resp. `< b₀`). Each compares one tilt with `e = 0`; monotonicity in `e` is not claimed. |
| `tiltCriticalBias_hasDerivAt` | `e ↦ b̄_N(e)` is differentiable at `0` with derivative `(N² − N + 1)/(9N²(N−1)²)`. |
| `tilt_three_cells_at_uniform_critical` | `N = 3`, `b = 1/12`: existence at `e = 1/2`, nonexistence at `e = 0` and `e = −1/2`. |

Supporting library results in `CrawfordSobel/Tilt*.lean`, machine-checked but outside the
Comparator surface:

| Declaration | Content |
|---|---|
| `tiltPrior_zero` | `e = 0` gives the uniform prior of the benchmark. |
| `tiltCentroid_eq_ratio` | The closed-form centroid is `∫θf / ∫f` on the cell. |
| `tilt_receiver_bestResponse_iff` | The unique best response among all reals, under the Bayes posterior, is the cell centroid. |
| `tilt_isEquilibrium_iff` | Equilibrium ⇔ centroid actions plus indifference at every interior cutoff. Sufficiency checks every deviation of every type. |
| `tilt_exists_of_le` | Existence at `b₁` implies existence at every `b ∈ [0,b₁]`. |
| `tilt_two_cells_iff` | `N = 2`: an equilibrium exists iff `b < 1/4 + e/12`. |

The derivative values are:

* `N = 2`: `1/12`
* `N = 3`: `7/324`
* `N = 4`: `13/1296 ≈ 0.0100309`
* `N = 5`: `7/1200`

Relative to `b₀`, the derivative is `τ_N = 2(N²−N+1)/(9N(N−1))`, which tends to `2/9` as `N → ∞`.

### Proof architecture (why this is more than a calculation identity)

1. **Bayesian layer.** The posterior of the weighted measure on an interval cell is computed
   (`tiltPosterior_eq_cond_cell`), and the conditional expected loss is reduced to
   `(a − c)² + const` (`tiltCondExpLoss_sub_centroid`).
2. **All-action sender incentive.** The centroids `y(p,q)` are jointly increasing (secant
   identity `tiltCentroid_sub`). Because of this, indifference at adjacent cutoffs implies
   optimality against every message (`sender_optimal_of_indifference`). The converse direction
   (indifference from global optimality) uses a closure/limit argument.
3. **Existence without a shooting/uniqueness argument.**
   * The best-reply map on cutoff profiles is monotone, and Knaster–Tarski (`OrderHom.gfp` on
     `ℕ → Icc 0 1`) gives a fixed point above any post-fixed profile (`tilt_exists_of_postfixed`).
   * A running-max argument shows that the fixed point is ordered.
   * A margin `b' − b > 0` forces strictly increasing cutoffs, so no cell collapses.
   * Explicit post-fixed profiles (the quartic candidate cutoffs `candCut`) give existence
     strictly beyond `b₀` for `e > 0` (`tilt_pos_exists`, `tilt_pos_exists_sharp`) and for small
     `e < 0` up to a first-order-sharp margin (`tilt_neg_exists_sharp`).
4. **Necessary conditions.** These come from the width recurrence
   `w_{i+1} − w_i = 4b − 2(δ_i + δ_{i+1})` (`tilt_width_recurrence`) with two-sided bounds on the
   centroid offsets `δ`:
   * `tilt_neg_necessary` gives `2bN(N−1) + 8|e|N(N−1)(N²−N+1)b²/(9(1−e)) < 1` for `e ≤ 0`;
   * `tilt_pos_necessary_sharp` gives the matching bound for small `e > 0`.
5. **Squeeze.** These four bounds sandwich `(b̄(h) − b₀)/h` between functions continuous at
   `h = 0` with common value `b₀τ_N` (`slope_bounds_pos`, `slope_bounds_neg`), which yields
   `HasDerivAt`.

   Since `b̄` is a supremum over all equilibria and the bounds hold for every equilibrium, no
   separate "no other branches" argument is needed. It is built into the statement.

## 3. General smooth tilts (originally a conjecture; now proved, see GENERAL_TILT_THRESHOLD.md)

> **Update.** The formula below is now a theorem for every continuous `g`, proved on paper and
> machine-checked in the `GeneralTilt` library (`CrawfordSobel.GeneralTilt.genCriticalBias_hasDerivAt_C1` and
> the variants listed in [`GENERAL_TILT_THRESHOLD.md`](GENERAL_TILT_THRESHOLD.md) §7). Blockers
> (B1)–(B2) below are resolved there by a squeeze argument: an exact identity, an explicit
> localisation, and Knaster–Tarski with a linearised post-fixed profile. The text of this
> section is kept as originally written.

For a general tilt `f_e = 1 + e g` with `∫₀¹ g = 0`, linearising the width recurrence at the
uniform critical configuration gives a candidate first-order formula. That configuration has
widths `w_i = 4b₀(i−1)`, so `w_1 = 0` (the collapsed first cell). The formula is

    d b̄_N / de |_{e=0} = Σ_{i=1}^{N−1} (N−i)(D_i + D_{i+1}) / (N(N−1)),
    D_i = (1/w_i) ∫_{cell i} (t − mid_i) g(t) dt,  D_1 = 0.

Derivation sketch:

1. The centroid offset is `δ_i = e D_i + O(e²)`.
2. Summing the recurrence `w_{i+1} − w_i = 4b − 2(δ_i + δ_{i+1})` with `w_1 = 0` and
   `Σ w_i = 1`, then differentiating in `e`, gives the formula.
3. For `g = 2t − 1` one has `D_i = w_i²/6`, and the formula reduces to the Lean value.

**Numerical check** ([`tilt_critical_bias_check.py`](tilt_critical_bias_check.py), mpmath, 40
digits):

* The script computes the critical bias by bisection on the collapsed-first-cell shooting
  problem, using genuine posterior means by quadrature.
* It compares a central finite difference with `h = 10⁻⁶` against the formula.
* Columns below: `N`, `g`, finite difference, formula.

```
2 linear 2t-1     0.0833333333333  0.0833333333333
2 cos 2pi t       0.0              2.6e-49
2 sin pi t - 2/pi 0.0             -6.5e-49
2 t^3 - 1/4       0.0375           0.0375
3 linear 2t-1     0.0216049382716  0.0216049382716
3 cos 2pi t      -0.00155023021387 -0.00155023021386
3 sin pi t - 2/pi 0.00358010332512 0.00358010332512
3 t^3 - 1/4       0.00910493827161 0.0091049382716
4 linear 2t-1     0.0100308641975  0.0100308641975
4 cos 2pi t      -0.00577194619897 -0.00577194619896
4 sin pi t - 2/pi 0.00282026254415 0.00282026254415
4 t^3 - 1/4       0.00382908950617 0.00382908950617
5 linear 2t-1     0.00583333333334 0.00583333333333
5 cos 2pi t      -0.00395381306312 -0.00395381306312
5 sin pi t - 2/pi 0.00191221596589 0.00191221596589
5 t^3 - 1/4       0.00210225       0.00210225
```

The `cos 2πt` rows show that the sign is **not** determined by first-order stochastic dominance
alone. For `N ≥ 3` the derivative is negative, although `cos 2πt` is symmetric and has mean
zero.

**Precise blockers for a general-`g` theorem:**

* **(B1)** The numerics, and the paper sketch, identify `b̄_N(e)` with the bias at which the
  collapsed-first-cell shooting solution reaches `1`. Making this rigorous for general `g` needs
  two things for small `|e|`:
  * existence for every `b` below that value (a monotone-shooting or condition-(M) argument);
  * nonexistence above it (a uniform comparison of all equilibria with the shooting solution).

  In Lean this is done only for the linear tilt, through explicit post-fixed profiles and
  explicit offset bounds. For general `g`, the offset bounds would need `C²`-type control of
  `g` on cells of width `O(b₀)`.
* **(B2)** No Lean statement of the general formula exists. The IFT route would require the
  implicit function theorem on the finite-dimensional cutoff system, together with an argument
  that its branch is the supremum. That argument is exactly (B1).
* **(B3)** The `e = −0.5` shooting rows in earlier exploratory runs are artifacts. There the
  extension of `f_e` outside `[0,1]` used by the root-finder is negative. No claim is made
  there.

## 4. Novelty audit (literature search, not a priority claim)

Checked:

* Crawford–Sobel (1982), Theorem 1 and Section 4.
* Kono–Kandori (2019, CIRJE-F-1123) corrigendum to CS.
* Szalay (2012), "Strategic information transmission and stochastic orders", SFB/TR 15 DP 386.
* Kazıklı, Sarıtaş, Gezici, Linder, Yüksel, arXiv:2012.08265.
* Sarıtaş, Furrer, Gezici, Linder, Yüksel, arXiv:1901.06738.
* Forward-citation and keyword searches.

Known, and not claimed here:

* **Interval structure.** This is CS Theorem 1. Here it is assumed, through the restriction to
  interval strategies, and not proved.
* **Uniqueness for log-concave priors.** Szalay (2012), Theorem 1; Kazıklı et al., Theorems 4–8.
  The linear tilt is log-concave. We do not need uniqueness, and we do not claim it.
* **Downward closedness of the existence set in `b`.** This follows from CS Lemma 6 and
  Theorem 1 under condition (M), which holds for this prior. Our Knaster–Tarski proof avoids
  (M), but that is a methodological remark, not a generalisation.
* **Comparative statics of cutoffs, conditional on existence.** Szalay (2012), Theorem 2
  (checked against the primary source, SFB/TR 15 DP 386, Sept. 2012, p. 17) assumes that `f` and
  `g` are log-concave and that the games under `f` and `g` *each have an equilibrium inducing `N`
  distinct Receiver actions*. Under `b(ω) > 0` and a strictly increasing `g/f`, it concludes that
  the cutoffs and actions are higher under `g`. The tilt family is log-concave and MLR-ordered in
  `e`, so that theorem compares cutoffs only where existence is already known. It does not give
  the critical bias, its sign of change, or its derivative.
* **Log-concave priors: uniqueness and bin bounds.** Kazıklı et al. (arXiv:2012.08265) bound
  the number of bins for log-concave priors. The two-cell threshold `b < E[θ]/2` is folklore
  (for this prior, `1/4 + e/12`), analogous to their Theorem 6.

Not found in the sources checked (this is a report on a limited search, not a priority claim):

* the first-order formula for `d b̄_N/de` (general or linear `g`) and the constant
  `(N²−N+1)/(9N²(N−1)²)`;
* a global strict sign statement for the critical bias under the linear tilt for `N ≥ 3`.

**Correction (later audit).** Chen and Gordon, *Information transmission in nested sender–receiver
games* (HAL hal-00973071, 2014; reported as *Economic Theory* 58(3), 2015), Theorem 1(i), stated
without condition (M), transfers existence of a κ-cell equilibrium to any game whose receiver
prior MLR-dominates. Since `f_e / f_0 = 1 + e(2θ − 1)` is increasing for `e > 0`, this already
implies the **weak** global sign statements `b̄_N(e) ≥ b̄_N(0)` (`e > 0`) and `≤` (`e < 0`). The
strict versions and the derivative are not stated there. This paper was missing from the audit
above.

## 5. Reproducing

```text
lake build                               # only the intended `sorry` warnings, all in Challenge.lean
./scripts/verify-comparator.sh           # needs bwrap
python3 research/tilt_critical_bias_check.py   # ~4 minutes, needs mpmath
```
