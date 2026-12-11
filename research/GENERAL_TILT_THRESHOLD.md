# The local existence threshold of N-cell cheap talk under a general prior perturbation

> **Status.** Theorems 1 and 2 below are machine-checked in Lean 4 / Mathlib, in the `GeneralTilt`
> library of this repository. Theorem 1 is checked for continuous `h`, and Theorem 2 for
> `h ∈ C¹[0,1]`. Both are also checked for the critical bias over **all** pure-strategy size-`N`
> equilibria, not only interval ones. This covers any finite message set with pooling and off-path
> messages (Propositions D and E, §4b), for null-measurable message sets; Proposition F shows that
> this hypothesis cannot be dropped. The check uses `lake build`, and `#print axioms` reports only
> `propext`, `Classical.choice` and `Quot.sound`.
>
> **Comparator surface.** Three statements, all about this pooled finite-message equilibrium
> notion, are compared by Comparator (`Challenge.lean`, namespace `CrawfordSobel.GeneralTilt.Main`):
> Theorem 1 (`genCriticalBiasPool_hasDerivAt`), the exact existence interval part of Theorem 2
> (`genBiasSetPool_eventually_Ico`), and the fixed-bias separation of §5
> (`shiftedLegendre3_fixed_bias_separation`).
>
> Statements about the literature report what a search found and did not find. They are not a
> priority claim.

## 1. Setting and result

Quadratic Crawford–Sobel (CS) game:

* the state `θ ∈ [0,1]` is drawn from a prior with density `f`;
* the sender has bias `b ≥ 0`, with losses `(a − θ − b)²` (sender) and `(a − θ)²` (receiver);
* an *N-cell equilibrium* is a pure strategy that is an ordered interval partition
  `0 = a_0 < a_1 < ⋯ < a_N = 1` (either tie assignment at cutoffs);
* receiver optimality is over all real actions under the Bayes posterior;
* sender optimality is against every message for every type.

For an integrable `h` and small `|ε|`, let `f_ε = 1 + ε h`. Write

    b̄_N(ε) = sup { b ≥ 0 : an N-cell equilibrium exists under f_ε }   (critical bias),
    b₀ = b̄_N(0) = 1/(2N(N−1)),
    x_i = i(i−1)/(N(N−1))  (i = 0, …, N)   (uniform critical cutoffs; x_0 = x_1 = 0),
    d_j = Cov_{U[x_{j−1}, x_j]}(θ, h(θ)) = (1/w_j) ∫_{x_{j−1}}^{x_j} (θ − m_j) h(θ) dθ,
          w_j = x_j − x_{j−1},  m_j = (x_{j−1}+x_j)/2,  d_1 = 0.

**Theorem 1 (exact local threshold derivative).** Let `N ≥ 2` and let `h` be continuous on
`[0,1]`. This includes every `h ∈ C¹[0,1]`, and zero integral is not needed. Then
`ε ↦ b̄_N(ε)` is differentiable at `0`, with

    b̄_N'(0) = Σ_{j=1}^{N−1} (N − j)(d_j + d_{j+1}) / (N(N−1))
            = Σ_{j=2}^{N}  (2N − 2j + 1) d_j / (N(N−1)).                 (★)

The second form follows by collecting the coefficient of each `d_j` and using `d_1 = 0`.

**Theorem 2 (C¹ refinement).** If moreover `h ∈ C¹[0,1]`, there are `ε₁ > 0` and a C¹ function
`B` on `(−ε₁, ε₁)` with the following properties for `|ε| < ε₁`:

* the set of biases supporting an N-cell equilibrium is exactly `[0, B(ε))`, so `b̄_N = B` is C¹
  near `0`;
* every equilibrium with bias near `b̄_N(ε)` lies on one C¹ branch, parametrised by the first
  cutoff `x_1 > 0`;
* along that branch the bias is strictly decreasing in `x_1`, with slope `−1/(2(N−1)) + o(1)`.

**Remarks.**

1. *Kernel form.* Since `d_j = (1/w_j) ∫_{cell j} (θ − m_j) h`, (★) reads
   `b̄_N'(0) = ∫₀¹ K_N h`. The kernel `K_N` is linear with zero mean on each critical cell `j ≥ 2`:
   `K_N(θ) = (2N − 2j + 1)(θ − m_j)/(w_j N(N−1))` on cell `j`. Adding a constant to `h` does not
   change (★); this matches the fact that the normalisation of the density is irrelevant.
2. *Only within-cell slopes matter.* The derivative is a positively weighted sum of within-cell
   covariances, with heavier weight on low cells. If `h` is nondecreasing, every `d_j ≥ 0`
   (Chebyshev), so `b̄_N'(0) ≥ 0`. This agrees with Chen–Gordon (§6). For non-monotone `h` the sign
   is not determined by the mean or by first-order stochastic dominance (§5).

## 2. Preliminaries

Fix `H` with `|h| ≤ H` on `[0,1]`. For `|ε| H ≤ 1/2` we have `f_ε ≥ 1/2` on `[0,1]`. All
statements below are for such `ε`.

**Extended centroid.** Parametrise the segment from `p` to `q` by `u ∈ [0,1]`,
`θ_u = p + u(q − p)`, and set

    S(φ; p, q) = ∫₀¹ φ(θ_u) du,      Y_ε(p, q) = S(θ f_ε; p, q) / S(f_ε; p, q).

This is defined for all `p, q ∈ [0,1]`, including `p = q`, where `Y_ε(p,p) = p`. For `p ≠ q`,
`S(φ; p, q) = (q − p)^{-1} ∫_p^q φ`, so `Y_ε(p,q) = ∫_p^q θ f_ε / ∫_p^q f_ε` is the posterior mean
on the cell. The following properties hold.

* (P1) *Symmetry and range.* `Y_ε(p,q) = Y_ε(q,p)`, and for `p < q`, `p ≤ Y_ε(p,q) < q`. The strict
  upper bound holds because `∫_p^q (q − θ) f_ε > 0`.
* (P2) *Monotonicity.* `Y_ε` is nondecreasing in each argument on `[0,1]²`. With
  `F(a,b) = ∫_a^b f_ε` and `M(a,b) = ∫_a^b θ f_ε`, additivity gives the following for
  `p < q < q'`:

      M(p,q')F(p,q) − M(p,q)F(p,q') = M(q,q')F(p,q) − M(p,q)F(q,q') ≥ qF(q,q')F(p,q) − qF(p,q)F(q,q') = 0.

  The case `q < q' < p` is symmetric. In the case `q < p < q'`, (P1) gives
  `Y(p,q) ≤ p ≤ Y(p,q')`.
* (P3) *Expansion.* Let `m(p,q) = S(h;p,q)` and
  `c(p,q) = S(θh;p,q) − ((p+q)/2) m(p,q) = Cov_{U}(θ, h)`. Then

      Y_ε(p,q) = (p+q)/2 + ε c(p,q) / (1 + ε m(p,q)),

  so `|Y_ε − (p+q)/2 − ε c| ≤ 4H²ε²` on `[0,1]²`. Here `c` is continuous on `[0,1]²`
  (parametric integral of a continuous integrand), `c(p,p) = 0`, and `c(x_{j−1}, x_j) = d_j`.

**Lemma A (equilibria = indifference system).** For cutoffs `0 = a_0 < ⋯ < a_N = 1` and any
interval strategy, `(σ, y)` is an equilibrium iff the following two conditions hold:

* `y_j = Y_ε(a_{j−1}, a_j)` for every cell (the receiver's unique best response is the posterior
  mean, since `E[(a−θ)²] = (a − Y)² + const`);
* `Y_ε(a_{i−1},a_i) + Y_ε(a_i,a_{i+1}) = 2(a_i + b)` for `i = 1,…,N−1`.

*Proof.* Global sender optimality makes each cutoff type indifferent between its two adjacent
actions, by continuity from both sides. Those actions are distinct by (P1), so their midpoint is
`a_i + b`. Conversely, actions increasing across cells together with indifference at each cutoff
deter every deviation, by the single-crossing of quadratic loss. ∎

**Lemma B (exact identity).** Write `δ_j = Y_ε(a_{j−1},a_j) − (a_{j−1}+a_j)/2`. The indifference
system is `Δ²a_i := a_{i+1} − 2a_i + a_{i−1} = 4b − 2(δ_i + δ_{i+1})`. With the discrete Taylor
formula `a_N = a_0 + N(a_1 − a_0) + Σ_{i=1}^{N−1} (N−i) Δ²a_i` and
`Σ_{i=1}^{N−1} (N−i) = N(N−1)/2`, every solution satisfies

    1 = N a_1 + 2bN(N−1) − 2 Σ_{i=1}^{N−1} (N−i)(δ_i + δ_{i+1}).          (E)

The uniform critical configuration `a = x`, `b = b₀`, `δ ≡ 0` satisfies (E) with `a_1 = 0`.

**Lemma C (existence from a post-fixed profile).** Let `P_0 = 0`, `P_j ∈ [0,1]`, and let `b' > 0`
satisfy

    P_i ≤ (Y_ε(P_{i−1},P_i) + Y_ε(P_i,P_{i+1}))/2 − b'     for i = 1, …, N−1.

Then an N-cell equilibrium exists at every `b ∈ [0, b')`. In particular the set of equilibrium
biases is downward closed: an equilibrium profile at `b₁` is post-fixed for `b' = b₁`.

*Proof.* On the complete lattice `[0,1]^{ℕ}`, let `T_b` fix coordinate `0` at `0` and
coordinates `≥ N` at `1`. Interior coordinates go to `clamp((Y(a_{i−1},a_i)+Y(a_i,a_{i+1}))/2 − b)`.
By (P2), `T_b` is monotone, and the clamped `P` satisfies `P ≤ T_b P`. Knaster–Tarski gives a
greatest fixed point `A ≥ P`, and at interior coordinates `A_i ≥ P_i + (b' − b)`, so no clamping
is active there.

The running maximum `M_j = max_{k≤j} A_k` satisfies `M ≤ T_b M`, so `M ≤ A`, and therefore `A`
is nondecreasing. Strictness holds by induction:

* `A_1 ≥ P_1 + b' − b > 0` if `N ≥ 2`;
* if `A_j < A_{j+1} = A_{j+2}`, the fixed-point equation at `j+1` gives
  `Y(A_j, A_{j+1}) = A_{j+1} + 2b ≥ A_{j+1}`, which contradicts (P1).

Lemma A turns `A` into an equilibrium. ∎

## 3. Proof of Theorem 1 (squeeze; this is the Lean proof)

Let `M_c = max_{[0,1]²} |c|`, `C = 4H²`, `γ(ε) = M_c|ε| + Cε²`, and
`B' = Σ_{j=1}^{N−1} (N−j)(d_j+d_{j+1})/(N(N−1))`. Fix `η > 0`.

**Step 1: localisation.** Take any solution `(a,b)` with `b ≥ b₀ − κ`. By (P3), `|δ_j| ≤ γ`.

* Since `a_1 > 0`, (E) gives `b < b₀ + γ`.
* (E) also gives `N a_1 ≤ 2N(N−1)(κ + γ)`.
* Apply the discrete Taylor formula to `a − x`. The second differences satisfy
  `|Δ²a_i − 4b₀| = |4(b − b₀) − 2(δ_i+δ_{i+1})| ≤ 4κ + 8γ`, which yields

      |a_j − x_j| ≤ 6N²(κ + γ)    for all j ≤ N.

  No compactness or branch selection is needed.

**Step 2: upper bound.** Choose `κ = |ε||B'|`, and let `ρ_c` be a uniform-continuity modulus of
`c` on `[0,1]²` for tolerance `η/2`.

1. If `b ≤ b₀ + εB' + η|ε|`, the bound holds and there is nothing to prove.
2. Otherwise `b ≥ b₀ − κ`. For `|ε|` small, Step 1 gives `|a_j − x_j| < ρ_c`, hence
   `|c(a_{j−1},a_j) − d_j| < η/2`.
3. Insert `δ_j = ε c(a_{j−1},a_j) + r_j`, with `|r_j| ≤ Cε²`, into (E) and use `a_1 > 0`:

       2bN(N−1) ≤ 1 + 2ε Σ (N−i)(c_i + c_{i+1}) + 2Cε² N(N−1)/2,
       b ≤ b₀ + εB' + |ε| η/2 + Cε² ≤ b₀ + εB' + η|ε|    once C|ε| ≤ η/2.

Hence every equilibrium bias is `≤ b₀ + εB' + η|ε|`.

**Step 3: lower bound.** Let `v` solve the linearised system:

    v_0 = v_1 = 0,    Δ²v_i = 4B' − 2(d_i + d_{i+1})   (i ≥ 1).

By the Taylor formula, `v_N = 2N(N−1)B' − 2Σ(N−i)(d_i+d_{i+1}) = 0`. This is exactly why `B'` is
the candidate.

Put `P = x + εv` and `b' = b₀ + εB' − η|ε|`.

* `P_0 = P_1 = 0` and `P_N = 1`.
* For `2 ≤ j ≤ N−1`, `x_j ∈ [4b₀, 1 − 4b₀]`, so `P_j ∈ [0,1]` once `|ε| max|v| ≤ 4b₀`.
* By (P3) and uniform continuity of `c` (now `|P − x| ≤ |ε| max|v|`),

      (Y(P_{i−1},P_i) + Y(P_i,P_{i+1}))/2 − P_i − b'
        ≥ Δ²P_i/4 + ε(d_i + d_{i+1})/2 − |ε|η/2 − Cε² − b'
        = η|ε|/2 − Cε² ≥ 0,

  using `Δ²P_i = 4b₀ + ε(4B' − 2(d_i + d_{i+1}))`.

Lemma C then gives an equilibrium at every `b ∈ [0, b')`, and `b' > 0` for small `|ε|`.

**Step 4.** Steps 2–3 give `|b̄_N(ε) − b₀ − εB'| ≤ η|ε|` for all small `|ε|`, including `ε = 0`,
which yields `b̄_N(0) = b₀`. Hence `b̄_N'(0) = B'`. ∎

Because `b̄_N` is a supremum over **all** equilibria and Step 2 bounds every equilibrium, no
"other branch" can raise the threshold. Step 1 replaces the compactness argument with an
explicit estimate.

## 4. Proof of Theorem 2 (implicit function theorem with `x_1` as parameter)

Extend `h` to a C¹ function on a neighbourhood of `[0,1]`, for example by its tangent lines at
the endpoints. The extension is only evaluated at parameters `x_1 ≤ 0`, which are never
equilibria. Differentiating under the integral sign, `S(φ; p, q)` is C¹ in `(p,q)` for C¹ `φ`.
So `Y(ε, p, q)` is C¹ near every point of `{|ε| ≤ ε₀} × [0,1]²`, including the diagonal `p = q`.
This is the purpose of the `u`-parametrisation.

**The system.** Unknowns `z = (a_2,…,a_{N−1}, b) ∈ ℝ^{N−1}`; parameters `(x_1, ε)`; fixed
`a_0 = 0`, `a_1 = x_1`, `a_N = 1`:

    G_i(z; x_1, ε) = Y_ε(a_{i−1},a_i) + Y_ε(a_i,a_{i+1}) − 2a_i − 2b,   i = 1,…,N−1.

At `(x_1, ε) = (0, 0)`, `z* = (x_2,…,x_{N−1}, b₀)` solves `G = 0`, because `Y_0` is the midpoint
and `Δ²x = 4b₀`.

**Jacobian.** At `ε = 0`, `∂Y/∂p = ∂Y/∂q = 1/2` identically, so
`D_z G · (δa, δb) = Δ²(δa)/2 − 2δb` with `δa_0 = δa_1 = δa_N = 0`. If this vanishes, then
`δa_i = 2δb·i(i−1)`. So `0 = δa_N = 2δb N(N−1)`, which forces `δb = 0` and `δa = 0`. The
Jacobian is invertible. For `N = 2` it is the scalar `−2`.

The IFT gives neighbourhoods `U ∋ (0,0)` and `V ∋ z*` and a C¹ map `Φ = (α, β) : U → V` such that,
for `(x_1,ε) ∈ U`, `G(z; x_1, ε) = 0` with `z ∈ V` holds iff `z = Φ(x_1, ε)`.

**Derivatives at (0,0).** Linearise `Δ²a_i = 4b − 2(δ_i + δ_{i+1})`, using the Taylor formula to
close at `a_N = 1`.

* *In `x_1`.* With `δa_1 = s`, `δa_i = s i + 2δb·i(i−1)`, so `0 = sN + 2δb N(N−1)`. Hence
  `∂β/∂x_1(0,0) = −1/(2(N−1)) < 0`.
* *In `ε`.* Here `∂δ_j/∂ε = d_j`, and `0 = 2N(N−1) δb − 2Σ(N−i)(d_i + d_{i+1})`. Hence
  `∂β/∂ε(0,0) = B'`, the expression in (★).

Shrink `U` to a box `(−δ,δ) × (−ε₀,ε₀)` on which `∂β/∂x_1 < 0`, and to `V` on which
`0 < a_2 < ⋯ < a_{N−1} < 1`.

**Existence.** For `x_1 ∈ (0, δ)`, `Φ(x_1, ε)` gives strictly increasing cutoffs. By Lemma A it
is an equilibrium with bias `β(x_1, ε)`, and `β(x_1,ε) ↑ β(0,ε)` as `x_1 ↓ 0`. With Lemma C,
`[0, β(0, ε)) ⊆` the bias set.

**No other near-or-above-threshold equilibria (compactness).** Suppose `ε_k → 0` and
equilibria `(a^k, b_k)` have `b_k ≥ β(0, ε_k)` but `(a^k_1, z^k) ∉ (−δ,δ) × V`. Biases are bounded
(`2b = y_1 + y_2 − 2a_1 ≤ 1`). Pass to a limit `(a*, b*)`:

* `b* ≥ b₀`;
* `a*` is weakly increasing with `a*_0 = 0`, `a*_N = 1`;
* by joint continuity of `Y` on `{p ≤ q}` (this needs the diagonal extension), `G(a*, b*; 0) = 0`,
  that is, `Δ²a* = 4b*`.

Then `a*_N = N a*_1 + 2b* N(N−1) = 1` with `a*_1 ≥ 0` and `b* ≥ b₀`. This forces `a*_1 = 0`,
`b* = b₀` and `a* = x`, a contradiction.

So for small `|ε|` every equilibrium with `b ≥ β(0,ε)` has `(a_1, z) ∈ (−δ,δ) × V`. IFT uniqueness
gives `b = β(a_1, ε)` with `a_1 > 0`, hence `b < β(0,ε)`, a contradiction.

The bias set is therefore exactly `[0, B(ε))` with `B(ε) = β(0, ε)`, which is C¹ with
`B'(0) = (★)`. ∎

**Lean.** Theorem 1 is formalised by the route of §3. Theorem 2 is formalised by this route,
with two simplifications:

* *Compactness replaced by an estimate.* The compactness step is replaced by the explicit
  localisation of Step 1 (§3). Every solution with `b ≥ B(ε) − δ_b` satisfies
  `|a_j − x_j| ≤ 6N²(κ + γ)`, so it lies in the IFT neighbourhood for small `|ε|`.
* *Slope from the explicit solution.* The slope `∂β/∂x_1(0,0) = −1/(2(N−1))` is read off the
  explicit `ε = 0` solution `a_i = s i + 2β i(i−1)`, `β = (1 − sN)/(2N(N−1))`, using IFT
  uniqueness. Strict monotonicity on a box then follows from continuity of `Dβ`.

The C¹ extension of `h` is obtained by integrating the clamped derivative,
`ĥ(θ) = h(0) + ∫₀^θ h'(clamp θ')dθ'`. Joint C¹ regularity of `Y` on the diagonal follows from
`ContDiff.parametric_intervalIntegral` applied to the `u`-parametrisation. Mathlib's
`ContDiffAt.implicitFunction` is applied on `(ℝ × ℝ) × (Fin (N−1) → ℝ)`. The partial Jacobian is
shown invertible by computing it along lines (`G` is affine in `z` at `ε = 0`) and using
injectivity in finite dimension.

## 4b. All pure-strategy equilibria are interval equilibria

**Proposition D.** Let `(σ, y)` be any pure-strategy equilibrium (§1) with messages `Fin N`. Assume
every message is sent with positive prior probability and the `N` actions are distinct. No
measurability or monotonicity of `σ` is assumed. After relabelling messages so that `y` increases,
`σ` is an interval strategy for the cutoffs `t_0 = 0`, `t_j = clamp((y_{j−1}+y_j)/2 − b)`,
`t_N = 1`, and `0 = t_0 < t_1 < ⋯ < t_N = 1`. Conversely, every interval equilibrium has distinct
actions and messages of positive probability. Hence, for `|ε| H < 1`, the bias set over all such
equilibria equals the interval bias set.

*Proof.* Comparing the sender's loss at `y_m` with `y_{m±1}` gives
`t_m ≤ θ ≤ t_{m+1}` for every `θ ∈ [0,1]` sending `m`. If `t_{m+1} ≤ t_m`, then
`σ⁻¹{m} ⊆ {t_m} ∪ [0,1]ᶜ`, which is null for the prior, a contradiction. Conversely, the actions are
the cell centroids, and these increase strictly by (P1). ∎

This is Crawford–Sobel's partition result specialised to `1 + εh` and to the equilibrium notion
used here.

**Proposition E (message merging).** Allow any finite message set `Fin M`, pooling (several
messages with the same action) and off-path messages (prior probability zero, arbitrary actions).
Assume each `σ⁻¹{m}` is null-measurable for the prior. Call the equilibrium size `N` if it has
exactly `N` distinct on-path actions `e_1 < ⋯ < e_N`. Then there is an interval equilibrium with `N`
messages at the same bias. Conversely, every interval equilibrium is of this kind with `M = N`.

*Proof.* Send `θ` to the index of `y(σ(θ))` if that action is on path, and otherwise to a sender-best
on-path action. This merged strategy is sender-optimal, its messages have positive probability, and
its actions are distinct. Proposition D therefore makes it an interval strategy for cutoffs
`t_0 < ⋯ < t_N`. Receiver optimality after each on-path message `m` gives
`∫_{σ⁻¹{m}} (θ − y_m) dμ = 0`. Summing over the pooled messages with action `e_k` uses additivity
of `μ`, which is where null-measurability is needed. The union of those message sets equals cell `k`
up to `μ`-null sets: off-path messages and the cell endpoints. So `∫_{cell k} (θ − e_k) dμ = 0`,
i.e. `e_k` is the centroid, and the merged strategy is an equilibrium. ∎

The null-measurability hypothesis is used only for this additivity. For non-measurable message
sets, `ProbabilityTheory.cond` is defined through measurable hulls and need not be additive.

**Proposition F (the hypothesis cannot be dropped).** Take the uniform prior (`ε = 0`) and `N = 2`.
The interval bias set is `[0, 1/4)`. Without null-measurability, however, bias `b = 27/100` admits
a pure-strategy equilibrium with three messages and exactly two distinct on-path actions.

*Proof.* Let `φ : ℝ → ℚ` be `ℚ`-linear with `φ(1) = 0` and `φ(√2) ≠ 0`. Such a `φ` exists because
`√2 ∉ ℚ·1`, using a dual functional on the `ℚ`-vector space `ℝ`. Fix `a` with `φ(a) = 1` and put
`V = {x : ⌊φ(x)⌋ even}`. For a rational `q`, `w = a − q` satisfies `φ(w) = 1`, so `x + w ∈ V ⟺ x ∉ V`
for all `x`, and `|w|` can be made arbitrarily small. If a measurable `F` with `λ(F) > 0` lay
inside `V`, or inside `Vᶜ`, then by Steinhaus `F − F` would contain such a `w = x − y` with
`x, y ∈ F`. But `x = y + w` lies on the other side of `V` from `y`, a contradiction. So every
measurable set that misses `V`, or misses `Vᶜ`, is null. Hence, for `S ⊆ T` with `T` measurable
and `T ∖ S` inside `V` (or `Vᶜ`), `λ|_S = λ|_T` as measures, and so the posteriors agree.

The sender strategy sends message 0 on `[0, 1/25]`. It sends message 1 on
`(1/25, 1/5] ∪ ((13/25, 1] ∩ V)` and message 2 on the rest of `(1/25, 1]`. The three posteriors are
uniform on `[0, 1/25]`, on `(1/25, 1/5] ∪ (13/25, 1]` and on `(1/5, 1]`. Their means are
`1/50`, `(24/625 + 456/625)/2 ÷ 16/25 = 3/5` and `3/5`. With actions `(1/50, 3/5, 3/5)`, type `θ`
prefers `1/50` iff `θ + 27/100 ≤ (1/50 + 3/5)/2 = 31/100`, i.e. iff `θ ≤ 1/25`. So the profile
is an equilibrium with on-path actions `{1/50, 3/5}`. But `27/100 ≥ 1/4`. ∎

Messages 1 and 2 split `(1/25, 1]` into two pieces whose measurable hulls overlap on `(13/25, 1]`.
Merging them would give the posterior on `(1/25, 1]`, with mean `13/25 ≠ 3/5`. By Proposition E,
some message set of this strategy is not null-measurable.

## 5. Checks

**Linear tilt.** `h = 2θ − 1` gives `d_j = w_j²/6 = 8b₀²(j−1)²/3` and

    b̄_N'(0) = (8b₀²/3) Σ_{i=0}^{N−1} (N−1−i)(i² + (i+1)²)/(N(N−1)) = (N² − N + 1)/(9N²(N−1)²).

The sum identity `Σ (N−1−i)(i²+(i+1)²) = N(N−1)(N²−N+1)/6` is proved in Lean. This reproduces the
existing machine-checked theorem by an independent route: `tiltCriticalBias_hasDerivAt'` in
`GeneralTilt/Linear.lean`, via the abstract theorem plus the bridge `tiltBiasSet_eq_sysBiasSet`.

**N = 3 and `h = ±(6θ² − 6θ + 1)` (shifted Legendre `P₂`).**

* `∫₀¹ h = ∫₀¹ θh = 0`, so the priors `1 ± εh` have identical means `1/2` for every `ε`.
* Critical cells `[0,0]`, `[0,1/3]`, `[1/3,1]`. For quadratic `h = αθ² + βθ + γ` one has
  `d(p,q) = (q−p)²(β + α(p+q))/12`, which gives
  `(d_1, d_2, d_3) = (0, −1/27, 2/27)` for `+h`.
* `b̄_3'(0) = (2(d_1+d_2) + (d_2+d_3))/6 = −1/162` for `+h`, and `+1/162` for `−h`.

  For N = 3 and any quadratic, `b̄_3'(0) = (19α + 21β)/1944`.

The checks are:

* Lean: `legendre2_threshold_derivative`, `legendre2_prior_mean`, `candSlope_three_quad`.
* Independent numerics: `research/general_tilt_threshold_check.py`. It uses mpmath Newton on the
  full `N−1`-equation system with `x_1 = 0` and a central difference with `ε = 10⁻⁶`, and agrees
  to `~10⁻¹⁵`. It also checks that the bias decreases in `x_1` and that a separate
  forward-shooting bisection gives the same threshold at `ε = ±10⁻³`.

A symmetric, mean-preserving perturbation therefore moves the three-cell threshold in either
direction. The sign is set by the within-cell covariances on the critical cells.

**N = 3 and `h = ±(20θ³ − 30θ² + 12θ − 1)` (shifted Legendre `P₃`): same mean and variance.**

* `∫₀¹ θᵏ h = 0` for `k = 0, 1, 2`, so for every `ε` the priors `1 ± εh` have total mass `1`, mean
  `1/2` and variance `1/12`, exactly as the uniform prior.
* For cubic `h = αθ³ + βθ² + γθ + δ`,
  `d(p,q) = (q−p)²(γ + β(p+q) + α(3(p+q)²/4 + 3(q−p)²/20))/12`, which gives
  `(d_1, d_2, d_3) = (0, 1/27, 0)` for `+h`.
* `b̄_3'(0) = (3d_2 + d_3)/6 = +1/54` for `+h`, and `−1/54` for `−h`.
* **Fixed-bias separation.** Combining this with the exact existence interval of Theorem 2
  (the bias set is `[0, b̄_3(ε))` near `ε = 0`): for every sufficiently small `ε > 0`, at the bias
  `b = 1/12` a size-3 equilibrium exists under `1 + εh` and none exists under `1 − εh`, although
  the two priors share the uniform mean and variance and are positive probability densities.

Lean: `shiftedLegendre3_fixed_bias_separation` (on the Comparator surface),
`shiftedLegendre3_threshold_derivative`, `shiftedLegendre3_moments`, `genCov_cubic`,
`candSlope_three_cubic` (`GeneralTilt/Main.lean`). The script
`research/general_tilt_threshold_check.py` also checks the slopes `±1/54` numerically.

So matching the first two moments of the uniform prior does not pin down even the sign of the
threshold shift.

## 6. Relation to the literature (search report, not a priority claim)

Checked against the primary texts:

* **Crawford–Sobel (1982)**, Theorem 1 and §4. Existence of equilibria of every size up to
  `N(b)` for a general prior. For the uniform prior, `N(b)` is the largest `i` with
  `2i(i−1)b < 1`. Nothing on how the threshold depends on the prior.
* **Szalay (2012)**, "Strategic information transmission and stochastic orders", SFB/TR 15 DP 386,
  Theorem 2. It assumes that `f` and `g` are log-concave and that the games under `f` and `g`
  *each have an equilibrium inducing N distinct Receiver actions*. Then, for `b(ω) > 0` and `g/f`
  strictly increasing, cutoffs and actions are higher under `g`.
  * It is a comparison **conditional on existence**.
  * It says nothing about the critical bias or its derivative.
  * Its log-concavity and MLR hypotheses exclude the non-monotone perturbations treated here
    (e.g. `±P₂`, for which `f_ε/f_0` is not monotone).
* **Chen & Gordon**, "Information transmission in nested sender–receiver games". Checked against
  HAL preprint hal-00973071 (2014). The published version is reported as *Economic Theory*
  58(3), 2015; not checked against the published text.
  * Theorem 1(i) is stated without condition (M). If game B is nested into game A, then
    existence of a κ-equilibrium in A implies existence in B, and "the maximum size of an
    equilibrium partition is higher in a nested game".
  * With common quadratic preferences, nestedness covers a receiver prior that MLR-dominates.
  * Consequently, for **nondecreasing** `h`, `b̄_N(ε) ≥ b̄_N(0)` for every `ε > 0` with `f_ε > 0`,
    and `≤` for every such `ε < 0`. This is an ordinal, existence-transferring result with no magnitude, and it
    is consistent with (★), since nondecreasing `h` gives `d_j ≥ 0`.
  * It also gives the *weak* version of the global sign statements for the linear tilt proved
    earlier in this repository, `tiltCriticalBias_pos_gt` / `_neg_lt`. The strict inequalities
    are not stated there. Earlier notes in this repository did not cite this paper; see the
    correction in `TILT_COMPARATIVE_STATICS.md` §4.
* **Kazıklı, Sarıtaş, Gezici, Linder, Yüksel**, arXiv:2012.08265, and **Sarıtaş et al.**,
  arXiv:1901.06738. Number of bins and uniqueness for log-concave, Gaussian or exponential
  sources. No prior-perturbation derivative.
* **Dilmé (2022)**, *GEB* 134. A first-order theory as the bias tends to zero with many cells. It
  is not a fixed-`N` threshold under a prior perturbation.

Not checked in full text: Kono–Kandori corrigendum (abstract only), Chen–Kartik–Sobel (2008),
Gordon (2010), Deimen–Szalay (2024), and the Alonso–Dessein–Matouschek / Ivanov / Frug /
Krishna–Morgan lines.

In the sources checked we found no first-order formula for the N-cell existence threshold under a
prior perturbation (in particular not (★)), and no example of mean-preserving perturbations with
opposite threshold slopes, nor one with equal means and variances. This reports a limited search;
it is not a priority claim.

## 7. What is formalised, and what is not

Lean, in the `GeneralTilt` library, with no `sorry`:

| Declaration | Content |
|---|---|
| `CrawfordSobel.GeneralTilt.genCriticalBias_hasDerivAt_C1` | Theorem 1 exactly as requested. `h ∈ C¹[0,1]` (`ContDiffOn ℝ 1 h (Icc 0 1)`) and `∫₀¹ h = 0` give: near `ε = 0` the prior is a probability measure with positive density, `b̄_N(0) = 1/(2N(N−1))`, and `HasDerivAt` with the one-based formula (★). |
| `CrawfordSobel.GeneralTilt.genCriticalBias_hasDerivAt_of_continuousOn` | The same conclusion for `h` only continuous on `[0,1]`. |
| `CrawfordSobel.GeneralTilt.genCriticalBias_hasDerivAt` | The same for continuous `h : ℝ → ℝ`. |
| `CrawfordSobel.GeneralTilt.genCriticalBias_C1` | **Theorem 2** for `h ∈ C¹[0,1]`. There are `ε₁, δ, δ_b > 0`, `β`, `α` such that `β(0,0) = b₀`, `∂_sβ(0,0) = −1/(2(N−1))`, and `ε ↦ β(0,ε)` has derivative (★) at `0`. For `\|ε\| < ε₁`: the bias set is exactly `[0, β(0,ε))`; the critical bias equals `β(0,ε)` and is C¹; `β` and `α` are jointly C¹ for `\|s\| < δ`; `s ↦ β(s,ε)` is strictly decreasing on `[0,δ)`; each `0 < s < δ` gives an equilibrium with cutoffs `α(s,ε)` and first cutoff `s`; and every equilibrium with bias `≥ β(0,ε) − δ_b` lies on this branch. |
| `CrawfordSobel.GeneralTilt.sys_C1_threshold` | §4 for an abstract centroid family that is C¹ at `{0} × [0,1]²` and equals the midpoint at `ε = 0`. |
| `CrawfordSobel.GeneralTilt.exists_contDiff_extension`, `contDiffAt_genCentroid`, `isInvertible_partial` | C¹ extension of `h`; joint C¹ regularity of the extended centroid, including the diagonal; invertible Jacobian. |
| `CrawfordSobel.GeneralTilt.isIntervalStrategy_of_equilibrium`, `genBiasSetAll_eq_genBiasSet` | Proposition D. |
| `CrawfordSobel.GeneralTilt.genCriticalBiasAll_hasDerivAt`, `genCriticalBiasAll_contDiffAt`, `genBiasSetAll_eventually_eq` | Theorems 1 and 2 for the critical bias over all pure-strategy size-`N` equilibria. |
| `CrawfordSobel.GeneralTilt.genBiasSetPool_eq_genBiasSet`, `genBiasSetPool_subset`, `receiver_moment` | Proposition E (message merging: any finite message set, pooling, off-path messages). |
| `CrawfordSobel.GeneralTilt.genBiasSetPoolAny_ne`, `mem_genBiasSetPoolAny`, `exists_not_nullMeasurableSet`, `volume_eq_zero_of_flip`, `exists_flip_set` | Proposition F (null-measurability cannot be dropped from Proposition E). |
| `CrawfordSobel.GeneralTilt.genCriticalBiasPool_hasDerivAt`, `genCriticalBiasPool_contDiffAt`, `genBiasSetPool_eventually_eq` | Theorems 1 and 2 for the critical bias over size-`N` equilibria (`N` distinct on-path actions) with any finite message set. **Compared** (the first). |
| `CrawfordSobel.GeneralTilt.genBiasSet_eq_sysBiasSet`, `gen_isEquilibrium_iff`, `gen_receiver_bestResponse_iff` | Lemma A for the genuine Bayesian model (posterior via `ProbabilityTheory.cond`, all-action receiver, all-deviation sender). |
| `CrawfordSobel.GeneralTilt.sysCriticalBias_hasDerivAt` | §3 for an abstract centroid family (hypotheses P1–P3). |
| `CrawfordSobel.GeneralTilt.sys_exists_of_postfixed`, `sysBiasSet_downward` | Lemma C. |
| `CrawfordSobel.GeneralTilt.exact_identity`, `localize`, `upper_bound`, `lower_bound`, `linV_N` | Lemma B and Steps 1–3. |
| `CrawfordSobel.GeneralTilt.genCentroid_isCentroidFamily`, `genCentroid_mono`, `genCov_eq_integral` | P1–P3 for `1 + εh`. |
| `CrawfordSobel.GeneralTilt.tiltCriticalBias_hasDerivAt'`, `candSlope_linCov` | Linear tilt recovered from (★). |
| `CrawfordSobel.GeneralTilt.legendre2_threshold_derivative`, `legendre2_prior_mean`, `candSlope_three_quad` | N = 3 example, equal means. |
| `CrawfordSobel.GeneralTilt.genBiasSetPool_eventually_Ico` | Exact existence interval for pooled finite-message equilibria: near `ε = 0` the bias set is `[0, b̄(ε))` with `b̄ > 0` and C¹. **Compared.** |
| `CrawfordSobel.GeneralTilt.shiftedLegendre3_fixed_bias_separation`, `shiftedLegendre3_threshold_derivative`, `shiftedLegendre3_moments`, `genCov_cubic` | N = 3 example, equal means and variances; fixed-bias existence versus nonexistence at `b = 1/12`. **Compared** (the first). |

**Not formalised (scope limits, not gaps in the stated theorems):**

* Proposition E assumes that the message sets `σ⁻¹{m}` are null-measurable for the prior.
  Proposition F shows this hypothesis is necessary. Proposition D needs no measurability.
* Mixed strategies and non-quadratic utilities are out of scope.
* Comparator compares only the three statements marked **Compared** above. Everything else in
  the table is machine-checked by `lake build` but not compared.
