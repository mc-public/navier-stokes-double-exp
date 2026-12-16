# A double-exponential estimate for the 3D Navier–Stokes equations

[简体中文](README.md) · English · [Lean proofs](upstream/PoolProbe/Regularity.lean) · [Independent formulation](upstream/Verify11.lean) · [Proof guide](blueprint/README.md)

This Lean 4 development proves that a uniform spatial $L^3$ bound on a classical solution of the 3D incompressible Navier–Stokes equations gives a double-exponential bound on its terminal $L^\infty$ norm. The precise estimate has a consequence for finite-time blow-up: **if blow-up occurs, the critical norm must reach a specified double-logarithmic growth rate along a sequence of times approaching the singular time.**

The two results have different proof status. Of the 12 numbered results in scope, the joint build checks **11 direct proofs and one conditional derivation**.

| Result | Type checked by Lean | Additional mathematical input |
|---|---|---|
| [Theorem 1.1: double-exponential bound](DoubleExp/Targets.lean#L18-L33) | `DoubleExp.Proved.regularity : DoubleExp.Regularity` | None |
| [Theorem 1.2: double-logarithmic blow-up criterion](DoubleExp/Targets.lean#L35-L45) | `DoubleExp.Proved.blowup_of_continuation : DoubleExp.Continuation → DoubleExp.Blowup` | Classical continuation criterion |

`Continuation` is an explicit argument, not an added axiom. Theorem 1.1 does not depend on it. Neither result asserts that finite-time blow-up occurs or that arbitrary initial data give global smooth solutions.

## Theorem 1.1: from the critical norm to terminal velocity

Consider the unforced equations with viscosity one on $\mathbb R^3$:

$$
\partial_t u-\Delta u+\operatorname{div}(u\otimes u)+\nabla p=0,
\qquad \operatorname{div}u=0.
$$

Here $u$ is the velocity, $p$ the pressure, and $\lVert\cdot\rVert_q$ the spatial $L^q(\mathbb R^3)$ norm. By a [classical solution](DoubleExp/Setting.lean#L44-L73) we mean that on each compact time subinterval, $u,p$ are smooth and both fields and all their mixed space-time derivatives belong to $L^\infty_tL^2_x$. Time derivatives are one-sided at included endpoints. Only finiteness is required: the sizes of these norms do not enter the absolute constants below. All logarithms are natural.

Fix the integers

$$
D_0=2^{52},\qquad F_0=2D_0+175,\qquad P_0=F_0+5,\qquad Q_0=2F_0+7.
$$

There are absolute constants $A_0,C\ge 2$ such that for every $T>0$, every $A\ge 2$ and every classical solution on $[0,T]$ satisfying

$$
\sup_{0\le s\le T}\lVert u(s)\rVert_3\le A,
$$

one has

$$
\sqrt T\,\lVert u(T)\rVert_\infty\le \exp\!\big(\exp(C A^{Q_0})\big).
$$

For $A\ge A_0$ one also has the following **precise bound**:

$$
\sqrt T\,\lVert u(T)\rVert_\infty
\le 2\sqrt 2\,\exp\!\left(P_0 A^3\log A\,\exp(A^{Q_0})\right).
$$

The inner exponential is $\exp(A^{Q_0})$, not $\exp(C A^{Q_0})$. This unit coefficient is what yields the lower bound **1** in the critical limsup below.

## Theorem 1.2: a necessary condition for finite-time blow-up

Suppose $[0,T_\ast)$ is the maximal forward interval of a classical solution, with $0<T_\ast<\infty$. Thus there is no classical extension past $T_\ast$ agreeing pointwise with both the original velocity and the original pressure on their entire time interval. Write

$$
H(t)=\log\!\left(e^e+\frac{T_\ast}{T_\ast-t}\right),
\qquad \Lambda(t)=\log H(t).
$$

**External input.** For any $0<S<\infty$, a classical solution on $[0,S)$ with $\int_0^S\lVert u(t)\rVert_\infty^2\,dt<\infty$ extends as a classical solution past $S$. This is the [Prodi–Serrin type continuation criterion](DoubleExp/Targets.lean#L54-L57) used here. The criterion itself is not proved in this repository.

Under this assumption,

$$
\limsup_{t\uparrow T_\ast}\frac{\lVert u(t)\rVert_3}{\Lambda(t)^{1/Q_0}}\ge 1.
$$

Consequently, for every $0<\gamma<1/Q_0$,

$$
\limsup_{t\uparrow T_\ast}\frac{\lVert u(t)\rVert_3}{\Lambda(t)^\gamma}=+\infty.
$$

These are **left-hand limits superior**, not lower bounds at every sufficiently late time.

### Proof of the blow-up criterion from Theorem 1.1

**1. Obtain uniform control on a terminal interval.** Suppose the first limsup is less than 1. Choose $c\in(0,1)$ strictly between that limsup and 1. There is an $a\in(0,T_\ast)$ such that $\lVert u(s)\rVert_3\le c\Lambda(s)^{1/Q_0}$ for every $a\le s<T_\ast$. Since $\Lambda$ increases to infinity, setting $A(t)=c\Lambda(t)^{1/Q_0}$ gives, for all $t$ sufficiently close to $T_\ast$,

$$
A(t)\ge A_0,\qquad \sup_{a\le s\le t}\lVert u(s)\rVert_3\le A(t).
$$

**2. Apply the precise estimate after translating time.** Translate $a$ to zero and apply Theorem 1.1 on the closed interval of length $t-a$. For $t\ge(a+T_\ast)/2$ we have $t-a\ge (T_\ast-a)/2$, so there is a constant $K$ independent of $t$ such that

$$
\lVert u(t)\rVert_\infty\le K\exp\!\left(P_0 A(t)^3\log A(t)\,e^{A(t)^{Q_0}}\right).
$$

Set $\ell=\Lambda(t)$. Then $H(t)=e^\ell$ and $A(t)^{Q_0}=c^{Q_0}\ell$. As $A(t)\ge2$ and $Q_0\ge4$, we have $A(t)^3\log A(t)\le A(t)^{Q_0}\le\ell$. Hence

$$
0\le \frac{P_0 A(t)^3\log A(t)\,e^{A(t)^{Q_0}}}{H(t)}
\le P_0\ell\,e^{-(1-c^{Q_0})\ell}\longrightarrow 0.
$$

The point is that $1-c^{Q_0}>0$. With only the coarse estimate, the unknown inner coefficient would instead give $1-Cc^{Q_0}$, which need not be positive for every $c<1$.

**3. Prove square integrability and reach a contradiction.** Choose $b\in(a,T_\ast)$ so that the ratio above is at most $1/4$ on $[b,T_\ast)$. Then

$$
\lVert u(t)\rVert_\infty^2\le K^2 e^{H(t)/2}
= K^2\sqrt{e^e+\frac{T_\ast}{T_\ast-t}}
\le K^2\left(e^{e/2}+\frac{\sqrt{T_\ast}}{\sqrt{T_\ast-t}}\right).
$$

The right-hand side is integrable on $[b,T_\ast)$. This is the only use of the external continuation criterion: translate $b$ to zero and extend this terminal solution past $T_\ast-b$. After translating back, the two solutions agree pointwise on $[b,T_\ast)$, so they glue to a classical extension past $T_\ast$. This contradicts maximality and proves the critical lower bound.

**4. Deduce the subcritical statements.** As the critical limsup is at least 1, choose $t_n\uparrow T_\ast$ along which the critical quotient is at least $1/2$. Then

$$
\frac{\lVert u(t_n)\rVert_3}{\Lambda(t_n)^\gamma}
\ge \frac12\Lambda(t_n)^{1/Q_0-\gamma}\longrightarrow+\infty.
$$

This proves the second limsup assertion. ∎

Lean references: [left limsup](DoubleExp/Growth/Limit.lean) → [time translation](DoubleExp/Growth/Tail.lean) → [exponent comparison](DoubleExp/Growth/Margin.lean) → [integrability and continuation](DoubleExp/Growth/Integral.lean) → [gluing](DoubleExp/Growth/Splice.lean) → [both conclusions](DoubleExp/Growth/Theorem.lean).

## Proof structure and verification

The key intermediate statement in Theorem 1.1 is [Proposition 1.3](DoubleExp/Targets.lean#L47-L52): a sufficiently large normalized terminal velocity at the origin forces a lower bound on the cubic mass in a slab at that same time. Applying this at several scales produces disjoint slabs. Their total cubic mass is at most $A^3$, which [limits the number of available scales](DoubleExp/Count/Precise.lean) and bounds the terminal velocity. See the [proof guide](blueprint/README.md) and [machine-readable dependency graph](blueprint/nodes.json).

Requirements: Git, [Elan](https://github.com/leanprover/elan), Python 3.10 or later, and sufficient disk space and network access for the initial dependency download. Lean is pinned to **4.36.0**. Use the [main lockfile](lake-manifest.json) and [joint lockfile](upstream/lake-manifest.json) as committed; do not run `lake update` first. From the repository root:

```sh
lake exe cache get
python scripts/check.py --pool
python scripts/verify11.py
```

- The first command fetches the Mathlib cache. The second builds both libraries and checks [statement hashes](blueprint/contracts.json), dependency revisions, proof types and axioms. **Keep `--pool` to verify Theorem 1.1.** The main library alone checks only the three direct results of Section 4.
- The third command first proves equivalence with an [independent coordinate formulation](upstream/Verify11.lean#L22-L78) without importing the joint proof, then applies Theorem 1.1. The axiom checks permit only `propext`, `Classical.choice` and `Quot.sound`.
- The [joint audit](upstream/Audit.lean#L329-L360) checks the precise estimate in 1.1 and the explicit premise in 1.2. The [manifest](formalization.json) distinguishes direct proofs, conditional derivations and intermediate reductions. Manuscripts, PDFs, third-party source trees and build caches are not distributed here. None of these commands requires the manuscript.
