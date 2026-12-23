# Erdős Problem 1116 / Hayman Problem 1.25 in Lean 4

> For a meromorphic function `f` let `n(r,a)` count the roots of `f(z) = a` in `|z| < r`.
> Is there a meromorphic `f` such that `limsup n(r,a) / n(r,b) = ∞` for every pair of
> distinct values `a ≠ b`?

Yes (S. Toppila 1976; A. A. Gol'dberg 1978 for entire functions). This repository formalizes it.

This is JSP-000927 in the catalog of the Justin Sun Prize repository.

## Theorems

| Theorem | Statement | File |
|---|---|---|
| `Erdos1116.toppila_meromorphic` | There is a meromorphic `f` with unbounded ratio for all `a ≠ b` on the Riemann sphere, **`∞` included** (Toppila, Theorem 2) | `Hayman/Toppila.lean` |
| `Erdos1116.erdos_1116` | There is an entire `f` with unbounded ratio for all finite `a ≠ b` (Toppila, Theorem 3; Gol'dberg) | `Hayman/Erdos1116.lean` |

```lean
theorem toppila_meromorphic :
    ∃ f : ℂ → ℂ, MeromorphicOn f Set.univ ∧
      ∀ a b : OnePoint ℂ, a ≠ b → ∀ M : ℕ, ∀ R : ℝ, ∃ r : ℝ, R < r ∧
        0 < sphereCount f r b ∧ M * sphereCount f r b < sphereCount f r a

theorem erdos_1116 :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ a b : ℂ, a ≠ b → UnboundedCountRatio f a b
```

## How the statements correspond to the problem

- `aPointCount f r a` is `n(r,a)` for finite `a`: the positive part of the divisor of `f - a` on the
  open disc of radius `r`, summed with multiplicity.
- `poleCount f r` is `n(r,∞)`: the negative part of the divisor of `f` on the same disc.
- `sphereCount f r : OnePoint ℂ → ℕ` puts the two together.
- `limsup n(r,a)/n(r,b) = ∞` is written without division: for all `M` and `R` there is `r > R` with
  `n(r,b) > 0` and `M · n(r,b) < n(r,a)`. So no case relies on `x / 0`.
- Toppila counts in the closed disc `|z| ≤ r`; the open disc gives the same upper limit.

`aPointCount`, `UnboundedCountRatio` and the statement of `erdos_1116` are copied from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(commit `c92e9b9`, `FormalConjectures/ErdosProblems/1116.lean`, Apache 2.0).
`poleCount`, `sphereCount` and the statement of `toppila_meromorphic` are new here and have not been
reviewed by anyone else.

## Build and check

Lean `v4.36.0` (`lean-toolchain`), mathlib `v4.36.0` (pinned in `lake-manifest.json`).

```bash
lake exe cache get
```

```bash
lake build
```

```bash
lake env lean Audit.lean
```

```bash
lake env leanchecker Hayman.Toppila
```

Expected output of the audit:

```text
'Erdos1116.toppila_meromorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1116.erdos_1116' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide` or added axioms.

## The meromorphic construction

`G(z) = z + Σ cᵢ / (z − pᵢ)`. Cluster `n` has `(n+2)!` poles on a short arc of the circle
`|z| = ρₙ`, with coefficients `cᵢ = i εₙ uᵢ (qₙ − pᵢ)`, where `uᵢ = pᵢ/ρₙ`, `εₙ` is tiny and
`(qₙ, θₙ)` runs densely, infinitely often. Far out, each value `w` is taken exactly once next to
each pole (contraction mapping), and it lies inside or outside `|z| = ρₙ` according to the sign of
`Im((w − qₙ) · conj uᵢ)`. A suitable choice of `qₙ, θₙ` puts the `a`-points inside and the
`b`-points outside.

The approach (clusters of poles on short arcs, inside versus outside the circle) is that of
Toppila's proof of Theorem 2. The estimates were redone for Lean.

## Provenance

- **Mathematics:** S. Toppila, *On the counting function for the a-values of a meromorphic function*,
  Ann. Acad. Sci. Fenn. Ser. A I Math. 2 (1976), 565–572. For entire functions also
  A. A. Gol'dberg, Sibirsk. Mat. Zh. 19 (1978), 28–36. Problem: W. K. Hayman (1974), Problem 1.25,
  attributed to P. Erdős.
- **Lean code:** written by Claude (Anthropic) through Claude Code, in a session run by the owner of
  this repository, who chose the problem and directed the work. No human has reviewed the proofs
  line by line; the assurance is the Lean kernel check.
- **Earlier formalization of the entire case:** [plby/lean-proofs](https://github.com/plby/lean-proofs)
  has a public Lean proof of `erdos_1116` that predates this repository. **No priority is claimed for
  the entire case.** The proof of `erdos_1116` here was written after seeing only that file's header,
  import list and the start of its docstring, not its proof.
- **Meromorphic case:** we found no earlier Lean formalization of it (the search was not exhaustive).
  The file above has no statement covering poles or `∞`. Its main theorem statement and the first
  lines of that proof were looked at after the first version of `Hayman/Toppila.lean` had been
  written, to check this.
- Whether the training data of the AI model included any of the code above cannot be determined.

## License

Apache 2.0.
