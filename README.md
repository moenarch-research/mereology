# mereology

[![CI](https://github.com/moenarch-research/mereology/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/mereology/actions/workflows/ci.yml)

The formal theory of parts and wholes in Lean 4, on top of Mathlib’s partial orders.

**[Tour with examples](https://moenarch-research.github.io/mereology/)** · [all definitions and theorems](https://moenarch-research.github.io/mereology/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`Mereology.Basic`](Mereology/Basic.lean) | overlap, and two notions of fusion besides Mathlib’s `IsLUB` |
| [`Mereology.Supplementation`](Mereology/Supplementation.lean) | weak and strong supplementation, complementation, and extensionality |
| [`Mereology.Fusion`](Mereology/Fusion.lean) | when the three notions of fusion agree; unrestricted fusion; parts free of a property |
| [`Mereology.Models`](Mereology/Models.lean) | nonempty sets as a model of everything, and three finite countermodels |

For example:

```lean
theorem Complementation.isLUB_iff_isFusion (h : Complementation α) (hs : s.Nonempty) :
    IsLUB s u ↔ IsFusion s u
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "Mereology"
git = "https://github.com/moenarch-research/mereology"
rev = "v0.1.0"
```

Then `import Mereology`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Parthood is a partial order throughout. Families are arbitrary sets, so the formation principles are second-order. Atomism, gunk and time-relative parthood are missing.

## Related work

* [linglib-community/linglib](https://github.com/linglib-community/linglib) contains a detailed treatment for linguistics: supplementation and remainders, three notions of fusion, several axiomatisations of classical mereology and its relation to complete Boolean algebras.
* [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) follows Pietruszczak: supplementation principles, sums and suprema, the relation to Boolean algebras, the finite models, and the theorem that classical mereology has no first-order axioms.
* [Mattias-Wikstrom/Mereology](https://github.com/Mattias-Wikstrom/Mereology) states several axiom systems for a mereology based on co-Heyting algebras. [zaljohar/MEREOLOGY](https://github.com/zaljohar/MEREOLOGY) interprets set theory in a mereology with labels.

This library is smaller. It assumes nothing but a partial order, keeps every principle as an explicit hypothesis, and has finite models that separate the principles.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* A. Varzi, *Mereology*, [Stanford Encyclopedia of Philosophy](https://plato.stanford.edu/entries/mereology/)

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
