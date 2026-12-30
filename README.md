# mereology

[![CI](https://github.com/moenarch-research/mereology/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/mereology/actions/workflows/ci.yml)

The formal theory of parts and wholes in Lean 4, on top of Mathlib’s partial orders.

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

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`. To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
```

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
