/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Mereology
import Mathlib.SetTheory.Cardinal.Finite

/-!
# How many things are on the table?

A stick, a brush and a cord lie on a table. How many things are there? Three, you may say. But if
one fixes the brush to the stick, there is a broom, and nobody brought it. Perhaps it was there
before, only in two pieces. Then the stick and the cord are one more thing, and so on. Counted in
this way, there are seven.

```figure
all (1,0) "all three"
sb (0,1) "broom" .accent
sc (1,1) "stick, cord"
bc (2,1) "brush, cord"
s (0,2) "stick"
b (1,2) "brush"
c (2,2) "cord"
sb -- all
sc -- all
bc -- all
s -- sb
s -- sc
b -- sb
b -- bc
c -- sc
c -- bc
caption: The seven things that can be made of three pieces. The broom is stick and
brush. A line leads up from a part to a whole.
```

**Mereology** is the theory of parts and wholes. It asks what follows if something is a part of
something else, and which wholes there are. The first question looks harmless and the second one
is disputed. This library shows how they hang together.
-/

namespace MereologyTest.Tour

open Mereology

/-- The things that can be made of three pieces are the nonempty sets of pieces. -/
abbrev Things := NonemptySets (Fin 3)

example : Nat.card Things = 7 := by
  classical
  simp only [Things, NonemptySets, ← Set.ne_empty_iff_nonempty,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_set,
    Fintype.card_fin, Fintype.card_subtype_eq]
  rfl

/-!
# What "part" means

Three assumptions are hardly ever disputed. Everything counts as a part of itself. A part of a part
is a part. Two different things are not parts of each other. This makes parthood an **order**, and
Lean writes `x ≤ y` for "`x` is a part of `y`". A **proper** part, `x < y`, is a part other than the
whole itself.

Two things **overlap** if they have a common part. The broom overlaps the pair of brush and cord,
because both contain the brush.
-/

example {α : Type} [PartialOrder α] (x y : α) : Overlap x y ↔ ∃ p, p ≤ x ∧ p ≤ y :=
  Iff.rfl

/-!
An order alone allows strange wholes. A thing could have one proper part and nothing besides. But if
you take the stick away from the broom, something should be left. This is **weak supplementation**:
if `x` is a proper part of `y`, then `y` has a part that does not overlap `x`.

One consequence: there is no "empty thing" that is a part of everything, unless there is only one
thing at all.
-/

example {α : Type} [PartialOrder α] (h : WeakSupplementation α) {n : α}
    (hn : ∀ x, n ≤ x) : Subsingleton α :=
  h.subsingleton hn

/-!
# The statue and the clay

A sculptor makes a statue from a lump of clay. Are the statue and the lump one thing or two? If you
squash the statue, it is gone, and the lump is still there. That speaks for two. But both consist of
the same clay.

The library contains a small world in which they are two. There are two halves, and two wholes, each
of which has exactly the two halves as proper parts.

```figure
l (0,0) "statue" .accent
r (1,0) "lump" .accent
a (0,1) "upper half"
b (1,1) "lower half"
a -- l
a -- r
b -- l
b -- r
caption: The model `TwoWholes`. In Lean the wholes are called `left` and `right`, and the halves `a`
and `b`.
```

Weak supplementation holds in this world: take one half away and the other is left. So this
principle does not exclude two things in the same place.
-/

example : WeakSupplementation TwoWholes := TwoWholes.weakSupplementation

example : (∀ p : TwoWholes, p < .left ↔ p < .right) ∧ TwoWholes.left ≠ .right :=
  TwoWholes.same_proper_parts

/-!
**Strong supplementation** excludes it. It says: if `x` is not a part of `y`, then some part of `x`
does not overlap `y`. The statue is not a part of the lump, but each part of it overlaps the lump,
so the principle fails here. Where it holds, things that have proper parts are the same if they have
the same ones:
-/

example : ¬ StrongSupplementation TwoWholes := TwoWholes.not_strongSupplementation

example {α : Type} [PartialOrder α] (h : StrongSupplementation α) {x y : α}
    (hx : ∃ p, p < x) (hxy : ∀ p, p < x ↔ p < y) : x = y :=
  h.eq_of_forall_lt_iff hx hxy

/-!
# Sums decide the question

What is the whole made of some given things? A **fusion** of them is a thing that contains them all
and nothing foreign: each of its parts overlaps one of them. The broom is the fusion of the stick
and the brush.

You may think that two questions are independent: whether any two things have a fusion, and whether
a statue differs from its clay. They are not. Whoever accepts weak supplementation, and accepts that
any two things have a fusion, has already accepted strong supplementation. For this person the
statue *is* the lump.
-/

example {α : Type} [PartialOrder α] (hw : WeakSupplementation α)
    (hf : BinaryFusion α) : StrongSupplementation α :=
  hw.strongSupplementation hf

/-!
In the small world above, the statue and the lump have no fusion, since nothing contains both.

Many authors go further and accept a fusion of *any* things, as long as there is at least one of
them: of your left shoe and the moon, or of all things that are red. Then there is also a fusion of
all things, and everything is a part of it.
-/

example {α : Type} [PartialOrder α] [Nonempty α] (h : UnrestrictedFusion α) :
    ∃ u : α, ∀ x, x ≤ u :=
  h.exists_forall_le

/-- The world of the stick, the brush and the cord accepts all fusions. -/
example : UnrestrictedFusion Things := NonemptySets.unrestrictedFusion

/-!
# The smallest container is not always the sum

One could define the whole in a simpler way: the smallest thing that contains all the given ones.
For the seven things on the table this is the same. In general it is not.

Imagine that only four things exist: the stick, the brush, the cord, and all three together. The
only thing that contains the stick and the brush is then all three together. So it is the smallest
one. But it contains the cord, which overlaps neither of the two, so it is not their fusion.

```figure
t (1,0) "all three" .accent
a (0,1) "stick"
b (1,1) "brush"
c (2,1) "cord" .mark
a -- t
b -- t
c -- t
caption: The model `ThreeAtoms`. Every collection has a smallest container, but the stick and the
brush have no fusion.
```
-/

/-- Every collection of at least one thing has a smallest container (a least upper bound). -/
example : UnrestrictedLUB ThreeAtoms := ThreeAtoms.unrestrictedLUB

/-- But two of the pieces have no fusion. -/
example : ∀ u, ¬ IsFusion {ThreeAtoms.a, ThreeAtoms.b} u :=
  ThreeAtoms.not_isFusion_atoms

/-!
Strong supplementation holds here too, so it does not help. What is missing is the *rest*. All three
without the stick should be a thing, brush and cord, and it does not exist. The principle that such
a rest always exists is called **complementation**. It makes the two definitions agree:
-/

example {α : Type} [PartialOrder α] (h : Complementation α) {s : Set α}
    (hs : s.Nonempty) {u : α} : IsLUB s u ↔ IsFusion s u :=
  h.isLUB_iff_isFusion hs

/-!
None of these principles is proved or refuted here. The library proves what each of them implies,
and it gives small worlds in which some hold and others fail.
-/

end MereologyTest.Tour
