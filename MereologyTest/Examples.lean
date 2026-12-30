/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Mereology

/-! Worked examples. -/

namespace MereologyTest

open Mereology

/-- Nonempty sets with the same proper parts are equal, if they have any. -/
example {X : Type} {s t : NonemptySets X} (hs : ∃ p, p < s) (h : ∀ p, p < s ↔ p < t) : s = t :=
  NonemptySets.complementation.strongSupplementation.eq_of_forall_lt_iff hs h

/-- Among nonempty sets, the least upper bound of a nonempty family is its fusion. -/
example {X : Type} {s : Set (NonemptySets X)} (hs : s.Nonempty) {u : NonemptySets X}
    (hu : IsLUB s u) : IsFusion s u :=
  (NonemptySets.complementation.isLUB_iff_isFusion hs).mp hu

/-- The statue and the clay: two different things can be made of the same atoms if only weak
supplementation holds. -/
example : ∃ u v : TwoWholes, u ≠ v ∧ IsFusion {.a, .b} u ∧ IsFusion {.a, .b} v :=
  ⟨.left, .right, by decide, TwoWholes.isFusion_atoms⟩

/-- Weak supplementation without binary fusions does not give strong supplementation. -/
example : ¬ BinaryFusion TwoWholes := fun h =>
  TwoWholes.not_strongSupplementation (TwoWholes.weakSupplementation.strongSupplementation h)

end MereologyTest
