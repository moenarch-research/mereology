/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mereology.Fusion
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Models and countermodels

* `NonemptySets X`, ordered by inclusion, satisfies complementation and unrestricted fusion. So
  the principles of this library are jointly consistent.
* `TwoWholes`: two atoms with two wholes made of both. Weak supplementation and unrestricted
  overlap fusion hold, strong supplementation fails, and the two wholes have the same proper parts.
* `ThreeAtoms`: three atoms under one top. Strong supplementation and all least upper bounds exist,
  but two of the atoms have no fusion, and complementation fails.
* `TwoAtoms`: two atoms and nothing else. Complementation holds, but the atoms have neither a least
  upper bound nor a fusion.
-/

@[expose] public section

namespace Mereology

/-! ### Nonempty sets -/

/-- The nonempty subsets of `X`, ordered by inclusion. -/
abbrev NonemptySets (X : Type*) := {s : Set X // s.Nonempty}

namespace NonemptySets

variable {X : Type*}

/-- Nonempty sets overlap iff they have a common member. -/
theorem overlap_iff {a b : NonemptySets X} : Overlap a b ↔ (a.1 ∩ b.1).Nonempty := by
  constructor
  · rintro ⟨p, hpa, hpb⟩
    obtain ⟨x, hx⟩ := p.2
    exact ⟨x, hpa hx, hpb hx⟩
  · intro h
    exact ⟨⟨_, h⟩, Set.inter_subset_left, Set.inter_subset_right⟩

theorem complementation : Complementation (NonemptySets X) := by
  intro a b hab
  refine ⟨⟨a.1 \ b.1, Set.sdiff_nonempty.mpr hab⟩, fun p => ?_⟩
  rw [overlap_iff, Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty]
  exact Set.subset_sdiff

theorem unrestrictedFusion : UnrestrictedFusion (NonemptySets X) := by
  intro s ⟨a, ha⟩
  obtain ⟨x, hx⟩ := a.2
  refine ⟨⟨⋃ b ∈ s, b.1, x, Set.mem_biUnion ha hx⟩,
    fun b hb => Set.subset_biUnion_of_mem (u := Subtype.val) hb, fun p hp => ?_⟩
  obtain ⟨y, hy⟩ := p.2
  obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp (hp hy)
  exact ⟨b, hb, overlap_iff.mpr ⟨y, hy, hyb⟩⟩

end NonemptySets

/-! ### Two wholes made of the same atoms -/

/-- Two atoms `a`, `b` and two wholes `left`, `right`. Each atom is part of each whole. -/
inductive TwoWholes
  | a | b | left | right
  deriving DecidableEq, Inhabited

namespace TwoWholes

instance : Fintype TwoWholes :=
  ⟨{.a, .b, .left, .right}, fun x => by cases x <;> decide⟩

/-- Parthood: identity, or an atom in a whole. -/
def Part (x y : TwoWholes) : Prop :=
  x = y ∨ ((x = .a ∨ x = .b) ∧ (y = .left ∨ y = .right))

instance : DecidableRel Part := fun x y => by unfold Part; infer_instance

instance : PartialOrder TwoWholes where
  le := Part
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE TwoWholes := inferInstanceAs (DecidableRel Part)

instance : DecidableLT TwoWholes := decidableLTOfDecidableLE

theorem weakSupplementation : WeakSupplementation TwoWholes := by
  unfold WeakSupplementation; decide

theorem not_strongSupplementation : ¬ StrongSupplementation TwoWholes := by
  unfold StrongSupplementation; decide

/-- The two wholes have the same proper parts, and are different. -/
theorem same_proper_parts : (∀ p : TwoWholes, p < .left ↔ p < .right) ∧ left ≠ right := by
  decide

/-- Both wholes are fusions of the two atoms, so fusions need not be unique. -/
theorem isFusion_atoms : IsFusion {a, b} left ∧ IsFusion {a, b} right := by
  rw [isFusion_pair, isFusion_pair]; decide

/-- `left` is an overlap fusion of both wholes, although `right` is not part of it. -/
theorem isOverlapFusion_wholes : IsOverlapFusion {left, right} left ∧ ¬ right ≤ left := by
  rw [isOverlapFusion_pair]; decide

/-- The two wholes together have no fusion. -/
theorem not_unrestrictedFusion : ¬ UnrestrictedFusion TwoWholes := fun h => by
  obtain ⟨t, ht⟩ := h.exists_forall_le
  revert t; decide

/-- Every nonempty family has an overlap fusion: whichever of `a`, `b`, `left`
has the same atoms. -/
theorem unrestrictedOverlapFusion : UnrestrictedOverlapFusion TwoWholes := by
  intro s hs
  have key : ∀ t : Finset TwoWholes, t.Nonempty →
      ∃ u, ∀ p, Overlap p u ↔ ∃ x ∈ t, Overlap p x := by decide
  classical
  obtain ⟨u, hu⟩ := key s.toFinset (Set.toFinset_nonempty.mpr hs)
  exact ⟨u, fun p => by simpa using hu p⟩

end TwoWholes

/-! ### Three atoms under one top -/

/-- Three atoms and one thing that contains them all. -/
inductive ThreeAtoms
  | a | b | c | top
  deriving DecidableEq, Inhabited

namespace ThreeAtoms

instance : Fintype ThreeAtoms :=
  ⟨{.a, .b, .c, .top}, fun x => by cases x <;> decide⟩

/-- Parthood: identity, or anything in the top. -/
def Part (x y : ThreeAtoms) : Prop :=
  x = y ∨ y = .top

instance : DecidableRel Part := fun x y => by unfold Part; infer_instance

instance : PartialOrder ThreeAtoms where
  le := Part
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE ThreeAtoms := inferInstanceAs (DecidableRel Part)

instance : DecidableLT ThreeAtoms := decidableLTOfDecidableLE

theorem strongSupplementation : StrongSupplementation ThreeAtoms := by
  unfold StrongSupplementation; decide

theorem unrestrictedLUB : UnrestrictedLUB ThreeAtoms := by
  intro s hs
  have key : ∀ t : Finset ThreeAtoms, t.Nonempty →
      ∃ u, (∀ x ∈ t, x ≤ u) ∧ ∀ v, (∀ x ∈ t, x ≤ v) → u ≤ v := by decide
  classical
  obtain ⟨u, hu, hv⟩ := key s.toFinset (Set.toFinset_nonempty.mpr hs)
  exact ⟨u, fun x hx => hu x (Set.mem_toFinset.mpr hx),
    fun v h => hv v fun x hx => h (Set.mem_toFinset.mp hx)⟩

/-- `a` and `b` have no fusion: their only upper bound has the part `c`, disjoint from both. -/
theorem not_isFusion_atoms (u : ThreeAtoms) : ¬ IsFusion {a, b} u := by
  rw [isFusion_pair]; revert u; decide

/-- The rest of the top without one atom is missing. -/
theorem not_complementation : ¬ Complementation ThreeAtoms := fun h =>
  have ⟨u, hu⟩ := (unrestrictedLUB.unrestrictedFusion h) {a, b} ⟨a, .inl rfl⟩
  not_isFusion_atoms u hu

end ThreeAtoms

/-! ### Two atoms -/

/-- Two atoms and nothing else. -/
inductive TwoAtoms
  | a | b
  deriving DecidableEq, Inhabited

namespace TwoAtoms

instance : Fintype TwoAtoms :=
  ⟨{.a, .b}, fun x => by cases x <;> decide⟩

instance : PartialOrder TwoAtoms where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : DecidableLE TwoAtoms := inferInstanceAs (DecidableEq TwoAtoms)

theorem complementation : Complementation TwoAtoms := by
  unfold Complementation; decide

/-- Nothing contains both atoms, so they have no least upper bound. -/
theorem not_isLUB_atoms (u : TwoAtoms) : ¬ IsLUB {a, b} u := fun h => by
  have ha : a ≤ u := h.1 (.inl rfl)
  have hb : b ≤ u := h.1 (.inr rfl)
  clear h
  revert u; decide

theorem not_isFusion_atoms (u : TwoAtoms) : ¬ IsFusion {a, b} u :=
  fun h => not_isLUB_atoms u (h.isLUB complementation.strongSupplementation)

end TwoAtoms

end Mereology
