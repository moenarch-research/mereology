/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.Bounds.Basic

/-!
# Parthood, overlap and fusion

Parthood is the order `≤` of a partial order. No null object is assumed or excluded. If there is
one, everything overlaps everything; see `WeakSupplementation.subsingleton`.

The literature has three notions of the whole made of the members of `s`:

* `IsLUB s u`, Mathlib's least upper bound;
* `IsFusion s u`: `u` contains the members, and every part of `u` overlaps one of them;
* `IsOverlapFusion s u`: exactly the things that overlap a member overlap `u`.

`IsFusion` implies `IsOverlapFusion` in every partial order. `Mereology.Fusion` gives the
conditions under which the three agree, and `Mereology.Models` shows that they can come apart.

## References

* A. Varzi, *Mereology*, Stanford Encyclopedia of Philosophy, §§ 3 and 4
-/

@[expose] public section

namespace Mereology

variable {α : Type*} [PartialOrder α] {x y p u : α} {s : Set α}

/-- `x` and `y` overlap: they have a common part. -/
def Overlap (x y : α) : Prop :=
  ∃ p, p ≤ x ∧ p ≤ y

instance [Fintype α] [DecidableLE α] : DecidableRel (Overlap (α := α)) :=
  fun x y => inferInstanceAs (Decidable (∃ p, p ≤ x ∧ p ≤ y))

theorem Overlap.refl (x : α) : Overlap x x :=
  ⟨x, le_rfl, le_rfl⟩

theorem Overlap.symm (h : Overlap x y) : Overlap y x :=
  let ⟨p, hx, hy⟩ := h; ⟨p, hy, hx⟩

theorem overlap_comm : Overlap x y ↔ Overlap y x :=
  ⟨.symm, .symm⟩

theorem Overlap.mono {x' y' : α} (h : Overlap x y) (hx : x ≤ x') (hy : y ≤ y') : Overlap x' y' :=
  let ⟨p, hpx, hpy⟩ := h; ⟨p, hpx.trans hx, hpy.trans hy⟩

theorem overlap_of_le (h : x ≤ y) : Overlap x y :=
  ⟨x, le_rfl, h⟩

/-- `u` is a fusion of `s`: it contains every member, and each of its parts overlaps a member. -/
def IsFusion (s : Set α) (u : α) : Prop :=
  (∀ x ∈ s, x ≤ u) ∧ ∀ p ≤ u, ∃ x ∈ s, Overlap p x

/-- `u` overlaps exactly what overlaps a member of `s`. That `u` contains the members is not
required. -/
def IsOverlapFusion (s : Set α) (u : α) : Prop :=
  ∀ p, Overlap p u ↔ ∃ x ∈ s, Overlap p x

/-- Only nonempty families have a fusion. -/
theorem IsFusion.nonempty (h : IsFusion s u) : s.Nonempty :=
  let ⟨x, hx, _⟩ := h.2 u le_rfl; ⟨x, hx⟩

/-- Only nonempty families have an overlap fusion. -/
theorem IsOverlapFusion.nonempty (h : IsOverlapFusion s u) : s.Nonempty :=
  let ⟨x, hx, _⟩ := (h u).mp (.refl u); ⟨x, hx⟩

/-- A thing is a fusion of itself alone. -/
theorem isFusion_singleton (x : α) : IsFusion {x} x :=
  ⟨fun _ h => (Set.mem_singleton_iff.mp h).le, fun _ hp => ⟨x, rfl, overlap_of_le hp⟩⟩

/-- A fusion of two things contains both, and each of its parts overlaps one of them. -/
theorem isFusion_pair :
    IsFusion {x, y} u ↔ (x ≤ u ∧ y ≤ u) ∧ ∀ p ≤ u, Overlap p x ∨ Overlap p y := by
  simp [IsFusion]

/-- An overlap fusion of two things overlaps exactly what overlaps one of them. -/
theorem isOverlapFusion_pair :
    IsOverlapFusion {x, y} u ↔ ∀ p, Overlap p u ↔ Overlap p x ∨ Overlap p y := by
  simp [IsOverlapFusion]

/-- A fusion is an overlap fusion, without any supplementation principle. -/
theorem IsFusion.isOverlapFusion (h : IsFusion s u) : IsOverlapFusion s u := by
  intro p
  constructor
  · rintro ⟨q, hqp, hqu⟩
    obtain ⟨x, hx, hqx⟩ := h.2 q hqu
    exact ⟨x, hx, hqx.mono hqp le_rfl⟩
  · rintro ⟨x, hx, hpx⟩
    exact hpx.mono le_rfl (h.1 x hx)

end Mereology
