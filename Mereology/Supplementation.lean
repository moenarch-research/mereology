/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mereology.Basic

/-!
# Supplementation principles

Each principle says that a difference between two things shows up in a part.

* `WeakSupplementation`: a proper part leaves a part of the whole that is disjoint from it.
* `StrongSupplementation`: if `x` is not part of `y`, some part of `x` is disjoint from `y`.
* `Complementation`: if `x` is not part of `y`, there is an exact remainder of `x` without `y`.

Complementation implies strong supplementation, which implies weak supplementation. Strong
supplementation says the same as `OverlapExtensional`: overlap determines parthood. Weak
supplementation with binary fusions implies strong supplementation.
-/

@[expose] public section

namespace Mereology

/-- Every proper part of a whole leaves a part of the whole that is disjoint from it. -/
def WeakSupplementation (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y : α, x < y → ∃ z ≤ y, ¬ Overlap z x

/-- If `x` is not part of `y`, then some part of `x` is disjoint from `y`. -/
def StrongSupplementation (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y : α, ¬ x ≤ y → ∃ z ≤ x, ¬ Overlap z y

/-- If `x` is not part of `y`, then `x` without `y` exists: something whose parts are exactly the
parts of `x` that are disjoint from `y`. -/
def Complementation (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y : α, ¬ x ≤ y → ∃ z, ∀ p, p ≤ z ↔ p ≤ x ∧ ¬ Overlap p y

/-- If everything that overlaps `x` overlaps `y`, then `x` is part of `y`. -/
def OverlapExtensional (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y : α, (∀ z, Overlap z x → Overlap z y) → x ≤ y

/-- Any two things have a fusion. -/
def BinaryFusion (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y : α, ∃ u, IsFusion {x, y} u

variable {α : Type*} [PartialOrder α]

/-- Strong supplementation implies weak supplementation. -/
theorem StrongSupplementation.weakSupplementation (h : StrongSupplementation α) :
    WeakSupplementation α :=
  fun x y hxy => h y x hxy.not_ge

/-- Complementation implies strong supplementation. -/
theorem Complementation.strongSupplementation (h : Complementation α) :
    StrongSupplementation α := fun x y hxy =>
  let ⟨z, hz⟩ := h x y hxy; ⟨z, (hz z).mp le_rfl⟩

/-- Strong supplementation holds iff overlap determines parthood. -/
theorem strongSupplementation_iff_overlapExtensional :
    StrongSupplementation α ↔ OverlapExtensional α := by
  constructor
  · intro h x y hxy
    by_contra hn
    obtain ⟨z, hzx, hzy⟩ := h x y hn
    exact hzy (hxy z (overlap_of_le hzx))
  · intro h x y hn
    by_contra hz
    refine hn (h x y ?_)
    rintro z ⟨p, hpz, hpx⟩
    by_contra hzy
    exact hz ⟨p, hpx, fun hpy => hzy (hpy.mono hpz le_rfl)⟩

/-- A null object is incompatible with weak supplementation, except in a one-element domain. -/
theorem WeakSupplementation.subsingleton (h : WeakSupplementation α) {n : α} (hn : ∀ x, n ≤ x) :
    Subsingleton α := by
  have eq (x : α) : x = n := by
    by_contra hx
    obtain ⟨z, -, hz⟩ := h n x (lt_of_le_of_ne (hn x) (Ne.symm hx))
    exact hz ⟨n, hn z, le_rfl⟩
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

/-- The proper parts principle: if `x` has proper parts and they are all parts of `y`, then `x` is
part of `y`. -/
theorem StrongSupplementation.le_of_forall_lt (h : StrongSupplementation α) {x y : α}
    (hx : ∃ p, p < x) (hxy : ∀ p < x, p ≤ y) : x ≤ y := by
  by_contra hn
  obtain ⟨z, hzx, hzy⟩ := h x y hn
  rcases hzx.lt_or_eq with hlt | rfl
  · exact hzy (overlap_of_le (hxy z hlt))
  · obtain ⟨p, hp⟩ := hx
    exact hzy ⟨p, hp.le, hxy p hp⟩

/-- Extensionality of proper parthood: composite things with the same proper parts are equal. -/
theorem StrongSupplementation.eq_of_forall_lt_iff (h : StrongSupplementation α) {x y : α}
    (hx : ∃ p, p < x) (hxy : ∀ p, p < x ↔ p < y) : x = y :=
  le_antisymm (h.le_of_forall_lt hx fun p hp => ((hxy p).mp hp).le)
    (h.le_of_forall_lt (hx.imp fun p => (hxy p).mp) fun p hp => ((hxy p).mpr hp).le)

/-- Weak supplementation and binary fusions together give strong supplementation. -/
theorem WeakSupplementation.strongSupplementation (hw : WeakSupplementation α)
    (hf : BinaryFusion α) : StrongSupplementation α := by
  intro x y hn
  by_contra hz
  have hx : ∀ p ≤ x, Overlap p y := fun p hp => by
    by_contra hpy
    exact hz ⟨p, hp, hpy⟩
  obtain ⟨u, hu⟩ := hf x y
  obtain ⟨⟨hxu, hyu⟩, hparts⟩ := isFusion_pair.mp hu
  have hall : ∀ p ≤ u, Overlap p y := fun p hp => by
    rcases hparts p hp with ⟨q, hqp, hqx⟩ | hpy
    · exact (hx q hqx).mono hqp le_rfl
    · exact hpy
  rcases hyu.lt_or_eq with hlt | rfl
  · obtain ⟨z, hzu, hzy⟩ := hw y u hlt
    exact hzy (hall z hzu)
  · exact hn hxu

end Mereology
