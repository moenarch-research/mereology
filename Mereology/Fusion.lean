/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mereology.Supplementation

/-!
# How the notions of fusion are related

* Under strong supplementation, `IsFusion` and `IsOverlapFusion` agree, fusions are unique, and
  every fusion is a least upper bound.
* Under complementation, `IsFusion` and `IsLUB` agree on nonempty families.
* If every nonempty family has a fusion, there is a greatest thing.
* `StrongSupplementation.exists_part_free`: a thing that lacks a property `N` has a part none of
  whose parts has `N`, provided its parts that have `N` fuse to something that has `N`.

Families are arbitrary sets, so the formation principles here are second-order.
-/

@[expose] public section

namespace Mereology

/-- Every nonempty family has a fusion. -/
def UnrestrictedFusion (α : Type*) [PartialOrder α] : Prop :=
  ∀ s : Set α, s.Nonempty → ∃ u, IsFusion s u

/-- Every nonempty family has an overlap fusion. -/
def UnrestrictedOverlapFusion (α : Type*) [PartialOrder α] : Prop :=
  ∀ s : Set α, s.Nonempty → ∃ u, IsOverlapFusion s u

/-- Every nonempty family has a least upper bound. -/
def UnrestrictedLUB (α : Type*) [PartialOrder α] : Prop :=
  ∀ s : Set α, s.Nonempty → ∃ u, IsLUB s u

variable {α : Type*} [PartialOrder α] {s : Set α} {u v : α}

/-- Under strong supplementation an overlap fusion contains the members of its family. -/
theorem StrongSupplementation.isOverlapFusion_iff_isFusion (h : StrongSupplementation α) :
    IsOverlapFusion s u ↔ IsFusion s u := by
  refine ⟨fun hu => ⟨fun x hx => ?_, fun p hp => (hu p).mp (overlap_of_le hp)⟩,
    IsFusion.isOverlapFusion⟩
  exact strongSupplementation_iff_overlapExtensional.mp h x u fun p hp => (hu p).mpr ⟨x, hx, hp⟩

/-- Under strong supplementation a fusion is a least upper bound. -/
theorem IsFusion.isLUB (hu : IsFusion s u) (h : StrongSupplementation α) : IsLUB s u := by
  refine ⟨fun x hx => hu.1 x hx, fun v hv => ?_⟩
  refine strongSupplementation_iff_overlapExtensional.mp h u v fun p hp => ?_
  obtain ⟨x, hx, hpx⟩ := (hu.isOverlapFusion p).mp hp
  exact hpx.mono le_rfl (hv hx)

/-- Under strong supplementation a family has at most one fusion. -/
theorem IsFusion.unique (hu : IsFusion s u) (hv : IsFusion s v) (h : StrongSupplementation α) :
    u = v :=
  (hu.isLUB h).unique (hv.isLUB h)

/-- Under complementation a least upper bound of a nonempty family has no parts beyond it: the
remainder of the bound without such a part would be a smaller bound. -/
theorem Complementation.isLUB_iff_isFusion (h : Complementation α) (hs : s.Nonempty) :
    IsLUB s u ↔ IsFusion s u := by
  refine ⟨fun hu => ⟨fun x hx => hu.1 hx, fun p hpu => ?_⟩,
    fun hu => hu.isLUB h.strongSupplementation⟩
  by_contra hnone
  have hdis : ∀ x ∈ s, ¬ Overlap x p := fun x hx ho => hnone ⟨x, hx, ho.symm⟩
  have hup : ¬ u ≤ p := fun hup =>
    let ⟨x, hx⟩ := hs; hdis x hx (overlap_of_le ((hu.1 hx).trans hup))
  obtain ⟨d, hd⟩ := h u p hup
  have hud : u ≤ d := hu.2 fun x hx => (hd x).mpr ⟨hu.1 hx, hdis x hx⟩
  exact ((hd p).mp (hpu.trans hud)).2 (.refl p)

/-- Under strong supplementation it is enough that every nonempty family has an overlap fusion. -/
theorem UnrestrictedOverlapFusion.unrestrictedFusion (hf : UnrestrictedOverlapFusion α)
    (h : StrongSupplementation α) : UnrestrictedFusion α :=
  fun s hs => (hf s hs).imp fun _ => h.isOverlapFusion_iff_isFusion.mp

/-- Under complementation it is enough that every nonempty family has a least upper bound. -/
theorem UnrestrictedLUB.unrestrictedFusion (hf : UnrestrictedLUB α) (h : Complementation α) :
    UnrestrictedFusion α :=
  fun s hs => (hf s hs).imp fun _ => (h.isLUB_iff_isFusion hs).mp

/-- If every nonempty family has a fusion, something contains everything. -/
theorem UnrestrictedFusion.exists_forall_le [Nonempty α] (h : UnrestrictedFusion α) :
    ∃ u : α, ∀ x, x ≤ u :=
  (h Set.univ Set.univ_nonempty).imp fun _ hu x => hu.1 x trivial

/-- Suppose `x` lacks `N`, but its parts that have `N`, if there are any, fuse to something that
has `N`. Then `x` has a part none of whose parts has `N`. -/
theorem StrongSupplementation.exists_part_free (h : StrongSupplementation α) {N : α → Prop} {x : α}
    (hx : ¬ N x) (hN : (∃ p ≤ x, N p) → ∃ n, IsFusion {p | p ≤ x ∧ N p} n ∧ N n) :
    ∃ q ≤ x, ∀ r ≤ q, ¬ N r := by
  by_cases hsome : ∃ p ≤ x, N p
  · obtain ⟨n, hn, hNn⟩ := hN hsome
    have hnx : n ≤ x := (hn.isLUB h).2 fun p hp => hp.1
    obtain ⟨q, hqx, hqn⟩ := h x n fun hxn => hx (le_antisymm hxn hnx ▸ hNn)
    exact ⟨q, hqx, fun r hrq hNr => hqn ⟨r, hrq, hn.1 r ⟨hrq.trans hqx, hNr⟩⟩⟩
  · exact ⟨x, le_rfl, fun r hr hNr => hsome ⟨r, hr, hNr⟩⟩

end Mereology
