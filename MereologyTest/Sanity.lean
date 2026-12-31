/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Mereology
import Mathlib.Order.Fin.Basic

/-! Positive and negative instances of each definition. -/

namespace MereologyTest.Sanity

open Mereology

/-! ### Overlap and fusion -/

/-- The two wholes overlap in the atoms, the atoms do not overlap. -/
example : Overlap TwoWholes.left .right ∧ Overlap TwoWholes.a .left ∧
    ¬ Overlap TwoWholes.a .b := by decide

/-- Sets overlap if they have a common member. -/
theorem overlap_mk {a b : Set ℕ} (ha : a.Nonempty) (hb : b.Nonempty) :
    Overlap (⟨a, ha⟩ : NonemptySets ℕ) ⟨b, hb⟩ ↔ ∃ x, x ∈ a ∧ x ∈ b := NonemptySets.overlap_iff

example : Overlap (⟨{0, 1}, by simp⟩ : NonemptySets ℕ) ⟨{1, 2}, by simp⟩ ∧
    ¬ Overlap (⟨{0, 1}, by simp⟩ : NonemptySets ℕ) ⟨{2, 3}, by simp⟩ := by
  simp [overlap_mk]

/-- The fusion of `{0}` and `{1}` is `{0, 1}`. The set `{0, 1, 2}` contains both, but has the part
`{2}`, and `{0}` lacks the member `{1}`. -/
example : IsFusion {⟨{0}, by simp⟩, ⟨{1}, by simp⟩} (⟨{0, 1}, by simp⟩ : NonemptySets ℕ) ∧
    ¬ IsFusion {⟨{0}, by simp⟩, ⟨{1}, by simp⟩} (⟨{0, 1, 2}, by simp⟩ : NonemptySets ℕ) ∧
    ¬ IsFusion {⟨{0}, by simp⟩, ⟨{1}, by simp⟩} (⟨{0}, by simp⟩ : NonemptySets ℕ) := by
  refine ⟨isFusion_pair.mpr ⟨⟨by simp, by simp⟩, fun p hp => ?_⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := p.2
    exact (hp hx).imp (fun h => NonemptySets.overlap_iff.mpr ⟨x, hx, h⟩)
      fun h => NonemptySets.overlap_iff.mpr ⟨x, hx, h⟩
  · have := (isFusion_pair.mp h).2 ⟨{2}, by simp⟩ (by simp)
    simp [overlap_mk] at this
  · have := (isFusion_pair.mp h).1.2
    simp at this

/-- An overlap fusion need not contain the members: `left` is one of `left` and `right`, but not a
fusion of them. The atom `a` is not even an overlap fusion, because `b` overlaps `left` and does
not overlap `a`. -/
example : IsOverlapFusion {TwoWholes.left, .right} .left ∧
    ¬ IsFusion {TwoWholes.left, .right} .left ∧ ¬ IsOverlapFusion {TwoWholes.left, .right} .a := by
  rw [isOverlapFusion_pair, isFusion_pair, isOverlapFusion_pair]; decide

/-! ### Principles of supplementation -/

/-- A thing with a single proper part violates weak supplementation. -/
example : ¬ WeakSupplementation (Fin 2) := by unfold WeakSupplementation; decide

/-- If the empty set counts as a thing, the subsets of a set of two violate weak supplementation:
everything overlaps everything. -/
example : ¬ WeakSupplementation (Set (Fin 2)) := fun h =>
  absurd (h.subsingleton (n := ∅) fun _ => Set.empty_subset _) (not_subsingleton _)

/-- Overlap determines parthood among three atoms with a top. It does not among the two wholes:
they overlap the same things. -/
example : OverlapExtensional ThreeAtoms ∧ ¬ OverlapExtensional TwoWholes ∧
    (∀ z, Overlap z TwoWholes.left ↔ Overlap z .right) := by
  unfold OverlapExtensional; decide

/-- The remainder of `{0, 1}` without `{1, 2}` is `{0}`. -/
example (p : NonemptySets ℕ) : p ≤ ⟨{0}, by simp⟩ ↔
    p ≤ ⟨{0, 1}, by simp⟩ ∧ ¬ Overlap p ⟨{1, 2}, by simp⟩ := by
  obtain ⟨p, hp⟩ := p
  rw [overlap_mk]
  change p ⊆ {0} ↔ p ⊆ {0, 1} ∧ _
  simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨fun y hy => .inl (h y hy), fun ⟨y, hy, hy'⟩ => by have := h y hy; lia⟩,
    fun h y hy => (h.1 y hy).resolve_right fun h1 => h.2 ⟨y, hy, .inl h1⟩⟩

/-! ### Two atoms and nothing else -/

/-- No atom is part of the other, and they do not overlap. -/
example : (∀ x y : TwoAtoms, x ≤ y ↔ x = y) ∧ ¬ Overlap TwoAtoms.a .b := by decide

/-- Strong supplementation holds, and still none of the three kinds of sums exists for both
atoms. So no principle of supplementation gives the existence of a whole. -/
example : StrongSupplementation TwoAtoms ∧ ¬ BinaryFusion TwoAtoms ∧
    ¬ UnrestrictedFusion TwoAtoms ∧ ¬ UnrestrictedLUB TwoAtoms ∧
    ¬ UnrestrictedOverlapFusion TwoAtoms := by
  have hs := TwoAtoms.complementation.strongSupplementation
  have hf : ¬ UnrestrictedFusion TwoAtoms := fun h =>
    let ⟨u, hu⟩ := h {.a, .b} ⟨.a, .inl rfl⟩; TwoAtoms.not_isFusion_atoms u hu
  exact ⟨hs, fun h => let ⟨u, hu⟩ := h .a .b; TwoAtoms.not_isFusion_atoms u hu, hf,
    fun h => hf (h.unrestrictedFusion TwoAtoms.complementation), fun h =>
    hf (h.unrestrictedFusion hs)⟩

/-- Directly for the overlap fusion: `a` does not overlap `b`, and `b` does not overlap `a`. -/
example : ∀ u : TwoAtoms, ¬ IsOverlapFusion {.a, .b} u := by
  simp only [isOverlapFusion_pair]; decide

/-! ### All sums -/

/-- In a linear order everything that is not empty has an overlap fusion, because everything
overlaps everything. Among the natural numbers not every family has a fusion: no number contains
all others. -/
example : UnrestrictedOverlapFusion ℕ ∧ ¬ UnrestrictedFusion ℕ ∧ ¬ UnrestrictedLUB ℕ := by
  have ho (x y : ℕ) : Overlap x y := ⟨0, x.zero_le, y.zero_le⟩
  refine ⟨fun s ⟨x, hx⟩ => ⟨0, fun p => ⟨fun _ => ⟨x, hx, ho p x⟩, fun _ => ho p 0⟩⟩, fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨u, hu⟩ := h.exists_forall_le
    exact absurd (hu (u + 1)) (by lia)
  · obtain ⟨u, hu⟩ := h Set.univ Set.univ_nonempty
    exact absurd (hu.1 (Set.mem_univ (u + 1))) (by lia)

/-- The nonempty sets have all three kinds of sums. -/
example {X : Type} : UnrestrictedFusion (NonemptySets X) ∧
    UnrestrictedOverlapFusion (NonemptySets X) ∧ UnrestrictedLUB (NonemptySets X) :=
  ⟨NonemptySets.unrestrictedFusion,
    fun s hs => (NonemptySets.unrestrictedFusion s hs).imp fun _ h => h.isOverlapFusion,
    fun s hs => (NonemptySets.unrestrictedFusion s hs).imp fun _ h =>
      h.isLUB NonemptySets.complementation.strongSupplementation⟩

end MereologyTest.Sanity
