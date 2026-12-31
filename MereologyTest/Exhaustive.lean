/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Mereology
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks on small finite orders.

In a finite order everything has an atom as a part, a thing without proper parts. So overlap,
fusion and the principles of supplementation can be said with atoms alone. The checks compare this
second formulation with the definitions of the library, in all orders on three things (in the
kernel) and on four things (compiled). -/

namespace MereologyTest.Exhaustive

open Mereology

/-- The relation on `n` things whose table is the binary number `m`. -/
def rel (n m : ℕ) (x y : Fin n) : Bool := m.testBit (n * x + y)

/-- The relation number `m` is a partial order. -/
def IsOrder (n m : ℕ) : Prop :=
  (∀ x, rel n m x x) ∧ (∀ x y z, rel n m x y → rel n m y z → rel n m x z) ∧
    ∀ x y, rel n m x y → rel n m y x → x = y

instance (n m : ℕ) : Decidable (IsOrder n m) := by unfold IsOrder; infer_instance

/-- The things of the order number `m`. -/
@[nolint unusedArguments]
def Thing {n m : ℕ} (_ : IsOrder n m) : Type := Fin n

section

variable {n m : ℕ} (h : IsOrder n m)

instance : Fintype (Thing h) := inferInstanceAs (Fintype (Fin n))

instance : DecidableEq (Thing h) := inferInstanceAs (DecidableEq (Fin n))

instance : PartialOrder (Thing h) where
  le x y := rel n m x y = true
  le_refl := h.1
  le_trans := h.2.1
  le_antisymm := h.2.2

instance : DecidableLE (Thing h) := fun x y => inferInstanceAs (Decidable (rel n m x y = true))

instance : DecidableLT (Thing h) := decidableLTOfDecidableLE

end

/-! ### The definitions of the library can be decided -/

section

variable {α : Type} [PartialOrder α] [Fintype α] [DecidableEq α] [DecidableLE α]

instance (s : Finset α) (u : α) : Decidable (IsFusion (s : Set α) u) :=
  inferInstanceAs (Decidable ((∀ x ∈ s, x ≤ u) ∧ ∀ p ≤ u, ∃ x ∈ s, Overlap p x))

instance (s : Finset α) (u : α) : Decidable (IsOverlapFusion (s : Set α) u) :=
  inferInstanceAs (Decidable (∀ p, Overlap p u ↔ ∃ x ∈ s, Overlap p x))

instance (s : Finset α) (u : α) : Decidable (IsLUB (s : Set α) u) :=
  decidable_of_iff ((∀ x ∈ s, x ≤ u) ∧ ∀ v, (∀ x ∈ s, x ≤ v) → u ≤ v) Iff.rfl

omit [PartialOrder α] [DecidableEq α] [DecidableLE α] in
/-- On a finite type the families can be taken from `Finset`. -/
theorem forall_family {F : Set α → α → Prop} :
    (∀ s : Set α, s.Nonempty → ∃ u, F s u) ↔ ∀ s : Finset α, s.Nonempty → ∃ u, F s u := by
  classical
  refine ⟨fun h s hs => h s hs, fun h s hs => ?_⟩
  simpa using h s.toFinset (Set.toFinset_nonempty.mpr hs)

instance : Decidable (UnrestrictedFusion α) := decidable_of_iff _ forall_family.symm

instance : Decidable (UnrestrictedOverlapFusion α) := decidable_of_iff _ forall_family.symm

instance : Decidable (UnrestrictedLUB α) := decidable_of_iff _ forall_family.symm

instance : Decidable (BinaryFusion α) :=
  decidable_of_iff (∀ x y : α, ∃ u, IsFusion (({x, y} : Finset α) : Set α) u)
    (by simp [BinaryFusion])

instance [DecidableLT α] : Decidable (WeakSupplementation α) := by
  unfold WeakSupplementation; infer_instance

instance : Decidable (StrongSupplementation α) := by
  unfold StrongSupplementation; infer_instance

instance : Decidable (Complementation α) := by unfold Complementation; infer_instance

instance : Decidable (OverlapExtensional α) := by unfold OverlapExtensional; infer_instance

/-! ### The same with atoms -/

/-- The atoms of `x`: its parts that have no other part. -/
def atoms (x : α) : Finset α := {a | a ≤ x ∧ ∀ p, p ≤ a → p = a}

/-- The atoms of the members of a family. -/
def atomsOf (s : Finset α) : Finset α := s.biUnion atoms

variable (α) in
/-- The definitions about things and families, each with its formulation by atoms: overlap is a
common atom, an overlap fusion has exactly the atoms of the members, and a fusion contains the
members in addition. -/
def ThingsAgree : Prop :=
  (∀ x y : α, Overlap x y ↔ (atoms x ∩ atoms y).Nonempty) ∧
  ∀ (s : Finset α) (u : α),
    (IsOverlapFusion (s : Set α) u ↔ atoms u = atomsOf s) ∧
    (IsFusion (s : Set α) u ↔ (∀ x ∈ s, x ≤ u) ∧ atoms u = atomsOf s)

variable (α) in
/-- The principles of supplementation, each with its formulation by atoms. Weak supplementation: a
proper part has fewer atoms. Strong supplementation: a thing is part of another if its atoms are.
Complementation: in addition there is a thing for the atoms of `x` that are not in `y`. -/
def SupplementationAgrees [DecidableLT α] : Prop :=
  (WeakSupplementation α ↔ ∀ x y : α, x < y → atoms x ⊂ atoms y) ∧
  (StrongSupplementation α ↔ ∀ x y : α, atoms x ⊆ atoms y → x ≤ y) ∧
  (OverlapExtensional α ↔ ∀ x y : α, atoms x ⊆ atoms y → x ≤ y) ∧
  (Complementation α ↔ (∀ x y : α, atoms x ⊆ atoms y → x ≤ y) ∧
    ∀ x y : α, ¬ x ≤ y → ∃ z : α, atoms z = atoms x \ atoms y)

variable (α) in
/-- The principles that say which sums exist, each with its formulation by atoms. -/
def SumsAgree : Prop :=
  (BinaryFusion α ↔ ∀ x y : α, ∃ u, x ≤ u ∧ y ≤ u ∧ atoms u = atoms x ∪ atoms y) ∧
  (UnrestrictedOverlapFusion α ↔ ∀ s : Finset α, s.Nonempty → ∃ u, atoms u = atomsOf s) ∧
  (UnrestrictedFusion α ↔ ∀ s : Finset α, s.Nonempty →
    ∃ u, (∀ x ∈ s, x ≤ u) ∧ atoms u = atomsOf s)

instance : Decidable (ThingsAgree α) := by unfold ThingsAgree; infer_instance

instance [DecidableLT α] : Decidable (SupplementationAgrees α) := by
  unfold SupplementationAgrees; infer_instance

instance : Decidable (SumsAgree α) := by unfold SumsAgree; infer_instance

end

/-- In every order on three things the two formulations agree. -/
example : ∀ m < 512, ∀ h : IsOrder 3 m,
    ThingsAgree (Thing h) ∧ SupplementationAgrees (Thing h) ∧ SumsAgree (Thing h) := by
  decide +kernel

-- The same for four things.
#guard (List.range 65536).all fun m =>
  if h : IsOrder 4 m then
    decide (ThingsAgree (Thing h) ∧ SupplementationAgrees (Thing h) ∧ SumsAgree (Thing h))
  else true

/-! ### How many orders satisfy which principle -/

/-- The number of orders on `n` things for which `P` answers yes. -/
def count (n : ℕ) (P : ∀ m, IsOrder n m → Bool) : ℕ :=
  (List.range (2 ^ (n * n))).countP fun m => if h : IsOrder n m then P m h else false

-- There are 19 orders on three things and 219 on four.
#guard count 3 (fun _ _ => true) = 19
#guard count 4 (fun _ _ => true) = 219

-- On three things: without a proper part (1 order), or two atoms and their sum (3 orders). For
-- so few things the three principles do not differ.
#guard count 3 (fun _ h => decide (WeakSupplementation (Thing h))) = 4
#guard count 3 (fun _ h => decide (StrongSupplementation (Thing h))) = 4
#guard count 3 (fun _ h => decide (Complementation (Thing h))) = 4

-- On four things they do. Complementation: four atoms (1 order), or two atoms, their sum and a
-- thing apart (12). Strong supplementation: also three atoms under one top (4). Weak
-- supplementation: also two wholes made of the same two atoms (6).
#guard count 4 (fun _ h => decide (Complementation (Thing h))) = 13
#guard count 4 (fun _ h => decide (StrongSupplementation (Thing h))) = 17
#guard count 4 (fun _ h => decide (WeakSupplementation (Thing h))) = 23

-- Weak supplementation with all fusions leaves the nonempty sets of atoms. Two atoms give three
-- things, so there are 3 such orders on three things and none on four.
#guard count 3 (fun _ h => decide
  (WeakSupplementation (Thing h) ∧ UnrestrictedFusion (Thing h))) = 3
#guard count 4 (fun _ h => decide
  (WeakSupplementation (Thing h) ∧ UnrestrictedFusion (Thing h))) = 0

-- With least upper bounds or overlap fusions in place of fusions there are more on four things:
-- the four orders of three atoms under one top, and the six with two wholes.
#guard count 4 (fun _ h => decide
  (WeakSupplementation (Thing h) ∧ UnrestrictedLUB (Thing h))) = 4
#guard count 4 (fun _ h => decide
  (WeakSupplementation (Thing h) ∧ UnrestrictedOverlapFusion (Thing h))) = 6

end MereologyTest.Exhaustive
