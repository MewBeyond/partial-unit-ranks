import Ranks.Fixer
import Ranks.Reflection
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The quotient by the rotations of the fixing subgroup. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Fixer
variable {m : Motion A} (H : Fixer m)

abbrev Q := A ⧸ H.rotations
abbrev quotient := Atlas.quotient H.rotations
abbrev out := H.quotient.out

lemma out_zero (x : A) : H.out x = 0 ↔ x ∈ H.rotations :=
  QuotientAddGroup.eq_zero_iff x

lemma out_eq (x y : A) : H.out x = H.out y ↔ x-y ∈ H.rotations := by
  rw [← H.out_zero,map_sub,sub_eq_zero]

lemma onto : Function.Surjective H.out := fun y => ⟨_,H.quotient.sect y⟩

def Stable := ∀ ⦃x⦄, x ∈ H.rotations → m.τ x ∈ H.rotations

lemma stable_neg (n : ∀ x, m.τ x = -x) : H.Stable := by
  intro x h
  rw [n]
  exact H.rotations.neg_mem h

def descend (s : H.Stable) : H.Q →+ H.Q :=
  QuotientAddGroup.map H.rotations H.rotations m.τ.toAddMonoidHom s

lemma down (s : H.Stable) (x : A) : H.descend s (H.out x) = H.out (m.τ x) := rfl

lemma down_sq (s : H.Stable) : Function.Involutive (H.descend s) := by
  intro x
  obtain ⟨a,rfl⟩ := H.onto x
  rw [H.down,H.down,m.invol]

def motion (s : H.Stable) : Motion H.Q :=
  ⟨AddEquiv.ofBijective (H.descend s) (H.down_sq s).bijective,H.down_sq s⟩

lemma motion_out (s : H.Stable) (x : A) : (H.motion s).τ (H.out x) = H.out (m.τ x) := rfl

lemma motion_neg (n : ∀ x, m.τ x = -x) : ∀ y, (H.motion (H.stable_neg n)).τ y = -y := by
  intro y
  obtain ⟨a,rfl⟩ := H.onto y
  rw [motion_out,n,map_neg]

lemma stable_flip {a : A} (h : (true,a) ∈ H.group) : H.Stable := by
  intro x t
  exact H.stable h t

def mirror {a : A} (h : (true,a) ∈ H.group) : Reflection H.Q where
  τ := (H.motion (H.stable_flip h)).τ
  sq := (H.motion (H.stable_flip h)).sq
  shift := H.out a
  anti := by
    have t := (H.out_zero _).mpr (H.flip_sq h)
    rw [map_add] at t
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

lemma mirror_neg {a : A} (h : (true,a) ∈ H.group)
    (n : ∀ x, m.τ x = -x) : ∀ y, (H.mirror h).τ y = -y :=
  H.motion_neg n

def liftLabel (z : Label H.Q) : Label A := (z.1,H.quotient.pick z.2)

def dropLabel (z : Label A) : Label H.Q := (z.1,H.out z.2)

lemma drop_lift (z : Label H.Q) : H.dropLabel (H.liftLabel z) = z :=
  Prod.ext rfl (H.quotient.sect z.2)

lemma descends (s : H.Stable) (z : Label A) (x : A) :
    H.out (turn m.τ z x) = turn (H.motion s).τ (H.dropLabel z) (H.out x) := by
  rcases z with ⟨_|_,b⟩ <;> simp only [turn,dropLabel,↓reduceIte,Bool.false_eq_true,
    ← H.motion_out s,map_add]

end Fixer

end UnitRank
