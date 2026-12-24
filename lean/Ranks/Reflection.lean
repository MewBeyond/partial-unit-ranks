import Ranks.Atlas
import Mathlib.Tactic.Abel

/-! Reflection data after quotienting by the rotations in the stabilizer. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A]

structure Reflection (A : Type*) [AddCommGroup A] where
  τ : A ≃+ A
  sq : Function.Involutive τ
  shift : A
  anti : τ shift = -shift

namespace Reflection

variable (q : Reflection A)

def delta : A →+ A := AddMonoidHom.id A - q.τ.toAddMonoidHom

@[simp] lemma delta_eq (x : A) : q.delta x = x - q.τ x := rfl

def B : AddSubgroup A := q.delta.range

lemma diff (x : A) : x - q.τ x ∈ q.B := ⟨x,rfl⟩

lemma double : q.shift + q.shift ∈ q.B := by
  simpa only [q.anti,sub_neg_eq_add] using q.diff q.shift

/-- The difference subgroup and the translate represented by the reflection. -/
def C : AddSubgroup A where
  carrier := {x | x ∈ q.B ∨ x - q.shift ∈ q.B}
  zero_mem' := Or.inl (q.B.zero_mem)
  add_mem' := by
    intro x y hx hy
    rcases hx with h | h <;> rcases hy with g | g
    · exact Or.inl (q.B.add_mem h g)
    · exact Or.inr (by rw [add_sub_assoc]; exact q.B.add_mem h g)
    · exact Or.inr (by rw [add_comm,add_sub_assoc]; exact q.B.add_mem g h)
    · refine Or.inl ?_
      convert q.B.add_mem (q.B.add_mem h g) q.double using 1
      abel
  neg_mem' := by
    intro x hx
    rcases hx with h | h
    · exact Or.inl (q.B.neg_mem h)
    · refine Or.inr ?_
      convert q.B.neg_mem (q.B.add_mem h q.double) using 1
      abel

lemma mem_C {x : A} : x ∈ q.C ↔ x ∈ q.B ∨ x - q.shift ∈ q.B := Iff.rfl

lemma sub : q.B ≤ q.C := fun _ hx => Or.inl hx

lemma shift_mem : q.shift ∈ q.C := Or.inr (by rw [sub_self];exact q.B.zero_mem)

lemma eq_B (h : q.shift ∈ q.B) : q.C = q.B := by
  refine le_antisymm (fun x hx => ?_) q.sub
  rcases q.mem_C.mp hx with m | m
  · exact m
  · simpa using q.B.add_mem m h

lemma neg_B {x : A} (h : x ∈ q.B) : q.τ x = -x := by
  obtain ⟨a,rfl⟩ := h
  rw [delta_eq,map_sub,q.sq,neg_sub]

lemma neg_C {x : A} (h : x ∈ q.C) : q.τ x = -x := by
  rcases q.mem_C.mp h with e | e
  · exact q.neg_B e
  · have h' := q.neg_B e
    rw [map_sub,q.anti,neg_sub,sub_neg_eq_add] at h'
    exact add_right_cancel (h'.trans (by abel : q.shift - x = -x + q.shift))

variable {T J : Type*} [AddCommGroup T] [AddCommGroup J]

def Uses (a : Atlas A T J) : Prop := ∀ x, x ∈ q.C ↔ ∃ y, a.inc y = x

lemma canonical : q.Uses (Atlas.quotient q.C) := by
  intro x
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩

lemma central : q.shift = 0 → q.Uses (Atlas.quotient q.B) := by
  intro h x
  rw [q.eq_B (by rw [h];exact q.B.zero_mem)]
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩

end Reflection

end UnitRank
