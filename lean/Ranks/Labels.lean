import Ranks.Fixed

/-! Cosets with the fixing subgroup on the right, represented by explicit embedding labels. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Fixer
variable {m : Motion A} (H : Fixer m)

def Transversal {ι : Type*} (rep : ι → Label A) : Prop :=
  (∀ g, ∃ i, ∃ z ∈ H.group, m.mul (rep i) z = g) ∧
    ∀ i j z, z ∈ H.group → m.mul (rep i) z = rep j → i = j

lemma in_coset (x y : A) (e : H.out x = H.out y) :
    (false,y-x) ∈ H.group := (H.out_eq y x).mp e.symm

lemma rotation_reps (n : ∀ x, m.τ x = -x) (h : H.NoFlip) :
    H.Transversal H.liftLabel := by
  constructor
  · rintro ⟨b,x⟩
    let z := H.quotient.pick (H.out x)
    have e : H.out z = H.out x := H.quotient.sect _
    cases b
    · exact ⟨(false,H.out x),_,H.in_coset _ _ e,Prod.ext rfl (add_sub_cancel ..)⟩
    · refine ⟨(true,H.out x),_,H.in_coset _ _ e.symm,Prod.ext rfl ?_⟩
      change z + m.τ (z-x) = x
      rw [n,neg_sub,add_sub_cancel]
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨_|_,z⟩ hz e
    · have g := congrArg H.dropLabel e
      have p : H.out z = 0 := (H.out_zero _).mpr hz
      rw [H.drop_lift] at g
      have o : ∀ t, H.out (H.quotient.pick t) = t := H.quotient.sect
      cases i <;> simpa [dropLabel,liftLabel,Motion.mul,n,o,p] using g
    · exact (h z hz).elim

def rot (x : H.Q) : Label A := H.liftLabel (false,x)

lemma reflection_reps {a : A} (h : (true,a) ∈ H.group) : H.Transversal H.rot := by
  constructor
  · rintro ⟨_|_,x⟩
    · exact ⟨H.out x,_,H.in_coset _ _ (H.quotient.sect _),Prod.ext rfl (add_sub_cancel ..)⟩
    · let z := H.quotient.pick (H.out (x-a))
      have c : H.out z = H.out (x-a) := H.quotient.sect _
      have t := H.prod (H.in_coset _ _ c) h
      refine ⟨H.out (x-a),_,t,Prod.ext rfl ?_⟩
      change z + (x-a-z+a) = x
      abel
  · rintro i j ⟨_|_,z⟩ hz e
    · have p : H.out z = 0 := (H.out_zero _).mpr hz
      have g : H.quotient.pick i + z = H.quotient.pick j := congrArg Prod.snd e
      have y := congrArg H.out g
      have o : ∀ t, H.out (H.quotient.pick t) = t := H.quotient.sect
      rwa [map_add,o,o,p,add_zero] at y
    · cases (show true = false from congrArg Prod.fst e)

end Fixer

end UnitRank
