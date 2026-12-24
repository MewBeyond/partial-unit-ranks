import Ranks.Atlas
import Ranks.Rotations
import Mathlib.Data.ZMod.Basic

/-! The difference cover of order seven and its lifts through a quotient. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Atlas
def fromSurjection {J : Type*} [AddCommGroup J] (g : A →+ J) (h : Function.Surjective g) :
    Atlas A g.ker J where
  inc := g.ker.subtype
  out := g
  pick := Function.surjInv h
  inj := Subtype.val_injective
  sect := Function.surjInv_eq h
  ker x := ⟨fun u => ⟨⟨x,u⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩

variable {J B : Type*} [AddCommGroup J] [AddCommGroup B] [Fintype A] [Fintype B]
   (a : Atlas A B J)

def fibres (D : Finset J) := univ.filter fun x => a.out x ∈ D

omit [Fintype B] in
@[simp] lemma in_fibres {D : Finset J} {x} : x ∈ a.fibres D ↔ a.out x ∈ D := by
  simp [fibres]

lemma count_fibres (D : Finset J) : #(a.fibres D) = #D * Fintype.card B := by
  have e : a.fibres D = (D ×ˢ (univ : Finset B)).image a.chart := by
    ext x
    constructor
    · intro h
      obtain ⟨⟨j,y⟩,rfl⟩ := a.chart.surjective x
      refine mem_image.mpr ⟨(j,y),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩
      change a.label j y ∈ a.fibres D at h
      rwa [in_fibres,out_label] at h
    · intro h
      obtain ⟨⟨j,y⟩,t,rfl⟩ := mem_image.mp h
      change a.label j y ∈ a.fibres D
      rw [in_fibres,out_label]
      exact (mem_product.mp t).1
  rw [e,card_image_of_injective _ a.chart.injective,card_product,card_univ]
end Atlas

def residues : Finset (ZMod 7) := {0,1,3}

lemma difference_cover (u : ZMod 7) :
    #(residues ∪ residues.image (u+·)) ≤ 5 := by
  revert u
  decide

lemma difference_attain :
    #(residues ∪ residues.image ((1 : ZMod 7)+·)) = 5 := by decide

def opposed (S : Finset A) :=
  (S.image fun x => (false,x)) ∪ (S.image fun x => (true,-x))

lemma opposed_size (S : Finset A) : #(opposed S) = 2 * #S := by
  have d : Disjoint (S.image fun x => (false,x)) (S.image fun x => (true,-x)) := by
    rw [disjoint_left]
    rintro y e f
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    obtain ⟨j,_,g⟩ := mem_image.mp f
    cases g
  rw [opposed,card_union_of_disjoint d,card_image_of_injective _ (by simp [Function.Injective]),
    card_image_of_injective _ (by simp [Function.Injective]),two_mul]

end UnitRank
