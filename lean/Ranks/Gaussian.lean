import Ranks.RayMap
import Ranks.FieldAction

/-! The classical ray presentation and its multiplication in residue coordinates. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open scoped ComplexConjugate
variable {h m ℓ r : ℕ} {E : Type*} [Field E] [NumberField E]

/-- Ordinary Gaussian ray data before taking either desired factor.
Coordinates are discrete additive exponents at one inert and two conjugate
split components. Only necessary conditions on the ray kernel are used. -/
structure GaussianRay (ℓ r : ℕ) (E : Type*) [Field E] [NumberField E] where
  ray : Residue ℓ r → (E ≃ₐ[ℚ] E)
  add : ∀ x y, ray (x+y) = ray x * ray y
  kernel : ∀ x, ray x = 1 → 4 • x.1 = 0 ∧ x.2.1+x.2.2 = 0
  arch : E →ₐ[ℚ] ℂ
  c : E ≃ₐ[ℚ] E
  conjAct : ∀ x, arch (c x) = conj (arch x)
  conjugate : ∀ x, c * ray x = ray (actionOnResidues x) * c
  outside : ∀ x, ray x ≠ c
  two : ∀ g, ∃ x, ray x = g ∨ ray x * c = g

namespace GaussianRay
variable (S : GaussianRay ℓ r E)

lemma c_sq : S.c * S.c = 1 := by
  ext x
  apply S.arch.injective
  change S.arch (S.c (S.c x)) = S.arch x
  rw [S.conjAct,S.conjAct,starRingEnd_self_apply]

lemma zero : S.ray 0 = 1 := by
  have e := S.add 0 0
  rw [zero_add] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

lemma diff (x y : Residue ℓ r) : S.ray (x-y) * S.ray y = S.ray x := by
  rw [← S.add,sub_add_cancel]

lemma separate (x y : Residue ℓ r) : S.ray x ≠ S.ray y * S.c := by
  intro h
  apply S.outside (x-y)
  apply mul_left_cancel (a := S.ray y)
  rw [← S.add,add_sub_cancel,h]

def word (x : Label (Residue ℓ r)) :=
  if x.1 then S.ray x.2 * S.c else S.ray x.2

lemma onto : Function.Surjective S.word := by
  intro g
  obtain ⟨x,l|l⟩ := S.two g
  · exact ⟨(false,x),l⟩
  · exact ⟨(true,x),l⟩

def concat (x y : Label (Residue ℓ r)) :=
  (xor x.1 y.1,x.2 + if x.1 then actionOnResidues y.2 else y.2)

theorem multiply (x y : Label (Residue ℓ r)) :
    S.word (concat x y) = S.word x * S.word y := by
  rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩ <;>
    simp [word,concat,S.add,mul_assoc,S.conjugate,← mul_assoc S.c,S.c_sq]

end GaussianRay

end UnitRank
