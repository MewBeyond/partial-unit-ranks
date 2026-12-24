import Ranks.CutField

/-! The quotient field and its restriction map. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open scoped ComplexConjugate
variable {A : Type*} [AddCommGroup A] {m : Motion A}
  {E : Type*} [Field E] [NumberField E]

/-- A quotient of a given Galois group, with its specified complex conjugation. -/
structure Presentation (m : Motion A) (E : Type*) [Field E] [NumberField E] where
  label : (E ≃ₐ[ℚ] E) → Label A
  onto : Function.Surjective label
  law : ∀ g h, label (g*h) = m.mul (label g) (label h)
  arch : E →ₐ[ℚ] ℂ
  conjAut : E ≃ₐ[ℚ] E
  conjAct : ∀ x, arch (conjAut x) = conj (arch x)
  conjLabel : label conjAut = (true,0)

namespace Presentation
variable (T : Presentation m E)

lemma identity : T.label 1 = Motion.unit A := by
  apply m.left_cancel (g := T.label 1)
  rw [← T.law,m.mul_one,mul_one]

lemma right (x : E ≃ₐ[ℚ] E) : m.mul (T.label x⁻¹) (T.label x) = Motion.unit A := by
  rw [← T.law,inv_mul_cancel,T.identity]

def kernel : Subgroup (E ≃ₐ[ℚ] E) where
  carrier := {g | T.label g = Motion.unit A}
  one_mem' := T.identity
  mul_mem' := fun {a b} ha hb => by
    change T.label (a*b) = _
    rw [T.law,show T.label a = _ from ha,m.one_mul]
    exact hb
  inv_mem' := fun {a} ha => by
    have e := T.right a
    rw [show T.label a = _ from ha,m.mul_one] at e
    exact e

instance normal : T.kernel.Normal where
  conj_mem a h g := by
    change T.label (g*a*g⁻¹) = Motion.unit A
    rw [T.law,T.law,show T.label a = _ from h,m.mul_one,← T.law,mul_inv_cancel,T.identity]

lemma same (x y : E ≃ₐ[ℚ] E) : T.label x = T.label y ↔ x⁻¹ * y ∈ T.kernel := by
  change _ ↔ T.label (x⁻¹ * y) = Motion.unit A
  rw [T.law,← T.right x]
  exact ⟨fun e => by rw [e],fun e => (m.left_cancel e).symm⟩

abbrev field := IntermediateField.fixedField T.kernel

variable [IsGalois ℚ E]

def down : (E ≃ₐ[ℚ] E) →* (T.field ≃ₐ[ℚ] T.field) :=
  AlgEquiv.restrictNormalHom T.field

lemma down_onto : Function.Surjective T.down := AlgEquiv.restrictNormalHom_surjective E

lemma compatible (x y : E ≃ₐ[ℚ] E) : T.down x = T.down y ↔ T.label x = T.label y := by
  rw [T.same,← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,down,
    IntermediateField.restrictNormalHom_ker,field,IntermediateField.fixingSubgroup_fixedField]

end Presentation

end UnitRank
