import Ranks.FieldQuotient

/-! Effective realization of the labelled quotient with complex conjugation. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open scoped ComplexConjugate
variable {A : Type*} [AddCommGroup A] {m : Motion A}
  {E : Type*} [Field E] [NumberField E]

namespace Presentation
variable [IsGalois ℚ E] (T : Presentation m E)

def choose (a : Label A) := (T.onto a).choose

omit [IsGalois ℚ E] in
lemma choose_spec (a : Label A) : T.label (T.choose a) = a := (T.onto a).choose_spec

lemma down_choose (g : E ≃ₐ[ℚ] E) : T.down (T.choose (T.label g)) = T.down g :=
  (T.compatible _ _).mpr (T.choose_spec _)

def identify : Label A ≃ (T.field ≃ₐ[ℚ] T.field) :=
  Equiv.ofBijective (fun a => T.down (T.choose a)) (by
    constructor
    · intro a b h
      simpa only [T.choose_spec] using (T.compatible _ _).mp h
    · intro z
      obtain ⟨g,rfl⟩ := T.down_onto z
      exact ⟨T.label g,T.down_choose _⟩)

theorem identify_mul (a b : Label A) : T.identify (m.mul a b) = T.identify a * T.identify b := by
  change T.down _ = T.down _ * T.down _
  rw [← map_mul,T.compatible,T.choose_spec,T.law,T.choose_spec,T.choose_spec]

def frame : Frame m T.field where
  aut := T.identify
  mul := T.identify_mul
  arch := T.arch.comp T.field.val
  conjugate x := by
    have e : T.identify (true,0) = T.down T.conjAut := by
      rw [← T.conjLabel]
      exact T.down_choose _
    rw [e]
    exact (congrArg T.arch (T.conjAut.restrictNormal_commutes T.field x)).trans (T.conjAct _)
end Presentation

end UnitRank
