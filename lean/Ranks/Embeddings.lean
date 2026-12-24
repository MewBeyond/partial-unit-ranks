import Ranks.CutField

/-! Embedding labels are exhaustive and distinct by the degree formula. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open NumberField
open scoped NumberField ComplexConjugate
variable {A : Type*} [AddCommGroup A] {m : Motion A}
  {E : Type*} [Field E] [NumberField E]

namespace Frame
variable (G : Frame m E) (H : Fixer m)

variable {ι : Type*} {rep : ι → Label A} {D : Type*} [Field D] [CharZero D]
  (e : E →ₐ[ℚ] D)

def atLabel (g : Label A) : (G.field H) →ₐ[ℚ] D :=
  (e.comp (G.aut g).toAlgHom).comp (G.field H).val

lemma distinct (t : H.Transversal rep) :
    Function.Injective (fun i => G.atLabel H e (rep i)) := by
  intro i j l
  let z := m.mul (m.inv (rep i)) (rep j)
  have h : G.aut z ∈ (G.field H).fixingSubgroup := by
    apply ((G.field H).mem_fixingSubgroup_iff _).mpr
    intro x hx
    have a : G.aut (rep i) x = G.aut (rep j) x :=
      e.injective (DFunLike.congr_fun l (⟨x,hx⟩ : G.field H))
    unfold z
    rw [G.mul,G.inverse,AlgEquiv.mul_apply,← a]
    exact (G.aut (rep i)).symm_apply_apply _
  rw [field,IntermediateField.fixingSubgroup_fixedField,G.aut_mem] at h
  exact t.2 i j z h (by unfold z;rw [← m.assoc,m.mul_inv,m.one_mul])

lemma trans_count [Fintype ι] [Fintype A] (t : H.Transversal rep) :
    Fintype.card ι * #H.group = Fintype.card (Label A) := by
  let f := fun x : ι × H.group => m.mul (rep x.1) x.2.val
  have h : Function.Bijective f := by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ (l : m.mul (rep i) b = m.mul (rep j) c)
      have a := t.2 i j _ (H.prod b.property (H.inv c.property))
        (by rw [← m.assoc,l,m.assoc,m.mul_inv,m.mul_one])
      subst j
      exact Prod.ext rfl (Subtype.ext (m.left_cancel l))
    · intro y
      obtain ⟨i,z,a,l⟩ := t.1 y
      exact ⟨(i,⟨z,a⟩),l⟩
  simpa using Fintype.card_congr (Equiv.ofBijective f h)

lemma field_degree [Fintype ι] [Fintype A] [IsGalois ℚ E]
    (t : H.Transversal rep) : finrank ℚ (G.field H) = Fintype.card ι := by
  apply Nat.eq_of_mul_eq_mul_right (card_pos.mpr (show H.group.Nonempty from ⟨_,H.one⟩))
  rw [trans_count H t,← G.sub_size H,← IntermediateField.finrank_fixedField_eq_card]
  rw [field,finrank_mul_finrank,← IsGalois.card_aut_eq_finrank,← Nat.card_congr G.aut,
    Nat.card_eq_fintype_card]

theorem complete_labels [Fintype ι] [Fintype A] [IsGalois ℚ E]
    (t : H.Transversal rep) :
    Function.Bijective (fun i => G.atLabel H e (rep i)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have j := G.distinct H e t
  refine ⟨j,le_antisymm (Fintype.card_le_of_injective _ j) ?_⟩
  rw [← Nat.card_eq_fintype_card,← G.field_degree H t]
  exact card_algHom_le_finrank ℚ _ _

end Frame

end UnitRank
