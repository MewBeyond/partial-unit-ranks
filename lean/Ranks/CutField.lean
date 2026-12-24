import Ranks.Galois
import Ranks.Labels

/-! Galois correspondence for every fixing subgroup. -/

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

def subgroup : Subgroup (E ≃ₐ[ℚ] E) where
  carrier := G.aut '' (H.group : Set (Label A))
  one_mem' := ⟨_,H.one,G.identity⟩
  mul_mem' := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,g,rfl⟩
    exact ⟨_,H.prod h g,G.mul ..⟩
  inv_mem' := by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨_,H.inv h,G.inverse _⟩

def field := IntermediateField.fixedField (G.subgroup H)

lemma aut_mem (z : Label A) : G.aut z ∈ G.subgroup H ↔ z ∈ H.group := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨y,f,e⟩
  exact G.aut.injective e ▸ f

lemma field_iff (x : E) :
    x ∈ G.field H ↔ ∀ z ∈ H.group, G.aut z x = x := by
  rw [field,IntermediateField.mem_fixedField_iff]
  constructor
  · exact fun h z e => h _ ((G.aut_mem H z).mpr e)
  · rintro h _ ⟨z,hz,rfl⟩
    exact h _ hz

lemma fixed_units (u : UnitsOf E) :
    G.action.fixed H u ↔ underlying u ∈ G.field H := by
  rw [G.field_iff]
  constructor
  · exact fun h z t => congrArg underlying (h z t)
  · exact fun h z t => faithful_units (h z t)

variable [Fintype A]
def stabilizer (L : IntermediateField ℚ E) : Fixer m where
  group := univ.filter fun g => G.aut g ∈ L.fixingSubgroup
  one := by simp
  prod := by
    intro x y h l
    simp only [mem_filter,mem_univ,true_and,G.mul] at *
    exact L.fixingSubgroup.mul_mem h l
  inv := by
    intro x h
    simp only [mem_filter,mem_univ,true_and,G.inverse] at *
    exact L.fixingSubgroup.inv_mem h

lemma recover [IsGalois ℚ E] (L : IntermediateField ℚ E) : G.field (G.stabilizer L) = L := by
  have eq : G.subgroup (G.stabilizer L) = L.fixingSubgroup := by
    ext f
    obtain ⟨z,rfl⟩ := G.aut.surjective f
    rw [G.aut_mem]
    simp [stabilizer]
  rw [field,eq,IsGalois.fixedField_fixingSubgroup]

omit [Fintype A] in
lemma sub_size : Nat.card (G.subgroup H) = #H.group := by
  let f := fun x : H.group => (⟨G.aut x,(G.aut_mem H x).mpr x.property⟩ : G.subgroup H)
  have h : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (G.aut.injective (congrArg Subtype.val e)),?_⟩
    rintro ⟨y,z,t,rfl⟩
    exact ⟨⟨z,t⟩,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f h),Nat.card_eq_fintype_card,Fintype.card_coe]
end Frame

end UnitRank
