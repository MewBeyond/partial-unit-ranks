import Ranks.Laplace

/-! All row subsets for a rotation-only fixing subgroup. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K] [Fintype A] [Rooted K]

lemma nz_card (K A : Type*) [Field K] [Rooted K] [AddCommGroup A] [Fintype A] :
    Fintype.card (NZ K A) = Fintype.card A - 1 := by
  unfold NZ
  rw [Fintype.card_subtype_compl (fun χ : Ch K A => χ = 0),char_card,Fintype.card_subtype_eq]

lemma drow_le (R : Finset (Bool × A)) (X : Ch K A → K) :
    drank R X ≤ min #R (Fintype.card A - 1) := by
  refine le_min (cols_dim ..) ?_
  simpa only [Module.finrank_pi,nz_card] using (cols K (drow X) R).finrank_le

theorem rotation_rank (K : Type*) [Field K] [Rooted K]
    [IsAddCyclic A] (R : Finset (Bool × A)) :
    Maximum (drank (K := K) R) (min #R (Fintype.card A - 1)) := by
  refine ⟨drow_le R,?_⟩
  obtain ⟨U,p,c⟩ := exists_subset_card_eq (min_le_left #R (Fintype.card A-1))
  obtain ⟨χ,iχ,g⟩ := frequency K A
  obtain ⟨b,S,T,s,t,e,v,h,k⟩ := type_split U
  have o : #U < Fintype.card A := by have := Fintype.card_pos (α := A);omega
  have z := (laplace g iχ s t e o v h k).1
  exact ⟨_,le_antisymm (drow_le R _) ((z.trans c).symm.le.trans
    (Submodule.finrank_mono (cols_mono p)))⟩

end UnitRank
