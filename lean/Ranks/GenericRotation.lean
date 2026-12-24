import Ranks.Action
import Ranks.Rotations

/-! The two types of embeddings on the whole cyclic augmentation. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

def seen {ι : Type*} (τ : A ≃+ A) (P : Submodule K (A → K))
    (rows : ι → Label A) (L : Test K A) :=
  finrank K (P.map (readings τ rows L))

lemma dentry (τ : A ≃+ A) (n : ∀ x, τ x = -x) (z : Label A) (χ : Ch K A) :
    act K τ z χ = (switch z.1 χ z.2) • ⇑(switch z.1 χ) := by
  ext x
  change χ (turn τ z x) = switch z.1 χ z.2 * switch z.1 χ x
  rcases z with ⟨_|_,a⟩ <;>
    simp [turn,switch,n,AddChar.map_add_eq_mul,AddChar.neg_apply,mul_comm]

variable [Fintype A] [Rooted K] [CharZero K]

lemma aug_span : aug K A = span K (Set.range (fun χ : NZ K A => (χ.val : A → K))) := by
  apply le_antisymm
  · intro x h
    refine zero_sum_span (fun χ ne => ?_) (aug_iff.mp h)
    exact subset_span (Set.mem_range.mpr ⟨(⟨χ,ne⟩ : NZ K A), rfl⟩)
  · refine span_le.mpr ?_
    rintro _ ⟨χ,rfl⟩
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr χ.property

lemma row_rank (τ : A ≃+ A) (n : ∀ x, τ x = -x)
    (R : Finset (Label A)) (L : Test K A) :
    seen τ (aug K A) (fun i : R => i.val) L =
      drank R (fun χ : Ch K A => L χ) := by
  let X := fun χ : Ch K A => L χ
  let M : Matrix R (NZ K A) K := Matrix.of (fun i => drow X i.val)
  have z : (aug K A).map (readings τ (fun i : R => i.val) L) =
      span K (Set.range M.col) := by
    rw [aug_span,map_span,← Set.range_comp]
    congr 2
    funext χ i
    change L (act K τ i.val χ.val) = X _ * _
    rw [dentry τ n,map_smul,smul_eq_mul,mul_comm]
  rw [seen,z,← M.rank_eq_finrank_span_cols,M.rank_eq_finrank_span_row,drank,cols_range]
  rfl

theorem rotation_max [IsAddCyclic A] (τ : A ≃+ A) (n : ∀ x, τ x = -x)
    (R : Finset (Label A)) :
    Maximum (seen τ (aug K A) (fun i : R => i.val)) (min #R (Fintype.card A - 1)) := by
  have z : Function.Surjective (fun L : Test K A => fun χ : Ch K A => L χ) :=
    fun X => (functional X).imp fun _ e => funext e
  exact (rotation_rank K R).change _ z (row_rank τ n R)

end UnitRank
