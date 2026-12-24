import Ranks.Witness

/-! Artin independence for all embeddings of a product of local fields. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {ι β K F V : Type*} [Fintype ι] [Fintype β] [Field K] [Field F]
  [Algebra K F] [CommRing V] [Algebra K V] (b : Basis ι K V)
  (e : ι → V →ₐ[K] F) (he : Function.Injective e)

def splitMatrix := Matrix.of fun i j => e i (b j)

lemma split_eval (i : ι) (x : V) :
    ∑ j, e i (b j) * algebraMap K F (b.equivFun x j) = e i x := by
  conv_rhs => rw [← b.sum_equivFun x,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Algebra.smul_def,mul_comm]

include he in
lemma basis_separates : IsUnit (splitMatrix b e).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit]
  let l : (ι → F) →ₗ[F] (V → F) :=
    { toFun := fun p x => ∑ j, p j * algebraMap K F (b.equivFun x j)
      map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  let f := fun i => (e i).toRingHom.toMonoidHom
  have h : Function.Injective f := fun _ _ t => he (AlgHom.ext fun x => DFunLike.congr_fun t x)
  have r : l ∘ (splitMatrix b e).row = (fun z : V →* F => (z : V → F)) ∘ f := by
    funext i x
    exact split_eval b e i x
  apply LinearIndependent.of_comp l
  rw [r]
  exact (linearIndependent_monoidHom V F).comp f h

include b he in
theorem split_rank (v : β → V) :
    (Matrix.of fun i j => e i (v j)).rank = finrank K (span K (Set.range v)) := by
  let N := Matrix.of fun i j => b.equivFun (v j) i
  have f : (Matrix.of fun i j => e i (v j)) =
      splitMatrix b e * (N.map (algebraMap K F)) := by
    ext i j
    exact (split_eval b e i (v j)).symm
  rw [f,Matrix.rank_mul_eq_right_of_isUnit_det _ _ (basis_separates b e he),scalar_rank,
    Matrix.rank_eq_finrank_span_cols]
  have h : (span K (Set.range v)).map b.equivFun.toLinearMap = span K (Set.range N.col) := by
    rw [map_span,← Set.range_comp]
    rfl
  rw [← h]
  exact (Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective
    (span K (Set.range v))).finrank_eq.symm

end UnitRank
