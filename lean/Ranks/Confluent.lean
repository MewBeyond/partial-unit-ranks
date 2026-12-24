import Ranks.Remainder

/-! The confluent matrix over the residue field and the distinct-node matrix in characteristic zero. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ}

lemma confluent (a : Fin n → ℕ) (h : Function.Injective fun i => (a i : K)) :
    LinearIndependent K (remTable (fun _ => (1 : K)) a).row := by
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  let v := fun _ : Fin n => (1 : K)
  have e : combo v a b = 0 := by
    ext j
    rw [coeff_zero]
    by_cases l : j < n
    · exact (combo_coeff v a b ⟨j,l⟩).trans (congrFun hb ⟨j,l⟩)
    · exact (degree_lt_iff_coeff_zero _ _).mp (combo_finite v a b) _ (not_lt.mp l)
  have d := combo_dvd v a b
  rw [e,sub_zero] at d
  refine sparse_one univ a h b ?_ i (mem_univ _)
  simpa [nodes,v] using d

lemma distinct_nodes (v : Fin n → K) (a : Fin n → ℕ) (h : Function.Injective v)
    (li : LinearIndependent K (remTable v a).row) :
    LinearIndependent K (fun i j => v j ^ a i) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  have e : combo v a b = 0 := by
    by_contra ne
    apply ne
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h
    · intro j
      have t : Polynomial.eval (v j) (nodes v) = 0 := by
        rw [nodes,eval_prod]
        exact prod_eq_zero (mem_univ j) (by simp)
      obtain ⟨r,eq⟩ := combo_dvd v a b
      have g := congrArg (Polynomial.eval (v j)) eq
      rw [eval_sub,eval_mul,t,zero_mul,sub_eq_zero,eval_finset_sum] at g
      have q := congrFun hb j
      rw [← g]
      simpa [eval_mul,Finset.sum_apply] using q
    · have g := combo_finite v a b
      rw [degree_eq_natDegree ne] at g
      simpa using g
  refine Fintype.linearIndependent_iff.mp li b ?_ i
  ext j
  rw [← combo_coeff,e,coeff_zero]
  rfl

end UnitRank
