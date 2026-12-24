import Ranks.Action

/-! Coordinates off the identity on a zero-sum representation. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K] [Fintype A]

abbrev Axis (A : Type*) [Zero A] := {x : A // x ≠ 0}

def edge (R : Type*) [Ring R] (i : Axis A) (x : A) : R :=
  (if i.val = x then 1 else 0) - if x = 0 then 1 else 0

omit [Fintype A] in
lemma edge_delta (R : Type*) [Ring R] (i j : Axis A) :
    edge R i j.val = if i = j then 1 else 0 := by
  simp [edge,j.property,Subtype.val_inj]

lemma edge_sum (R : Type*) [Ring R] (i : Axis A) :
    ∑ x, edge R i x = 0 := by
  simp [edge,sum_sub_distrib]

lemma equal_off_zero {R : Type*} [AddCommGroup R] {u v : A → R}
    (hu : ∑ a, u a = 0) (hv : ∑ a, v a = 0)
    (e : ∀ i : Axis A, u i.val = v i.val) : u = v := by
  ext x
  by_cases z : x = 0
  · subst x
    rw [← add_sum_erase _ _ (mem_univ (0 : A))] at hu hv
    have y : ∑ i ∈ univ.erase 0, u i = ∑ i ∈ univ.erase 0, v i :=
      sum_congr rfl fun i h => e ⟨i,(mem_erase.mp h).1⟩
    rw [y] at hu
    exact add_right_cancel (hu.trans hv.symm)
  · exact e ⟨x,z⟩

lemma edge_decomp {v : A → K} (h : v ∈ aug K A) :
    ∑ i : Axis A, v i.val • edge K i = v := by
  apply equal_off_zero _ (aug_iff.mp h)
  · intro i
    simp [Finset.sum_apply,edge_delta]
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [← mul_sum,edge_sum,mul_zero]

def linearForm (Y : Axis A → K) : Test K A where
  toFun v := ∑ i : Axis A, v i.val * Y i
  map_add' := by intro x y; simp [add_mul,sum_add_distrib]
  map_smul' := by intro c x; simp [mul_sum,mul_assoc]

lemma test_edge (L : Test K A) {v : A → K} (h : v ∈ aug K A) :
    linearForm (fun i => L (edge K i)) v = L v := by
  have eq := congrArg L (edge_decomp h)
  rw [map_sum] at eq
  simpa only [map_smul,smul_eq_mul] using eq

end UnitRank
