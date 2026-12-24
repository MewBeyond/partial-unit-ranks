import Ranks.Action
import Ranks.DualAction

/-! Fixed vectors for a shifted involution and the phase of a pair. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Reflection
variable (q : Reflection A)

def reflect (K : Type*) [Field K] := act K q.τ (true,q.shift)
def sym (K : Type*) [Field K] : (A → K) →ₗ[K] (A → K) := LinearMap.id + q.reflect K

lemma mirror_sq (f : A → K) : q.reflect K (q.reflect K f) = f := by
  ext x
  change f (q.τ (q.τ (x + q.shift) + q.shift)) = _
  rw [map_add,q.sq,q.anti,add_neg_cancel_right]

lemma mirror_char (χ : Ch K A) :
    q.reflect K χ = χ (-q.shift) • (q.swapChar χ : A → K) := by
  ext x
  change χ (q.τ (x+q.shift)) = χ (-q.shift) * χ (q.τ x)
  rw [map_add,q.anti,AddChar.map_add_eq_mul,mul_comm]

def weight (χ : Ch K A) : K := if WellOrderingRel χ (q.swapChar χ) then 1 else χ q.shift

lemma weight_ne (χ : Ch K A) : q.weight χ ≠ 0 := by
  rw [weight];split
  · exact one_ne_zero
  · exact char_ne χ q.shift

lemma weight_swap {χ : Ch K A} (h : q.swapChar χ ≠ χ) :
    q.weight (q.swapChar χ) = q.weight χ * χ (-q.shift) := by
  rw [weight,weight,q.swap_sq]
  rcases trichotomous (r := WellOrderingRel) χ (q.swapChar χ) with t | t | t
  · rw [if_pos t,if_neg (asymm t),one_mul]
    exact congrArg χ q.anti
  · exact (h t.symm).elim
  · rw [if_pos t,if_neg (asymm t),← AddChar.map_add_eq_mul,add_neg_cancel,
      AddChar.map_zero_eq_one]

lemma sign_cancel {χ : Ch K A} (h : q.swapChar χ = χ) (g : χ q.shift ≠ 1) :
    q.sym K χ = 0 := by
  have u : χ (-q.shift) = χ q.shift :=
    (congrArg χ q.anti).symm.trans (DFunLike.congr_fun h q.shift)
  have z : 1 + χ q.shift = 0 := by
    have t : χ q.shift * χ q.shift = 1 := by
      nth_rw 2 [← u]
      rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
    exact (mul_eq_zero.mp (show (χ q.shift-1)*(1+χ q.shift) = 0 by
      linear_combination t)).resolve_left (sub_ne_zero.mpr g)
  change (χ : A → K) + q.reflect K χ = 0
  rw [mirror_char,h,u]
  nth_rw 1 [← one_smul K (χ : A → K)]
  rw [← add_smul,z,zero_smul]

variable [Fintype A]

def plus (K : Type*) [Field K] := aug K A ⊓ LinearMap.ker (q.reflect K - LinearMap.id)

lemma plus_iff {v : A → K} : v ∈ q.plus K ↔ v ∈ aug K A ∧ q.reflect K v = v := by
  rw [plus,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

lemma sym_mem {v : A → K} (m : v ∈ aug K A) : q.sym K v ∈ q.plus K := by
  rw [plus_iff]
  change v + q.reflect K v ∈ aug K A ∧ q.reflect K (v + q.reflect K v) = v + q.reflect K v
  refine ⟨Submodule.add_mem _ m ?_,by rw [map_add,mirror_sq,add_comm]⟩
  exact (act_sum _ _ _).trans (aug_iff.mp m)

lemma plus_span [Rooted K] [CharZero K] {P : Submodule K (A → K)}
    (h : ∀ χ : Ch K A, χ ≠ 0 → q.sym K χ ∈ P) : q.plus K ≤ P := by
  intro v hv
  obtain ⟨a,b⟩ := q.plus_iff.mp hv
  have e : q.sym K v ∈ P :=
    show v ∈ P.comap (q.sym K) from zero_sum_span (fun χ t => h χ t) (aug_iff.mp a)
  change v + q.reflect K v ∈ P at e
  rw [b,← two_smul K] at e
  exact descaled (by norm_num : (2 : K) ≠ 0) e

end Reflection

end UnitRank
