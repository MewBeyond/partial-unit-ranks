import Ranks.Mirror

/-! The observation matrix on Fourier columns of the fixed subspace. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]

  (a : Atlas A C J) (S : J → Finset C) (q : Reflection A) (L : Test K A)

def Atlas.observe : (A → K) →ₗ[K] Rows S K :=
  LinearMap.pi fun j => LinearMap.pi fun y => L.comp
    (LinearMap.funLeft K K (fun x => x + a.label j y))

lemma Atlas.observe_char (χ : Ch K A) :
    a.observe S L χ = L χ • a.col S χ := by
  ext j y
  change L (fun x => χ (x + a.label j y)) = L χ * χ (a.label j y)
  have g : (fun x => χ (x + a.label j y)) = χ (a.label j y) • (χ : A → K) := by
    funext x
    rw [AddChar.map_add_eq_mul,mul_comm]
    rfl
  rw [g,map_smul,smul_eq_mul,mul_comm]

namespace Reflection

def weighted (χ : Ch K A) := q.weight χ * L χ

lemma pair_image {χ : Ch K A} (h : q.swapChar χ ≠ χ) :
    mixture (a.col S) (q.weighted L) (pairOf q.swapChar χ) =
      q.weight χ • a.observe S L (q.sym K χ) := by
  have z : q.sym K χ = (χ : A → K) + χ (-q.shift) • (q.swapChar χ : A → K) := by
    rw [sym,LinearMap.add_apply,LinearMap.id_apply,q.mirror_char]
  rw [z,map_add,map_smul,a.observe_char,a.observe_char,mixture,pairOf,sum_insert
    (show χ ∉ ({q.swapChar χ} : Finset (Ch K A)) by simpa using Ne.symm h),sum_singleton,
    weighted,weighted,q.weight_swap h,smul_add]
  simp only [mul_smul]

variable [Fintype A] [CharZero K]

lemma pair_mem {χ : Ch K A} (h : q.swapChar χ ≠ χ) :
    mixture (a.col S) (q.weighted L) (pairOf q.swapChar χ) ∈
      (q.plus K).map (a.observe S L) := by
  rw [q.pair_image a S L h]
  apply Submodule.smul_mem
  apply Submodule.mem_map_of_mem
  apply q.sym_mem
  exact AddChar.sum_eq_zero_iff_ne_zero.mpr (by rintro rfl;exact h (map_zero _))

lemma keep {χ : Ch K A} (b : q.Uses a) (m : χ ∈ a.fixed K) :
    (χ : A → K) ∈ q.plus K := by
  rw [Atlas.fixed,mem_erase,a.mem_lifts,mem_singleton] at m
  obtain ⟨h,u⟩ := (q.survives b χ).mp m.2
  apply q.plus_iff.mpr
  refine ⟨AddChar.sum_eq_zero_iff_ne_zero.mpr m.1,?_⟩
  rw [q.mirror_char,h,AddChar.map_neg_eq_inv,u,inv_one,one_smul]

end Reflection

end UnitRank
