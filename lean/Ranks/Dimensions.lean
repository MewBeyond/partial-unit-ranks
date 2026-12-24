import Ranks.Rows
import Ranks.Worst

/-! Dimensions of the full and reflection-invariant augmentations. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]
  [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]

lemma aug_dimension : finrank K (aug K A) = Fintype.card A - 1 := by
  have li : LinearIndependent K (fun i : NZ K A => (i.val : A → K)) :=
    (char_indep K A).comp _ Subtype.val_injective
  rw [aug_span,finrank_span_eq_card li,nz_card]

namespace Spectrum
variable (s : Spectrum a K)

lemma all_value :
    s.value (fun _ => univ) = s.cost + (Fintype.card J - 1) := by
  let S := fun _ : J => (univ : Finset C)
  apply le_antisymm ((s.endpoints S).2.trans (Nat.add_le_add_left (min_le_right ..) _))
  obtain ⟨W,h,t⟩ := (s.reduction S).attained
  have z := s.book S h.allowed
  have p : Fintype.card J > 0 := Fintype.card_pos
  have q : penalty S W ≤ 1 := by unfold penalty; split <;> decide
  rw [← t] at z
  simp only [S,full_rows,card_insert_of_notMem (s.nonzero h.allowed),sum_const,
    card_univ,smul_eq_mul,Nat.mul_succ] at z
  change s.cost + _ ≤ s.value S
  dsimp only [S] at *
  omega

end Spectrum

namespace Reflection
variable (q : Reflection A)

lemma plus_dimension (u : q.Uses a) :
    finrank K (q.plus K) = (q.spectrum K u).cost + (Fintype.card J-1) := by
  rw [← (q.spectrum K u).all_value]
  let S := fun _ : J => (univ : Finset C)
  have h := q.mirror_max (K := K) a S u
  obtain ⟨L,eq⟩ := h.2
  apply le_antisymm _ (eq.symm.le.trans (Submodule.finrank_map_le _ _))
  let Y : Test K A := LinearMap.proj 0
  have y : Function.Injective (a.observe S Y) := by
    intro v w e
    ext x
    obtain ⟨⟨j,i⟩,rfl⟩ := a.bijective.surjective x
    have g := congrFun (congrFun e j) (⟨i,mem_univ i⟩ : ↥(univ : Finset C))
    change v (0+a.label j i) = w (0+a.label j i) at g
    simpa using g
  rw [← projected_ker (q.plus K) (a.observe S Y),LinearMap.ker_eq_bot.mpr y,
    inf_bot_eq,finrank_bot,add_zero]
  exact h.1 Y
end Reflection

end UnitRank
