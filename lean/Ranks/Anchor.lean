import Ranks.UnitSpan

/-! Rational independence at one embedding and the cleared logarithm identity. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A U : Type*} [AddCommGroup A] [AddCommGroup U] {m : Motion A}
  [Fintype A] {t : Transport m U} (D : Lattice t)
  {K : Type*} [Field K] [CharZero K]

/-- Restriction of a logarithm to the global group. V may be taken as
the inverse image of a small group of principal units. -/
def LocallyFaithful (log : U →+ K) : Prop :=
  ∃ V : AddSubgroup U, (∀ u, ∃ n : ℕ, n ≠ 0 ∧ n • u ∈ V) ∧ Set.InjOn log V

omit [CharZero K] in
lemma LocallyFaithful.torsion {log : U →+ K} (v : LocallyFaithful log)
    (u : U) (e : log u = 0) : tors u := by
  obtain ⟨V,h,f⟩ := v
  obtain ⟨n,nz,b⟩ := h u
  exact ⟨n,nz,f b V.zero_mem (by rw [map_nsmul,e,smul_zero,map_zero])⟩

namespace Lattice
lemma coord_relation (c : Axis A → ℤ) (i : Axis A) :
    D.coord (∑ j, c j • D.anchor j) i.val = c i * (D.scale : ℤ) := by
  rw [map_sum,Finset.sum_apply]
  simp only [map_zsmul,Pi.smul_apply,smul_eq_mul,D.axis,edge_delta]
  simp

lemma free_anchor (c : Axis A → ℤ) (h : tors (∑ j, c j • D.anchor j)) : ∀ i, c i = 0 := by
  have e := D.cast_inj _ (tors_killed ℚ (D.vector ℚ) h)
  intro i
  have z := D.coord_relation c i
  rw [e,Pi.zero_apply] at z
  exact (mul_eq_zero.mp z.symm).resolve_right (Int.natCast_ne_zero.mpr D.pos.ne')

lemma anchored_logs (log : U →+ K) (h : LocallyFaithful log) :
    LinearIndependent ℚ (fun i => log (D.anchor i)) := by
  apply rational_li
  intro c e
  apply D.free_anchor
  apply h.torsion
  simp only [map_sum,map_zsmul,e]

lemma denoms (u : U) :
    tors (D.scale • u - ∑ i : Axis A, D.coord u i.val • D.anchor i) := by
  apply D.kernel
  rw [map_sub,sub_eq_zero]
  refine equal_off_zero (D.augmentation _) (D.augmentation _) ?_
  intro i
  rw [D.coord_relation,map_nsmul,Pi.smul_apply,nsmul_eq_mul,mul_comm]

lemma realize_log (log : U →+ K) (u : U) :
    linearForm (fun i => log (D.anchor i)) (D.vector K u) = (D.scale : K) * log u := by
  have h := tors_killed K log (D.denoms u)
  rw [map_sub,sub_eq_zero,map_nsmul,nsmul_eq_mul,map_sum] at h
  rw [h]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul K]
  rfl
end Lattice

end UnitRank
