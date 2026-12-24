import Ranks.Lattice
import Ranks.Independence

/-! Norm descent realizes exactly the fixed vectors after scalar extension. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A U : Type*} [AddCommGroup A] [AddCommGroup U] {m : Motion A}
  [Fintype A] {t : Transport m U} (D : Lattice t)
  {K : Type*} [Field K] [CharZero K]

namespace Lattice
variable {β : Type*} [Fintype β] {H : Fixer m} {b : β → U} (r : t.UnitBasis H b)

include D r in
lemma basis_li : LinearIndependent K (fun i => D.vector K (b i)) := by
  have q : LinearIndependent ℚ (fun i => D.vector ℚ (b i)) := by
    apply rational_li
    intro c e
    apply r.free
    apply D.kernel
    apply D.cast_inj (K := ℚ)
    simp only [map_sum,map_zsmul,e]
  have a := cast_columns (K := K) q
  simpa [vector] using a

include r in
lemma norm_in_span (u : U) :
    H.average K (D.vector K u) ∈ span K (Set.range fun i => D.vector K (b i)) := by
  obtain ⟨c,h⟩ := r.spans _ (t.norm_fixed H u)
  have e := tors_killed K (D.vector K) h
  rw [map_sub,sub_eq_zero,Transport.norm,map_sum,map_sum] at e
  rw [Fixer.average,LinearMap.sum_apply]
  simp_rw [← D.intertwine]
  rw [e]
  apply Submodule.sum_mem
  intro i _
  rw [map_zsmul,← Int.cast_smul_eq_zsmul K]
  exact Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩)

include r in
lemma basis_span :
    span K (Set.range fun i => D.vector K (b i)) = H.fixedSpace K := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact H.fixed_iff.mpr ⟨D.mem _,fun g h => by rw [← D.intertwine,r.fixed i g h]⟩
  · intro v hv
    have y : H.average K v ∈ span K (Set.range fun i => D.vector K (b i)) := by
      nth_rw 1 [← edge_decomp (H.fixed_iff.mp hv).1]
      rw [map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      apply Submodule.smul_mem
      have o := D.norm_in_span (K := K) r (D.anchor i)
      rw [D.anchored,map_smul] at o
      exact descaled (Nat.cast_ne_zero.mpr D.pos.ne') o
    rw [H.average_fix hv] at y
    exact descaled (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,H.one⟩).ne') y

include D r in
theorem dimension (K : Type*) [Field K] [CharZero K] :
    finrank K (H.fixedSpace K) = Fintype.card β := by
  rw [← D.basis_span r,finrank_span_eq_card (D.basis_li r)]
end Lattice

end UnitRank
