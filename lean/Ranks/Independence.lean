import Ranks.Peak

/-! Removing denominators and extending independent rational columns to the coefficient field. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open scoped nonZeroDivisors

variable {ι A : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma rational_li {v : ι → V}
    (l : ∀ b : ι → ℤ, ∑ i, b i • v i = 0 → ∀ i, b i = 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro b e i
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰ b
  have t : ∀ j, ∃ n : ℤ, (n : ℚ) = (d.val : ℚ) * b j := by
    intro j
    obtain ⟨n,g⟩ := h j
    exact ⟨n,by simpa [Algebra.smul_def] using g⟩
  choose a ha using t
  have z : ∑ j, a j • v j = 0 := by
    simp_rw [← Int.cast_smul_eq_zsmul ℚ,ha,mul_smul]
    rw [← Finset.smul_sum,e,smul_zero]
  have y := ha i
  rw [l a z i,Int.cast_zero] at y
  exact (mul_eq_zero.mp y.symm).resolve_left (Int.cast_ne_zero.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property))

variable [Fintype A] {K : Type*} [Field K] [CharZero K]

lemma cast_columns {v : ι → A → ℚ} (hv : LinearIndependent ℚ v) :
    LinearIndependent K (fun i a => (v i a : K)) := by
  let M : Matrix A ι ℚ := Matrix.of fun a i => v i a
  have z : M.rank = Fintype.card ι := by
    rw [M.rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hv
  have e := (scalar_rank M (algebraMap ℚ K)).trans z
  rw [Matrix.rank_eq_finrank_span_cols] at e
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  exact e.symm

end UnitRank
