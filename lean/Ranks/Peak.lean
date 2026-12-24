import Ranks.Witness
import Ranks.Answer
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Algebraic independence and rational specialization of all finite minors. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K F ι β σ : Type*} [Field K] [Field F] [Fintype ι] [Fintype β]
open MvPolynomial

lemma find_rational (M : Matrix ι β (MvPolynomial σ ℚ))
    (l : MvPolynomial σ ℚ →+* K) :
    ∃ y : σ → ℚ, (M.map l).rank ≤ (M.map (MvPolynomial.eval y)).rank := by
  obtain ⟨f,g,u⟩ := witness (M.map l)
  let P := (M.submatrix f g).det
  have nz : l P ≠ 0 := by
    rw [show P = (M.submatrix f g).det from rfl,l.map_det]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp u))
  have t : ∃ y : σ → ℚ, MvPolynomial.eval y P ≠ 0 := by
    by_contra! ne
    have z : P = 0 := MvPolynomial.funext fun y => (ne y).trans (map_zero _).symm
    exact nz (by rw [z,map_zero])
  obtain ⟨y,hy⟩ := t
  refine ⟨y,witness_bound _ f g ?_⟩
  rw [show P = (M.submatrix f g).det from rfl,RingHom.map_det] at hy
  exact Matrix.linearIndependent_rows_of_det_ne_zero hy

variable [CharZero K]
def specrk (M : Matrix ι β (MvPolynomial σ ℚ)) (x : σ → K) :=
  (M.map (aeval x)).rank

lemma dominates (M : Matrix ι β (MvPolynomial σ ℚ)) {x : σ → K}
    (h : AlgebraicIndependent ℚ x) [CharZero F] (y : σ → F) :
    specrk M y ≤ specrk M x :=
  rank_specialize M (aeval y).toRingHom (aeval x).toRingHom
    (fun p e => by
      have z : p = 0 := h ((show aeval x p = 0 from e).trans (map_zero _).symm)
      rw [z,map_zero])

lemma other_field (M : Matrix ι β (MvPolynomial σ ℚ))
    (K : Type*) [Field K] [CharZero K] (y : σ → ℚ) :
    (M.map (MvPolynomial.eval y)).rank ≤ specrk M (algebraMap ℚ K ∘ y) := by
  have e : (aeval (algebraMap ℚ K ∘ y) : MvPolynomial σ ℚ →ₐ[ℚ] K).toRingHom =
      (algebraMap ℚ K).comp (MvPolynomial.eval y) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp
    · intro i
      simp
  apply rank_specialize M (MvPolynomial.eval y) (aeval (algebraMap ℚ K ∘ y)).toRingHom
  intro p h
  rw [e,RingHom.comp_apply] at h
  exact (algebraMap ℚ K).injective (h.trans (map_zero _).symm)

theorem rank_peak (M : Matrix ι β (MvPolynomial σ ℚ)) {x : σ → K}
    (h : AlgebraicIndependent ℚ x) (F : Type*) [Field F] [CharZero F] :
    Maximum (specrk (K := F) M) (specrk M x) := by
  obtain ⟨z,b⟩ := find_rational M (aeval x).toRingHom
  exact ⟨dominates M h,_,le_antisymm (dominates M h _) (b.trans (other_field M F z))⟩

end UnitRank
