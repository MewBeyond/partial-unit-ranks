import Ranks.Restriction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orthonormal Fourier columns and extension by zero. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] [Fintype A]

open scoped InnerProductSpace ComplexConjugate
abbrev eu {ι : Type*} := (EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv

lemma conjugated (χ : Ch ℂ A) (x : A) : conj (χ x) = χ (-x) := by
  apply mul_left_cancel₀ (char_ne χ x)
  rw [RCLike.mul_conj,χ.norm_apply,← χ.map_add_eq_mul]
  simp

lemma four_orth :
    Orthonormal ℂ (fun χ : Ch ℂ A =>
      ((Real.sqrt (Fintype.card A) : ℂ)⁻¹) • eu (χ : A → ℂ)) := by
  constructor
  · intro χ
    have q : ‖eu (χ : A → ℂ)‖ = Real.sqrt (Fintype.card A) := by
      rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq]
      simp [eu,χ.norm_apply]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),q,inv_mul_cancel₀]
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  · intro χ ψ h
    rw [inner_smul_left,inner_smul_right,PiLp.inner_apply]
    change _ * (_ * (∑ x : A, ψ x * conj (χ x))) = 0
    simp only [conjugated,← AddChar.sub_apply,
      AddChar.sum_eq_zero_iff_ne_zero.mpr (sub_ne_zero.mpr h.symm),mul_zero]

def pad (s : Finset A) (v : EuclideanSpace ℂ s) : EuclideanSpace ℂ A :=
  eu (fun x => if h : x ∈ s then v ⟨x,h⟩ else 0)

omit [AddCommGroup A] in
lemma pad_sum {M : Type*} [AddCommMonoid M] (s : Finset A) (g : A → ℂ → M)
    (z : ∀ x, g x 0 = 0) (v : EuclideanSpace ℂ s) :
    ∑ x, g x (pad s v x) = ∑ x : s, g x (v x) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ s)]
  have t : Subtype.fintype (fun x => x ∈ s) = Finset.Subtype.fintype s :=
    Subsingleton.elim ..
  rw [t]
  change (∑ x : s, g x (if h : x.val ∈ s then v ⟨x.val,h⟩ else 0)) +
    (∑ x : {x // x ∉ s}, g x (if h : x.val ∈ s then v ⟨x.val,h⟩ else 0)) = _
  rw [sum_eq_zero (s := (univ : Finset {x // x ∉ s})) (by
    intro i _
    rw [dif_neg i.property,z]),add_zero]
  exact sum_congr rfl fun i _ => by rw [dif_pos i.property]

end UnitRank
