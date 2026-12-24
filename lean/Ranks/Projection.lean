import Ranks.Orthogonal

/-! The Hilbert–Schmidt proof over the complex numbers. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open scoped InnerProductSpace

lemma project_energy {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (u : ι → H) (W : Finset ι) (m : ℝ)
    (b : ∀ x : H, ∑ i ∈ W, ‖⟪u i, x⟫_ℂ‖ ^ 2 ≤ m * ‖x‖ ^ 2) :
    ∑ i ∈ W, ‖u i‖ ^ 2 ≤ m * finrank ℂ (cols ℂ u W) := by
  let P := cols ℂ u W
  let e := stdOrthonormalBasis ℂ P
  calc
    _ = ∑ i ∈ W, ∑ j, ‖⟪u i,(e j : H)⟫_ℂ‖ ^ 2 :=
      sum_congr rfl fun i hi => (e.sum_sq_norm_inner_left ⟨u i,col_mem hi⟩).symm
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_sum fun j _ => b (e j)).trans ?_
      have unit (i) : ‖(e i : H)‖ = 1 := e.orthonormal.norm_eq_one i
      simp [unit,P,mul_comm]

variable {A : Type*} [AddCommGroup A] [Fintype A]

lemma bessel_four (s : Finset A) (W : Finset (Ch ℂ A)) (x : EuclideanSpace ℂ s) :
    ∑ χ ∈ W, ‖⟪eu (four s χ), x⟫_ℂ‖ ^ 2 ≤ (Fintype.card A : ℝ) * ‖x‖ ^ 2 := by
  have d (χ : Ch ℂ A) : ⟪eu (χ : A → ℂ), pad s x⟫_ℂ = ⟪eu (four s χ), x⟫_ℂ := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    exact pad_sum s (fun i a => ⟪χ i,a⟫_ℂ) (by simp) x
  have q : ‖pad s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact pad_sum s (fun _ a => ‖a‖ ^ 2) (by simp) x
  have t := (four_orth (A := A)).sum_inner_products_le (s := W) (pad s x)
  simp only [inner_smul_left,d,q,norm_mul,RCLike.norm_conj,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),← mul_sum] at t
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp t

/-- Hilbert–Schmidt estimate obtained by projecting the Fourier rectangle
onto an orthonormal basis of its column space. -/
theorem hilbert_schmidt (s : Finset A) (W : Finset (Ch ℂ A)) :
    #s * #W ≤ Fintype.card A * pieceRank s W := by
  have h := project_energy (eu ∘ four s) W _ (bessel_four s W)
  have d (χ : Ch ℂ A) : ‖eu (four s χ)‖ ^ 2 = (#s : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [eu,four,χ.norm_apply]
  simp only [Function.comp_apply,d,sum_const,nsmul_eq_mul] at h
  have e : cols ℂ (eu ∘ four s) W = (cols ℂ (four s) W).map eu.toLinearMap := by
    rw [cols,cols,Submodule.map_span,Set.image_image];rfl
  rw [e,LinearEquiv.finrank_map_eq,mul_comm] at h
  unfold pieceRank
  exact_mod_cast h

end UnitRank
