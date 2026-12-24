import Ranks.Restriction

/-! Averaging translates of an independent family on a rectangle. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A K : Type*} [AddCommGroup A] [Field K]

lemma four_mul (s : Finset A) (χ η : Ch K A) :
    four s χ * four s η = four s (χ+η) := rfl

lemma trans_bound {ι : Type*} [Fintype ι] (s : Finset A) (W : Finset (Ch K A))
    (b : ι → Ch K A) (li : LinearIndependent K (four s ∘ b)) (η : Ch K A) :
    #({i | b i + η ∈ W} : Finset ι) ≤ pieceRank s W := by
  let U := univ.filter fun i => b i + η ∈ W
  let v := fun i : U => four s (b i + η)
  have h : LinearIndependent K v := by
    apply LinearIndependent.of_comp (LinearMap.mulLeft K (four s (-η)))
    have e : ⇑(LinearMap.mulLeft K (four s (-η))) ∘ v =
        four s ∘ b ∘ (fun i : U => i.val) := by
      funext i
      change four s (-η) * four s (b i + η) = four s (b i)
      rw [four_mul,add_comm,add_neg_cancel_right]
    rw [e]
    exact li.comp _ Subtype.val_injective
  have t : span K (Set.range v) ≤ cols K (four s) W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact col_mem (v := four s) (mem_filter.mp i.property).2
  simpa only [finrank_span_eq_card h,Fintype.card_coe] using Submodule.finrank_mono t

variable [Fintype A] [Rooted K]

/-- The projection bound in arbitrary splitting fields by averaging a
translated Fourier basis. -/
theorem rectangle (s : Finset A) (W : Finset (Ch K A)) :
    #s * #W ≤ Fintype.card A * pieceRank s W := by
  obtain ⟨ι,b,_,spanb,li⟩ := exists_linearIndependent' K (four (K := K) s)
  letI := @Fintype.ofFinite ι li.finite
  have e := finrank_span_eq_card li
  rw [spanb,four_span,finrank_top,Module.finrank_pi,Fintype.card_coe] at e
  have h (η : Ch K A) : (∑ i, if b i + η ∈ W then 1 else 0) ≤ pieceRank s W := by
    rw [sum_boole,Nat.cast_id]
    exact trans_bound s W b li η
  have a := sum_le_sum (s := univ) (fun η _ => h η)
  rw [sum_comm] at a
  have g (i : ι) : (∑ η, if b i + η ∈ W then 1 else 0) = #W := by
    rw [Fintype.sum_equiv (Equiv.addLeft (b i)) (fun η => if b i + η ∈ W then 1 else 0)
      (fun x => if x ∈ W then (1 : ℕ) else 0)
      (fun _ => rfl),sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]
  simpa only [g,sum_const,smul_eq_mul,card_univ,char_card,← e] using a

end UnitRank
