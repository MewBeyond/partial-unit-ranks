import Ranks.Estimates

/-! Restriction to a coset and detection of the constant. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {C T N : Type*} [AddCommGroup C] [AddCommGroup T] [AddCommGroup N]
  {K : Type*} [Field K] [Fintype T] (u : Atlas C T N)

namespace Atlas

def coset (x : C) : Finset C := univ.image fun t => x + u.inc t

lemma coset_size (x : C) : #(u.coset x) = Fintype.card T := by
  rw [coset,card_image_of_injective _ (fun _ _ e => u.inj (add_left_cancel e)),card_univ]

def cosetIso (x : C) : T ≃ ↥(u.coset x) := by
  refine Equiv.ofBijective
    (fun t => ⟨x + u.inc t,mem_image.mpr ⟨t,mem_univ _,rfl⟩⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_coe,u.coset_size]
  exact ⟨fun a b e => u.inj (add_left_cancel (congrArg Subtype.val e)),rfl⟩

lemma coset_rank (x : C) (W : Finset (Ch K C)) :
    pieceRank (u.coset x) W = #(W.image u.res) := by
  let e := u.cosetIso x
  let L : (u.coset x → K) ≃ₗ[K] (T → K) :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := fun _ => by ext; simp
      right_inv := fun _ => by ext; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let y := fun ψ : Ch K T => (ψ : T → K)
  have z : L.toLinearMap ∘ four (u.coset x) =
      fun χ : Ch K C => χ x • (y ∘ u.res) χ := by
    funext χ i
    exact χ.map_add_eq_mul x (u.inc i)
  rw [pieceRank,← L.finrank_map_eq,cols_map,z,scaled_congr _ _ _ (fun χ _ =>
    char_ne χ x),← cols_image]
  exact cols_indep ((char_indep K T).comp _ Subtype.val_injective)

lemma coset_covered {x : C} {W : Finset (Ch K C)} {χ : Ch K C} (h : χ ∈ W)
    (e : u.res χ = 0) : ¬exposed (u.coset x) W := by
  intro t
  apply t
  apply descaled (char_ne χ x)
  have z : χ x • (1 : u.coset x → K) = four (u.coset x) χ := by
    ext j
    obtain ⟨i,_,hi⟩ := mem_image.mp j.property
    have r : χ (u.inc i) = 1 := DFunLike.congr_fun e i
    change χ x * 1 = χ j.val
    rw [← hi,AddChar.map_add_eq_mul,r]
  rw [z]
  exact col_mem h
end Atlas

end UnitRank
