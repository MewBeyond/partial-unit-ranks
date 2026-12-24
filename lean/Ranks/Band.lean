import Ranks.Reciprocal
import Ranks.Block

/-! Consecutive bands for the two remaining Vandermonde blocks. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K] [Fintype A] [Rooted K] {χ : Ch K A} (c : Generates χ)

def band {r k : ℕ} (h : r+k < Fintype.card A) (i : Fin k) : NZ K A :=
  ⟨(r+1+i.val) • χ,c.ne (by omega) (by rw [char_card];omega)⟩

lemma tail_free {r k : ℕ} (h : r+k < Fintype.card A) (i : Fin k) :
    (band c h i).val ∉ initial χ r := by
  intro v
  obtain ⟨j,m,e⟩ := mem_image.mp v
  rw [mem_range] at m
  have z := c.inj (i := j+1) (j := r+1+i.val) (by rw [char_card];omega)
    (by rw [char_card];omega) e
  omega

lemma head_hit {k : ℕ} (h : 0+k < Fintype.card A) (i : Fin k) :
    (band c h i).val ∈ initial χ k := initial_in (i := 0+1+i.val) (by omega) (by omega)

omit [Rooted K] [Fintype A] in
lemma type_injective {b : Bool} {T : Finset (Bool × A)}
    (t : ∀ z ∈ T, z.1 = b) :
    Function.Injective (fun z : T => switch b z.val.2) := by
  intro x y e
  apply Subtype.ext
  apply Prod.ext ((t x x.property).trans (t y y.property).symm)
  simpa only [switch_sq] using congrArg (switch b) e

lemma band_free {r : ℕ} {T : Finset (Bool × A)} (h : r + #T < Fintype.card A)
    (iχ : Function.Injective χ) {b : Bool} (t : ∀ z ∈ T, z.1 = b)
    {X : Ch K A → K} (v : ∀ z ∈ T, ∀ i : Fin #T,
      drow X z (band c h i) = (band c h i).val (switch b z.2)) :
    LinearIndependent K (fun z : T => (LinearMap.funLeft K K (band c h)) (drow X z)) := by
  let y := fun z : T => χ (switch b z.val.2)
  have a : Function.Injective y := iχ.comp (type_injective t)
  have e : (fun z : T => (LinearMap.funLeft K K (band c h)) (drow X z)) =
      fun z i => y z ^ (r+1+i.val) := by
    funext z i
    change drow X z (band c h i) = _
    rw [v z z.property i]
    exact χ.nsmul_apply _ _
  rw [e]
  exact shifted_powers (Fintype.card_coe T) a (fun _ => char_ne χ _) _

end UnitRank
