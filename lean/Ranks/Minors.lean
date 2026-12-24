import Ranks.Chord
import Mathlib.LinearAlgebra.Vandermonde

/-! Restricting a family of character columns to a square minor. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]
  {n : ℕ} {s : Finset A}

/-- Coordinates indexed by at most as many objects as are available. -/
lemma sample {ι : Type*} [Fintype ι] (h : n ≤ Fintype.card ι) :
    ∃ f : Fin n → ι, Function.Injective f :=
  ⟨(Fintype.equivFin ι).symm ∘ Fin.castLE h,
    (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h)⟩

lemma sharp_from (h : ∀ n ≤ #s, ∀ w : Fin n → Ch K A, Function.Injective w →
    LinearIndependent K fun i => four s (w i)) : Sharp K s := by
  intro W
  let r := min #s #W
  obtain ⟨u,hu⟩ := sample (show r ≤ Fintype.card W by
    rw [Fintype.card_coe]; exact min_le_right ..)
  let w : Fin r → Ch K A := Subtype.val ∘ u
  have a := h _ (min_le_left ..) w (Subtype.val_injective.comp hu)
  apply le_antisymm (le_min (piece_rows ..) (piece_width ..))
  have b : span K (Set.range (fun i => four s (w i))) ≤ cols K (four s) W := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact col_mem (u i).property
  have t := Submodule.finrank_mono b
  rw [finrank_span_eq_card a,Fintype.card_fin] at t
  exact t

lemma power_rows (y : Fin n → K) (inj : Function.Injective y) (v : Fin n → K)
    (nz : ∀ i, v i ≠ 0) :
    LinearIndependent K fun i => (fun j : Fin n => v i * y i ^ j.val) := by
  have z := Matrix.linearIndependent_rows_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  let w := fun i => Units.mk0 (v i) (nz i)
  have b : (w • (fun i => Matrix.vandermonde y i)) =
      fun i (j : Fin n) => v i * y i ^ j.val := by
    funext i j
    exact congrArg (v i * ·) (Matrix.vandermonde_apply y i j)
  rw [← b]
  exact z.units_smul w

end UnitRank
