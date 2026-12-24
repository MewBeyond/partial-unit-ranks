import Ranks.Base
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Specialization of square minors. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {R F K n : Type*} [CommRing R] [Field F] [Field K] [Fintype n]

/-- A minor which survives in the smaller quotient survives in the larger one. -/
lemma transfer_minor (f : R →+* F) (g : R →+* K) (incl : ∀ x, g x = 0 → f x = 0)
    (M : Matrix n n R) (li : LinearIndependent F (f.mapMatrix M).row) :
    LinearIndependent K (g.mapMatrix M).row := by
  rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero,← RingHom.map_det] at li ⊢
  exact mt (incl M.det) li

end UnitRank
