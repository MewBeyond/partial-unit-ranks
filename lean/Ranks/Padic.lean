import Ranks.Galois
import Ranks.Logarithms
import Mathlib.NumberTheory.Padics.Complex

/-! The normalization, field embeddings and the unit-only independence implication. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E]

scoped instance padZero (p : ℕ) [Fact p.Prime] : CharZero ℂ_[p] where
  cast_injective := by
    intro x y e
    have t : (x : ℚ_[p]) = (y : ℚ_[p]) := by
      apply (algebraMap ℚ_[p] ℂ_[p]).injective
      rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective t

abbrev Qbar := AlgebraicClosure ℚ

/-- The chosen embedding into the completed algebraic closure and the
normalization of the logarithm on its multiplicative group. Its value
at zero will never occur. -/
structure Arithmetic (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [NumberField E] where
  iota : Qbar →ₐ[ℚ] ℂ_[p]
  alg : E →ₐ[ℚ] Qbar
  log : ℂ_[p] → ℂ_[p]
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y
  normalize : log p = 0
  series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ_[p], ‖z‖ < r →
    HasSum (fun j : ℕ => (-1 : ℂ_[p])^j * z^(j+1) / ((j:ℂ_[p])+1)) (log (1+z))

namespace Arithmetic
variable (P : Arithmetic p E)

def emb : E →ₐ[ℚ] ℂ_[p] := P.iota.comp P.alg

lemma nonzero (u : UnitsOf E) : P.emb (underlying u) ≠ 0 :=
  fun e => unit_ne u (P.emb.injective (e.trans (map_zero P.emb).symm))

lemma log_one : P.log 1 = 0 := by
  have t := P.mul one_ne_zero one_ne_zero
  rw [one_mul] at t
  exact add_left_cancel (t.symm.trans (add_zero _).symm)

def logUnit : UnitsOf E →+ ℂ_[p] where
  toFun u := P.log (P.emb (underlying u))
  map_zero' := by rw [show underlying (0 : UnitsOf E) = 1 from rfl,map_one,P.log_one]
  map_add' u v := by rw [unit_product,map_mul,P.mul (P.nonzero u) (P.nonzero v)]

/-- The sole conjectural input, restricted to lists of units of E. -/
def U : Prop :=
  letI : Algebra Qbar ℂ_[p] := P.iota.toRingHom.toAlgebra
  ∀ n : ℕ, ∀ u : Fin n → UnitsOf E, LinearIndependent ℚ (P.logUnit ∘ u) →
    AlgebraicIndependent Qbar (P.logUnit ∘ u)

lemma over_rat {B D ι : Type*} [Field B] [Field D] [CharZero B] [CharZero D]
    (i : B →ₐ[ℚ] D) (v : ι → D)
    (h : letI : Algebra B D := i.toRingHom.toAlgebra; AlgebraicIndependent B v) :
    AlgebraicIndependent ℚ v := by
  letI : Algebra B D := i.toRingHom.toAlgebra
  letI : IsScalarTower ℚ B D :=
    IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  exact AlgebraicIndependent.restrictScalars (algebraMap ℚ B).injective h

lemma rational (h : P.U) : Independence P.logUnit :=
  fun n u l => over_rat P.iota _ (h n u l)
end Arithmetic

end UnitRank
