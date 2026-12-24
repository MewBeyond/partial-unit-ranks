import Ranks.Lattice
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Complex.Basic

/-! Concrete Galois actions on the units of the ring of integers. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open NumberField
open scoped NumberField ComplexConjugate
variable {A : Type*} [AddCommGroup A] {m : Motion A}
  {E : Type*} [Field E]

abbrev UnitsOf (E : Type*) [Field E] := Additive (𝓞 E)ˣ

def underlying (u : UnitsOf E) : E := ((u.toMul.val : 𝓞 E) : E)

lemma faithful_units : Function.Injective (underlying (E := E)) :=
  fun _ _ h => Additive.toMul.injective (_root_.Units.ext (RingOfIntegers.ext h))

lemma unit_ne (u : UnitsOf E) : underlying u ≠ 0 := NumberField.Units.coe_ne_zero u.toMul

lemma unit_product (u v : UnitsOf E) :
    underlying (u+v) = underlying u * underlying v := rfl

def restrictUnits {F : Type*} [Field F] (σ : E →+* F) : UnitsOf E →+ UnitsOf F :=
  MonoidHom.toAdditive (_root_.Units.map (RingOfIntegers.mapRingHom σ).toMonoidHom)

lemma underlying_restrict {F : Type*} [Field F] (σ : E →+* F) (u : UnitsOf E) :
    underlying (restrictUnits σ u) = σ (underlying u) := rfl

structure Frame (m : Motion A) (E : Type*) [Field E] [NumberField E] where
  aut : Label A ≃ (E ≃ₐ[ℚ] E)
  mul : ∀ g h, aut (m.mul g h) = aut g * aut h
  arch : E →ₐ[ℚ] ℂ
  conjugate : ∀ x, arch (aut (true,0) x) = conj (arch x)

namespace Frame
variable [NumberField E] (G : Frame m E)

@[simp] lemma identity : G.aut (Motion.unit A) = 1 := by
  have e := G.mul (Motion.unit A) (Motion.unit A)
  rw [m.one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

lemma inverse (x : Label A) : G.aut (m.inv x) = (G.aut x)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← G.mul,m.inv_mul,G.identity])

def action : Transport m (UnitsOf E) where
  op g := restrictUnits (G.aut g).toRingEquiv.toRingHom
  mul g h u := by
    apply faithful_units
    rw [G.mul]
    rfl
  ident u := by
    apply faithful_units
    rw [G.identity]
    rfl

lemma transported (g : Label A) (u : UnitsOf E) :
    underlying (G.action.op g u) = G.aut g (underlying u) := rfl

end Frame

end UnitRank
