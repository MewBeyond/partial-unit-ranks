import Ranks.Confluent
import Ranks.Transfer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-! Cyclotomic specialization for square Fourier minors. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  {ζ : K} (u : IsPrimitiveRoot ζ p)

include u in
lemma reduce_one (g : ℤ[X]) (e : (aeval ζ) g = 0) :
    (aeval (1 : ZMod p)) g = 0 := by
  have t := minpoly.isIntegrallyClosed_dvd (u.isIntegral hp.out.pos) e
  rw [← cyclotomic_eq_minpoly u hp.out.pos] at t
  obtain ⟨q,rfl⟩ := t
  rw [map_mul,aeval_def,eval₂_one_cyclotomic_prime,ZMod.natCast_self,zero_mul]

include u in
/-- Chebotarev's nonvanishing theorem on a square submatrix, with
possibly zero exponents on either side. -/
theorem prime_minor {n : ℕ} (a r : Fin n → Fin p)
    (ha : Function.Injective a) (hr : Function.Injective r) :
    LinearIndependent K (fun i j => (ζ ^ (r j).val) ^ (a i).val) := by
  let e := fun i => (a i).val
  let v : Fin n → ℤ[X] := fun j => X ^ (r j).val
  let f : ℤ[X] →+* ZMod p := (aeval (1 : ZMod p)).toRingHom
  let g : ℤ[X] →+* K := (aeval ζ).toRingHom
  have hi : Function.Injective (fun i => (e i : ZMod p)) := by
    intro i j h
    apply ha
    exact Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ p).mp h).eq_of_lt_of_lt
      (a i).isLt (a j).isLt)
  have hf : f ∘ v = fun _ => 1 := by
    funext j
    change (aeval (1 : ZMod p)) (X ^ (r j).val : ℤ[X]) = 1
    rw [_root_.map_pow,aeval_X,one_pow]
  have hg : g ∘ v = fun j => ζ ^ (r j).val := by
    funext j
    change (aeval ζ) (X ^ (r j).val : ℤ[X]) = _
    rw [_root_.map_pow,aeval_X]
  apply distinct_nodes (fun j => ζ ^ (r j).val) e
    (fun i j h => hr (Fin.ext (u.pow_inj (r i).isLt (r j).isLt h)))
  rw [← hg,← table_natural]
  apply transfer_minor f g (reduce_one u)
  erw [table_natural f v e,hf]
  exact confluent e hi

end UnitRank
