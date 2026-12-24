import Ranks.Base
import Mathlib.Algebra.Polynomial.Derivative

/-! Vanishing orders detected by the Euler derivative. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open Polynomial
open scoped Polynomial

variable {K ι : Type*} [Field K]

lemma euler_step (a b : K) (n : ℕ) :
    X * derivative (C b * X ^ n) - C a * (C b * X ^ n) =
     C (((n : K) - a)*b) * X ^ n := by
  rw [derivative_C_mul,derivative_X_pow,map_mul,map_sub]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

/-- A sparse polynomial with exponents distinct in the field cannot
vanish at one to order at least the number of available monomials. -/
lemma sparse_one (s : Finset ι) (e : ι → ℕ) (h : Function.Injective fun i => (e i : K))
    (b : ι → K)
    (z : (X-1) ^ #s ∣ ∑ i ∈ s, C (b i) * X ^ e i) : ∀ i ∈ s, b i = 0 := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s ni ih =>
    rw [card_insert_of_notMem ni] at z
    have t := pow_sub_one_dvd_derivative_of_pow_dvd z
    rw [Nat.add_sub_cancel] at t
    have u := dvd_trans (pow_dvd_pow (X-1) (Nat.le_succ #s)) z
    have v := dvd_sub (dvd_mul_of_dvd_right t X)
      (dvd_mul_of_dvd_right u (C (e i : K)))
    rw [derivative_sum,mul_sum,mul_sum,← sum_sub_distrib] at v
    simp_rw [euler_step] at v
    rw [sum_insert ni,sub_self,zero_mul,map_zero,zero_mul,zero_add] at v
    have rest (j : ι) (hj : j ∈ s) : b j = 0 :=
      (mul_eq_zero.mp (ih _ v j hj)).resolve_left
        (sub_ne_zero.mpr fun l => ni (h l ▸ hj))
    rw [sum_insert ni,sum_eq_zero (fun j hj => by rw [rest j hj,map_zero,zero_mul]),add_zero] at z
    obtain ⟨r,g⟩ := z
    have m := congrArg (Polynomial.eval 1) g
    simp at m
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact m
    · exact rest j hj

end UnitRank
