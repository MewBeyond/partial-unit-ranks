import Ranks.Base

/-! Exact balance, gap and row counts for the two composite configurations. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {h a d e z v b r : ℕ}

/-- The integral balance equation is twice the desired number of full slices
times the difference of the two slice lengths. -/
structure Tuned (h a d e : ℕ) : Prop where
  hp : 0 < h
  dp : 1 < d
  ep : 1 < e
  odd : Odd (d*e)
  eqn : 2*a*(d*e-d) = h*(d*e+1-2*d)

def saving (h d : ℕ) := h*(d-1)/(2*d)

namespace Tuned
variable (t : Tuned h a d e)
include t

lemma split : 2*a + (h-2*a) = h ∧ 2*a < h := by
  have g : 2*d ≤ d*e := by rw [mul_comm 2]; exact Nat.mul_le_mul_left d t.ep
  have y : d*e+1-2*d < d*e-d := by have := t.dp; omega
  have n := t.eqn.trans_lt (Nat.mul_lt_mul_of_pos_left y t.hp)
  have v := Nat.lt_of_mul_lt_mul_right n
  omega

lemma vacant : a < h := by have := t.split;omega

lemma product : (h-2*a)*d*(e-1) = h*(d-1) := by
  have u : d*e-d = d*(e-1) := by rw [Nat.mul_sub,mul_one]
  have p := t.dp
  have y := Nat.mul_le_mul_left d (show 2 ≤ e from t.ep)
  have j : d*e+1-2*d + (d-1) = d*(e-1) := by rw [← u,mul_comm 2];omega
  have u' := t.eqn
  rw [u] at u'
  nlinarith only [congrArg (h * ·) j,congrArg (· * (d*(e-1))) t.split.1,u']

lemma relation : (h-2*a)*(e-1)*d + h = h*d := by
  nlinarith only [t.product,congrArg (h * ·) (Nat.sub_add_cancel (show 1 ≤ d from t.dp.le))]

lemma money : 2*saving h d = (h-2*a)*(e-1) := by
  have dp := t.dp
  have eodd := (Nat.odd_mul.mp t.odd).2
  obtain ⟨j,e'⟩ := eodd
  have m := t.product
  have c : e-1 = 2*j := by omega
  rw [c] at m
  have r : h*(d-1) = (2*d)*((h-2*a)*j) := by rw [← m]; ring
  rw [saving,r,Nat.mul_div_cancel_left _ (by omega : 0 < 2*d),c]
  ring

lemma saving_pos : 0 < saving h d := by
  have g := Nat.mul_pos (Nat.sub_pos_of_lt t.split.2) (Nat.sub_pos_of_lt t.ep)
  rw [← t.money] at g
  omega

lemma size : a*(d*e) + (h-a)*d = h*(d*e-1)/2 + h := by
  have y := Nat.mul_le_mul_left d (show 2 ≤ e from t.ep)
  have p := t.dp
  have u := t.eqn
  have v := t.vacant
  have m : d*e+1-2*d + 2*d = d*e+1 := by rw [mul_comm 2]; omega
  have c : d*e-d+d = d*e := by omega
  have z : d*e-1+1 = d*e := by omega
  have q : 2*(a*(d*e)+(h-a)*d) = h*(d*e-1) + 2*h := by
    nlinarith only [u,congrArg (2*a * ·) c,congrArg (h * ·) m,
      congrArg (h * ·) z,congrArg (· * d) (Nat.sub_add_cancel v.le)]
  omega

end Tuned

end UnitRank
