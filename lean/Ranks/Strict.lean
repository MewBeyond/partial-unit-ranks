import Ranks.Tuning

/-! The least bill forces one restriction value and the whole annihilator. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {h a d e z v b r : ℕ}

namespace Tuned
variable (t : Tuned h a d e)
include t

lemma steep : (h-2*a)*e < 2*(h-a) := by
  have z : (h-2*a)*(e-1) < h :=
    Nat.lt_of_mul_lt_mul_right (show (h-2*a)*(e-1)*d < h*d by
      have := t.relation;have := t.hp;omega)
  nlinarith only [z,congrArg ((h-2*a) * ·) (Nat.sub_add_cancel t.ep.le),
    t.split.1,Nat.sub_add_cancel t.vacant.le]

lemma balance (e0 : r * 2 + h*(z-1) = b*2 + (a*z+(h-a)*v)*2)
    (p : 0 < z) (q : 0 < v) :
    2*(r+saving h d)+(h-2*a)*z =
      2*(b+h)+(h-2*a)*e+2*(h-a)*(v-1) := by
  nlinarith only [e0,congrArg (h * ·) (Nat.sub_add_cancel p),
    congrArg (2*(h-a) * ·) (Nat.sub_add_cancel q),Nat.sub_add_cancel t.vacant.le,
    t.split.1,congrArg (· * z) t.split.1,t.money,
    congrArg ((h-2*a) * ·) (Nat.sub_add_cancel t.ep.le)]

lemma strict_min (e0 : r * 2 + h*(z-1) = b*2 + (a*z+(h-a)*v)*2)
    (p : 0 < z) (q : 0 < v) (cap : z ≤ e*v) (l : r+saving h d ≤ b+h) :
    z = e ∧ v = 1 ∧ r+saving h d = b+h := by
  have c := t.balance e0 p q
  have u := Nat.mul_le_mul_left (h-2*a) cap
  have e1 : v = 1 := by
    by_contra ne
    have g := Nat.mul_lt_mul_of_pos_right t.steep (show 0 < v-1 by omega)
    nlinarith only [c,l,u,g,congrArg ((h-2*a)*e * ·) (Nat.sub_add_cancel q)]
  subst v
  rw [mul_one] at cap
  simp only [Nat.sub_self,mul_zero,add_zero] at c
  have z1 : z = e := by
    by_contra w
    have y := Nat.mul_lt_mul_of_pos_left (show z < e by omega)
      (Nat.sub_pos_of_lt t.split.2)
    omega
  subst z
  exact ⟨rfl,rfl,by omega⟩

omit t in
lemma many {g : ℕ} (hp : 0 < g) (dp : 1 < d) (ep : 1 < e) (od : Odd (d*e)) :
    Tuned (2*(d*e-d)*g) ((d*e+1-2*d)*g) d e := by
  have z : d < d*e := by simpa using Nat.mul_lt_mul_of_pos_left ep (by omega : 0 < d)
  exact ⟨by have := Nat.sub_pos_of_lt z; positivity,dp,ep,od,by ring⟩

end Tuned

end UnitRank
