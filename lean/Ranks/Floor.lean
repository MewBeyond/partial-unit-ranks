import Ranks.Base
import Mathlib.Tactic.Linarith

/-! Integer endpoints of the two affine lower bounds. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {k M d f b r y : ℕ}

def ceiling (k M : ℕ) := (k + M - 1) / M

def worst (k M d f b : ℕ) :=
  min (k - (d-1)*k / M) (b + min (ceiling k M) (f-1))

lemma ceil_le (m : 0 < M) : ceiling k M ≤ r ↔ k ≤ r * M := by
  rw [← Nat.lt_succ_iff,ceiling,Nat.div_lt_iff_lt_mul m,Nat.succ_mul]
  omega

lemma slope_floor (m : 0 < M) (_dp : 1 ≤ d) (dm : d ≤ M)
    (t : k * (M-d)+k ≤ r * M) : k - (d-1)*k / M ≤ r := by
  rw [Nat.sub_le_iff_le_add',← Nat.sub_le_iff_le_add,Nat.le_div_iff_mul_le m]
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  rw [Nat.mul_sub] at t
  have := Nat.mul_le_mul_left k dm
  rw [Nat.sub_mul,one_mul]
  rw [Nat.mul_comm d k]
  omega

lemma slope_base (m : 0 < M) (t : b * M + k ≤ r * M) :
    b + ceiling k M ≤ r := by
  have l : b ≤ r := Nat.le_of_mul_le_mul_right (by omega : b*M ≤ r*M) m
  rw [add_comm,← Nat.le_sub_iff_add_le l,ceil_le m,Nat.sub_mul]
  omega

lemma tilt_down (y0 : y ≤ M-d) (even : b * 2 = f * (M-d))
    (l : 2*k < f*M) :
    2*(k*(M-d)) + M*(f*y) ≤ 2*(b*M) + 2*(k*y) := by
  have e := Nat.mul_le_mul_left (f*M-2*k) y0
  rw [Nat.mul_comm, Nat.mul_comm (f*M-2*k),Nat.mul_sub,Nat.mul_sub] at e
  have a := Nat.mul_le_mul_left y l.le
  have c := Nat.mul_le_mul_left (M-d) l.le
  nlinarith only [e,Nat.sub_add_cancel a,Nat.sub_add_cancel c,congrArg (· * M) even]

lemma tilt_up (l : f*M ≤ 2*k) (y : ℕ) : M * (f*y) ≤ 2 * (k*y) := by
  nlinarith only [Nat.mul_le_mul_right y l]

lemma exposed_down (m : 0 < M) (fp : 0 < f) (dp : 1 ≤ d)
    (dm : d ≤ M) (ds : d ≤ 2) (l : 2*k < f*M)
    (t : k*(M-d) + (f-1)*M ≤ r*M) : k - (d-1)*k / M ≤ r := by
  by_cases g : f = 1
  · subst f
    rw [one_mul] at l
    have c := Nat.mul_le_mul_left k ds
    rw [Nat.mul_sub] at t
    have h : k*M < (r+1)*M := by rw [Nat.succ_mul]; omega
    exact (Nat.sub_le k _).trans (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h))
  · have y := Nat.mul_le_mul_right M (show f ≤ 2*(f-1) by omega)
    rw [mul_assoc] at y
    exact slope_floor m dp dm (by omega)

variable {u : ℕ}

lemma covered_estimate (m : 0 < M) (dp : 1 ≤ d) (dm : d ≤ M)
    (y0 : y ≤ M-d) (even : b * 2 = f * (M-d))
    (e : r * 2 + f*y = b*2 + u*2) (h : k*(y+1) ≤ M*u) :
    worst k M d f b ≤ r := by
  unfold worst
  have v := congrArg (· * M) e
  rcases lt_or_ge (2*k) (f*M) with l|l
  · apply min_le_of_left_le
    apply slope_floor m dp dm
    nlinarith only [h,v,tilt_down y0 even l]
  · exact min_le_of_right_le ((Nat.add_le_add_left (min_le_left _ _) b).trans
      (slope_base m (by nlinarith only [h,v,tilt_up l y])))

lemma independent_estimate (m : 0 < M) (fp : 0 < f) (dp : 1 ≤ d)
    (dm : d ≤ M) (ds : d ≤ 2) (y0 : y ≤ M-d) (even : b * 2 = f * (M-d))
    (e : (r+1) * 2 + f*y = b*2 + u*2) (h : k*y+f*M ≤ M*u) :
    worst k M d f b ≤ r := by
  unfold worst
  have v := congrArg (· * M) e
  have g : (f-1) * M + M = f*M := by rw [← Nat.succ_mul,show (f-1).succ = f by omega]
  rcases lt_or_ge (2*k) (f*M) with l|l
  · apply min_le_of_left_le
    apply exposed_down m fp dp dm ds l
    nlinarith only [h,v,g,tilt_down y0 even l]
  · apply min_le_of_right_le
    apply (Nat.add_le_add_left (min_le_right _ _) b).trans
    apply Nat.le_of_mul_le_mul_right _ m
    nlinarith only [h,v,g,tilt_up l y]

end UnitRank
