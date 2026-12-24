import Ranks.Worst

/-! Chord estimates for slices with all minors nonzero. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

lemma chord (z L x : ℕ) (t : x ≤ L+1) (l : z ≤ L) :
    z*x + (L-z) * (if 0 < x then 1 else 0) ≤ L * min x (z+1) := by
  by_cases e : 0 < x
  · rw [if_pos e]
    rcases le_total x (z+1) with g|g
    · rw [min_eq_left g]
      nlinarith only [Nat.mul_le_mul_left (L-z) e,
        congrArg (· * x) (Nat.sub_add_cancel l),Nat.sub_add_cancel l]
    · rw [min_eq_right g]
      nlinarith only [Nat.mul_le_mul_left z t,Nat.sub_add_cancel l]
  · simp [show x = 0 by omega]

lemma chord_min {L z f k t r b u : ℕ} (m : 0 < L)
    (h : z ≤ L) (e : b * 2 = f * L) (a : r*2+f*z = b*2+u*2)
    (q : z*k + (L-z)*t ≤ L*u) : min k (b+t) ≤ r := by
  have v : (L-z)*(b+t)+z*k ≤ L*r := by
    nlinarith only [q,congrArg (· * z) e,congrArg (· * L) a,
      congrArg (· * b) (Nat.sub_add_cancel h)]
  apply Nat.le_of_mul_le_mul_left _ m
  conv_lhs => lhs; rw [← Nat.sub_add_cancel h]
  rw [add_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right ..))
    (Nat.mul_le_mul_left _ (min_le_left ..))).trans v

def Sharp {C : Type*} [AddCommGroup C] (K : Type*) [Field K] (U : Finset C) : Prop :=
  ∀ W : Finset (Ch K C), pieceRank U W = min #U #W

variable {C K : Type*} [AddCommGroup C] [Field K] {U : Finset C}

lemma Sharp.independent (a : Sharp K U) {W : Finset (Ch K C)}
    (e : exposed U W) : pieceRank U (insert 0 W) = #W+1 := by
  have b := piece_rows U (insert 0 W)
  rw [piece_const,if_pos e,a W] at b ⊢
  omega

lemma Sharp.empty : Sharp K (∅ : Finset C) := by
  intro W
  have h := piece_rows (∅ : Finset C) W
  simpa using h

lemma Sharp.full [Fintype C] [Rooted K] : Sharp K (univ : Finset C) := by
  intro W
  rw [full_rows,min_eq_right]
  simpa [char_card] using card_le_univ W

end UnitRank
