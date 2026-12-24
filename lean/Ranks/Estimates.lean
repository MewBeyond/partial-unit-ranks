import Ranks.Reduction
import Ranks.Translate

/-! Endpoint cuts and integer accounting. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]
  [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]
  (s : Spectrum a K) (S : J → Finset C)

def occupied : ℕ := #(univ.filter fun j => (S j).Nonempty)

omit [AddCommGroup C] [AddCommGroup J] [Fintype C] in
lemma occupied_sum : occupied S = ∑ j, if (S j).Nonempty then 1 else 0 := by
  rw [sum_boole,Nat.cast_id,occupied]

omit [AddCommGroup C] [AddCommGroup J] in
lemma seats_le : seats S ≤ Fintype.card J * Fintype.card C := by
  simpa using sum_le_sum (s := univ) fun j _ => card_le_univ (S j)

omit [Fintype C] [Rooted K] [CharZero K] in
lemma allowed_nil (D : Finset (Ch K C)) : Allowed D ∅ :=
  ⟨by simp,by simp⟩

namespace Spectrum

abbrev cost := pairsBudget (Fintype.card J) (Fintype.card C) #s.D

omit [CharZero K] in
lemma cost_twice : s.cost * 2 = Fintype.card J * (Fintype.card C - #s.D) := by
  unfold cost pairsBudget
  rw [← s.blocks_size]
  omega

omit [CharZero K] [Fintype A] [Fintype J] in
lemma last_size : #(univ \ s.D) = Fintype.card C - #s.D := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,char_card]

omit [CharZero K] [Fintype A] [Fintype J] in
lemma room : #s.D ≤ Fintype.card C := by
  simpa only [char_card] using card_le_univ s.D

variable {W : Finset (Ch K C)}

omit [CharZero K] [Fintype A] [Fintype J] in
lemma fits (h : Allowed s.D W) : #W ≤ Fintype.card C - #s.D := by
  rw [← s.last_size]
  exact card_le_card fun x hx => mem_sdiff.mpr ⟨mem_univ _,h.outside x hx⟩

omit [CharZero K] [Fintype A] [Fintype J] [Fintype C] [Rooted K] in
lemma nonzero (h : Allowed s.D W) : (0 : Ch K C) ∉ W := fun w => h.outside 0 w s.zero

omit [CharZero K] in
lemma book (h : Allowed s.D W) :
    bill s.D S W * 2 + Fintype.card J * #W =
      s.cost * 2 + (∑ j, pieceRank (S j) (insert 0 W)) * 2 := by
  obtain ⟨T,t,e⟩ := s.retained h
  have l := twice s.inv t
  rw [e,a.lifts_card] at l
  have n := Nat.mul_le_mul_left (Fintype.card J) (s.fits h)
  rw [bill,Nat.mul_sub,s.cost_twice,← s.blocks_size,l]
  rw [← s.blocks_size,l] at n
  omega

omit [CharZero K] [Rooted K] [Fintype A] in
lemma empty_bill : bill s.D S ∅ = s.cost + occupied S := by
  rw [bill,occupied_sum]
  simp only [card_empty,Nat.sub_zero,insert_empty_eq,nonempty_rank]
  rfl

lemma endpoints : s.value S ≤ seats S ∧
    s.value S ≤ s.cost + min (occupied S) (Fintype.card J - 1) := by
  have ans := s.reduction S
  constructor
  · refine (ans.upper s.last_allowed).trans ?_
    rw [bill,s.last_size,Nat.sub_self,mul_zero,Nat.zero_div,zero_add]
    exact sum_le_sum fun _ _ => piece_rows ..
  · have b := ans.bound _ (allowed_nil _)
    rw [s.empty_bill S] at b
    by_cases y : ∀ j, (S j).Nonempty
    · rw [penalty,if_pos (fun j => free_empty (y j))] at b
      have l : occupied S ≤ Fintype.card J := card_le_univ _
      omega
    · have l : occupied S < Fintype.card J := by
        apply lt_of_not_ge
        intro z
        have u := eq_univ_of_card _ (le_antisymm (card_le_univ _) z)
        exact y fun j => (mem_filter.mp (show j ∈ univ.filter (fun j => (S j).Nonempty)
          from u.symm ▸ mem_univ j)).2
      omega

end Spectrum

end UnitRank
