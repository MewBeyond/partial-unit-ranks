import Ranks.Pack

/-! Full slices attain the integer lower bound. -/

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

namespace Spectrum
lemma packed_width {P : Finset J} (h : ∀ j ∈ P, S j = univ) :
    s.value S + #P * (#s.D - 1) ≤ seats S := by
  let W := univ \ s.D
  have a := (s.reduction S).upper s.last_allowed
  rw [bill,s.last_size,Nat.sub_self,mul_zero,Nat.zero_div,zero_add] at a
  have t (j) :
      pieceRank (S j) (insert 0 W) + (if j ∈ P then #s.D-1 else 0) ≤ #(S j) := by
    by_cases m : j ∈ P
    · rw [h j m,card_univ,if_pos m]
      have y := piece_width (univ : Finset C) (insert 0 W)
      rw [card_insert_of_notMem (s.nonzero s.last_allowed),s.last_size] at y
      have := s.room
      have p := card_pos.mpr (show s.D.Nonempty from ⟨0,s.zero⟩)
      omega
    · rw [if_neg m,add_zero]
      exact piece_rows ..
  have y := sum_le_sum (s := univ) fun j _ => t j
  rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul] at y
  exact (Nat.add_le_add_right a _).trans y

/-- Minimum over arbitrary sets of rows with the given cardinality. -/
theorem worst_rank (ds : #s.D ≤ 2) (k : ℕ) (l : k ≤ Fintype.card J * Fintype.card C) :
    IsLeast {r | ∃ S : J → Finset C, seats S = k ∧ s.value S = r}
      (worst k (Fintype.card C) #s.D (Fintype.card J) s.cost) := by
  constructor
  · obtain ⟨U,P,ck,t,p,a⟩ := pack k l
    refine ⟨U,ck,le_antisymm ?_ (ck ▸ s.lower U ds)⟩
    apply le_min
    · have b := s.packed_width U a
      rw [ck,p] at b
      have g : 0 < #s.D := card_pos.mpr ⟨0,s.zero⟩
      rcases (show #s.D = 1 ∨ #s.D = 2 by omega) with v|v <;> simp [v] at b ⊢ <;> omega
    · exact (s.endpoints U).2.trans (Nat.add_le_add_left (min_le_min t le_rfl) _)
  · rintro _ ⟨U,rfl,rfl⟩
    exact s.lower U ds
end Spectrum

end UnitRank
