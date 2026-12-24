import Ranks.Chord

/-! Closed form on full-minor slices, including one-point groups. -/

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

lemma sharp_formula (one : #s.D = 1) (full : ∀ j, Sharp K (S j)) :
    s.value S = min (seats S) (s.cost + min (occupied S) (Fintype.card J - 1)) := by
  apply le_antisymm (le_min (s.endpoints S).1 (s.endpoints S).2)
  obtain ⟨W,w,e⟩ := (s.reduction S).attained
  have eq := s.book S w.allowed
  have z := s.fits w.allowed
  have c := s.cost_twice
  rw [one] at c z
  rw [← e,penalty] at eq
  split at eq
  · rename_i h
    have d (j) := (full j).independent (h j)
    simp only [d,sum_const,smul_eq_mul,card_univ,Nat.mul_succ] at eq
    have := Fintype.card_pos (α := J)
    omega
  · rw [Nat.add_zero] at eq
    by_cases m : 0 < Fintype.card C - 1
    · apply (min_le_min (le_refl (seats S))
        (Nat.add_le_add_left (min_le_left (occupied S) (Fintype.card J-1)) s.cost)).trans
      apply chord_min m z c eq
      rw [seats,occupied_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [full j _,card_insert_of_notMem (s.nonzero w.allowed)]
      simp only [← card_pos]
      exact chord _ _ _ (by have := card_le_univ (S j);omega) z
    · have u := card_eq_zero.mp (show #W = 0 by omega)
      subst W
      rw [card_empty,mul_zero] at eq
      have y := s.book S (allowed_nil _)
      rw [s.empty_bill S,card_empty,mul_zero] at y
      omega

end Spectrum

end UnitRank
