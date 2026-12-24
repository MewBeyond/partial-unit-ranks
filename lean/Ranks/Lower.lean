import Ranks.Floor
import Ranks.Estimates

/-! The universal lower bound with the constant exposed or covered. -/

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
theorem lower (ds : #s.D ≤ 2) :
    worst (seats S) (Fintype.card C) #s.D (Fintype.card J) s.cost ≤ s.value S := by
  obtain ⟨W,hw,eq⟩ := (s.reduction S).attained
  have b := s.book S hw.allowed
  rw [← eq,penalty] at b
  have p := card_pos.mpr (show s.D.Nonempty from ⟨0,s.zero⟩)
  split at b
  · rename_i he
    apply independent_estimate Fintype.card_pos Fintype.card_pos p s.room ds
      (s.fits hw.allowed) s.cost_twice b
    unfold seats
    simpa only [← sum_mul,← mul_sum,card_univ,sum_add_distrib,sum_const,
      smul_eq_mul] using sum_le_sum (s := univ) (fun j _ => show
        #(S j) * #W + Fintype.card C ≤ Fintype.card C * pieceRank (S j) (insert 0 W) by
      rw [piece_const,if_pos (he j),Nat.mul_succ]
      exact Nat.add_le_add_right (rectangle (S j) W) _)
  · rw [Nat.add_zero] at b
    apply covered_estimate Fintype.card_pos p s.room (s.fits hw.allowed) s.cost_twice b
    rw [← card_insert_of_notMem (s.nonzero hw.allowed),seats,sum_mul,mul_sum]
    exact sum_le_sum fun j _ => rectangle (S j) _
end Spectrum

end UnitRank
