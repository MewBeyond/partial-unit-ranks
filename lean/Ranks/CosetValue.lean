import Ranks.Profile

/-! Exact evaluation at the subgroup profile. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]
  [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]
  (s : Spectrum a K)
  {T N : Type*} [AddCommGroup T] [AddCommGroup N] [Fintype T] [Fintype N]
  (u : Atlas C T N) (L : Finset J) (x : J → C)

namespace Spectrum

omit [Fintype N] [CharZero K] in
lemma coset_bill {W : Finset (Ch K C)} (h : Allowed s.D W) :
    bill s.D (u.small L x) W * 2 + Fintype.card J * (#(insert 0 W)-1) =
      s.cost*2 + (#L * #(insert 0 W) +
        (Fintype.card J - #L) * #((insert 0 W).image u.res))*2 := by
  rw [← u.small_score L x,card_insert_of_notMem (s.nonzero h),Nat.add_sub_cancel]
  exact s.book _ h

theorem coset_result (one : s.D = {0})
    (b : Tuned (Fintype.card J) #L (Fintype.card T) (Fintype.card N)) :
    s.value (u.small L x) + saving (Fintype.card J) (Fintype.card T) =
      s.cost + Fintype.card J := by
  let Y := u.lifts ({0} : Finset (Ch K T))
  let W := Y.erase 0
  have ins : insert 0 W = Y := insert_erase (by simp [Y])
  have h : Allowed s.D W := by
    rw [one]
    constructor
    · intro χ e
      rw [mem_singleton]
      exact (mem_erase.mp e).1
    · intro χ e
      simp [W,Y] at e ⊢
      exact e
  have base : bill s.D (u.small L x) W + saving (Fintype.card J) (Fintype.card T) =
      s.cost + Fintype.card J := by
    have f := s.coset_bill u L x h
    rw [ins,show Y = u.lifts ({0} : Finset (Ch K T)) from rfl,u.lifts_card,u.image_lifts,card_singleton,mul_one] at f
    have q := b.balance f (by have := b.ep;omega) (by omega)
    omega
  obtain ⟨U,g,e⟩ := (s.reduction (u.small L x)).attained
  have p : (insert 0 U).Nonempty := insert_nonempty ..
  obtain ⟨z,v,o⟩ := b.strict_min (s.coset_bill u L x g.allowed) (card_pos.mpr p)
    (card_pos.mpr (p.image u.res)) (u.capacity _) ((Nat.add_le_add_right (g.best W h) _).trans
      base.le)
  rw [u.small_penalty L x b.vacant U (by rw [z]; exact b.ep) v,add_zero] at e
  rwa [e]

end Spectrum

end UnitRank
