import Ranks.Composite
import Ranks.Prime

/-! Closed forms, unbounded discrepancies, and their precise hypotheses. -/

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
theorem closed (one : #s.D = 1)
    (h : Fintype.card C = 1 ∨ (Fintype.card C).Prime ∨
      ∀ j, (S j).Nonempty → Interval (S j)) :
    s.value S = min (seats S) (s.cost + min (occupied S) (Fintype.card J - 1)) := by
  apply s.sharp_formula S one
  intro j
  rcases h with h|h|h
  · exact singleton_sharp K h _
  · exact prime_sharp K h _
  · rcases (S j).eq_empty_or_nonempty with t|t
    · rw [t];exact Sharp.empty
    · exact (h j t).sharp K
end Spectrum

lemma multiple_saving {d e g : ℕ} (gd : 1 < d) :
    saving (2*(d*e-d)*g) d = (d-1)*(e-1)*g := by
  have f : 2*(d*e-d)*g*(d-1) = (2*d)*((d-1)*(e-1)*g) := by
    rw [show d*e-d = d*(e-1) by rw [Nat.mul_sub,mul_one]]
    ring
  rw [saving,f,Nat.mul_div_cancel_left _ (by omega : 0 < 2*d)]

/-- With the second factor fixed, the gap can exceed any prescribed number. -/
theorem arbitrary_gap (K C : Type*) [Field K] [CharZero K] [Rooted K]
    [AddCommGroup C] [Fintype C] [IsAddCyclic C] (od : Odd (Fintype.card C))
    {d e : ℕ} (m : Fintype.card C = d*e) (gd : 1 < d) (ge : 1 < e) (n : ℕ) :
    ∃ (h : ℕ) (_h : NeZero h) (U V : ZMod h → Finset C),
      let r := (productSystem K (ZMod h) C od).value
      (∀ j, #(U j) = #(V j)) ∧ r V + n < r U := by
  let h := 2*(d*e-d)*(n+2)
  have t : Tuned h ((d*e+1-2*d)*(n+2)) d e :=
    Tuned.many (by omega) gd ge (m ▸ od)
  letI : NeZero h := ⟨t.hp.ne'⟩
  obtain ⟨U,L,H,_,_,_,l,g,k⟩ := composite K (ZMod h) C od m
    (a := (d*e+1-2*d)*(n+2)) (by rw [ZMod.card];exact t) 0
  have w : n+2 ≤ saving (Fintype.card (ZMod h)) d := by
    rw [ZMod.card,show h = 2*(d*e-d)*(n+2) from rfl,multiple_saving gd]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  exact ⟨h,inferInstance,U,_,l,by omega⟩

end UnitRank
