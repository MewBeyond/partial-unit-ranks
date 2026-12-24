import Ranks.IntervalValue
import Ranks.Product
import Mathlib.Data.ZMod.Basic

/-! Arbitrary odd composite order and the explicit pair at nine by six. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

def productSystem (K J C : Type*) [Field K] [AddCommGroup J] [AddCommGroup C]
    [Fintype C] (h : Odd (Fintype.card C)) : Spectrum (prodAtlas J C) K :=
  (productMirror J C).spectrum K (prod_uses h)

/-- Every integral tuning produces the two stated costs with the same
ordered list of slice sizes. The cosets may be translated separately. -/
theorem composite (K J C : Type*) [Field K] [Rooted K] [CharZero K]
    [AddCommGroup J] [AddCommGroup C] [Fintype C] [Fintype J] [IsAddCyclic C]
    (od : Odd (Fintype.card C)) {d e a : ℕ} (m : Fintype.card C = d*e)
    (t : Tuned (Fintype.card J) a d e) (x : J → C) :
    let s := productSystem K J C od
    let b := Fintype.card J * (Fintype.card C - 1) / 2
    ∃ (U : J → Finset C) (L : Finset J) (H : AddSubgroup C),
      #L = a ∧ Fintype.card H = d ∧
      (∀ j, Interval (U j) ∨ U j = univ) ∧
      (∀ j, #(U j) = #((Atlas.quotient H).small L x j)) ∧
      s.value U + 1 = b + Fintype.card J ∧
      s.value ((Atlas.quotient H).small L x) + saving (Fintype.card J) d =
        b + Fintype.card J := by
  intro s b
  have o : s.D = {0} := (productMirror J C).dead_small (prod_uses od)
    (productMirror J C).B.zero_mem
  obtain ⟨H,c,k⟩ := has_subgroup m
  obtain ⟨L,_,g⟩ := exists_subset_card_eq
    (show a ≤ #(univ : Finset J) by rw [card_univ];exact t.vacant.le)
  have z : s.cost = b := by rw [Spectrum.cost,pairsBudget,o,card_singleton]
  obtain ⟨U,l,f,v,w⟩ := s.separation (Atlas.quotient H) L x o inferInstance
    (by rwa [c,k,g])
  rw [z] at v
  rw [z,c] at w
  exact ⟨U,L,H,g,c,l,f,v,w⟩

theorem nine_six (K : Type*) [Field K] [Rooted K] [CharZero K] :
    let s := productSystem K (ZMod 6) (ZMod 9) (by rw [ZMod.card];exact ⟨4,rfl⟩)
    ∃ U V, (∀ j, #(U j) = #(V j)) ∧ s.value U = 29 ∧ s.value V = 28 := by
  intro s
  obtain ⟨U,L,H,_,_,_,l,g,k⟩ := composite K (ZMod 6) (ZMod 9)
    (by rw [ZMod.card];exact ⟨4,rfl⟩) (d := 3) (e := 3) (by rw [ZMod.card])
    (a := 2) (by rw [ZMod.card];exact ⟨by decide,by decide,by decide,⟨4,rfl⟩,rfl⟩) 0
  have h : Fintype.card (ZMod 6) * (Fintype.card (ZMod 9) - 1) / 2 +
      Fintype.card (ZMod 6) = 30 := by rw [ZMod.card,ZMod.card]
  have o : saving (Fintype.card (ZMod 6)) 3 = 2 := by rw [ZMod.card];rfl
  rw [h] at g k
  rw [o] at k
  exact ⟨U,_,l,Nat.add_right_cancel g,Nat.add_right_cancel k⟩

end UnitRank
