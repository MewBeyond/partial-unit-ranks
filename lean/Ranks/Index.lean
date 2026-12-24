import Ranks.DualAction

/-! Computing the excluded index by counting fixed lifts. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

namespace Reflection
variable {A T J K : Type*} [AddCommGroup A] [AddCommGroup T] [AddCommGroup J] [Field K]
  (q : Reflection A) {a : Atlas A T J}
variable [Fintype A] [Fintype T] [Fintype J]
  [Rooted K]

lemma index_mul (K : Type*) [Field K] [Rooted K] (h : q.Uses a) :
    #(q.dead K a) * Fintype.card q.B = Fintype.card T := by
  classical
  let b := Atlas.quotient q.B
  have m : a.lifts (q.dead K a) = b.lifts {(0 : Ch K q.B)} := by
    ext χ
    rw [a.mem_lifts,b.mem_lifts,mem_singleton]
    change a.res χ ∈ (q.spectrum K h).D ↔ _
    rw [← (q.spectrum K h).fixed]
    change q.swapChar χ = χ ↔ b.res χ = 0
    rw [q.swap_iff]
    refine ⟨fun z => ?_,fun z x y => ?_⟩
    · ext x
      exact z x x.property
    · exact DFunLike.congr_fun z (⟨x,y⟩ : q.B)
  have z := congrArg Finset.card m
  rw [a.lifts_card,b.lifts_card,card_singleton,mul_one] at z
  have n := b.size.symm.trans a.size
  rw [← z,mul_assoc] at n
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos n

omit [Fintype J] in
lemma size_le (h : q.Uses a) : Fintype.card T ≤ Fintype.card q.B * 2 := by
  let g := fun p : q.B × Bool => if p.2 then p.1.val + q.shift else p.1.val
  have gmem (p) : g p ∈ q.C := by
    unfold g
    split
    · exact q.C.add_mem (q.sub p.1.property) q.shift_mem
    · exact q.sub p.1.property
  choose f hf using fun p => (h (g p)).mp (gmem p)
  have fs : Function.Surjective f := by
    intro y
    rcases q.mem_C.mp ((h _).mpr ⟨y,rfl⟩) with hy | hy
    · exact ⟨(⟨a.inc y,hy⟩,false),a.inj (hf _)⟩
    · refine ⟨(⟨a.inc y-q.shift,hy⟩,true), a.inj ?_⟩
      rw [hf]
      exact sub_add_cancel _ _
  simpa using Fintype.card_le_of_surjective f fs

lemma index (K : Type*) [Field K] [Rooted K] (h : q.Uses a) :
    #(q.dead K a) = 1 ∨ #(q.dead K a) = 2 := by
  have pos := Fintype.card_pos (α := T)
  have e := q.index_mul K h
  have b := q.size_le h
  rw [← e,mul_comm] at b
  have t := Nat.le_of_mul_le_mul_left b Fintype.card_pos
  have n : #(q.dead K a) ≠ 0 := by intro u;rw [u,zero_mul] at e;omega
  omega

lemma size_dvd (K : Type*) [Field K] [Rooted K] (h : q.Uses a) :
    #(q.dead K a) ∣ Fintype.card T := ⟨_,(q.index_mul K h).symm⟩

end Reflection

end UnitRank
