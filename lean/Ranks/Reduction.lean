import Ranks.Answer

/-! The complete reduced rank calculation. Actual logarithms do not enter. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]
  [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]

namespace Spectrum
variable (s : Spectrum a K) (S : J → Finset C)

omit [Fintype C] [Fintype J] [CharZero K] [Rooted K] in
lemma restore :
    cols K (a.col S) (a.lifts {0}) =
    cols K (a.col S) (a.fixed K) ⊔ (K ∙ (1 : Rows S K)) := by
  have i : (0 : Ch K A) ∈ a.lifts {0} := by simp
  have e : a.col S (0 : Ch K A) = 1 := rfl
  conv_lhs => rw [← insert_erase i,cols_insert,e]
  rw [Atlas.fixed,sup_comm]

lemma net_bill {T : Finset (Finset (Ch K A))} {W : Finset (Ch K C)}
    (h : T ⊆ s.blocks) (e : flat T = a.lifts W) :
    cut (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks T + penalty S W =
      bill s.D S W := by
  rw [← s.full_bill S h e,restore S,cut_line]
  congr 1
  rw [space,e,a.lifts_eq,a.fixed_eq]
  unfold penalty
  split
  · rename_i ok
    rw [if_neg ((absorb S W).mpr ok)]
  · rename_i bad
    rw [if_pos (not_not.mp (mt (absorb S W).mp bad))]

omit [CharZero K] in
lemma least_bill {T : Finset (Finset (Ch K A))} {W : Finset (Ch K C)}
    (t : First (a.col S) (cols K (a.col S) (a.lifts {0})) s.blocks T)
    (h : Allowed s.D W) (e : flat T = a.lifts W) :
    LeastBill s.D S W := by
  have b : Minimizes s.D S W := by
    refine ⟨h,fun U u => ?_⟩
    obtain ⟨L,l,g⟩ := s.retained u
    rw [← s.full_bill S t.sub e,← s.full_bill S l g]
    exact t.best L l
  refine ⟨b,fun U u => ?_⟩
  obtain ⟨L,l,g⟩ := s.retained u.allowed
  have le := u.best W h
  rw [← s.full_bill S t.sub e,← s.full_bill S l g] at le
  have inc := flat_mono (t.small L ⟨l,fun R r => le.trans (t.best R r)⟩)
  rw [e,g] at inc
  simpa only [a.image_lifts] using image_mono (f := a.res) inc

def value : ℕ :=
  cut (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks
    (exists_optimal (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks).choose

omit [Fintype C] [Fintype J] [Rooted K] [CharZero K] in
lemma value_eq {T : Finset (Finset (Ch K A))}
    (t : Optimal (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks T) :
    s.value S = cut (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks T := by
  have b := (exists_optimal (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks).choose_spec
  exact le_antisymm (b.best T t.sub) (t.best _ b.sub)

/-- The character cut formula, valid even for empty selections. -/
theorem reduction : Answer s.D S (s.value S) := by
  obtain ⟨T,t⟩ := first_exists (a.col S) (cols K (a.col S) (a.lifts {0})) s.blocks
  obtain ⟨W,h,e⟩ := s.compressed S t
  have best := s.least_bill S t h e
  rw [restore S] at t
  rw [s.value_eq S t.delete]
  refine ⟨fun U u => ?_,W,best,s.net_bill S t.sub e⟩
  obtain ⟨L,l,g⟩ := s.retained u
  rw [← s.net_bill S l g]
  exact Nat.add_le_add_right (t.delete.best L l) _

omit [Fintype C] [Rooted K] [CharZero K] in
theorem evaluate :
    Maximum (fun x => finrank K (picked (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks x))
      (s.value S) := selection (pairs_separate s.inv)
        (exists_optimal (a.col S) (cols K (a.col S) (a.fixed K)) s.blocks).choose_spec

end Spectrum

end UnitRank
