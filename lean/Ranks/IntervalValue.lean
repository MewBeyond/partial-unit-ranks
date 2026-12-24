import Ranks.CosetValue

/-! Equal slice cardinalities, with exact ranks for both profiles. -/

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

namespace Atlas

omit [AddCommGroup J] [Fintype N] [Fintype J] in
lemma medium (hc : IsAddCyclic C) :
    ∃ U : J → Finset C, (∀ j, Interval (U j) ∨ U j = univ) ∧
      ∀ j, #(U j) = #(u.small L x j) := by
  obtain ⟨g,h⟩ := has_cycle (A := C)
  have p := Fintype.card_le_of_injective _ u.inj
  let l := fun j => runSet g (x j) (Fintype.card T)
  refine ⟨profile L l,?_,?_⟩
  · intro j
    rw [profile]
    split
    · exact Or.inr rfl
    · exact Or.inl (run_interval h (x j) p)
  · intro j
    rw [profile,u.small_card]
    split
    · exact card_univ
    · exact run_card h (x j) p

omit [AddCommGroup J] [Fintype N] in
lemma small_rows :
    seats (u.small L x) = #L * Fintype.card C + (Fintype.card J - #L)*Fintype.card T :=
  two_levels L _ (fun j hj => by rw [u.small_card,if_pos hj])
    (fun j hj => by rw [u.small_card,if_neg hj])

end Atlas

namespace Spectrum
theorem separation (one : s.D = {0}) (hc : IsAddCyclic C)
    (b : Tuned (Fintype.card J) #L (Fintype.card T) (Fintype.card N)) :
    ∃ U : J → Finset C, (∀ j, Interval (U j) ∨ U j = univ) ∧
      (∀ j, #(U j) = #(u.small L x j)) ∧
      s.value U + 1 = s.cost + Fintype.card J ∧
      s.value (u.small L x) + saving (Fintype.card J) (Fintype.card T) =
        s.cost + Fintype.card J := by
  obtain ⟨U,h,g⟩ := u.medium L x hc
  refine ⟨U,h,g,?_,s.coset_result u L x one b⟩
  have y : seats U = s.cost + Fintype.card J := by
    have o : seats U = seats (u.small L x) := sum_congr rfl (fun i _ => g i)
    rw [o,u.small_rows,cost,pairsBudget,one,card_singleton,u.size,
      mul_comm (Fintype.card N)]
    exact b.size
  have u0 : occupied U = Fintype.card J := by
    have n (j) : (U j).Nonempty := by
      rw [← card_pos,g,u.small_card]
      split <;> exact Fintype.card_pos
    simp [occupied,n]
  have full (j) : Sharp K (U j) := by
    rcases h j with l|l
    · exact l.sharp K
    · rw [l];exact Sharp.full
  rw [s.sharp_formula U (by rw [one,card_singleton]) full,y,u0]
  have := b.hp
  omega

end Spectrum

end UnitRank
