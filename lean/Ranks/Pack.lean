import Ranks.Lower

/-! A deterministic packing into whole slices and one remainder. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {C J : Type*} [AddCommGroup C] [AddCommGroup J] [Fintype C] [Fintype J]

lemma ceil_formula {k M : ℕ} (m : 0 < M) :
    ceiling k M = k / M + if k % M = 0 then 0 else 1 := by
  have t := Nat.div_add_mod k M
  rw [mul_comm] at t
  have l := Nat.mod_lt k m
  apply le_antisymm
  · rw [ceil_le m,add_mul]
    split <;> simp_all only [zero_mul,one_mul] <;> omega
  · have u := (ceil_le m).mp (le_refl (ceiling k M))
    split
    · rw [add_zero]
      apply Nat.le_of_mul_le_mul_right _ m; omega
    · apply Nat.lt_of_mul_lt_mul_right (show k/M*M < ceiling k M*M by omega)

omit [AddCommGroup C] [AddCommGroup J] in
lemma pack [Nonempty J] [Nonempty C] (k : ℕ) (l : k ≤ Fintype.card J * Fintype.card C) :
    ∃ (S : J → Finset C) (P : Finset J), seats S = k ∧
      occupied S ≤ ceiling k (Fintype.card C) ∧ #P = k / Fintype.card C ∧
      ∀ j ∈ P, S j = univ := by
  let M := Fintype.card C
  have m : 0 < M := Fintype.card_pos
  have cap := (ceil_le m).mpr l
  rw [ceil_formula m] at cap
  obtain ⟨P,_,p⟩ := exists_subset_card_eq (show k/M ≤ #(univ : Finset J) from by
    rw [card_univ];omega)
  obtain ⟨T,_,t⟩ := exists_subset_card_eq (show k%M ≤ #(univ : Finset C) from by
    rw [card_univ];exact (Nat.mod_lt k m).le)
  obtain ⟨j₀,h⟩ : ∃ j₀ : J, j₀ ∈ P → k%M = 0 := by
    by_cases a : k%M = 0
    · exact ⟨Classical.arbitrary J,fun _ => a⟩
    rw [if_neg a] at cap
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show #P < #(univ : Finset J) by rw [p,card_univ];omega)
    exact ⟨j,fun b => (hj b).elim⟩
  let S := fun j => if j ∈ P then (univ : Finset C) else if j = j₀ then T else ∅
  refine ⟨S,P,?_,?_,p,fun j hj => if_pos hj⟩
  · have c (j) : #(S j) = (if j ∈ P then M else 0) +
        (if j = j₀ then k%M else 0) := by
      by_cases hj : j = j₀
      · subst j
        by_cases g : j₀ ∈ P
        · simp [S,g,h g,M]
        · simp [S,g,t]
      · by_cases g : j ∈ P <;> simp [S,g,M,hj]
    rw [seats]
    simp only [c,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,smul_eq_mul,p]
    simpa [mul_comm] using Nat.div_add_mod k M
  · have c (j) : (if (S j).Nonempty then 1 else 0) ≤
        (if j ∈ P then 1 else 0) + if j = j₀ then (if k%M = 0 then 0 else 1) else 0 := by
      by_cases g : j ∈ P
      · split_ifs <;> omega
      by_cases b : j = j₀
      · subst j
        simp only [S,if_neg g,↓reduceIte,← card_pos,t]
        split_ifs <;> omega
      simp [S,g,b]
    rw [occupied_sum,ceil_formula m]
    refine (sum_le_sum fun j _ => c j).trans ?_
    simp [sum_add_distrib,sum_ite_mem,p]

end UnitRank
