import Ranks.Coset
import Ranks.Interval
import Ranks.Strict

/-! Coset profiles and the vanishing of the constant correction. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {C T N : Type*} [AddCommGroup C] [AddCommGroup T] [AddCommGroup N]
  {K : Type*} [Field K] [Fintype T] [Fintype C] [Fintype N] [Rooted K]
  {J : Type*} [Fintype J] (u : Atlas C T N) (L : Finset J)

def profile (L : Finset J) (s : J → Finset C) (j : J) := if j ∈ L then univ else s j

lemma two_levels (g : J → ℕ) {r t : ℕ} (a : ∀ j ∈ L, g j = r) (b : ∀ j ∉ L, g j = t) :
    ∑ j, g j = #L * r + (Fintype.card J - #L) * t := by
  rw [← sum_add_sum_compl L g,sum_congr rfl a]
  have h : ∑ j ∈ Lᶜ, g j = ∑ _j ∈ Lᶜ, t :=
    sum_congr rfl fun j hj => b j (mem_compl.mp hj)
  rw [h,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_compl]

namespace Atlas

variable (x : J → C)

def small := profile L (fun j => u.coset (x j))

omit [Fintype N] [Fintype J] in
lemma small_card (j : J) :
    #(u.small L x j) = if j ∈ L then Fintype.card C else Fintype.card T := by
  simp only [small,profile]
  split <;> simp [u.coset_size]

omit [Fintype N] [Rooted K] in
lemma small_score (U : Finset (Ch K C)) :
    ∑ j, pieceRank (u.small L x j) U =
      #L * #U + (Fintype.card J - #L) * #(U.image u.res) := by
  exact two_levels L _ (fun j hj => by rw [small,profile,if_pos hj,full_rows])
    (fun j hj => by rw [small,profile,if_neg hj,u.coset_rank])

lemma capacity (U : Finset (Ch K C)) : #U ≤ Fintype.card N * #(U.image u.res) := by
  rw [← u.lifts_card (U.image u.res)]
  exact card_le_card fun i hi => u.mem_lifts.mpr (mem_image_of_mem _ hi)

omit [Fintype N] [Rooted K] in
lemma small_penalty (l : #L < Fintype.card J) (W : Finset (Ch K C))
    (z : 1 < #(insert 0 W)) (v : #((insert 0 W).image u.res) = 1) :
    penalty (u.small L x) W = 0 := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show #L < #(univ : Finset J) by rwa [card_univ])
  have p : (0 : Ch K C) ∈ insert 0 W := mem_insert_self ..
  obtain ⟨χ,hm,e⟩ := exists_mem_notMem_of_card_lt_card
    (show #({0} : Finset (Ch K C)) < #(insert 0 W) by rwa [card_singleton])
  have w := (mem_insert.mp hm).resolve_left (mt mem_singleton.mpr e)
  have a := card_eq_one.mp v
  obtain ⟨ψ,b⟩ := a
  have g (i) (hi : i ∈ insert 0 W) : u.res i = ψ :=
    mem_singleton.mp (b ▸ mem_image_of_mem u.res hi)
  have y : u.res χ = 0 := (g χ hm).trans ((g 0 p).symm.trans (map_zero u.res))
  rw [penalty,if_neg]
  intro he
  have f := he j
  rw [small,profile,if_neg hj] at f
  exact u.coset_covered w y f

end Atlas

end UnitRank
