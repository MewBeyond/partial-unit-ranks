import Ranks.Prime

/-! Primitive frequencies and the initial interval disjoint from its negative. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] [Fintype A] {K : Type*} [Field K]

lemma frequency (K A : Type*) [Field K] [Rooted K] [AddCommGroup A]
    [Fintype A] [IsAddCyclic A] :
    ∃ χ : Ch K A, Function.Injective χ ∧ Generates χ := by
  let n := Fintype.card A
  letI : NeZero n := ⟨Fintype.card_ne_zero⟩
  letI := Rooted.roots (K := K) n
  obtain ⟨ζ,u⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  obtain ⟨g,t⟩ := has_cycle (A := A)
  obtain ⟨v,h⟩ := coord_char t u rfl
  obtain ⟨i,l,p⟩ := u.eq_pow_of_pow_eq_one u.pow_eq_one
  let χ := v.symm ⟨i,l⟩
  have z : χ g = ζ := by rw [← h];simp [χ,p]
  refine ⟨χ,?_,?_⟩
  · intro x y e
    obtain ⟨j,rfl⟩ := t.2 x
    obtain ⟨k,rfl⟩ := t.2 y
    rw [AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,z] at e
    rw [show j = k from Fin.ext (u.pow_inj j.isLt k.isLt e)]
  · rw [Generates,Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,Fintype.card_fin _⟩
    intro j k e
    have b := DFunLike.congr_fun e g
    rw [AddChar.nsmul_apply,AddChar.nsmul_apply,z] at b
    have q : Fintype.card (Ch K A) = n := char_card
    exact Fin.ext (u.pow_inj (q ▸ j.isLt) (q ▸ k.isLt) b)

def initial (χ : Ch K A) (s : ℕ) :=
  (range s).image fun i => (i+1) • χ

omit [Fintype A] in
lemma initial_in {χ : Ch K A} {i s : ℕ} (h : 0 < i) (l : i ≤ s) :
    i • χ ∈ initial χ s :=
  mem_image.mpr ⟨i-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel h]⟩

lemma disjoint_opposite [Rooted K] {χ : Ch K A}
    (c : Generates χ) {s : ℕ} (p : s+s < Fintype.card A) :
    ∀ ψ ∈ initial χ s, -ψ ∉ initial χ s := by
  intro ψ h g
  obtain ⟨i,r,hi⟩ := mem_image.mp h
  obtain ⟨j,t,hj⟩ := mem_image.mp g
  rw [mem_range] at r t
  apply c.ne (i := i+1+(j+1)) (by omega) (by rw [char_card];omega)
  rw [add_smul,hi,hj,add_neg_cancel]

end UnitRank
