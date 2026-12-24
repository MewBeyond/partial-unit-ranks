import Ranks.Symmetry
import Ranks.Minimum

/-! The invariant cuts and their exact integer costs. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]

structure Allowed (D W : Finset (Ch K C)) : Prop where
  outside : ∀ x ∈ W, x ∉ D
  neg : ∀ x ∈ W, -x ∈ W

variable [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]

def bill (D : Finset (Ch K C)) (S : J → Finset C) (W : Finset (Ch K C)) : ℕ :=
  Fintype.card J * (Fintype.card C - #D - #W) / 2 +
    ∑ j, pieceRank (S j) (insert 0 W)

def penalty (S : J → Finset C) (W : Finset (Ch K C)) : ℕ :=
  if ∀ j, exposed (S j) W then 1 else 0

def seats (S : J → Finset C) : ℕ := ∑ j, #(S j)

def pairsBudget (f M d : ℕ) : ℕ := f * (M-d) / 2

namespace Spectrum
variable (s : Spectrum a K) (S : J → Finset C)

omit [CharZero K] [Fintype J] in
lemma neg_D (x : Ch K C) (hx : x ∈ s.D) : -x ∈ s.D := by
  obtain ⟨χ,rfl⟩ := a.restrict_surj x
  rw [← s.neg,(s.fixed χ).mpr hx]
  exact hx

omit [CharZero K] [Fintype J] in
lemma last_allowed : Allowed s.D (univ \ s.D) := by
  constructor
  · exact fun _ h => (mem_sdiff.mp h).2
  · intro x h
    exact mem_sdiff.mpr ⟨mem_univ _,fun e =>
      (mem_sdiff.mp h).2 (by simpa using s.neg_D (-x) e)⟩

omit [CharZero K] in
lemma blocks_size : #s.blocks * 2 = Fintype.card J * (Fintype.card C - #s.D) := by
  have e : flat s.blocks = a.lifts (univ \ s.D) := by
    ext i
    simp [s.move]
  rw [← twice s.inv (Subset.refl s.blocks),e,a.lifts_card,
    card_sdiff_of_subset (subset_univ _),card_univ,char_card]

omit [CharZero K] [Rooted K] [Fintype C] [Fintype J] in
lemma retained {W : Finset (Ch K C)} (h : Allowed s.D W) :
    ∃ T ⊆ s.blocks, flat T = a.lifts W := by
  apply pair_cut
  · intro i hi
    exact fun eq => h.outside _ (a.mem_lifts.mp hi) ((s.fixed i).mp eq)
  · intro i hi
    rw [a.mem_lifts,s.neg]
    exact h.neg _ (a.mem_lifts.mp hi)

omit [CharZero K] [Rooted K] [Fintype C] in
lemma compressed {T : Finset (Finset (Ch K A))}
    (t : First (a.col S) (cols K (a.col S) (a.lifts {0})) s.blocks T) :
    ∃ W, Allowed s.D W ∧ flat T = a.lifts W := by
  have h (η : Ch K J) : (flat T).image (Equiv.addRight (a.liftChar η)) = flat T :=
    t.invariant _ (fun _ hp => s.shift_block η hp)
      ⟨scaleRows S η, Atlas.scale_fixed S η,fun χ => a.twirl S χ η⟩
  refine ⟨(flat T).image a.res,⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hi
    exact s.move.mp (flat_mono t.sub hχ)
  · intro i hi
    obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨s.σ χ,flat_stable s.inv t.sub hχ,s.neg χ⟩
  · symm
    refine a.saturated fun χ hχ η => ?_
    have m := mem_image_of_mem (Equiv.addRight (a.liftChar η)) hχ
    rw [h] at m
    exact m

omit [CharZero K] in
lemma full_bill {T : Finset (Finset (Ch K A))} {W : Finset (Ch K C)}
    (h : T ⊆ s.blocks) (e : flat T = a.lifts W) :
    cut (a.col S) (cols K (a.col S) (a.lifts {0})) s.blocks T = bill s.D S W := by
  have c := twice s.inv h
  rw [e,a.lifts_card] at c
  have m : a.lifts {0} ∪ flat T = a.lifts (insert 0 W) := by
    rw [e,← a.lifts_union,singleton_union]
  rw [cut,space,← cols_union,m,a.lifts_eq,dim_pieces,bill]
  rw [Nat.mul_sub,← s.blocks_size,c]
  omega

end Spectrum

end UnitRank
