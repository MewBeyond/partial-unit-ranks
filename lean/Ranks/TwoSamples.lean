import Ranks.PlaceExamples

/-! The two rank evaluations on equal-size sets of split places. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
  (P : Arithmetic p E) {β : Type*} [Fintype β] {A : Type*} [AddCommGroup A] [Fintype A]
  {m : Motion A} {ι : Type*} [Fintype ι]

namespace Frame
variable {h n : ℕ} [NeZero h] [NeZero n] (F : Frame (factorMotion h n) E)

theorem composite_places (D : Lattice F.action) (v : LocallyFaithful P.logUnit) (u : P.U)
    {b : β → UnitsOf (F.field (factorMotion h n).central)} (hb : Fundamental b)
    (s : SplitAt p (F.field (factorMotion h n).central))
    {d e a : ℕ} (q : n = d*e) (t : Tuned h a d e) (x : ZMod h → ZMod n) :
    let measure := fun U => P.rank b (overPlaces p (F.sample P U))
    let peak := h*(n-1)/2 + h
    ∃ (U : ZMod h → Finset (ZMod n)) (L : Finset (ZMod h)) (H : AddSubgroup (ZMod n)),
      #L = a ∧ Fintype.card H = d ∧
      (∀ j, Interval (U j) ∨ U j = univ) ∧
      (∀ j, #(U j) = #((Atlas.quotient H).small L x j)) ∧
      measure U + 1 = peak ∧ measure ((Atlas.quotient H).small L x) + saving h d = peak := by
  have o : Odd (Fintype.card (ZMod n)) := by rw [ZMod.card,q];exact t.odd
  obtain ⟨U,L,H,g,c,l,k,y,z⟩ := composite Qbar (ZMod h) (ZMod n) o
    (by rw [ZMod.card,q]) (by rw [ZMod.card];exact t) x
  refine ⟨U,L,H,g,c,l,k,?_,?_⟩
  · dsimp only
    rw [F.sample_rank P D v u hb s o]
    simpa only [ZMod.card] using y
  · dsimp only
    rw [F.sample_rank P D v u hb s o]
    simpa only [ZMod.card] using z

end Frame

end UnitRank
