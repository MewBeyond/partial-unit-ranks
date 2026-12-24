import Ranks.Actual
import Ranks.Central

/-! The unit-only hypothesis applied to the reflection and dihedral laws. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E] (P : Arithmetic p E)
  {β : Type*} [Fintype β] {A : Type*} [AddCommGroup A] [Fintype A] {m : Motion A}
  {C J : Type*} [AddCommGroup C] [Fintype C] [AddCommGroup J] [Fintype J]
namespace Frame
variable (G : Frame m E) (D : Lattice G.action) (v : LocallyFaithful P.logUnit) (u : P.U)
include D v u

theorem reflect (H : Fixer m) {x : A} (h : (true,x) ∈ H.group)
    {a : Atlas H.Q C J} (q : (H.mirror h).Uses a)
    {b : β → UnitsOf (G.field H)} (hb : Fundamental b) :
    Evaluated ((H.mirror h).spectrum Qbar q) (G.measure P H H.rot b) :=
  H.exact_mirror h q (G.peak P H H.rot D hb v u Qbar)

theorem center {a : Atlas A C J} (q : m.pivot.Uses a)
    {b : β → UnitsOf (G.field m.central)} (hb : Fundamental b) :
    Evaluated (m.pivot.spectrum Qbar q) (G.measure P m.central (fun x => (false,x)) b) :=
  fun I => (G.peak P m.central _ D hb v u Qbar I).unique (m.on_center Qbar q I)

theorem sharp {a : Atlas A C J} (q : m.pivot.Uses a)
    {b : β → UnitsOf (G.field m.central)} (hb : Fundamental b)
    (I : Finset A) (t : Fintype.card C = 1 ∨ (Fintype.card C).Prime ∨
      ∀ j, (a.splitRows I j).Nonempty → Interval (a.splitRows I j)) :
    G.measure P m.central (fun x => (false,x)) b I =
      min #I (Fintype.card J * (Fintype.card C-1) / 2 +
        min (occupied (a.splitRows I)) (Fintype.card J-1)) := by
  have e : (m.pivot.spectrum Qbar q).D = {0} :=
    m.pivot.dead_small q m.pivot.B.zero_mem
  rw [(G.center P D v u q hb).simple (by rw [e,card_singleton]) I t,
    Spectrum.cost,pairsBudget,e,card_singleton]

theorem minimum (H : Fixer m) {x : A} (h : (true,x) ∈ H.group)
    {a : Atlas H.Q C J} (q : (H.mirror h).Uses a)
    {b : β → UnitsOf (G.field H)} (hb : Fundamental b)
    (k : ℕ) (t : k ≤ Fintype.card H.Q) :
    let s := (H.mirror h).spectrum Qbar q
    IsLeast {n | ∃ I, #I = k ∧ G.measure P H H.rot b I = n}
      (worst k (Fintype.card C) #s.D (Fintype.card J) s.cost) := by
  apply (G.reflect P D v u H h q hb).worst_case _ k t
  exact ((H.mirror h).index Qbar q).elim (fun e => e.le.trans (by decide)) Eq.le

theorem dihedral [IsGalois ℚ E] [IsAddCyclic A]
    (n : ∀ x, m.τ x = -x) (H : Fixer m)
    {b : β → UnitsOf (G.field H)} (hb : Fundamental b)
    (I : Finset (G.field H →ₐ[ℚ] ℂ_[p])) :
    P.rank b I = min #I (Fintype.card β) := by
  rcases H.dihedral Qbar n with ⟨_,t,c⟩|⟨_,t,c⟩
  · exact G.full P H _ D hb v u t c I
  · exact G.full P H _ D hb v u t c I

theorem paired [IsAddCyclic A] (n : ∀ x, m.τ x = -x) (a : Atlas A C (ZMod 7))
    {b : β → UnitsOf (G.field m.trivial)} (hb : Fundamental b) :
    let R := opposed (a.fibres residues)
    G.measure P m.trivial id b R = 6 * Fintype.card A / 7 ∧
    Maximum (fun y => #(R.image (pairLabel y))) (5 * Fintype.card A / 7) := by
  intro R
  refine ⟨?_,(seven_gap a Qbar).2.1⟩
  rw [(G.peak P _ id D hb v u Qbar R).unique (m.on_whole Qbar n R)]
  exact (rotation_rank Qbar R).unique (seven_gap a Qbar).1
end Frame

end UnitRank
