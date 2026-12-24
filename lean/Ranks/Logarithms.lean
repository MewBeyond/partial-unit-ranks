import Ranks.Pencil

/-! The generic comparison for unit logarithms obtained from scalar independence. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A U : Type*} [AddCommGroup A] [AddCommGroup U] {m : Motion A}
  [Fintype A] {t : Transport m U} (D : Lattice t)
  {K : Type*} [Field K] [CharZero K]
  {ι β : Type*} [Fintype β] {H : Fixer m} {b : β → U} (r : t.UnitBasis H b)
  (rows : ι → Label A)

/-- Finite-family implication over the rationals. In the arithmetic
application this is deduced by restricting scalars from the pinned unit case. -/
def Independence (log : U →+ K) : Prop :=
  ∀ n : ℕ, ∀ u : Fin n → U, LinearIndependent ℚ (log ∘ u) → AlgebraicIndependent ℚ (log ∘ u)

lemma anchors (log : U →+ K) (v : LocallyFaithful log) (l : Independence log) :
    AlgebraicIndependent ℚ (fun i => log (D.anchor i)) := by
  let e := Fintype.equivFin (Axis A)
  have t := l _ (D.anchor ∘ e.symm) ((D.anchored_logs log v).comp e.symm e.symm.injective)
  simpa only [Function.comp_def,Equiv.symm_apply_apply] using t.comp e e.injective

def Transport.localRank (t : Transport m U) (b : β → U) (rep : ι → Label A)
    (log : U →+ K) (I : Finset ι) :=
  (t.logTable b (fun i : I => rep i) log).rank

namespace Lattice
include D r

theorem comparison [Fintype ι] (log : U →+ K) (v : LocallyFaithful log)
    (l : Independence log) (F : Type*) [Field F] [CharZero F] :
    Maximum (seen m.τ (H.fixedSpace F) rows) (t.logTable b rows log).rank := by
  have p := rank_peak (D.pencil b rows) (anchors D log v l) F
  rw [D.actual] at p
  obtain ⟨y,e⟩ := p.2
  refine ⟨fun L => ?_,linearForm y,?_⟩
  · rw [D.seen_pencil r rows L]
    exact p.1 _
  · rwa [← D.pencil_seen r]

theorem equality (I : Finset ι) (log : U →+ K) (v : LocallyFaithful log)
    (l : Independence log) (F : Type*) [Field F] [CharZero F] {u : ℕ}
    (rank : Maximum (H.assess F rows I) u) : t.localRank b rows log I = u :=
  (D.comparison r (fun i : I => rows i) log v l F).unique rank

theorem transfer_complete (log : U →+ K) (v : LocallyFaithful log) (l : Independence log)
    (F : Type*) [Field F] [CharZero F] (g : H.Complete F rows) (I : Finset ι) :
    t.localRank b rows log I = min #I (Fintype.card β) := by
  rw [D.equality r rows I log v l F (g I),D.dimension r]

end Lattice

end UnitRank
