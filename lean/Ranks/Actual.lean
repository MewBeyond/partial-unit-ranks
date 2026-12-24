import Ranks.UnitsDescent
import Ranks.Padic

/-! Actual embedding matrices and transfer from the algebraic comparison. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E]
  {β ι : Type*} {L : Type*} [Field L] [CharZero L] (P : Arithmetic p E)

def Arithmetic.matrix (b : β → UnitsOf L) (σ : ι → (L →ₐ[ℚ] ℂ_[p])) : Matrix ι β ℂ_[p] :=
  Matrix.of fun i j => P.log (σ i (underlying (b j)))

def Arithmetic.rank [Fintype β] (b : β → UnitsOf L) (I : Finset (L →ₐ[ℚ] ℂ_[p])) :=
  (P.matrix b fun i : I => i.val).rank

lemma Arithmetic.by_labels [Fintype β] (b : β → UnitsOf L)
    (e : ι ≃ (L →ₐ[ℚ] ℂ_[p])) (I : Finset ι) :
    P.rank b (I.map e.toEmbedding) = (P.matrix b (fun i : I => e i)).rank := by
  let w : I ≃ (I.map e.toEmbedding) := e.subtypeEquiv (by
    intro i
    exact (Finset.mem_map' e.toEmbedding).symm)
  exact (Matrix.rank_reindex w.symm (Equiv.refl β) (P.matrix b
    (fun i : I.map e.toEmbedding => i.val))).symm

namespace Frame
variable {A : Type*} [AddCommGroup A] {m : Motion A} (G : Frame m E)
  (H : Fixer m) (rep : ι → Label A) [Fintype β] (b : β → UnitsOf (G.field H))

def measure (I : Finset ι) :=
  (P.matrix b fun i : I => G.atLabel H P.emb (rep i)).rank

lemma measure_eq (I : Finset ι) : G.measure P H rep b I =
    G.action.localRank (G.liftUnit H ∘ b) rep P.logUnit I := rfl

variable [Fintype A] (D : Lattice G.action) {b} (hb : Fundamental b)
  (v : LocallyFaithful P.logUnit) (u : P.U)
include D hb v u

theorem peak (F : Type*) [Field F] [CharZero F] (I : Finset ι) :
    Maximum (H.assess F rep I) (G.measure P H rep b I) :=
  D.comparison (G.unit_basis H hb) (fun i : I => rep i) P.logUnit v (P.rational u) F

theorem full [IsGalois ℚ E] [Fintype ι] (t : H.Transversal rep) (c : H.Complete Qbar rep)
    (I : Finset (G.field H →ₐ[ℚ] ℂ_[p])) :
    P.rank b I = min #I (Fintype.card β) := by
  let e := Equiv.ofBijective _ (G.complete_labels H P.emb t)
  obtain ⟨J,rfl⟩ := e.finsetCongr.surjective I
  change P.rank b (J.map e.toEmbedding) = min #(J.map e.toEmbedding) _
  rw [P.by_labels,card_map]
  exact D.transfer_complete (G.unit_basis H hb) rep P.logUnit v (P.rational u) Qbar c J

end Frame

end UnitRank
