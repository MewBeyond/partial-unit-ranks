import Ranks.ArithmeticRows
import Ranks.SplitPlaces

/-! From arbitrary slice layouts to sets of whole places at split primes. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
  (P : Arithmetic p E) {β : Type*} [Fintype β] {A : Type*} [AddCommGroup A] [Fintype A]
  {m : Motion A} {ι : Type*} [Fintype ι]

namespace Frame

variable (G : Frame m E) (H : Fixer m) (rep : ι → Label A)

def sites (I : Finset ι) :=
  I.image (fun i => place (G.atLabel H P.emb (rep i)))

theorem at_split (s : SplitAt p (G.field H)) (t : H.Transversal rep)
    (b : β → UnitsOf (G.field H)) (I : Finset ι) :
    #(G.sites P H rep I) = #I ∧
    P.rank b (overPlaces p (G.sites P H rep I)) = G.measure P H rep b I := by
  let e := Equiv.ofBijective _ (G.complete_labels H P.emb t)
  have h : overPlaces p (G.sites P H rep I) = I.map e.toEmbedding := by
    ext y
    simp only [overPlaces,mem_filter,mem_univ,true_and,sites,mem_image,mem_map]
    exact ⟨fun ⟨i,a,l⟩ => ⟨i,a,s l⟩,fun ⟨i,a,l⟩ => ⟨i,a,congrArg place l⟩⟩
  refine ⟨card_image_of_injective _ (Function.Injective.comp s e.injective),?_⟩
  rw [h]
  exact P.by_labels b e I

variable {h n : ℕ} [NeZero h] [NeZero n] (F : Frame (factorMotion h n) E)

def sample (U : ZMod h → Finset (ZMod n)) :=
  F.sites P (factorMotion h n).central (fun x => (false,x)) ((prodAtlas (ZMod h) (ZMod n)).layout U)

theorem sample_rank (D : Lattice F.action) (v : LocallyFaithful P.logUnit) (u : P.U)
    {b : β → UnitsOf (F.field (factorMotion h n).central)} (hb : Fundamental b)
    (s : SplitAt p (F.field (factorMotion h n).central)) (o : Odd (Fintype.card (ZMod n)))
    (U : ZMod h → Finset (ZMod n)) :
    P.rank b (overPlaces p (F.sample P U)) =
      (productSystem Qbar (ZMod h) (ZMod n) o).value U := by
  rw [sample,(F.at_split P _ _ s (factorMotion h n).central_reps b _).2]
  exact (F.center P D v u (prod_uses o) hb).at_layout U

end Frame

end UnitRank
