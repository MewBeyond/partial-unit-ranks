import Ranks.Augment

/-! Character ranks on arbitrary restrictions, full slices and proper slices. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A K : Type*} [AddCommGroup A] [Field K]

variable (s : Finset A) (W : Finset (Ch K A))

lemma piece_rows : pieceRank s W ≤ #s := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    (cols K (four s) W).finrank_le

lemma piece_width : pieceRank s W ≤ #W := cols_dim ..

lemma nonempty_rank :
    pieceRank s ({0} : Finset (Ch K A)) = if s.Nonempty then 1 else 0 := by
  rw [pieceRank,cols_single]
  have e : four s (0 : Ch K A) = (1 : s → K) := rfl
  rw [e]
  split
  · rename_i h
    obtain ⟨i,m⟩ := h
    exact finrank_span_singleton (fun w => one_ne_zero (congrFun w (⟨i,m⟩ : s)))
  · rename_i h
    have z : (1 : s → K) = 0 := funext fun i => (h ⟨i,i.property⟩).elim
    simp [z]

lemma free_empty {s : Finset A} (ne : s.Nonempty) :
    exposed s (∅ : Finset (Ch K A)) := by
  obtain ⟨x,hx⟩ := ne
  unfold exposed
  rw [cols_empty,Submodule.mem_bot]
  exact fun e => one_ne_zero (congrFun e (⟨x,hx⟩ : s))

variable [Fintype A]

lemma full_rows : pieceRank (univ : Finset A) W = #W := by
  apply cols_indep
  let ev : (↥(univ : Finset A) → K) →ₗ[K] (A → K) :=
    LinearMap.funLeft K K (fun x : A => (⟨x,mem_univ x⟩ : ↥(univ : Finset A)))
  exact LinearIndependent.of_comp ev
    ((char_indep K A).comp (fun i : W => (i : Ch K A)) Subtype.val_injective)

variable [Rooted K]

lemma four_span (K : Type*) [Field K] [Rooted K] :
    span K (Set.range (four (K := K) s)) = ⊤ := by
  let P := span K (Set.range (four (K := K) s))
  let L : (A → K) →ₗ[K] (s → K) := LinearMap.funLeft K K Subtype.val
  have e : P.comap L = ⊤ := char_expand fun χ => subset_span ⟨χ,rfl⟩
  apply top_unique
  intro y _
  let f := Function.extend (@Subtype.val _ (fun x => x ∈ s)) y 0
  have m : L f ∈ P := show f ∈ P.comap L by rw [e];trivial
  have eq : L f = y := funext fun i => Subtype.val_injective.extend_apply _ _ i
  exact eq ▸ m

lemma all_freq (K : Type*) [Field K] [Rooted K] :
    pieceRank s (univ : Finset (Ch K A)) = #s := by
  rw [pieceRank,cols,coe_univ,Set.image_univ,four_span,finrank_top,Module.finrank_pi,
    Fintype.card_coe]

lemma span_proper (K : Type*) [Field K] [Rooted K] [CharZero K]
    (h : #s < Fintype.card A) : ¬exposed s ((univ : Finset (Ch K A)).erase 0) := by
  classical
  obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card (by rwa [card_univ] : #s < #(univ : Finset A))
  let P := cols K (four s) (univ.erase (0 : Ch K A))
  let L : (A → K) →ₗ[K] (s → K) := LinearMap.funLeft K K Subtype.val
  let v := fun x => 1 - (Pi.single i (Fintype.card A : K) : A → K) x
  have hm : L v ∈ P := by
    change v ∈ P.comap L
    refine zero_sum_span (fun χ hχ => ?_) (by simp [v,sum_sub_distrib])
    exact col_mem (v := four s) (mem_erase.mpr ⟨hχ,mem_univ _⟩)
  have e : L v = 1 := by
    ext x
    change v x = 1
    simp [v,show x.val ≠ i from fun t => hi.2 (t ▸ x.property)]
  exact fun o => o (e ▸ hm)

end UnitRank
