import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Column spaces on finite sets. All dimensions are over the coefficient field. -/
noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {α β K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def cols (K : Type*) [Field K] [Module K V] (v : α → V) (s : Finset α) : Submodule K V :=
  span K (v '' (s : Set α))

variable {v : α → V} {s t : Finset α} {a : α} {P Q : Submodule K V}

lemma cols_le : cols K v s ≤ P ↔ ∀ i ∈ s, v i ∈ P := by
  rw [cols,span_le]
  exact ⟨fun h i hi => h ⟨i,hi,rfl⟩,fun h _ ⟨i,hi,eq⟩ => eq ▸ h i hi⟩

lemma col_mem (h : a ∈ s) : v a ∈ cols K v s :=
  cols_le.mp le_rfl a h

lemma cols_mono (h : s ⊆ t) : cols K v s ≤ cols K v t :=
  cols_le.mpr fun _ u => col_mem (h u)

@[simp] lemma cols_empty : cols K v ∅ = ⊥ := by simp [cols]

lemma cols_insert [DecidableEq α] (i : α) (s : Finset α) :
    cols K v (insert i s) = (K ∙ v i) ⊔ cols K v s := by
  simp only [cols, coe_insert, Set.image_insert_eq, span_insert]

lemma cols_union [DecidableEq α] (s t : Finset α) :
    cols K v (s ∪ t) = cols K v s ⊔ cols K v t := by
  simp only [cols, coe_union, Set.image_union, span_union]

lemma cols_single (i : α) : cols K v {i} = K ∙ v i := by simp [cols]

lemma cols_image [DecidableEq α] (e : β → α) (u : Finset β) :
    cols K v (u.image e) = cols K (v ∘ e) u := by
  simp only [cols, coe_image, Set.image_image,Function.comp_def]

lemma cols_map (e : V →ₗ[K] W) : (cols K v s).map e = cols K (e ∘ v) s := by
  rw [cols,cols,Submodule.map_span,Set.image_image]
  rfl

lemma cols_congr {w : α → V} (h : ∀ i ∈ s, v i = w i) : cols K v s = cols K w s := by
  unfold cols
  rw [Set.image_congr (show Set.EqOn v w s from h)]

lemma cols_sup_le : P ⊔ cols K v s ≤ Q ↔ P ≤ Q ∧ ∀ i ∈ s, v i ∈ Q := by
  rw [sup_le_iff,cols_le]

lemma cols_dim (K : Type*) [Field K] [Module K V] (v : α → V) (s : Finset α) :
    finrank K (cols K v s) ≤ #s := by
  classical
  rw [cols,← coe_image]
  simpa using (finrank_span_le_card (R := K) (↑(s.image v) : Set V)).trans
    (by simpa using card_image_le (s := s) (f := v) : (↑(s.image v) : Set V).toFinset.card ≤ #s)

lemma dim_sup [FiniteDimensional K V] (P Q : Submodule K V) :
    finrank K (P ⊔ Q : Submodule K V) ≤ finrank K P + finrank K Q :=
  Submodule.finrank_add_le_finrank_add_finrank P Q

lemma dim_sup_line [FiniteDimensional K V] (P : Submodule K V) (x : V) :
    finrank K (P ⊔ K ∙ x : Submodule K V) =
      finrank K P + if x ∈ P then 0 else 1 := by
  by_cases h : x ∈ P
  · rw [if_pos h, sup_eq_left.mpr ((span_singleton_le_iff_mem _ _).mpr h),Nat.add_zero]
  have hn : x ≠ 0 := by rintro rfl; exact h (P.zero_mem)
  have hl : P < P ⊔ K ∙ x :=
    lt_of_le_of_ne le_sup_left fun e => h ((span_singleton_le_iff_mem _ _).mp (sup_eq_left.mp e.symm))
  have hu := dim_sup P (K ∙ x)
  rw [finrank_span_singleton hn] at hu
  rw [if_neg h]
  exact le_antisymm hu (Submodule.finrank_lt_finrank_of_lt hl)

end UnitRank
