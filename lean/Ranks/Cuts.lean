import Ranks.Base

/-! A cut charges one for each omitted block and dimension for the retained columns. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {α K V : Type*} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V]
  {v : α → V} {D : Submodule K V} {B S T : Finset (Finset α)}

def flat (S : Finset (Finset α)) : Finset α := S.biUnion id

lemma mem_flat {i : α} : i ∈ flat S ↔ ∃ p ∈ S, i ∈ p := mem_biUnion

lemma flat_mono (h : S ⊆ T) : flat S ⊆ flat T := by
  intro i hi
  obtain ⟨p,hp,u⟩ := mem_flat.mp hi
  exact mem_flat.mpr ⟨p,h hp,u⟩

@[simp] lemma flat_empty : flat (∅ : Finset (Finset α)) = ∅ := by simp [flat]

lemma flat_insert (p : Finset α) (T : Finset (Finset α)) :
    flat (insert p T) = p ∪ flat T := by
  ext i
  simp [mem_flat]

lemma flat_union (S T : Finset (Finset α)) :
    flat (S ∪ T) = flat S ∪ flat T := by
  ext i
  simp only [mem_union,mem_flat]
  grind

def space (v : α → V) (D : Submodule K V) (T : Finset (Finset α)) : Submodule K V :=
  D ⊔ cols K v (flat T)

lemma space_mono (h : S ⊆ T) : space v D S ≤ space v D T :=
  sup_le_sup_left (cols_mono (flat_mono h)) D

@[simp] lemma space_empty : space v D ∅ = D := by simp [space]

lemma space_union : space v D (S ∪ T) = space v D S ⊔ space v D T := by
  simp only [space,flat_union,cols_union]
  rw [sup_sup_sup_comm D _ D, sup_idem]

lemma space_insert {p : Finset α} : space v D (insert p T) = space v D T ⊔ cols K v p := by
  rw [space,space,flat_insert,cols_union,sup_assoc,sup_comm (cols K v p)]

def cut (v : α → V) (D : Submodule K V) (B T : Finset (Finset α)) : ℕ :=
  (#B - #T) + finrank K (space v D T)

lemma cut_submod [FiniteDimensional K V] (a : S ⊆ B) (b : T ⊆ B) :
    cut v D B (S ∪ T) + cut v D B (S ∩ T) ≤ cut v D B S + cut v D B T := by
  have h : space v D (S ∩ T) ≤ space v D S ⊓ space v D T :=
    le_inf (space_mono inter_subset_left) (space_mono inter_subset_right)
  have h₁ := Submodule.finrank_mono h
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (space v D S) (space v D T)
  have h₃ := card_le_card (union_subset a b)
  have h₄ := card_le_card a
  have h₅ := card_le_card b
  have h₆ := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  have h₇ := card_union_add_card_inter S T
  unfold cut
  rw [space_union]
  omega

structure Optimal (v : α → V) (D : Submodule K V) (B T : Finset (Finset α)) : Prop where
  sub : T ⊆ B
  best : ∀ S ⊆ B, cut v D B T ≤ cut v D B S

lemma exists_optimal (v : α → V) (D : Submodule K V) (B : Finset (Finset α)) :
    ∃ T, Optimal v D B T := by
  obtain ⟨T,t,h⟩ := exists_min_image B.powerset (cut v D B) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  exact ⟨T,mem_powerset.mp t,fun S hs => h S (mem_powerset.mpr hs)⟩

lemma Optimal.inter [FiniteDimensional K V] (a : Optimal v D B S) (b : Optimal v D B T) :
    Optimal v D B (S ∩ T) := by
  refine ⟨Subset.trans inter_subset_left a.sub,fun U u => ?_⟩
  have h := cut_submod (v := v) (D := D) a.sub b.sub
  have c := a.best _ (union_subset a.sub b.sub)
  have d := b.best U u
  omega

lemma exists_least [FiniteDimensional K V] (v : α → V) (D : Submodule K V) (B : Finset (Finset α)) :
    ∃ T, Optimal v D B T ∧ ∀ S, Optimal v D B S → T ⊆ S := by
  let L := B.powerset.filter (Optimal v D B)
  have eq (S) : S ∈ L ↔ Optimal v D B S :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩
  obtain ⟨U,u⟩ := exists_optimal v D B
  obtain ⟨T,t,h⟩ := exists_min_image L card ⟨U,(eq _).mpr u⟩
  have ht := (eq _).mp t
  refine ⟨T,ht,fun S s => ?_⟩
  have he : T ∩ S = T := eq_of_subset_of_card_le inter_subset_left
    (h _ ((eq _).mpr (ht.inter s)))
  exact he ▸ (inter_subset_right : T ∩ S ⊆ S)

end UnitRank
