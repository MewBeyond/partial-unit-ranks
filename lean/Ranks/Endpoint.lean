import Ranks.Cuts

/-! The union of tight sets gives a simultaneous choice. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {α K V : Type*} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {v : α → V} {D : Submodule K V} {B S T : Finset (Finset α)}

lemma Optimal.union (a : Optimal v D B S) (b : Optimal v D B T) :
    Optimal v D B (S ∪ T) := by
  refine ⟨union_subset a.sub b.sub,fun U u => ?_⟩
  have h := cut_submod (v := v) (D := D) a.sub b.sub
  have c := a.best (S ∩ T) (Subset.trans inter_subset_left a.sub)
  have d := b.best U u
  omega

lemma exists_greatest (v : α → V) (D : Submodule K V) (B : Finset (Finset α)) :
    ∃ T, Optimal v D B T ∧ ∀ S, Optimal v D B S → S ⊆ T := by
  let L := B.powerset.filter (Optimal v D B)
  have eq (S) : S ∈ L ↔ Optimal v D B S :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩
  obtain ⟨U,u⟩ := exists_optimal v D B
  obtain ⟨T,t,h⟩ := exists_max_image L card ⟨U,(eq _).mpr u⟩
  have ht := (eq _).mp t
  refine ⟨T,ht,fun S s => ?_⟩
  have he : S ∪ T = T := eq_of_subset_of_card_le subset_union_right
    (h _ ((eq _).mpr (s.union ht))) |>.symm
  exact he ▸ (subset_union_left : S ⊆ S ∪ T)

lemma cut_line (x : V) :
    cut v (D ⊔ (K ∙ x)) B S =
      cut v D B S + if x ∈ space v D S then 0 else 1 := by
  have e : space v (D ⊔ (K ∙ x)) S = space v D S ⊔ (K ∙ x) := by
    rw [space,space,sup_assoc,sup_assoc,sup_comm (K ∙ x)]
  rw [cut,cut,e,dim_sup_line,add_assoc]

/-- A single choice preserving all the residual cut inequalities. -/
lemma pick_endpoint {p : Finset α} (hp : p ∉ B) (ne : p.Nonempty) {r : ℕ}
    (ok : ∀ S ⊆ insert p B, r ≤ cut v D (insert p B) S) :
    ∃ a ∈ p, ∀ S ⊆ B, r ≤ cut v (D ⊔ (K ∙ v a)) B S := by
  obtain ⟨T,t,g⟩ := exists_greatest v D B
  by_cases all : r ≤ cut v D B T
  · obtain ⟨a,ha⟩ := ne
    refine ⟨a,ha,fun S h => ?_⟩
    rw [cut_line]
    exact (all.trans (t.best S h)).trans (Nat.le_add_right ..)
  have hpt : p ∉ T := fun h => hp (t.sub h)
  have stuck := ok (insert p T) (insert_subset_insert p t.sub)
  rw [cut,card_insert_of_notMem hp,card_insert_of_notMem hpt,space_insert] at stuck
  have escape : ¬cols K v p ≤ space v D T := by
    intro h
    rw [sup_eq_left.mpr h] at stuck
    unfold cut at all
    omega
  rw [cols_le] at escape
  push Not at escape
  obtain ⟨a,ha,an⟩ := escape
  refine ⟨a,ha,fun S h => ?_⟩
  rw [cut_line]
  by_cases hi : r ≤ cut v D B S
  · exact hi.trans (Nat.le_add_right ..)
  have up := ok S (Subset.trans h (subset_insert ..))
  have tt := ok T (Subset.trans t.sub (subset_insert ..))
  unfold cut at up tt
  rw [card_insert_of_notMem hp] at up tt
  have ht := card_le_card t.sub
  have hs := card_le_card h
  have eq : cut v D B S = cut v D B T := by
    unfold cut at hi all ⊢
    omega
  have sub := g S ⟨h,fun U u => eq ▸ t.best U u⟩
  rw [if_neg (show v a ∉ space v D S from fun h' => an (space_mono sub h'))]
  unfold cut
  omega

end UnitRank
