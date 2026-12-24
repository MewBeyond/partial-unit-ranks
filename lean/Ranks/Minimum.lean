import Ranks.Selection

/-! Minimization with the global constant still present. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {α K V : Type*} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {v : α → V} {D : Submodule K V} {B T : Finset (Finset α)}

structure First (v : α → V) (D : Submodule K V) (B T : Finset (Finset α)) : Prop
    extends Optimal v D B T where
  small : ∀ S, Optimal v D B S → T ⊆ S

lemma first_exists (v : α → V) (D : Submodule K V) (B : Finset (Finset α)) :
    ∃ T, First v D B T := by
  obtain ⟨T,h,s⟩ := exists_least v D B
  exact ⟨T,h,s⟩

/-- A full least minimizer remains optimal on deleting one fixed column. -/
lemma First.delete {x : V} (t : First v (D ⊔ (K ∙ x)) B T) :
    Optimal v D B T := by
  refine ⟨t.sub,fun S hs => ?_⟩
  have cmp := t.best S hs
  by_contra! bad
  have eq : Optimal v (D ⊔ (K ∙ x)) B S := by
    refine ⟨hs,fun U u => le_trans ?_ (t.best U u)⟩
    rw [cut_line,cut_line]
    split_ifs <;> omega
  have sub := t.small S eq
  rw [cut_line,cut_line] at cmp
  by_cases h : x ∈ space v D T
  · rw [if_pos h,if_pos (space_mono sub h)] at cmp
    omega
  · rw [if_neg h] at cmp
    split at cmp <;> omega

omit [FiniteDimensional K V] in
lemma First.loss {x : V} (t : First v (D ⊔ (K ∙ x)) B T) :
    x ∉ space v D T ↔ ∃ S, Optimal v (D ⊔ (K ∙ x)) B S ∧ x ∉ space v D S := by
  refine ⟨fun h => ⟨T,t.toOptimal,h⟩,?_⟩
  rintro ⟨S,h,e⟩ hx
  exact e (space_mono (t.small _ h) hx)

lemma First.invariant (t : First v D B T) (g : α ≃ α)
    (stable : ∀ p ∈ B, p.image g ∈ B)
    (symm : ∃ L : V ≃ₗ[K] V, D.map L.toLinearMap = D ∧ ∀ a, L (v a) = v (g a)) :
    (flat T).image g = flat T := by
  obtain ⟨L,hD,hv⟩ := symm
  let act := fun p : Finset α => p.image g
  let U := T.image act
  have sub : U ⊆ B := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact stable p (t.sub hp)
  have size : #U = #T := card_image_of_injective T (Finset.image_injective g.injective)
  have flatU : flat U = (flat T).image g := by
    ext i
    simp only [mem_flat, U, act, mem_image]
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact ⟨j,⟨p,hp,hj⟩,rfl⟩
    · rintro ⟨j,⟨p,hp,hj⟩,rfl⟩
      exact ⟨_,⟨p,hp,rfl⟩,mem_image_of_mem _ hj⟩
  have e : space v D U = (space v D T).map L.toLinearMap := by
    rw [space,space,Submodule.map_sup,hD,cols_map,flatU,cols_image]
    exact congrArg (D ⊔ ·) (cols_congr fun i _ => (hv i).symm)
  have opt : Optimal v D B U := by
    refine ⟨sub,fun S h => le_trans ?_ (t.best S h)⟩
    rw [cut,cut,size,e]
    exact Nat.add_le_add_left (Submodule.finrank_map_le ..) _
  rw [← flatU,eq_of_subset_of_card_le (t.small U opt) size.le]

end UnitRank
