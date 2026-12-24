import Ranks.Endpoint

/-! Selecting one linear combination in each disjoint block. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {α K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {v : α → V} {D : Submodule K V} {B T : Finset (Finset α)}


def mixture (v : α → V) (x : α → K) (p : Finset α) : V :=
  ∑ a ∈ p, x a • v a

def picked (v : α → V) (D : Submodule K V) (B : Finset (Finset α)) (x : α → K) :=
  D ⊔ cols K (mixture v x) B

def Separate (B : Finset (Finset α)) : Prop :=
  (∀ p ∈ B, p.Nonempty) ∧ ∀ p ∈ B, ∀ q ∈ B, ∀ a ∈ p, a ∈ q → p = q

lemma mixture_congr {p : Finset α} {x y : α → K} (h : ∀ a ∈ p, x a = y a) :
    mixture v x p = mixture v y p :=
  sum_congr rfl fun i hi => by rw [h i hi]

variable [DecidableEq α] [FiniteDimensional K V]

lemma picked_le (x : α → K) (ht : T ⊆ B) :
    finrank K (picked v D B x) ≤ cut v D B T := by
  let P := cols K (mixture v x) (B \ T)
  have inc : picked v D B x ≤ space v D T ⊔ P := by
    refine cols_sup_le.mpr ⟨le_sup_left.trans le_sup_left,fun p hp => ?_⟩
    by_cases h : p ∈ T
    · apply Submodule.mem_sup_left
      apply Submodule.mem_sup_right
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (col_mem (mem_flat.mpr ⟨p,h,ha⟩))
    · exact Submodule.mem_sup_right (col_mem (mem_sdiff.mpr ⟨hp,h⟩))
  have bound : finrank K P ≤ #(B \ T) := cols_dim ..
  rw [card_sdiff_of_subset ht] at bound
  unfold cut
  exact (Submodule.finrank_mono inc).trans ((dim_sup ..).trans
    ((Nat.add_le_add_left bound _).trans (Nat.add_comm _ _).le))

lemma pick_lower (B : Finset (Finset α)) (sep : Separate B) {r : ℕ}
    (ok : ∀ S ⊆ B, r ≤ cut v D B S) :
    ∃ x : α → K, r ≤ finrank K (picked v D B x) := by
  induction B using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨0,?_⟩
    have z := ok ∅ (by simp)
    rw [cut,space_empty,Nat.sub_self,Nat.zero_add] at z
    rw [picked,cols_empty,sup_bot_eq]
    exact z
  | @insert p B hp ih =>
    have sub := subset_insert p B
    obtain ⟨a,ha,h⟩ := pick_endpoint hp (sep.1 p (mem_insert_self ..)) ok
    have sb : Separate B :=
      ⟨fun q hq => sep.1 _ (sub hq),
       fun q hq t ht => sep.2 _ (sub hq) _ (sub ht)⟩
    obtain ⟨x,hx⟩ := ih sb h
    let y : α → K := fun i => if i ∈ p then (if i = a then 1 else 0) else x i
    have onp : mixture v y p = v a := by
      rw [mixture,sum_eq_single_of_mem a ha]
      · simp [y,ha]
      · intro i hi ne
        simp [y,hi,ne]
    have eq : cols K (mixture v y) B = cols K (mixture v x) B := by
      refine cols_congr fun q hq => mixture_congr fun i hi => if_neg ?_
      exact fun t => hp ((sep.2 p (mem_insert_self ..) q (sub hq) i t hi).symm ▸ hq)
    refine ⟨y,?_⟩
    unfold picked at hx ⊢
    rw [cols_insert,onp,eq,← sup_assoc]
    exact hx

/-- Exact linear selection, allowing independent coefficient variables on disjoint blocks. -/
theorem selection (sep : Separate B) (best : Optimal v D B T) :
    (∀ x : α → K, finrank K (picked v D B x) ≤ cut v D B T) ∧
    ∃ x : α → K, finrank K (picked v D B x) = cut v D B T := by
  obtain ⟨x,h⟩ := pick_lower B sep best.best
  exact ⟨fun y => picked_le y best.sub,x,le_antisymm (picked_le x best.sub) h⟩

end UnitRank
