import Ranks.Selection

/-! Two-element orbits, including those within a single restriction fiber. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

def pairOf (σ : α → α) (i : α) : Finset α := {i, σ i}

variable [Fintype α]

def pairs (σ : α → α) : Finset (Finset α) :=
  (univ.filter fun i => σ i ≠ i).image (pairOf σ)

variable {σ : α → α} {T : Finset (Finset α)} {p : Finset α} {i : α}

lemma mem_pairs : p ∈ pairs σ ↔ ∃ i, σ i ≠ i ∧ pairOf σ i = p := by
  simp [pairs]

omit [Fintype α] in
lemma pair_flip (h : Function.Involutive σ) (i : α) :
    pairOf σ (σ i) = pairOf σ i := by simp only [pairOf,h i,pair_comm]

lemma pair_unique (h : Function.Involutive σ) (hp : p ∈ pairs σ) (hi : i ∈ p) :
    σ i ≠ i ∧ pairOf σ i = p := by
  obtain ⟨j,ne,rfl⟩ := mem_pairs.mp hp
  rcases mem_insert.mp hi with rfl | hs
  · exact ⟨ne,rfl⟩
  · obtain rfl := mem_singleton.mp hs
    exact ⟨by rw [h j];exact Ne.symm ne,pair_flip h j⟩

lemma pairs_separate (h : Function.Involutive σ) : Separate (pairs σ) := by
  constructor
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_pairs.mp hp
    exact ⟨i,mem_insert_self ..⟩
  · exact fun p hp q hq i x y => (pair_unique h hp x).2.symm.trans (pair_unique h hq y).2

lemma flat_pairs (h : Function.Involutive σ) : i ∈ flat (pairs σ) ↔ σ i ≠ i := by
  constructor
  · intro hi
    obtain ⟨p,hp,x⟩ := mem_flat.mp hi
    exact (pair_unique h hp x).1
  · exact fun u => mem_flat.mpr ⟨pairOf σ i,mem_pairs.mpr ⟨i,u,rfl⟩,mem_insert_self ..⟩

lemma flat_stable (h : Function.Involutive σ) (s : T ⊆ pairs σ) (hi : i ∈ flat T) :
    σ i ∈ flat T := by
  obtain ⟨p,hp,x⟩ := mem_flat.mp hi
  exact mem_flat.mpr ⟨p,hp,by rw [← (pair_unique h (s hp) x).2];simp [pairOf]⟩

lemma twice (h : Function.Involutive σ) (s : T ⊆ pairs σ) :
    #(flat T) = #T * 2 := by
  have dis : T.toSet.PairwiseDisjoint id := by
    intro p hp q hq ne
    exact disjoint_left.mpr fun i u v => ne ((pairs_separate h).2 _ (s hp) _ (s hq) i u v)
  rw [flat,card_biUnion dis]
  trans ∑ _p ∈ T, 2
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨i,ne,rfl⟩ := mem_pairs.mp (s hp)
    simp [pairOf,Ne.symm ne]
  · simp

/-- Restrict the two-element orbits to a stable subset of the moving set. -/
lemma pair_cut {L : Finset α}
    (moves : ∀ i ∈ L, σ i ≠ i) (stable : ∀ i ∈ L, σ i ∈ L) :
    ∃ T ⊆ pairs σ, flat T = L := by
  let T := L.image (pairOf σ)
  have sub : T ⊆ pairs σ := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_pairs.mpr ⟨i,moves i hi,rfl⟩
  refine ⟨T,sub,?_⟩
  ext x
  rw [mem_flat]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rcases mem_insert.mp hx with h | h
    · exact h.symm ▸ hi
    · exact (mem_singleton.mp h).symm ▸ stable _ hi
  · intro hx
    exact ⟨pairOf σ x,mem_image_of_mem _ hx,mem_insert_self ..⟩

end UnitRank
