import Ranks.Observed

/-! Identifying the generic subspace of reflected unit vectors with the disjoint-pair optimization. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]

  (a : Atlas A C J) (S : J → Finset C) (q : Reflection A) (L : Test K A)
  [Fintype A] [CharZero K] [Rooted K]

namespace Reflection

def assembled (X : Ch K A → K) :=
  picked (a.col S) (cols K (a.col S) (a.fixed K)) (pairs q.swapChar) X

lemma observable (b : q.Uses a) :
    (q.plus K).map (a.observe S L) ≤ q.assembled a S (q.weighted L) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply q.plus_span
  intro χ ne
  change a.observe S L (q.sym K χ) ∈ q.assembled a S (q.weighted L)
  by_cases h : q.swapChar χ = χ
  · by_cases g : χ q.shift = 1
    · have m : χ ∈ a.fixed K := by
        rw [Atlas.fixed,mem_erase,a.mem_lifts,mem_singleton,q.survives b]
        exact ⟨ne,h,g⟩
      have t : (χ : A → K) ∈ q.plus K := q.keep a b m
      rw [sym,LinearMap.add_apply,LinearMap.id_apply,(q.plus_iff.mp t).2,map_add,
        a.observe_char]
      exact Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.smul_mem _ _ (col_mem m))
        (Submodule.smul_mem _ _ (col_mem m)))
    · rw [q.sign_cancel h g,map_zero]
      exact zero_mem _
  · apply Submodule.mem_sup_right
    apply descaled (q.weight_ne χ)
    rw [← q.pair_image a S L h]
    exact col_mem (mem_pairs.mpr ⟨χ,h,rfl⟩)

omit [Rooted K] in
lemma realizes (b : q.Uses a) (X : Ch K A → K) (t : ∀ χ : Ch K A,
    L χ = if q.swapChar χ = χ then 1 else (q.weight χ)⁻¹ * X χ) :
    q.assembled a S X ≤ (q.plus K).map (a.observe S L) := by
  apply cols_sup_le.mpr
  constructor
  · refine cols_le.mpr fun χ m => ?_
    have y : q.swapChar χ = χ := ((q.survives b χ).mp
      (mem_singleton.mp (a.mem_lifts.mp (mem_erase.mp m).2))).1
    have e := Submodule.mem_map_of_mem (q.keep a b m) (f := (a.observe S L))
    rwa [a.observe_char,t,if_pos y,one_smul] at e
  · intro p hp
    obtain ⟨χ,h,rfl⟩ := mem_pairs.mp hp
    have j : mixture (a.col S) X (pairOf q.swapChar χ) =
        mixture (a.col S) (q.weighted L) (pairOf q.swapChar χ) := by
      apply mixture_congr
      intro η u
      rw [weighted,t,if_neg (pair_unique q.swap_sq hp u).1,mul_inv_cancel_left₀ (q.weight_ne η)]
    rw [j]
    exact q.pair_mem a S L h

theorem mirror_max [Fintype C] [Fintype J] (b : q.Uses a) :
    Maximum (fun Y : Test K A => finrank K ((q.plus K).map (a.observe S Y)))
      ((q.spectrum K b).value S) := by
  have m : Maximum (fun X : Ch K A → K => finrank K (q.assembled a S X)) ((q.spectrum K b).value S) :=
    (q.spectrum K b).evaluate S
  have h (Y : Test K A) : finrank K ((q.plus K).map (a.observe S Y)) ≤
      (q.spectrum K b).value S :=
    (Submodule.finrank_mono (q.observable a S Y b)).trans (m.1 _)
  obtain ⟨X,e⟩ := m.2
  obtain ⟨Y,he⟩ := functional (fun χ => if q.swapChar χ = χ then 1 else (q.weight χ)⁻¹ * X χ)
  exact ⟨h,Y,le_antisymm (h Y) (e.symm.le.trans (Submodule.finrank_mono
    (q.realizes a S Y b X he)))⟩

end Reflection

end UnitRank
