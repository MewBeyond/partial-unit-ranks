import Ranks.Transfer

/-! Two successive basis selections produce a square witness for the rank. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K F R ι β : Type*} [Field K] [Field F] [CommRing R]
  [Fintype ι] [Fintype β]

omit [Fintype ι] in
lemma choose_independent {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {v : ι → V} {n : ℕ} (e : finrank K (span K (Set.range v)) = n) :
    ∃ f : Fin n → ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨κ,b,_,p,q⟩ := exists_linearIndependent' K v
  letI := @Fintype.ofFinite κ q.finite
  let g := (Fintype.equivFinOfCardEq (show Fintype.card κ = n by
    rw [← finrank_span_eq_card q,p,e])).symm
  exact ⟨b ∘ g,q.comp g g.injective⟩

lemma witness (M : Matrix ι β K) :
    ∃ (f : Fin M.rank → ι) (g : Fin M.rank → β), LinearIndependent K (M.submatrix f g).row := by
  obtain ⟨f,h⟩ := choose_independent M.rank_eq_finrank_span_row.symm
  let P := M.submatrix f id
  have z : P.rank = M.rank := by
    rw [P.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card h).trans (Fintype.card_fin _)
  obtain ⟨g,t⟩ := choose_independent (P.rank_eq_finrank_span_cols.symm.trans z)
  refine ⟨f,g,?_⟩
  rw [Matrix.linearIndependent_rows_iff_isUnit,← Matrix.linearIndependent_cols_iff_isUnit]
  exact t

lemma witness_bound (M : Matrix ι β K) {n : ℕ} (f : Fin n → ι) (g : Fin n → β)
    (h : LinearIndependent K (M.submatrix f g).row) : n ≤ M.rank := by
  have a : LinearIndependent K (M.row ∘ f) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K g) h
  rw [M.rank_eq_finrank_span_row]
  have k := Submodule.finrank_mono (span_mono (R := K) (Set.range_comp_subset_range f M.row))
  rw [finrank_span_eq_card a,Fintype.card_fin] at k
  exact k

lemma rank_specialize (M : Matrix ι β R) (e : R →+* F) (l : R →+* K)
    (h : ∀ x, l x = 0 → e x = 0) : (M.map e).rank ≤ (M.map l).rank := by
  obtain ⟨f,g,u⟩ := witness (M.map e)
  exact witness_bound _ f g (transfer_minor e l h (M.submatrix f g) u)

lemma scalar_rank (M : Matrix ι β F) (l : F →+* K) : (M.map l).rank = M.rank := by
  have a := rank_specialize M (RingHom.id F) l
    (fun _ h => l.injective (h.trans (map_zero l).symm))
  have b := rank_specialize M l (RingHom.id F)
    (fun x h => by change x = (0 : F) at h;rw [h,map_zero])
  exact le_antisymm b a

end UnitRank
