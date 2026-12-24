import Ranks.Separability
import Ranks.Actual

/-! Closure and pro-p dimensions from the rationalized ray sequence. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {E L : Type*} [Field E] [NumberField E] [Field L] [CharZero L]
  {ι β : Type*} [Fintype ι] [Fintype β] (P : Arithmetic p E) (σ : ι → (L →ₐ[ℚ] ℂ_[p]))
  (V Z X : Type*) [CommRing V] [Algebra ℚ_[p] V]
  [AddCommGroup Z] [Module ℚ_[p] Z] [AddCommGroup X] [Module ℚ_[p] X]

/-- Data for a union of whole places. V is the product of completions,
Z the rationalized unit closure and X the rationalized Galois group.
The exact sequence and log compatibility refer to all units. -/
structure LocalData where
  coord : Basis ι ℚ_[p] V
  diagonal : L →+* V
  project : ι → (V →ₐ[ℚ_[p]] ℂ_[p])
  extend : ∀ i x, project i (diagonal x) = σ i x
  logs : UnitsOf L →+ V
  compatible : ∀ i x, project i (logs x) = P.log (σ i (underlying x))
  incl : Z →ₗ[ℚ_[p]] V
  artin : V →ₗ[ℚ_[p]] X
  inject : Function.Injective incl
  onto : Function.Surjective artin
  exactness : LinearMap.range incl = LinearMap.ker artin
  closure : LinearMap.range incl = span ℚ_[p] (Set.range logs)

variable {V Z X P σ}
namespace LocalData
variable (R : LocalData P σ V Z X) {b : β → UnitsOf L}

omit [Fintype ι] in
lemma project_inj (h : Function.Injective σ) : Function.Injective R.project := by
  intro i j e
  apply h
  ext x
  rw [← R.extend,← R.extend,e]

omit [Fintype ι] in
lemma log_span (f : Fundamental b) :
    span ℚ_[p] (Set.range (R.logs ∘ b)) = LinearMap.range R.incl := by
  rw [R.closure]
  apply le_antisymm (span_mono (Set.range_comp_subset_range _ _))
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  obtain ⟨c,l⟩ := f.spans u
  have e := tors_killed ℚ_[p] R.logs l
  rw [map_sub,sub_eq_zero,map_sum] at e
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℚ_[p]]
  exact Submodule.smul_mem _ _ (subset_span ⟨j,rfl⟩)

include R in
theorem place_dimensions (h : Function.Injective σ) (f : Fundamental b) :
    (P.matrix b σ).rank = finrank ℚ_[p] Z ∧
    Fintype.card ι - (P.matrix b σ).rank = finrank ℚ_[p] X := by
  haveI := FiniteDimensional.of_fintype_basis R.coord
  have a : P.matrix b σ = Matrix.of fun i j => R.project i ((R.logs ∘ b) j) := by
    ext i j
    exact (R.compatible i (b j)).symm
  rw [a,split_rank R.coord R.project (R.project_inj h),R.log_span f]
  refine ⟨LinearMap.finrank_range_of_inj R.inject,?_⟩
  have z := R.artin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr R.onto,finrank_top,← R.exactness,finrank_eq_card_basis R.coord] at z
  omega

end LocalData

end UnitRank
