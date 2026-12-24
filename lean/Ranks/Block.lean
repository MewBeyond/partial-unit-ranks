import Ranks.Minors
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Rank of a block triangular restriction and geometric progressions. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {ι K V H : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup H] [Module K H] [FiniteDimensional K V]

lemma projected_ker (P : Submodule K V) (f : V →ₗ[K] H) :
    finrank K (P.map f) + finrank K (P ⊓ LinearMap.ker f : Submodule K V) =
      finrank K P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  rw [LinearMap.ker_comp] at h
  rw [← Submodule.finrank_map_subtype_eq P (LinearMap.ker f |>.comap P.subtype)] at h
  rwa [Submodule.map_comap_eq,Submodule.range_subtype] at h

lemma diagonal_block [FiniteDimensional K H] (v : ι → V) (R S T : Finset ι) (h : S ⊆ R) (g : T ⊆ R)
    (f : V →ₗ[K] H) (small : LinearIndependent K (fun i : S => f (v i)))
    (big : LinearIndependent K (fun i : T => v i)) (zero : ∀ i ∈ T, f (v i) = 0) :
    #S + #T ≤ finrank K (cols K v R) := by
  rw [← projected_ker (cols K v R) f,cols_map]
  have z : cols K v T ≤ LinearMap.ker f :=
    cols_le.mpr fun i hi => LinearMap.mem_ker.mpr (zero i hi)
  have x := Submodule.finrank_mono (cols_mono (K := K) (v := f ∘ v) h)
  have y := Submodule.finrank_mono (le_inf (cols_mono g) z)
  rw [cols_indep (v := f ∘ v) small] at x
  rw [cols_indep (v := v) big] at y
  exact Nat.add_le_add x y

omit [FiniteDimensional K V] in
lemma shifted_powers {n : ℕ} [Fintype ι] (card : Fintype.card ι = n)
    {y : ι → K} (inj : Function.Injective y) (ne : ∀ i, y i ≠ 0) (r : ℕ) :
    LinearIndependent K fun i => (fun j : Fin n => y i ^ (r+j.val)) := by
  let e := Fintype.equivFinOfCardEq card
  have h := (power_rows (y ∘ e.symm) (inj.comp e.symm.injective)
    (fun i => y (e.symm i) ^ r) fun i => pow_ne_zero r (ne _)).comp e e.injective
  simpa only [Function.comp_def,Equiv.symm_apply_apply,pow_add] using h

end UnitRank
