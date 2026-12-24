import Ranks.Euler
import Mathlib.Algebra.Polynomial.Roots

/-! Monic division commutes with both evaluation maps, even when the nodes merge. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open Polynomial
open scoped Polynomial

variable {R K : Type*} [CommRing R] [Field K] {n : ℕ}

def nodes (v : Fin n → R) := ∏ i, (X - C (v i))

lemma nodes_monic (v : Fin n → R) : (nodes v).Monic := monic_prod_X_sub_C v univ

lemma nodes_degree (v : Fin n → K) : (nodes v).degree = n := by
  rw [nodes,degree_prod]
  simp

def remTable (v : Fin n → R) (a : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (X^(a i) %ₘ nodes v).coeff j.val

lemma table_natural (f : R →+* K) (v : Fin n → R) (a : Fin n → ℕ) :
    f.mapMatrix (remTable v a) = remTable (f ∘ v) a := by
  ext i j
  change f ((X ^ (a i) %ₘ nodes v).coeff j.val) = _
  rw [← coeff_map,Polynomial.map_modByMonic f (nodes_monic v)]
  simp [nodes,Polynomial.map_prod,remTable]

def combo (v : Fin n → K) (a : Fin n → ℕ) (b : Fin n → K) :=
  ∑ i, C (b i) * (X^(a i) %ₘ nodes v)

lemma combo_finite (v : Fin n → K) (a : Fin n → ℕ) (b : Fin n → K) :
    (combo v a b).degree < n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro j hj
  rw [combo,finset_sum_coeff]
  apply sum_eq_zero
  intro i _
  have t := degree_modByMonic_lt (X^(a i)) (nodes_monic v)
  rw [nodes_degree] at t
  rw [coeff_C_mul,(degree_lt_iff_coeff_zero _ _).mp t j hj,mul_zero]

lemma combo_coeff (v : Fin n → K) (a : Fin n → ℕ) (b : Fin n → K) (j : Fin n) :
    (combo v a b).coeff j.val = (∑ i, b i • (remTable v a).row i) j := by
  simp [combo,finset_sum_coeff,coeff_C_mul,Finset.sum_apply,Matrix.row,remTable]

lemma combo_dvd (v : Fin n → K) (a : Fin n → ℕ) (b : Fin n → K) :
    nodes v ∣ (∑ i, C (b i) * X^(a i)) - combo v a b := by
  rw [combo,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sub,modByMonic_eq_sub_mul_div _ (nodes_monic v),sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

end UnitRank
