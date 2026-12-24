import Ranks.Anchor
import Ranks.AllSubgroups

/-! The rational polynomial matrix derived from the action on a unit basis. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A U : Type*} [AddCommGroup A] [AddCommGroup U] {m : Motion A}
  [Fintype A] {t : Transport m U} (D : Lattice t)
  {K : Type*} [Field K] [CharZero K]
  {ι β : Type*} [Fintype β] {H : Fixer m} {b : β → U} (r : t.UnitBasis H b)
  (rows : ι → Label A)

def Transport.logTable (t : Transport m U) (b : β → U) (rows : ι → Label A)
    (log : U →+ K) : Matrix ι β K :=
  Matrix.of fun i j => log (t.op (rows i) (b j))

omit [CharZero K] in
lemma rank_scale {c : K} (e : c ≠ 0) (M : Matrix ι β K) :
    (c • M).rank = M.rank := by
  have g := scaled_congr M.col univ (fun _ => c) (fun _ _ => e)
  simp only [cols,coe_univ,Set.image_univ] at g
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols,← g]
  rfl

namespace Lattice

def pencil (b : β → U) (rows : ι → Label A) : Matrix ι β (MvPolynomial (Axis A) ℚ) :=
  Matrix.of fun i j => ∑ x : Axis A, (D.coord (t.op (rows i) (b j)) x.val) • MvPolynomial.X x

omit [Fintype β] in
lemma pencil_eval (y : Axis A → K) (i : ι) (j : β) :
    MvPolynomial.aeval y (D.pencil b rows i j) =
      linearForm y (D.vector K (t.op (rows i) (b j))) := by
  simp only [pencil,Matrix.of_apply,map_sum,map_zsmul,MvPolynomial.aeval_X,
    ← Int.cast_smul_eq_zsmul K,smul_eq_mul]
  rfl

include r in
lemma seen_rank (L : Test K A) :
    seen m.τ (H.fixedSpace K) rows L =
      (Matrix.of fun i j => L (D.vector K (t.op (rows i) (b j)))).rank := by
  rw [seen,← D.basis_span r,map_span,← Set.range_comp,Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun w : β → ι → K => finrank K (span K (Set.range w)))
  funext j i
  exact congrArg L (D.intertwine (rows i) (b j)).symm

include r in
lemma seen_pencil (L : Test K A) :
    seen m.τ (H.fixedSpace K) rows L =
      specrk (D.pencil b rows) (fun i => L (edge K i)) := by
  rw [D.seen_rank r rows,specrk]
  congr 1
  ext i j
  rw [Matrix.map_apply,D.pencil_eval,test_edge _ (D.mem _)]
  rfl

include r in
lemma pencil_seen (y : Axis A → K) :
    specrk (D.pencil b rows) y = seen m.τ (H.fixedSpace K) rows (linearForm y) := by
  rw [D.seen_rank r rows,specrk]
  congr 1
  ext i j
  exact D.pencil_eval rows y i j

lemma actual (log : U →+ K) :
    specrk (D.pencil b rows) (fun i => log (D.anchor i)) = (t.logTable b rows log).rank := by
  have e : (D.pencil b rows).map (MvPolynomial.aeval (fun i => log (D.anchor i))) =
      (D.scale : K) • t.logTable b rows log := by
    ext i j
    rw [Matrix.map_apply,D.pencil_eval,D.realize_log]
    rfl
  rw [specrk,e,rank_scale (Nat.cast_ne_zero.mpr D.pos.ne')]

end Lattice

end UnitRank
