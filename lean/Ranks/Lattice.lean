import Ranks.Fixer
import Ranks.Axes

/-! Transport of units, the rational augmentation and an integral presentation. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A U : Type*} [AddCommGroup A] [AddCommGroup U] {m : Motion A}

def tors (u : U) : Prop := ∃ r : ℕ, r ≠ 0 ∧ r • u = 0

structure Transport (m : Motion A) (U : Type*) [AddCommGroup U] where
  op : Label A → U →+ U
  mul : ∀ g h u, op (m.mul g h) u = op g (op h u)
  ident : ∀ u, op (Motion.unit A) u = u

namespace Transport
variable (t : Transport m U)

def fixed (H : Fixer m) (u : U) := ∀ z ∈ H.group, t.op z u = u

def norm (H : Fixer m) (u : U) := ∑ z ∈ H.group, t.op z u

lemma norm_fixed (H : Fixer m) (u : U) : t.fixed H (t.norm H u) := by
  intro z hz
  rw [norm,map_sum]
  simp_rw [← t.mul]
  exact H.perm_sum (fun x => t.op x u) hz

/-- A basis modulo torsion, in the additive notation of the unit group. -/
structure UnitBasis {β : Type*} [Fintype β] (H : Fixer m) (b : β → U) : Prop where
  fixed : ∀ i, t.fixed H (b i)
  spans : ∀ u, t.fixed H u → ∃ c : β → ℤ, tors (u - ∑ i, c i • b i)
  free : ∀ c : β → ℤ, tors (∑ i, c i • b i) → ∀ i, c i = 0

end Transport

variable [Fintype A]

/-- Integral coordinates obtained by clearing denominators in the equivariant
rational Dirichlet isomorphism and its inverse. -/
structure Lattice (t : Transport m U) where
  coord : U →+ (A → ℤ)
  augmentation : ∀ u, ∑ x, coord u x = 0
  kernel : ∀ u, coord u = 0 → tors u
  compat : ∀ g u x, coord (t.op g u) x = coord u (turn m.τ g x)
  scale : ℕ
  pos : 0 < scale
  anchor : Axis A → U
  axis : ∀ i x, coord (anchor i) x = (scale : ℤ) * edge ℤ i x

namespace Lattice
variable {t : Transport m U} (D : Lattice t) {K : Type*} [Field K]

def vector (K : Type*) [Field K] : U →+ (A → K) where
  toFun u x := (D.coord u x : K)
  map_add' := by intro x y;ext;simp
  map_zero' := by ext;simp

lemma mem (u : U) : D.vector K u ∈ aug K A := by
  rw [aug_iff]
  change ∑ x, (D.coord u x : K) = 0
  rw [← Int.cast_sum,D.augmentation,Int.cast_zero]

lemma intertwine (g : Label A) (u : U) :
    D.vector K (t.op g u) = act K m.τ g (D.vector K u) := by
  funext x
  exact congrArg Int.cast (D.compat g u x)

lemma anchored (i : Axis A) : D.vector K (D.anchor i) = (D.scale : K) • edge K i := by
  funext x
  change (D.coord (D.anchor i) x : K) = _ * _
  rw [D.axis]
  simp [edge,apply_ite Int.cast]

lemma cast_inj [CharZero K] (u : U) (e : D.vector K u = 0) : D.coord u = 0 := by
  funext x
  exact Int.cast_eq_zero.mp (show (D.coord u x : K) = 0 from congrFun e x)

end Lattice

lemma tors_killed (K : Type*) [Field K] [CharZero K] {V : Type*}
    [AddCommGroup V] [Module K V] (f : U →+ V) {u : U} (h : tors u) : f u = 0 := by
  obtain ⟨n,ne,z⟩ := h
  have q := congrArg f z
  rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul K] at q
  exact (smul_eq_zero.mp q).resolve_left (Nat.cast_ne_zero.mpr ne)

end UnitRank
