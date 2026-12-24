import Ranks.Reduction
import Ranks.Reflection

/-! The spectrum on a reflection quotient. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

namespace Reflection

variable {A T J K : Type*} [AddCommGroup A] [AddCommGroup T] [AddCommGroup J] [Field K]
  (q : Reflection A) {a : Atlas A T J}

def swapChar : Ch K A →+ Ch K A where
  toFun χ := χ.compAddMonoidHom q.τ.toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

lemma swap_sq : Function.Involutive (q.swapChar (K := K)) := by
  intro χ
  ext x
  exact congrArg χ (q.sq x)

lemma swap_iff (χ : Ch K A) :
    q.swapChar χ = χ ↔ ∀ x ∈ q.B, χ x = 1 := by
  constructor
  · intro h x hx
    obtain ⟨z,rfl⟩ := hx
    rw [delta_eq,AddChar.map_sub_eq_div,div_eq_one_iff_eq (char_ne χ _)]
    exact (DFunLike.congr_fun h z).symm
  · intro h
    ext x
    have t := h _ (q.diff x)
    rw [AddChar.map_sub_eq_div,div_eq_one_iff_eq (char_ne χ _)] at t
    exact t.symm

variable [Fintype T]

def dead (K : Type*) [Field K] (a : Atlas A T J) : Finset (Ch K T) :=
  univ.filter fun ψ => ∀ y, a.inc y ∈ q.B → ψ y = 1

lemma mem_dead {ψ : Ch K T} : ψ ∈ q.dead K a ↔ ∀ y, a.inc y ∈ q.B → ψ y = 1 := by
  simp only [dead,mem_filter,mem_univ,true_and]

def spectrum (K : Type*) [Field K] (h : q.Uses a) : Spectrum a K where
  σ := q.swapChar
  D := q.dead K a
  inv := q.swap_sq
  neg := by
    intro χ
    ext y
    have u := q.neg_C ((h _).mpr ⟨y,rfl⟩)
    exact congrArg χ (u.trans (map_neg a.inc y).symm)
  fixed := by
    intro χ
    rw [q.swap_iff,q.mem_dead]
    constructor
    · exact fun he y hy => he _ hy
    · intro he x hx
      obtain ⟨y,rfl⟩ := (h x).mp (q.sub hx)
      exact he y hx

omit [Fintype T] in
/-- The fixed frequencies that survive the shift are the ones trivial on C. -/
lemma survives (h : q.Uses a) (χ : Ch K A) :
    a.res χ = 0 ↔ q.swapChar χ = χ ∧ χ q.shift = 1 := by
  rw [q.swap_iff]
  constructor
  · intro u
    have f (x) (hx : x ∈ q.C) : χ x = 1 := by
      obtain ⟨y,rfl⟩ := (h x).mp hx
      exact DFunLike.congr_fun u y
    exact ⟨fun x hx => f x (q.sub hx),f _ q.shift_mem⟩
  · rintro ⟨f,g⟩
    ext y
    change χ (a.inc y) = 1
    rcases q.mem_C.mp ((h _).mpr ⟨y,rfl⟩) with u | u
    · exact f _ u
    · simpa [AddChar.map_sub_eq_div,g] using f _ u

lemma dead_small (h : q.Uses a) (t : q.shift ∈ q.B) : q.dead K a = {0} := by
  ext ψ
  rw [mem_singleton,q.mem_dead]
  refine ⟨fun e => ?_,by rintro rfl;intro y _;rfl⟩
  ext y
  exact e y (by rw [← q.eq_B t]; exact (h _).mpr ⟨y,rfl⟩)

end Reflection

end UnitRank
