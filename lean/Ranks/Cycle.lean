import Ranks.Sharp
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Explicit generator coordinates. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] [Fintype A] {K : Type*} [Field K]

def Generates (g : A) : Prop :=
  Function.Bijective fun i : Fin (Fintype.card A) => i.val • g

lemma mod_action (n : ℤ) (g : A) : (n % (Fintype.card A : ℤ)) • g = n • g := by
  have e := congrArg (fun i : ℤ => i • g) (Int.emod_add_mul_ediv n (Fintype.card A))
  simp only [add_smul,mul_comm (Fintype.card A : ℤ),mul_smul,natCast_zsmul,
    card_nsmul_eq_zero,smul_zero,add_zero] at e
  exact e

lemma generator {g : A} (h : ∀ x, x ∈ AddSubgroup.zmultiples g) : Generates g := by
  rw [Generates,Fintype.bijective_iff_surjective_and_card]
  refine ⟨fun x => ?_,Fintype.card_fin _⟩
  obtain ⟨i,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (h x)
  have p : 0 < (Fintype.card A : ℤ) := by exact_mod_cast Fintype.card_pos
  have l := Int.emod_nonneg i p.ne'
  refine ⟨⟨_,(Int.toNat_lt l).mpr (Int.emod_lt_of_pos i p)⟩,?_⟩
  change (i % (Fintype.card A : ℤ)).toNat • g = _
  rw [← natCast_zsmul,Int.toNat_of_nonneg l,mod_action]

lemma has_cycle [IsAddCyclic A] : ∃ g : A, Generates g := by
  obtain ⟨g,h⟩ := IsAddCyclic.exists_generator (α := A)
  exact ⟨g,generator h⟩

lemma Generates.equal {g : A} (h : Generates g) :
    Function.Injective fun χ : Ch K A => χ g := by
  intro χ ψ e
  change χ g = ψ g at e
  ext x
  obtain ⟨i,rfl⟩ := h.2 x
  rw [AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,e]

lemma Generates.cyclic {g : A} (h : Generates g) : IsAddCyclic A := by
  refine ⟨⟨g, fun x => ?_⟩⟩
  obtain ⟨i,rfl⟩ := h.2 x
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨i.val, natCast_zsmul ..⟩

lemma Generates.inj {g : A} (h : Generates g) {i j : ℕ} (hi : i < Fintype.card A)
    (hj : j < Fintype.card A) (e : i • g = j • g) : i = j :=
  congrArg Fin.val (h.1 (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) e)

lemma Generates.ne {g : A} (h : Generates g) {i : ℕ} (p : 0 < i)
    (hi : i < Fintype.card A) : i • g ≠ 0 := by
  intro t
  have := h.inj hi Fintype.card_pos (t.trans (zero_smul ℕ g).symm)
  omega

end UnitRank
