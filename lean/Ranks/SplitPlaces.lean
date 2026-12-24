import Ranks.Places
import Ranks.Realization

/-! Whole-place row sets and how complete splitting removes the constraint. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharZero L] {ι : Type*}

def place (e : L →ₐ[ℚ] ℂ_[p]) : L → ℝ := fun x => ‖e x‖

def SplitAt (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharZero L] : Prop :=
  Function.Injective (place (p := p) (L := L))

/-- The usual infinitude of completely split primes, in the formulation
that distinct embeddings induce distinct absolute values. -/
def SplitPrimes : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ),
  ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧ SplitAt p F

variable [FiniteDimensional ℚ L]

def overPlaces (p : ℕ) [Fact p.Prime] (T : Finset (L → ℝ)) : Finset (L →ₐ[ℚ] ℂ_[p]) :=
  univ.filter fun e => place e ∈ T

theorem choose_places (h : SplitAt p L) (I : Finset (L →ₐ[ℚ] ℂ_[p])) :
    ∃ T : Finset (L → ℝ), #T = #I ∧ overPlaces p T = I := by
  refine ⟨I.image place,card_image_of_injective _ h,?_⟩
  ext e
  simp only [overPlaces,mem_filter,mem_univ,true_and,mem_image]
  exact ⟨fun ⟨_,a,b⟩ => h b ▸ a,fun a => ⟨_,a,rfl⟩⟩

theorem split_selection (s : SplitPrimes) (F : Type) [Field F] [NumberField F] (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), n < p ∧
      ∀ I : Finset (F →ₐ[ℚ] ℂ_[p]), ∃ T : Finset (F → ℝ), #T = #I ∧ overPlaces p T = I := by
  obtain ⟨p,f,l,h⟩ := s F n
  exact ⟨p,f,l,choose_places h⟩

end UnitRank
