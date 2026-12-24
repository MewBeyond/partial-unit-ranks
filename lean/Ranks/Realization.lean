import Ranks.RayQuotient

/-! Existence of all the composite-example groups from classical ray and prime data. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

/-- Only the two reduced progression classes plus and minus one are needed. -/
def Progressions : Prop := ∀ n : ℕ, 0 < n →
  (∃ ℓ, Nat.Prime ℓ ∧ n ∣ ℓ+1) ∧ ∀ b : ℕ, ∃ r, Nat.Prime r ∧ b < r ∧ n ∣ r-1

/-- Ray existence for the Gaussian integers at two rational primes.
There is no parameter for a desired cyclic order in this statement. -/
def GaussianReciprocity : Prop :=
  ∀ ℓ r : ℕ, Nat.Prime ℓ → Nat.Prime r → ℓ < r → 4 ∣ ℓ+1 → 4 ∣ r-1 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (GaussianRay ℓ r E)

def Realized {A : Type} [AddCommGroup A] (q : Motion A) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (Frame q E)

theorem realize (p : Progressions) (g : GaussianReciprocity) (h m : ℕ)
    (pos : 0 < h) (odd : Odd m) : Realized (factorMotion h m) := by
  have pm : 0 < m := by obtain ⟨a,t⟩ := odd;omega
  obtain ⟨ℓ,a,v⟩ := (p (4*m) (Nat.mul_pos (by decide) pm)).1
  obtain ⟨r,b,l,w⟩ := (p (4*h) (Nat.mul_pos (by decide) pos)).2 ℓ
  obtain ⟨E,f,n,i,⟨S⟩⟩ := g ℓ r a b l (dvd_trans (dvd_mul_right _ _) v)
    (dvd_trans (dvd_mul_right _ _) w)
  let T := S.quotient (show Moduli h m ℓ r from ⟨odd,a.one_lt,v,w⟩)
  exact ⟨T.field,inferInstance,inferInstance,inferInstance,⟨T.frame⟩⟩

end UnitRank
