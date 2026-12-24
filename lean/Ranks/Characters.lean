import Ranks.Base
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Finite Fourier coordinates over any characteristic-zero splitting field. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

/-- All finite root orders are available. This also covers a field supplied
with an embedding of an algebraic closure of the rationals. -/
class Rooted (K : Type*) [Field K] : Prop where
  roots : ∀ n : ℕ, [NeZero n] → HasEnoughRootsOfUnity K n

instance (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : Rooted K where
  roots n _ := by
    have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
    infer_instance

abbrev Ch (K A : Type*) [Field K] [AddCommGroup A] := AddChar A K

variable {K A : Type*} [Field K] [AddCommGroup A]

lemma char_ne (χ : Ch K A) (a : A) : χ a ≠ 0 := (χ.val_isUnit a).ne_zero

lemma char_indep (K A : Type*) [Field K] [AddCommGroup A] :
    LinearIndependent K (fun χ : Ch K A => (χ : A → K)) :=
  (linearIndependent_monoidHom (Multiplicative A) K).comp
    AddChar.toMonoidHomEquiv AddChar.toMonoidHomEquiv.injective

scoped instance charFintype [Finite A] : Fintype (Ch K A) :=
  @Fintype.ofFinite _ (char_indep K A).finite

variable [Rooted K] [Fintype A]

lemma char_card : Fintype.card (Ch K A) = Fintype.card A := by
  let G := Multiplicative A
  haveI : NeZero (Monoid.exponent G) := inferInstance
  haveI := Rooted.roots (K := K) (Monoid.exponent G)
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G K
  exact Fintype.card_congr ((AddChar.toMonoidHomEquiv.trans
    MonoidHom.toHomUnitsMulEquiv.toEquiv).trans e.toEquiv)

lemma char_span (K A : Type*) [Field K] [Rooted K] [AddCommGroup A] [Fintype A] :
    span K (Set.range (fun χ : Ch K A => (χ : A → K))) = ⊤ :=
  (char_indep K A).span_eq_top_of_card_eq_finrank (by rw [char_card,Module.finrank_pi])

lemma char_expand {P : Submodule K (A → K)} (h : ∀ χ : Ch K A, (χ : A → K) ∈ P) :
    P = ⊤ := by
  apply top_unique
  rw [← char_span K A]
  exact span_le.mpr (by rintro _ ⟨χ,rfl⟩;exact h χ)

lemma extends_char {C : Type*} [AddCommGroup C] [Fintype C]
    (j : C →+ A) (hj : Function.Injective j) (ψ : Ch K C) :
    ∃ χ : Ch K A, χ.compAddMonoidHom j = ψ := by
  let S : Set (Ch K C) := Set.range fun χ : Ch K A => χ.compAddMonoidHom j
  let P := span K ((fun χ : Ch K C => (χ : C → K)) '' S)
  let f : (A → K) →ₗ[K] (C → K) := LinearMap.funLeft K K j
  have h : P.comap f = ⊤ := char_expand fun χ =>
    subset_span (s := (fun χ : Ch K C => (χ : C → K)) '' S)
      ⟨χ.compAddMonoidHom j,⟨χ,rfl⟩,rfl⟩
  let y := Function.extend j (ψ : C → K) 0
  have hm : f y ∈ P := show y ∈ P.comap f by rw [h];trivial
  have hy : f y = (ψ : C → K) := funext fun c => hj.extend_apply _ _ _
  rw [hy] at hm
  by_contra hn
  exact (char_indep K C).notMem_span_image (s := S) (x := ψ) hn hm

end UnitRank
