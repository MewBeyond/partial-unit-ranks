import Ranks.Answer

/-! Permutation action on the augmentation and observation by a linear form. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

abbrev Label (A : Type*) := Bool × A
abbrev Test (K A : Type*) [Field K] := (A → K) →ₗ[K] K

def turn (τ : A ≃+ A) (z : Label A) (x : A) : A :=
  if z.1 then τ (x + z.2) else x + z.2

def act (K : Type*) [Field K] (τ : A ≃+ A) (z : Label A) :
    (A → K) →ₗ[K] (A → K) :=
  LinearMap.funLeft K K (turn τ z)

def readings {ι : Type*} (τ : A ≃+ A) (rows : ι → Label A) (L : Test K A) :
    (A → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => L.comp (act K τ (rows i))

lemma readings_at {ι : Type*} (τ : A ≃+ A) (rows : ι → Label A) (L : Test K A)
    (v : A → K) (i : ι) : readings τ rows L v i = L (v ∘ turn τ (rows i)) := rfl

lemma turn_perm (τ : A ≃+ A) (z : Label A) : Function.Bijective (turn τ z) := by
  rcases z with ⟨_|_,a⟩
  · exact (Equiv.addRight a).bijective
  · exact τ.bijective.comp (Equiv.addRight a).bijective

variable [Fintype A]

def aug (K A : Type*) [Field K] [AddCommGroup A] [Fintype A] : Submodule K (A → K) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    simp_all [sum_add_distrib]
  smul_mem' := by
    intro c v hv
    simp_all [← mul_sum]

lemma aug_iff {v : A → K} : v ∈ aug K A ↔ ∑ i, v i = 0 := Iff.rfl

lemma act_sum (τ : A ≃+ A) (z : Label A) (v : A → K) :
    ∑ x, act K τ z v x = ∑ x, v x :=
  Fintype.sum_equiv (Equiv.ofBijective _ (turn_perm τ z)) _ _ (fun _ => rfl)

variable [Rooted K]

lemma functional (X : Ch K A → K) : ∃ L : Test K A, ∀ χ : Ch K A, L χ = X χ := by
  let b := basisOfLinearIndependentOfCardEqFinrank (char_indep K A)
    (by rw [char_card,Module.finrank_pi])
  have t : ⇑b = fun χ : Ch K A => (χ : A → K) := coe_basisOfLinearIndependentOfCardEqFinrank ..
  refine ⟨b.constr K X, fun χ => ?_⟩
  simpa only [t] using b.constr_basis K X χ

lemma Maximum.change {X Y : Type*} {f : X → ℕ} {g : Y → ℕ} {r : ℕ}
    (h : Maximum f r) (u : Y → X) (s : Function.Surjective u)
    (e : ∀ y, g y = f (u y)) : Maximum g r := by
  obtain ⟨x,hx⟩ := h.2
  obtain ⟨y,rfl⟩ := s x
  exact ⟨fun z => (e z).le.trans (h.1 _),y,(e y).trans hx⟩

end UnitRank
