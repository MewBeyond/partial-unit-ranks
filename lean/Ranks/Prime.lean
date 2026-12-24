import Ranks.Interval
import Ranks.PrimeMinor

/-! Fourier restrictions at prime order. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] [Fintype A] {K : Type*} [Field K] [Rooted K]

lemma coord_char {p : ℕ} [NeZero p] {g : A} (h : Generates g)
    {ζ : K} (u : IsPrimitiveRoot ζ p) (e : Fintype.card A = p) :
    ∃ v : Ch K A ≃ Fin p, ∀ χ : Ch K A, ζ ^ (v χ).val = χ g := by
  have d (χ : Ch K A) : ∃ i : Fin p, ζ^i.val = χ g := by
    have t : (χ g)^p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow,← e,card_nsmul_eq_zero,AddChar.map_zero_eq_one]
    obtain ⟨i,hi,y⟩ := u.eq_pow_of_pow_eq_one t
    exact ⟨⟨i,hi⟩,y⟩
  choose v hv using d
  have inj : Function.Injective v := by
    intro x y eq
    apply h.equal
    exact (hv x).symm.trans ((congrArg (fun i => ζ ^ (i : Fin p).val) eq).trans (hv y))
  have bij := (Fintype.bijective_iff_injective_and_card v).mpr
    ⟨inj,by rw [Fintype.card_fin,char_card,e]⟩
  exact ⟨Equiv.ofBijective v bij,hv⟩

lemma prime_sharp (K : Type*) [Field K] [CharZero K] [Rooted K]
    (p : (Fintype.card A).Prime) (s : Finset A) : Sharp K s := by
  let m := Fintype.card A
  letI : Fact m.Prime := ⟨p⟩
  letI : IsAddCyclic A := isAddCyclic_of_prime_card (p := m) Nat.card_eq_fintype_card
  letI : NeZero m := ⟨p.ne_zero⟩
  letI := Rooted.roots (K := K) m
  obtain ⟨ζ,u⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  obtain ⟨g,hg⟩ := has_cycle (A := A)
  obtain ⟨v,hv⟩ := coord_char hg u rfl
  let l := Equiv.ofBijective _ hg
  apply sharp_from
  intro n h w hw
  obtain ⟨row,inj⟩ := sample (show n ≤ Fintype.card s by rwa [Fintype.card_coe])
  let r := l.symm ∘ Subtype.val ∘ row
  have hr := l.symm.injective.comp (Subtype.val_injective.comp inj)
  apply LinearIndependent.of_comp (LinearMap.funLeft K K row)
  have b : ⇑(LinearMap.funLeft K K row) ∘ (fun i => four s (w i)) =
      fun i j => (ζ ^ (v (w i)).val) ^ (r j).val := by
    funext i j
    rw [hv,← AddChar.map_nsmul_eq_pow]
    exact congrArg (w i) (l.apply_symm_apply (row j).val).symm
  rw [b]
  have eq : (fun i j => (ζ ^ (v (w i)).val) ^ (r j).val) =
      fun i j => (ζ ^ (r j).val) ^ (v (w i)).val := by
    funext i j
    rw [← pow_mul,← pow_mul,mul_comm]
  rw [eq]
  exact prime_minor u (v ∘ w) r (v.injective.comp hw) hr

end UnitRank
