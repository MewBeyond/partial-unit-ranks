import Ranks.Band

/-! The distinguished Laplace term survives with the actual reciprocal variables. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

def drank (R : Finset (Bool × A)) (X : Ch K A → K) := finrank K (cols K (drow X) R)

omit [AddCommGroup A] in
lemma type_split (R : Finset (Bool × A)) :
    ∃ (b : Bool) (S T : Finset (Bool × A)),
      S ⊆ R ∧ T ⊆ R ∧ #S + #T = #R ∧ #S ≤ #T ∧
      (∀ z ∈ S, z.1 = b) ∧ ∀ z ∈ T, z.1 = !b := by
  let U := R.filter fun z => z.1 = true
  let V := R.filter fun z => ¬z.1 = true
  have e : #U + #V = #R := filter_card_add_filter_neg_card_eq_card _
  have u (z) (h : z ∈ U) : z.1 = true := (mem_filter.mp h).2
  have v (z) (h : z ∈ V) : z.1 = false := Bool.eq_false_iff.mpr (mem_filter.mp h).2
  rcases le_total (#U) (#V) with l|l
  · exact ⟨true,U,V,filter_subset ..,filter_subset ..,e,l,u,v⟩
  · exact ⟨false,V,U,filter_subset ..,filter_subset ..,by omega,l,v,u⟩

variable [Fintype A] [Rooted K]

theorem laplace {χ : Ch K A} (c : Generates χ) (iχ : Function.Injective χ)
    {R S T : Finset (Bool × A)} {b : Bool}
    (s : S ⊆ R) (t : T ⊆ R) (card : #S + #T = #R) (n : #R < Fintype.card A)
    (le : #S ≤ #T) (small : ∀ z ∈ S, z.1 = b) (big : ∀ z ∈ T, z.1 = !b) :
    drank R (isolate b (initial χ #S)) = #R ∧
    ∀ V, #V = #(initial χ #S) → charge V = charge (initial χ #S) → V = initial χ #S := by
  have h : 0 + #S < Fintype.card A := by omega
  have l := disjoint_opposite c (s := #S) (by omega)
  let X := isolate b (initial χ #S)
  refine ⟨le_antisymm (cols_dim ..) ?_,fun _ g => unique_supplier _ _ g l⟩
  rw [← card]
  apply diagonal_block (drow X) R S T s t (LinearMap.funLeft K K (band c h))
  · exact band_free c h iχ small (fun z hz i =>
      isolated_small l (small z hz) (head_hit c h i))
  · have g : #S + #T < Fintype.card A := card.trans_lt n
    apply LinearIndependent.of_comp (LinearMap.funLeft K K (band c g))
    exact band_free c g iχ big (X := X) (by
      intro z hz i
      rw [show X = isolate b (initial χ #S) from rfl,isolated_big _ (big z hz),
        if_neg (tail_free c g i)])
  · intro z hz
    ext i
    change drow (isolate b (initial χ #S)) z (band c h i) = 0
    rw [isolated_big _ (big z hz),if_pos (head_hit c h i)]

end UnitRank
