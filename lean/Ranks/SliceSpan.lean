import Ranks.Augment
import Ranks.Fibre

/-! Lifting every extension of a local frequency separates the cosets. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup C]
  {K : Type*} [Field K]

abbrev Rows {J C : Type*} (S : J → Finset C) (K : Type*) := (j : J) → (S j → K)

def pieces (S : J → Finset C) (W : Finset (Ch K C)) : Submodule K (Rows S K) :=
  Submodule.pi Set.univ (fun j => cols K (four (S j)) W)

lemma mem_pieces {S : J → Finset C} {W : Finset (Ch K C)} {u : Rows S K} :
    u ∈ pieces S W ↔ ∀ j, u j ∈ cols K (four (S j)) W := by
  simp only [pieces,Submodule.mem_pi,Set.mem_univ,forall_true_left]

def piecesEquiv (S : J → Finset C) (W : Finset (Ch K C)) :
    pieces S W ≃ₗ[K] ((j : J) → cols K (four (S j)) W) where
  toFun v j := ⟨v.val j,mem_pieces.mp v.property j⟩
  invFun z := ⟨fun j => (z j).val,mem_pieces.mpr fun j => (z j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dim_pieces [Fintype J] (S : J → Finset C) (W : Finset (Ch K C)) :
    finrank K (pieces S W) = ∑ j, pieceRank (S j) W := by
  rw [(piecesEquiv S W).finrank_eq,Module.finrank_pi_fintype]
  rfl

def multBy {S : J → Finset C} (v : Rows S K) : (J → K) →ₗ[K] Rows S K where
  toFun c j := c j • v j
  map_add' x y := funext fun j => add_smul (x j) (y j) (v j)
  map_smul' k x := funext fun j => mul_smul k (x j) (v j)

namespace Atlas

variable [AddCommGroup A] [AddCommGroup J]
variable (a : Atlas A C J) (S : J → Finset C)

def col (χ : Ch K A) : Rows S K := fun j x => χ (a.label j x)

lemma col_slice (χ : Ch K A) (j : J) :
    a.col S χ j = χ (a.pick j) • four (S j) (a.res χ) :=
  funext fun x => χ.map_add_eq_mul (a.pick j) (a.inc x)

lemma twirl (χ : Ch K A) (η : Ch K J) :
    multBy (a.col S χ) (η : J → K) = a.col S (χ + a.liftChar η) := by
  ext j x
  change η j * χ (a.label j x) = χ (a.label j x) * η (a.out (a.label j x))
  rw [a.out_label, mul_comm]

variable [Fintype A] [Fintype J] [Rooted K]

lemma isolate {W : Finset (Ch K C)} {χ : Ch K A} (h : a.res χ ∈ W) (u : J → K) :
    multBy (a.col S χ) u ∈ cols K (a.col S) (a.lifts W) := by
  let P := cols K (a.col S) (a.lifts W)
  have e : P.comap (multBy (a.col S χ)) = ⊤ := by
    refine char_expand fun η => ?_
    rw [mem_comap,a.twirl]
    exact col_mem (a.mem_lifts.mpr (by rw [map_add,a.res_lift,add_zero];exact h))
  change u ∈ P.comap _
  rw [e]
  trivial

lemma lifts_eq [Fintype C] (W : Finset (Ch K C)) :
    cols K (a.col S) (a.lifts W) = pieces S W := by
  classical
  refine le_antisymm (cols_le.mpr fun χ h => mem_pieces.mpr fun j => ?_) ?_
  · rw [a.col_slice]
    exact Submodule.smul_mem _ _ (col_mem (a.mem_lifts.mp h))
  intro u hu
  let v := fun j => LinearMap.single K (fun i => S i → K) j
  have e : ∑ j, v j (u j) = u := by
    ext1 i
    rw [Fintype.sum_apply]
    exact Fintype.sum_pi_single i u
  rw [← e]
  refine Submodule.sum_mem _ fun j _ => ?_
  have sub : cols K (four (S j)) W ≤ (cols K (a.col S) (a.lifts W)).comap (v j) := by
    refine cols_le.mpr fun ψ hψ => ?_
    obtain ⟨χ,rfl⟩ := a.restrict_surj ψ
    rw [mem_comap]
    apply descaled (char_ne χ (a.pick j))
    have eq : χ (a.pick j) • v j (four (S j) (a.res χ)) =
        multBy (a.col S χ) (Pi.single j 1) := by
      ext1 i
      change (χ (a.pick j)) • ((Pi.single j (four (S j) (a.res χ)) : Rows S K) i) =
        ((Pi.single j (1 : K) : J → K) i) • a.col S χ i
      by_cases hij : i = j
      · subst i
        rw [Pi.single_eq_same,Pi.single_eq_same,one_smul,a.col_slice]
      · rw [Pi.single_eq_of_ne hij,Pi.single_eq_of_ne hij,smul_zero,zero_smul]
    rw [eq]
    exact a.isolate S hψ _
  exact sub (mem_pieces.mp hu j)

end Atlas

end UnitRank
