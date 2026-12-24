import Ranks.Difference

/-! Left multiplication by a reflection and the archimedean pairing bound. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

def pairLabel (u : A) (r : Bool × A) := if r.1 then u-r.2 else r.2

lemma paired (S : Finset A) (u : A) :
    (opposed S).image (pairLabel u) = S ∪ S.image (u+·) := by
  rw [opposed,image_union,image_image,image_image]
  simp only [Function.comp_def,pairLabel,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add,image_id']

variable {B : Type*} [AddCommGroup B] [Fintype A] [Fintype B] (a : Atlas A B (ZMod 7))

omit [Fintype B] in
lemma paired_count (u : A) :
    (opposed (a.fibres residues)).image (pairLabel u) =
      a.fibres (residues ∪ residues.image (a.out u+·)) := by
  rw [paired]
  ext x
  rw [mem_union,Atlas.in_fibres,Atlas.in_fibres,mem_union]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨y,z,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,a.in_fibres.mp z,(map_add a.out _ _).symm⟩
  · intro h
    obtain ⟨v,g,e⟩ := mem_image.mp h
    refine mem_image.mpr ⟨x-u,a.in_fibres.mpr ?_,add_sub_cancel ..⟩
    rw [map_sub,← e,add_sub_cancel_left]
    exact g

lemma pair_limit :
    let R := opposed (a.fibres residues)
    #R = 6 * Fintype.card B ∧
      Maximum (fun u => #(R.image (pairLabel u))) (5 * Fintype.card B) := by
  intro R
  refine ⟨?_,fun u => ?_,a.pick 1,?_⟩
  · rw [opposed_size,a.count_fibres,show #residues = 3 by decide,← mul_assoc];rfl
  · dsimp only [R]
    rw [paired_count,a.count_fibres]
    exact Nat.mul_le_mul_right _ (difference_cover _)
  · dsimp only [R]
    rw [paired_count,a.count_fibres,a.sect,difference_attain]

theorem seven_gap (K : Type*) [Field K] [Rooted K] [IsAddCyclic A] :
    let R := opposed (a.fibres residues)
    Maximum (drank (K := K) R) (6 * Fintype.card A / 7) ∧
    Maximum (fun u => #(R.image (pairLabel u))) (5 * Fintype.card A / 7) ∧
    ∀ u, #(R.image (pairLabel u)) + Fintype.card A / 7 ≤ 6 * Fintype.card A / 7 := by
  intro R
  have e := a.size
  rw [ZMod.card] at e
  obtain ⟨l,j⟩ := pair_limit a
  have d : min #R (Fintype.card A-1) = 6 * (Fintype.card A) / 7 := by
    have := Fintype.card_pos (α := B)
    rw [l];omega
  refine ⟨d ▸ rotation_rank K R,?_,fun u => ?_⟩
  · rw [show 5 * Fintype.card A / 7 = 5 * Fintype.card B by omega]
    exact j
  · have v : #(R.image (pairLabel u)) ≤ 5 * Fintype.card B := j.1 u
    omega

def seventh {n : ℕ} (h : 7 ∣ n) :=
  Atlas.fromSurjection (ZMod.castHom h (ZMod 7)).toAddMonoidHom (ZMod.castHom_surjective h)

end UnitRank
