import Ranks.Atlas

/-! Restriction fibers and their complete orbits. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  [Fintype A] {K : Type*} [Field K]

namespace Atlas

variable (a : Atlas A C J)

def lifts (W : Finset (Ch K C)) : Finset (Ch K A) :=
  univ.filter (fun χ => a.res χ ∈ W)

@[simp] lemma mem_lifts {W : Finset (Ch K C)} {χ : Ch K A} :
    χ ∈ a.lifts W ↔ a.res χ ∈ W := by simp [lifts]

lemma lifts_mono {U W : Finset (Ch K C)} (h : U ⊆ W) : a.lifts U ⊆ a.lifts W :=
  fun _ u => a.mem_lifts.mpr (h (a.mem_lifts.mp u))

lemma lifts_union (U W : Finset (Ch K C)) :
    a.lifts (U ∪ W) = a.lifts U ∪ a.lifts W := by
  ext; simp

lemma restrict_surj [Fintype C] [Rooted K] : Function.Surjective (a.res (K := K)) :=
  fun χ => extends_char a.inc a.inj χ

lemma image_lifts [Fintype C] [Rooted K] (W : Finset (Ch K C)) : (a.lifts W).image a.res = W := by
  ext ψ
  refine ⟨?_,fun h => ?_⟩
  · intro h
    obtain ⟨χ,o,rfl⟩ := mem_image.mp h
    exact a.mem_lifts.mp o
  · obtain ⟨χ,rfl⟩ := a.restrict_surj ψ
    exact mem_image.mpr ⟨χ,a.mem_lifts.mpr h,rfl⟩

omit [Fintype A] in
lemma same_fibre {χ φ : Ch K A} (h : a.res χ = a.res φ) :
    ∃ η : Ch K J, χ + a.liftChar η = φ := by
  obtain ⟨η,e⟩ := a.factor (χ := φ - χ) (by rw [map_sub,h,sub_self])
  exact ⟨η,by rw [e,add_sub_cancel]⟩

lemma saturated {T : Finset (Ch K A)}
    (h : ∀ χ ∈ T, ∀ η : Ch K J, χ + a.liftChar η ∈ T) :
    a.lifts (T.image a.res) = T := by
  ext φ
  rw [mem_lifts]
  refine ⟨fun hφ => ?_,fun u => mem_image_of_mem _ u⟩
  obtain ⟨χ,hχ,e⟩ := mem_image.mp hφ
  obtain ⟨η,rfl⟩ := a.same_fibre e
  exact h χ hχ η

lemma lifts_card [Fintype C] [Fintype J] [Rooted K] (W : Finset (Ch K C)) :
    #(a.lifts W) = Fintype.card J * #W := by
  choose rep hr using (a.restrict_surj (K := K))
  rw [← char_card (K := K) (A := J),← card_univ,← card_product]
  let f := fun p : Ch K J × Ch K C => rep p.2 + a.liftChar p.1
  have hf (p) : a.res (f p) = p.2 := by simp [f,hr]
  symm
  apply card_bij (fun p _ => f p)
  · intro p hp
    rw [mem_lifts,hf]
    exact (mem_product.mp hp).2
  · rintro ⟨i,x⟩ _ ⟨j,y⟩ _ he
    have hx : x = y := (hf (i,x)).symm.trans ((congrArg a.res he).trans (hf (j,y)))
    subst y
    exact Prod.ext (a.lift_inj (add_left_cancel he)) rfl
  · intro χ hχ
    obtain ⟨η,e⟩ := a.same_fibre (hr (a.res χ))
    exact ⟨(η,a.res χ),mem_product.mpr ⟨mem_univ _,a.mem_lifts.mp hχ⟩,e⟩
end Atlas

end UnitRank
