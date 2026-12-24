import Ranks.GenericMirror
import Ranks.GenericRotation

/-! All subsets of rotation labels are equivalent to independent slice choices. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]

  (a : Atlas A C J) (S : J → Finset C) (q : Reflection A)

abbrev Cells {C J : Type*} (S : J → Finset C) := Σ j, ↥(S j)

def rowForm : Rows S K ≃ₗ[K] (Cells S → K) where
  toFun v z := v z.1 z.2
  invFun v j y := v ⟨j,y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Atlas

def site (z : Cells S) := a.label z.1 z.2

lemma site_inj : Function.Injective (a.site S) := by
  rintro ⟨j,x⟩ ⟨k,y⟩ e
  have g := congrArg a.out e
  simp only [site,out_label] at g
  subst k
  exact congrArg (Sigma.mk j) (Subtype.ext (a.inj (add_left_cancel e)))

variable [Fintype C] [Fintype J]
def layout : Finset A := univ.image (a.site S)
def splitRows (I : Finset A) (j : J) := univ.filter (fun x => a.label j x ∈ I)

omit [Fintype C] in
lemma layout_card : #(a.layout S) = seats S := by
  rw [layout,card_image_of_injective _ (a.site_inj S),card_univ,Fintype.card_sigma]
  simp [seats]

lemma split_layout : a.splitRows (a.layout S) = S := by
  funext j
  ext x
  rw [splitRows,mem_filter,and_iff_right (mem_univ _),layout,mem_image]
  constructor
  · rintro ⟨⟨k,y⟩,_,e⟩
    change a.label k y = a.label j x at e
    have l : k = j := by simpa only [out_label] using congrArg a.out e
    subst k
    exact a.inj (add_left_cancel e) ▸ y.property
  · exact fun t => ⟨⟨j,⟨x,t⟩⟩,mem_univ _,rfl⟩

lemma layout_split (I : Finset A) : a.layout (a.splitRows I) = I := by
  ext x
  rw [layout,mem_image]
  constructor
  · rintro ⟨⟨j,y⟩,_,rfl⟩
    exact (mem_filter.mp y.property).2
  · intro hx
    obtain ⟨⟨j,y⟩,e⟩ := a.bijective.surjective x
    change a.label j y = x at e
    exact ⟨⟨j,⟨y,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hx⟩⟩⟩,mem_univ _,e⟩

end Atlas

def rotRows (I : Finset A) (i : I) : Label A := (false,i.val)

theorem mirror_seen [Fintype A] [Fintype C] [Fintype J] [Rooted K] [CharZero K]
    (h : q.Uses a) (I : Finset A) :
    Maximum (seen q.τ (q.plus K) (rotRows I)) ((q.spectrum K h).value (a.splitRows I)) := by
  let U := a.splitRows I
  let g : Cells U → I := fun i => ⟨a.site U i,(mem_filter.mp i.2.property).2⟩
  have j : Function.Injective g := fun _ _ eq => a.site_inj U (congrArg Subtype.val eq)
  have w : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card,Fintype.card_coe]
    refine ⟨j,?_⟩
    rw [← a.layout_split I,a.layout_card]
    simp [U,Cells,Fintype.card_sigma,seats]
  let e := Equiv.ofBijective g w
  let B : (I → K) ≃ₗ[K] (Cells U → K) :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := fun _ => by ext; simp
      right_inv := fun _ => by ext; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have eq : seen q.τ (q.plus K) (rotRows I) =
      fun Y : Test K A => finrank K ((q.plus K).map (a.observe U Y)) := by
    funext Y
    rw [seen,← B.finrank_map_eq,← (rowForm U (K := K)).finrank_map_eq
      ((q.plus K).map (a.observe U Y)),← Submodule.map_comp,← Submodule.map_comp]
    rfl
  rw [eq]
  exact q.mirror_max a U h

end UnitRank
