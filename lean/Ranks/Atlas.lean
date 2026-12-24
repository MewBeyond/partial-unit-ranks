import Ranks.Characters
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! Transversals and restriction of characters. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

/-- An inclusion, its quotient and a transversal. The transversal need not be additive. -/
structure Atlas (A C J : Type*) [AddCommGroup A] [AddCommGroup C] [AddCommGroup J] where
  inc : C →+ A
  out : A →+ J
  pick : J → A
  inj : Function.Injective inc
  sect : ∀ j, out (pick j) = j
  ker : ∀ x, out x = 0 ↔ ∃ y, inc y = x

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
namespace Atlas

variable (a : Atlas A C J)

lemma out_inc (x : C) : a.out (a.inc x) = 0 := (a.ker _).mpr ⟨x,rfl⟩

lemma decompose (x : A) : ∃ y, a.inc y = x - a.pick (a.out x) :=
  (a.ker _).mp (by rw [map_sub,a.sect,sub_self])

def label (j : J) (y : C) : A := a.pick j + a.inc y

@[simp] lemma out_label (j : J) (y : C) : a.out (a.label j y) = j := by
  rw [label,map_add,a.sect,a.out_inc,add_zero]

lemma bijective : Function.Bijective (fun p : J × C => a.label p.1 p.2) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ (h : a.label i x = a.label j y)
    have hj : i = j := by simpa only [out_label] using congrArg a.out h
    subst j
    have := a.inj (add_left_cancel h)
    exact Prod.ext rfl this
  · intro x
    obtain ⟨y,h⟩ := a.decompose x
    exact ⟨(a.out x,y),by simp [label,h]⟩

def chart : (J × C) ≃ A := Equiv.ofBijective _ a.bijective

include a in
lemma size [Fintype A] [Fintype C] [Fintype J] :
    Fintype.card A = Fintype.card J * Fintype.card C := by
  rw [← Fintype.card_congr a.chart,Fintype.card_prod]

variable {K : Type*} [Field K]

def res : Ch K A →+ Ch K C where
  toFun χ := χ.compAddMonoidHom a.inc
  map_zero' := rfl
  map_add' _ _ := rfl

def liftChar : Ch K J →+ Ch K A where
  toFun χ := χ.compAddMonoidHom a.out
  map_zero' := rfl
  map_add' _ _ := rfl

lemma lift_inj : Function.Injective (a.liftChar (K := K)) :=
  AddChar.compAddMonoidHom_injective_left a.out (Function.RightInverse.surjective a.sect)

@[simp] lemma res_lift (ψ : Ch K J) : a.res (a.liftChar ψ) = 0 := by
  ext x
  change ψ (a.out (a.inc x)) = 1
  rw [a.out_inc, AddChar.map_zero_eq_one]

lemma factor {χ : Ch K A} (h : a.res χ = 0) :
    ∃ ψ : Ch K J, a.liftChar ψ = χ := by
  have agree (x : A) : χ (a.pick (a.out x)) = χ x := by
    obtain ⟨y,hy⟩ := a.decompose x
    have m : χ (a.inc y) = 1 := DFunLike.congr_fun h y
    rw [hy,χ.map_sub_eq_div,div_eq_one_iff_eq (char_ne χ _)] at m
    exact m.symm
  let ψ : Ch K J := {
    toFun := fun j => χ (a.pick j)
    map_zero_eq_one' := by simpa using agree 0
    map_add_eq_mul' := fun i j => by
      simpa only [map_add,a.sect, AddChar.map_add_eq_mul] using agree (a.pick i + a.pick j) }
  exact ⟨ψ,by ext x;exact agree x⟩

def quotient (C : AddSubgroup A) : Atlas A C (A ⧸ C) where
  inc := C.subtype
  out := QuotientAddGroup.mk' C
  pick := Function.surjInv (QuotientAddGroup.mk'_surjective C)
  inj := Subtype.val_injective
  sect := Function.surjInv_eq _
  ker x := by
    change QuotientAddGroup.mk x = (0 : A ⧸ C) ↔ ∃ y : C, y.val = x
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨y,rfl⟩;exact y.property⟩

end Atlas

end UnitRank
