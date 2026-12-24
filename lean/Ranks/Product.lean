import Ranks.Index
import Ranks.Cycle

/-! Subgroup orders and the involution fixing the first direct factor. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {C J : Type*} [AddCommGroup C] [AddCommGroup J] [Fintype C] [Fintype J]

def prodAtlas (J C : Type*) [AddCommGroup J] [AddCommGroup C] :
    Atlas (J × C) C J where
  inc := AddMonoidHom.inr J C
  out := AddMonoidHom.fst J C
  pick j := (j,0)
  inj := fun x y e => congrArg Prod.snd e
  sect _ := rfl
  ker := by
    rintro ⟨j,x⟩
    refine ⟨fun h => ⟨x,Prod.ext h.symm rfl⟩,?_⟩
    rintro ⟨y,e⟩
    exact (congrArg Prod.fst e).symm

def productMirror (J C : Type*) [AddCommGroup J] [AddCommGroup C] :
    Reflection (J × C) where
  τ := AddEquiv.prodCongr (AddEquiv.refl J) (AddEquiv.neg C)
  sq p := Prod.ext rfl (neg_neg p.2)
  shift := 0
  anti := by rw [map_zero,neg_zero]

lemma twice_onto (h : Odd (Fintype.card C)) (x : C) : ∃ y, y+y=x := by
  obtain ⟨k,t⟩ := h
  have z := card_nsmul_eq_zero (x := x)
  rw [t,add_smul,one_smul,mul_smul,two_smul] at z
  exact ⟨-(k • x),by rw [← neg_add,neg_eq_iff_add_eq_zero];exact z⟩

omit [Fintype J] in
lemma prod_uses (h : Odd (Fintype.card C)) :
    (productMirror J C).Uses (prodAtlas J C) := by
  let q := productMirror J C
  intro x
  rw [q.eq_B (show q.shift ∈ q.B from q.B.zero_mem)]
  constructor
  · rintro ⟨⟨j,c⟩,rfl⟩
    exact ⟨c - -c, Prod.ext (sub_self j).symm rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := twice_onto h y
    exact ⟨(0,z),Prod.ext (sub_self (0 : J)) (sub_neg_eq_add z z)⟩

omit [AddCommGroup J] [Fintype J] in
lemma has_subgroup [IsAddCyclic C] {d e : ℕ} (m : Fintype.card C = d*e) :
    ∃ H : AddSubgroup C, Fintype.card H = d ∧ Fintype.card (C ⧸ H) = e := by
  obtain ⟨g,h⟩ := IsAddCyclic.exists_generator (α := C)
  have a : addOrderOf g = Fintype.card C := by
    rw [← Fintype.card_zmultiples]
    exact Fintype.card_congr (Equiv.ofBijective (AddSubgroup.zmultiples g).subtype
      ⟨Subtype.val_injective,fun x => ⟨⟨x,h x⟩,rfl⟩⟩)
  have b := Fintype.card_pos (α := C)
  rw [m] at b
  let H := AddSubgroup.zmultiples (e • g)
  have s : Fintype.card H = d := by
    rw [Fintype.card_zmultiples,addOrderOf_nsmul,a,m,Nat.gcd_eq_right (dvd_mul_left e d),
      Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left b)]
  refine ⟨H,s,?_⟩
  have z := (Atlas.quotient H).size
  rw [s,m,mul_comm] at z
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_right b) z.symm

end UnitRank
