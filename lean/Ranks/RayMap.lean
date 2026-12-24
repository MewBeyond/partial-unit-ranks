import Ranks.Product
import Ranks.Motion

/-! A simultaneous quotient of the inert and split residue groups. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {h m ℓ r : ℕ}

def factorMotion (h m : ℕ) : Motion (ZMod h × ZMod m) :=
  ⟨(productMirror (ZMod h) (ZMod m)).τ,(productMirror (ZMod h) (ZMod m)).sq⟩

abbrev Residue (ℓ r : ℕ) := ZMod (ℓ^2-1) × ZMod (r-1) × ZMod (r-1)

def actionOnResidues (x : Residue ℓ r) : Residue ℓ r := (ℓ • x.1,x.2.2,x.2.1)

structure Moduli (h m ℓ r : ℕ) : Prop where
  odd : Odd m
  large : 1 < ℓ
  inert : 4*m ∣ ℓ+1
  split : 4*h ∣ r-1

namespace Moduli
variable (t : Moduli h m ℓ r)

include t
lemma divides : m ∣ ℓ+1 := dvd_trans (dvd_mul_left _ _) t.inert

lemma inert_order : m ∣ ℓ^2-1 := by
  have z := t.large
  rw [show ℓ^2-1 = (ℓ+1)*(ℓ-1) by
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show 1 ≤ ℓ from by omega)
    rw [e,show 1+n-1=n by omega]
    exact Nat.sub_eq_of_eq_add (by ring)]
  exact dvd_mul_of_dvd_left t.divides _

lemma real_order : h ∣ r-1 := dvd_trans (dvd_mul_left _ _) t.split

def fold : Residue ℓ r →+ ZMod h × ZMod m where
  toFun x := ((ZMod.castHom t.real_order (ZMod h)) (x.2.1+x.2.2),
    (ZMod.castHom t.inert_order (ZMod m)) x.1)
  map_zero' := Prod.ext (by simp) (map_zero _)
  map_add' := by
    intro x y
    apply Prod.ext
    · let f := ZMod.castHom t.real_order (ZMod h)
      change f ((x.2.1+y.2.1)+(x.2.2+y.2.2)) = f _ + f _
      rw [← map_add f,add_add_add_comm]
    · exact map_add _ _ _

theorem onto : Function.Surjective t.fold := by
  rintro ⟨x,y⟩
  obtain ⟨b,rfl⟩ := ZMod.castHom_surjective t.real_order x
  obtain ⟨a,rfl⟩ := ZMod.castHom_surjective t.inert_order y
  exact ⟨(a,b,0),Prod.ext (congrArg (ZMod.castHom t.real_order (ZMod h)) (add_zero b)) rfl⟩

theorem equivariant (x : Residue ℓ r) :
    t.fold (actionOnResidues x) = (factorMotion h m).τ (t.fold x) := by
  have j : (ℓ : ZMod m) = -1 := by
    have b := (ZMod.natCast_eq_zero_iff (ℓ+1) m).mpr t.divides
    rw [Nat.cast_add,Nat.cast_one] at b
    exact eq_neg_of_add_eq_zero_left b
  refine Prod.ext (congrArg (ZMod.castHom t.real_order (ZMod h)) (add_comm _ _)) ?_
  change ZMod.castHom t.inert_order (ZMod m) (ℓ • x.1) =
    -ZMod.castHom t.inert_order (ZMod m) x.1
  rw [map_nsmul,nsmul_eq_mul,j,neg_one_mul]

theorem kills_units (x : Residue ℓ r) (a : 4 • x.1 = 0) (b : x.2.1+x.2.2 = 0) :
    t.fold x = 0 := by
  refine Prod.ext ((congrArg (ZMod.castHom t.real_order (ZMod h)) b).trans (map_zero _)) ?_
  have e := congrArg (ZMod.castHom t.inert_order (ZMod m)) a
  rw [map_nsmul,map_zero,nsmul_eq_mul] at e
  have u := (ZMod.isUnit_iff_coprime 4 m).mpr (t.odd.coprime_two_left.pow_left 2)
  exact u.mul_left_cancel (e.trans (mul_zero _).symm)
end Moduli

end UnitRank
