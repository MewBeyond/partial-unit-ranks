import Ranks.Descend

/-! Pullback of observations and linear forms across the rotation quotient. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Fixer
variable {m : Motion A} (H : Fixer m)

def pull (K : Type*) [Field K] : (H.Q → K) →ₗ[K] (A → K) :=
  LinearMap.funLeft K K H.out

lemma pull_inj : Function.Injective (H.pull K) := by
  intro v w e
  funext y
  obtain ⟨x,rfl⟩ := H.onto y
  exact congrFun e x

lemma pull_act (s : H.Stable) (v : H.Q → K) (z : Label A) :
    act K m.τ z (H.pull K v) = H.pull K (act K (H.motion s).τ (H.dropLabel z) v) := by
  ext x
  exact congrArg v (H.descends s z x)

lemma pull_tests : Function.Surjective (fun L : Test K A => L.comp (H.pull K)) := by
  intro F
  let lift := LinearMap.funLeft K K H.quotient.pick
  exact ⟨F.comp lift,by
    ext v
    change F (fun x => v (H.out (H.quotient.pick x))) = F v
    simp only [show ∀ x, H.out (H.quotient.pick x) = x from H.quotient.sect]⟩

lemma pull_seen (s : H.Stable) {ι : Type*} (rows : ι → Label H.Q)
    (L : Test K A) :
    (readings m.τ (H.liftLabel ∘ rows) L).comp (H.pull K) =
      readings (H.motion s).τ rows (L.comp (H.pull K)) := by
  ext v i
  change L (act K m.τ (H.liftLabel (rows i)) (H.pull K v)) = _
  rw [H.pull_act s,H.drop_lift]
  rfl

variable [Fintype A]

lemma pull_total (v : H.Q → K) :
    ∑ x, H.pull K v x = (Fintype.card H.rotations : K) * ∑ y, v y := by
  rw [← Equiv.sum_comp H.quotient.chart,Fintype.sum_prod_type]
  have e (i : H.Q) (y : H.rotations) : H.pull K v (H.quotient.chart (i,y)) = v i :=
    congrArg v (H.quotient.out_label i y)
  simp only [e,sum_const,card_univ,nsmul_eq_mul,mul_sum]

lemma pull_augment [CharZero K] (v : H.Q → K) :
    H.pull K v ∈ aug K A ↔ v ∈ aug K H.Q := by
  rw [aug_iff,aug_iff,H.pull_total,mul_eq_zero,or_iff_right
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma pull_of_fixed [CharZero K] {v : A → K} (h : v ∈ H.fixedSpace K) :
    ∃ y ∈ aug K H.Q, H.pull K y = v := by
  let y := v ∘ H.quotient.pick
  have e : H.pull K y = v := by
    ext x
    let z := H.quotient.pick (H.out x)
    have t : z-x ∈ H.rotations := (H.out_eq z x).mp (H.quotient.sect _)
    have g := congrFun ((H.fixed_iff.mp h).2 (false,z-x) t) x
    change v (x+(z-x)) = v x at g
    rw [add_sub_cancel] at g
    exact g
  exact ⟨y,(H.pull_augment y).mp (e.symm ▸ (H.fixed_iff.mp h).1),e⟩
end Fixer

end UnitRank
