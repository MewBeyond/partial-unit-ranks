import Ranks.Motion

/-! Arbitrary fixing subgroups, their rotations and the norm on the unit representation. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

structure Fixer (m : Motion A) where
  group : Finset (Label A)
  one : Motion.unit A ∈ group
  prod : ∀ {x y}, x ∈ group → y ∈ group → m.mul x y ∈ group
  inv : ∀ {x}, x ∈ group → m.inv x ∈ group

namespace Fixer
variable {m : Motion A} (H : Fixer m)

lemma perm_sum {V : Type*} [AddCommMonoid V] (v : Label A → V)
    {g : Label A} (s : g ∈ H.group) :
    ∑ x ∈ H.group, v (m.mul g x) = ∑ x ∈ H.group, v x := by
  refine sum_bij (fun x _ => m.mul g x) (fun _ t => H.prod s t)
    (fun _ _ _ _ e => m.left_cancel e) (fun y h => ?_) (fun _ _ => rfl)
  exact ⟨m.mul (m.inv g) y,H.prod (H.inv s) h,by simp only [← m.assoc,m.mul_inv,m.one_mul]⟩

def rotations : AddSubgroup A where
  carrier := {x | (false,x) ∈ H.group}
  zero_mem' := H.one
  add_mem' h g := H.prod h g
  neg_mem' h := H.inv h

def NoFlip := ∀ x, (true,x) ∉ H.group

lemma stable {a : A} (h : (true,a) ∈ H.group) {x : A} (g : x ∈ H.rotations) :
    m.τ x ∈ H.rotations := by
  have y := H.prod (H.prod h (show (false,x) ∈ H.group from g)) (H.inv h)
  simpa [Motion.mul,Motion.inv,m.invol,rotations] using y

lemma flip_sq {a : A} (h : (true,a) ∈ H.group) : a + m.τ a ∈ H.rotations := H.prod h h

lemma flip_diff {a x : A} (h : (true,a) ∈ H.group) (g : (true,x) ∈ H.group) :
    x-a ∈ H.rotations := by
  have y := H.prod g (H.inv h)
  simpa [Motion.mul,Motion.inv,m.invol,rotations,sub_eq_add_neg] using y

variable [Fintype A]

def fixedSpace (K : Type*) [Field K] : Submodule K (A → K) where
  carrier := {v | v ∈ aug K A ∧ ∀ z ∈ H.group, act K m.τ z v = v}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨Submodule.add_mem _ a c,fun z h => by rw [map_add,b z h,d z h]⟩
  smul_mem' := by
    rintro r x ⟨a,b⟩
    exact ⟨Submodule.smul_mem _ r a,fun z h => by rw [map_smul,b z h]⟩

lemma fixed_iff {v : A → K} :
    v ∈ H.fixedSpace K ↔ v ∈ aug K A ∧ ∀ z ∈ H.group, act K m.τ z v = v := Iff.rfl

def average (K : Type*) [Field K] := ∑ z ∈ H.group, act K m.τ z

lemma average_mem {v : A → K} (h : v ∈ aug K A) :
    H.average K v ∈ H.fixedSpace K := by
  rw [average,LinearMap.sum_apply,H.fixed_iff]
  constructor
  · apply Submodule.sum_mem
    exact fun z _ => (act_sum m.τ z v).trans (aug_iff.mp h)
  · intro g t
    rw [map_sum]
    simp_rw [← m.act_mul]
    exact H.perm_sum (fun z => act K m.τ z v) t

lemma average_fix {v : A → K} (h : v ∈ H.fixedSpace K) :
    H.average K v = (#H.group : K) • v := by
  rw [average,LinearMap.sum_apply,sum_congr rfl (H.fixed_iff.mp h).2,sum_const,Nat.cast_smul_eq_nsmul]

end Fixer

end UnitRank
