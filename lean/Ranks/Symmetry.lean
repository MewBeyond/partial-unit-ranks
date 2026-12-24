import Ranks.Orbits
import Ranks.Balance

/-! Frequency shifts act before the global constant is deleted. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]

structure Spectrum (a : Atlas A C J) (K : Type*) [Field K] where
  σ : Ch K A →+ Ch K A
  D : Finset (Ch K C)
  inv : Function.Involutive σ
  neg : ∀ χ, a.res (σ χ) = -a.res χ
  fixed : ∀ χ, σ χ = χ ↔ a.res χ ∈ D

variable [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}

def scaleRows (S : J → Finset C) (η : Ch K J) : Rows S K ≃ₗ[K] Rows S K where
  toFun := fun v => multBy v (η : J → K)
  invFun v := multBy v (fun j => (-η) j)
  left_inv := by
    intro v; ext j y
    change (-η) j * (η j * v j y) = _
    rw [AddChar.neg_apply',inv_mul_cancel_left₀ (char_ne η _)]
  right_inv := by
    intro v; ext j y
    change η j * ((-η) j * v j y) = _
    rw [AddChar.neg_apply',mul_inv_cancel_left₀ (char_ne η _)]
  map_add' x y := funext fun j => smul_add (η j) (x j) (y j)
  map_smul' b v := funext fun j => smul_comm (η j) b (v j)

namespace Spectrum

variable (s : Spectrum a K)

omit [Fintype A] [Fintype C] [Fintype J] in
lemma zero : (0 : Ch K C) ∈ s.D := by
  simpa only [map_zero] using (s.fixed 0).mp (map_zero s.σ)

omit [Fintype A] [Fintype C] [Fintype J] in
lemma shift (χ : Ch K A) (η : Ch K J) :
    s.σ (χ + a.liftChar η) = s.σ χ + a.liftChar η := by
  rw [map_add,(s.fixed (a.liftChar η)).mpr (by rw [a.res_lift];exact s.zero)]

def blocks : Finset (Finset (Ch K A)) := pairs s.σ

omit [Fintype C] [Fintype J] in
lemma move {χ : Ch K A} : χ ∈ flat s.blocks ↔ a.res χ ∉ s.D := by
  rw [blocks,flat_pairs s.inv,ne_eq,s.fixed]

omit [Fintype C] [Fintype J] in
lemma shift_block (η : Ch K J) {p : Finset (Ch K A)} (hp : p ∈ s.blocks) :
    p.image (Equiv.addRight (a.liftChar η)) ∈ s.blocks := by
  obtain ⟨χ,h,rfl⟩ := mem_pairs.mp hp
  apply mem_pairs.mpr
  refine ⟨χ + a.liftChar η,by rw [s.shift]; exact fun u => h (add_right_cancel u),?_⟩
  simp only [pairOf,s.shift,image_insert,image_singleton,Equiv.coe_addRight]

end Spectrum

namespace Atlas

omit [Fintype C] [Fintype J] in
lemma scale_fixed (S : J → Finset C) (η : Ch K J) :
    (cols K (a.col S) (a.lifts {0})).map (scaleRows S η).toLinearMap =
      cols K (a.col S) (a.lifts {0}) := by
  have e : (a.lifts {0}).image (Equiv.addRight (a.liftChar η)) = a.lifts {0} := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ (Equiv.injective _)).ge
    intro φ hφ
    obtain ⟨χ,h,rfl⟩ := mem_image.mp hφ
    change χ + a.liftChar η ∈ a.lifts {0}
    simpa only [mem_lifts,map_add,res_lift,add_zero] using a.mem_lifts.mp h
  rw [cols_map]
  calc
    _ = cols K (a.col S) ((a.lifts {0}).image (Equiv.addRight (a.liftChar η))) := by
      rw [cols_image]
      exact cols_congr fun χ _ => a.twirl S χ η
    _ = _ := by rw [e]

end Atlas

end UnitRank
