import Ranks.Pull
import Ranks.Dimensions

/-! The two exact descriptions of the subfield representation. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Fixer
variable {m : Motion A} (H : Fixer m)

variable [Fintype A] [CharZero K]

lemma pull_fixed (s : H.Stable) {y : H.Q → K} :
    H.pull K y ∈ H.fixedSpace K ↔ y ∈ aug K H.Q ∧
      ∀ z ∈ H.group, act K (H.motion s).τ (H.dropLabel z) y = y := by
  rw [H.fixed_iff,H.pull_augment]
  simp only [H.pull_act s,H.pull_inj.eq_iff]

omit [Fintype A] in
lemma project_rot (x : A) (h : (false,x) ∈ H.group) :
    H.dropLabel (false,x) = Motion.unit H.Q := Prod.ext rfl ((H.out_zero x).mpr h)

omit [Fintype A] in
lemma project_flip {a x : A} (h : (true,a) ∈ H.group) (t : (true,x) ∈ H.group) :
    H.dropLabel (true,x) = (true,H.out a) := Prod.ext rfl ((H.out_eq x a).mpr (H.flip_diff h t))

lemma rotations_map (s : H.Stable) (y : H.NoFlip) :
    H.fixedSpace K = (aug K H.Q).map (H.pull K) := by
  apply le_antisymm
  · exact fun _ h => H.pull_of_fixed h
  · rintro _ ⟨v,h,rfl⟩
    refine (H.pull_fixed s).mpr ⟨h,?_⟩
    rintro ⟨_|_,x⟩ hx
    · rw [H.project_rot _ hx,(H.motion s).act_one]
    · exact (y x hx).elim

lemma reflection_map {a : A} (h : (true,a) ∈ H.group) :
    H.fixedSpace K = ((H.mirror h).plus K).map (H.pull K) := by
  let s := H.stable_flip h
  apply le_antisymm
  · intro v hv
    obtain ⟨y,c,rfl⟩ := H.pull_of_fixed hv
    refine ⟨y,(H.mirror h).plus_iff.mpr ⟨c,?_⟩,rfl⟩
    exact ((H.pull_fixed s).mp hv).2 (true,a) h
  · rintro _ ⟨y,e,rfl⟩
    obtain ⟨j,u⟩ := (H.mirror h).plus_iff.mp e
    refine (H.pull_fixed s).mpr ⟨j,?_⟩
    rintro ⟨_|_,x⟩ hx
    · rw [H.project_rot _ hx,(H.motion s).act_one]
    · rw [H.project_flip h hx]
      exact u

omit [CharZero K] in
lemma dim_pull (P : Submodule K (H.Q → K)) :
    finrank K (P.map (H.pull K)) = finrank K P := by
  have j := projected_ker P (H.pull K)
  rwa [LinearMap.ker_eq_bot.mpr H.pull_inj,inf_bot_eq,finrank_bot,add_zero] at j

omit [CharZero K] in
lemma quotient_max {P : Submodule K (H.Q → K)} (s : H.Stable)
    (e : H.fixedSpace K = P.map (H.pull K))
    {ι : Type*} (rows : ι → Label H.Q) {r : ℕ}
    (f : Maximum (seen (H.motion s).τ P rows) r) :
    Maximum (seen m.τ (H.fixedSpace K) (H.liftLabel ∘ rows)) r := by
  refine f.change _ H.pull_tests ?_
  intro L
  rw [seen,e,← Submodule.map_comp,H.pull_seen s]
  rfl
end Fixer

end UnitRank
