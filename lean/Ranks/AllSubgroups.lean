import Ranks.Labels
import Ranks.Inversion
import Ranks.Dichotomy

/-! Unconditional generic ranks on the fixed subspaces for all subgroups. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Fixer
variable {m : Motion A} (H : Fixer m)
  [Fintype A] [Rooted K] [CharZero K]

def assess (K : Type*) [Field K] {ι : Type*} (rep : ι → Label A) (I : Finset ι) :=
  seen m.τ (H.fixedSpace K) (fun i : I => rep i)

def Complete (K : Type*) [Field K] {ι : Type*} (rep : ι → Label A) : Prop :=
  ∀ I, Maximum (H.assess K rep I) (min #I (finrank K (H.fixedSpace K)))

variable {C J : Type*} [AddCommGroup C] [AddCommGroup J] [Fintype C] [Fintype J]
  {a : A} (h : (true,a) ∈ H.group) {b : Atlas H.Q C J}

omit [Fintype A] in
lemma quotient_cyclic [IsAddCyclic A] : IsAddCyclic H.Q := by
  obtain ⟨g,t⟩ := IsAddCyclic.exists_generator (α := A)
  refine ⟨⟨H.out g,fun y => ?_⟩⟩
  obtain ⟨x,rfl⟩ := H.onto y
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (t x)
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,(map_zsmul H.out n g).symm⟩

theorem mirror_value (u : (H.mirror h).Uses b) (I : Finset H.Q) :
    Maximum (H.assess K H.rot I)
      (((H.mirror h).spectrum K u).value (b.splitRows I)) := by
  apply H.quotient_max (H.stable_flip h) (H.reflection_map h) (rotRows I)
  exact mirror_seen b (H.mirror h) u I

theorem mirror_dim (u : (H.mirror h).Uses b) :
    finrank K (H.fixedSpace K) =
      ((H.mirror h).spectrum K u).cost + (Fintype.card J-1) := by
  rw [H.reflection_map h,H.dim_pull,(H.mirror h).plus_dimension u]

theorem no_flip_dim (n : ∀ x, m.τ x = -x) (y : H.NoFlip) :
    finrank K (H.fixedSpace K) = Fintype.card H.Q - 1 := by
  rw [H.rotations_map (H.stable_neg n) y,H.dim_pull,aug_dimension]

variable [IsAddCyclic A]

theorem rotation_complete (K : Type*) [Field K] [Rooted K] [CharZero K]
    (n : ∀ x, m.τ x = -x) (y : H.NoFlip) : H.Complete K H.liftLabel := by
  letI := H.quotient_cyclic
  intro I
  rw [H.no_flip_dim n y]
  exact H.quotient_max (H.stable_neg n) (H.rotations_map (H.stable_neg n) y)
    (fun i : I => i.val) (rotation_max _ (H.motion_neg n) I)

include h in
theorem mirror_complete (K : Type*) [Field K] [Rooted K] [CharZero K]
    (n : ∀ x, m.τ x = -x) : H.Complete K H.rot := by
  letI := H.quotient_cyclic
  intro I
  let q := H.mirror h
  let b := Atlas.quotient q.C
  have u : (H.mirror h).Uses b := q.canonical
  have l : seats (b.splitRows I) = #I := by rw [← b.layout_card,b.layout_split]
  have t := H.mirror_value (K := K) h u I
  rwa [reflected_dihedral _ _ u (H.mirror_neg h n),l,← H.mirror_dim h u] at t

theorem dihedral (K : Type*) [Field K] [Rooted K] [CharZero K]
    (n : ∀ x, m.τ x = -x) :
    (H.NoFlip ∧ H.Transversal H.liftLabel ∧ H.Complete K H.liftLabel) ∨
    ((∃ x, (true,x) ∈ H.group) ∧ H.Transversal H.rot ∧ H.Complete K H.rot) := by
  by_cases g : H.NoFlip
  · exact Or.inl ⟨g,H.rotation_reps n g,H.rotation_complete K n g⟩
  unfold NoFlip at g
  push Not at g
  obtain ⟨x,hx⟩ := g
  exact Or.inr ⟨⟨x,hx⟩,H.reflection_reps hx,H.mirror_complete hx K n⟩

end Fixer

end UnitRank
