import Ranks.AllSubgroups

/-! The reduced formula and both extrema as functions of embedding subsets. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]
  [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]
  (s : Spectrum a K)

/-- A function of actual row sets, indexed by the ambient rotation labels. -/
def Evaluated (r : Finset A → ℕ) := ∀ I, r I = s.value (a.splitRows I)

namespace Evaluated
variable {s} {r : Finset A → ℕ} (v : Evaluated s r)
include v

theorem reduced (I : Finset A) :
    Answer s.D (a.splitRows I) (r I) := by
  rw [v I]
  exact s.reduction _

theorem worst_case (ds : #s.D ≤ 2) (k : ℕ) (h : k ≤ Fintype.card A) :
    IsLeast {n | ∃ I, #I = k ∧ r I = n}
      (worst k (Fintype.card C) #s.D (Fintype.card J) s.cost) := by
  rw [a.size] at h
  have e := s.worst_rank ds k h
  obtain ⟨U,f,g⟩ := e.1
  refine ⟨⟨a.layout U,(a.layout_card U).trans f,?_⟩,?_⟩
  · rw [v,a.split_layout,g]
  · rintro y ⟨I,w,rfl⟩
    exact e.2 ⟨_,by rw [← a.layout_card (a.splitRows I),a.layout_split,w],(v I).symm⟩

theorem simple (one : #s.D = 1) (I : Finset A)
    (h : Fintype.card C = 1 ∨ (Fintype.card C).Prime ∨
      ∀ j, (a.splitRows I j).Nonempty → Interval (a.splitRows I j)) :
    r I = min #I (s.cost + min (occupied (a.splitRows I)) (Fintype.card J-1)) := by
  rw [v,s.closed _ one h,← a.layout_card (a.splitRows I),a.layout_split]

omit [Rooted K] [CharZero K] in
theorem at_layout (U : J → Finset C) : r (a.layout U) = s.value U := by
  rw [v,a.split_layout]
end Evaluated

namespace Fixer
variable {m : Motion A} (H : Fixer m) {x : A} (h : (true,x) ∈ H.group)
   {u : Atlas H.Q C J}

theorem exact_mirror (b : (H.mirror h).Uses u) {r : Finset H.Q → ℕ}
    (g : ∀ I, Maximum (H.assess K H.rot I) (r I)) :
    Evaluated ((H.mirror h).spectrum K b) r :=
  fun I => (g I).unique (H.mirror_value h b I)

end Fixer

end UnitRank
