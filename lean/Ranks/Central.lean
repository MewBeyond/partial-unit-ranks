import Ranks.Statements
import Ranks.Gap

/-! Complex conjugation and the identity subgroup without quotient relabelling. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

namespace Motion

def pivot (m : Motion A) : Reflection A := ⟨m.τ,m.sq,0,by simp⟩

def central (m : Motion A) : Fixer m where
  group := {(false,0),(true,0)}
  one := mem_insert_self ..
  prod := by
    intro x y hx hy
    simp only [mem_insert,mem_singleton] at *
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [mul]
  inv := by
    intro x hx
    simp only [mem_insert,mem_singleton] at *
    rcases hx with rfl|rfl <;> simp [inv]

def trivial (m : Motion A) : Fixer m where
  group := {unit A}
  one := mem_singleton_self _
  prod := by
    intro x y hx hy
    rw [mem_singleton] at *
    rw [hx,hy,mul_one]
  inv := by
    intro x hx
    rw [mem_singleton] at *
    simp [hx,unit,inv]

variable (m : Motion A)
lemma central_reps : m.central.Transversal (fun x => (false,x)) := by
  constructor
  · rintro ⟨b,x⟩
    exact ⟨x,(b,0),by cases b <;> simp [central],Prod.ext (by cases b <;> rfl) (add_zero x)⟩
  · intro i j z hz e
    have a : i + z.2 = j := congrArg Prod.snd e
    simp only [central,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> simpa using a

lemma trivial_reps : m.trivial.Transversal id := by
  constructor
  · exact fun x => ⟨x,_,m.trivial.one,m.mul_one x⟩
  · intro i j z hz e
    rw [show z = unit A from mem_singleton.mp hz,mul_one] at e
    exact e

variable [Fintype A]

lemma central_space (K : Type*) [Field K] :
    m.central.fixedSpace K = m.pivot.plus K := by
  ext v
  rw [Fixer.fixed_iff,Reflection.plus_iff]
  constructor
  · exact fun h => ⟨h.1,h.2 _ (mem_insert_of_mem (mem_singleton_self _))⟩
  · refine fun h => ⟨h.1,?_⟩
    intro z hz
    simp only [central,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact m.act_one v
    · exact h.2

lemma whole_space (K : Type*) [Field K] :
    m.trivial.fixedSpace K = aug K A := by
  ext v
  rw [Fixer.fixed_iff]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro z hz
  rw [show z = unit A from mem_singleton.mp hz,m.act_one]

variable [Rooted K] [CharZero K]

theorem on_center (K : Type*) [Field K] [CharZero K] [Rooted K]
    {C J : Type*} [AddCommGroup C] [AddCommGroup J] [Fintype C] [Fintype J]
    {a : Atlas A C J} (h : m.pivot.Uses a) (I : Finset A) :
    Maximum (m.central.assess K (fun x => (false,x)) I)
      ((m.pivot.spectrum K h).value (a.splitRows I)) := by
  rw [Fixer.assess,m.central_space]
  exact mirror_seen a m.pivot h I

theorem on_whole (K : Type*) [Field K] [CharZero K] [Rooted K]
    [IsAddCyclic A] (n : ∀ x, m.τ x = -x) (R : Finset (Label A)) :
    Maximum (m.trivial.assess K id R) (min #R (Fintype.card A - 1)) := by
  rw [Fixer.assess,m.whole_space]
  exact rotation_max m.τ n R

end Motion

end UnitRank
