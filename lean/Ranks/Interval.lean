import Ranks.Cycle
import Ranks.Minors

/-! Full minors on intervals in any generator order. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] [Fintype A] {K : Type*} [Field K]

def Interval (s : Finset A) : Prop :=
  ∃ g a : A, Generates g ∧ ∀ i < #s, a + i • g ∈ s

lemma Interval.sharp {s : Finset A} (K : Type*) [Field K] (t : Interval s) :
    Sharp K s := by
  obtain ⟨g,a,c,e⟩ := t
  apply sharp_from
  intro n h w hw
  let row := fun i : Fin n => (⟨a + i.val • g, e _ (i.isLt.trans_le h)⟩ : s)
  apply LinearIndependent.of_comp (LinearMap.funLeft K K row)
  have eq :
      ⇑(LinearMap.funLeft K K row) ∘ (fun i => four s (w i)) =
        fun i j => w i a * w i g ^ j.val := by
    funext i j
    change w i (a + j.val • g) = _
    rw [AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
  rw [eq]
  exact power_rows _ (c.equal.comp hw) _ (fun i => char_ne (w i) a)

def runSet (g a : A) (n : ℕ) := (range n).image fun i => a + i • g

lemma run_card {g : A} (c : Generates g) (a : A) {n : ℕ} (h : n ≤ Fintype.card A) :
    #(runSet g a n) = n := by
  rw [runSet,card_image_iff.mpr,card_range]
  intro i hi j hj e
  exact c.inj ((mem_range.mp hi).trans_le h) ((mem_range.mp hj).trans_le h)
    (add_left_cancel e)

lemma run_interval {g : A} (c : Generates g) (a : A) {n : ℕ} (h : n ≤ Fintype.card A) :
    Interval (runSet g a n) := by
  refine ⟨g,a,c,fun i l => mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩⟩
  rwa [run_card c a h] at l

lemma singleton_sharp (K : Type*) [Field K] [Rooted K]
    (one : Fintype.card A = 1) (s : Finset A) : Sharp K s := by
  by_cases e : s = ∅
  · rw [e];exact Sharp.empty
  have z := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have := card_le_univ s
  rw [eq_univ_of_card s (by omega)]
  exact Sharp.full

end UnitRank
