import Ranks.Costs

/-! The reduced minimum, least witness and one-dimensional correction. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {C J K : Type*} [AddCommGroup C] [Field K] [Fintype C] [Fintype J]

structure Minimizes (D : Finset (Ch K C)) (S : J → Finset C) (W : Finset (Ch K C)) : Prop where
  allowed : Allowed D W
  best : ∀ U, Allowed D U → bill D S W ≤ bill D S U

structure LeastBill (D : Finset (Ch K C)) (S : J → Finset C) (W : Finset (Ch K C)) : Prop
    extends Minimizes D S W where
  sub : ∀ U, Minimizes D S U → W ⊆ U

/-- Certificate for the value of the reduced minimum with the constant deleted. -/
structure Answer (D : Finset (Ch K C)) (S : J → Finset C) (r : ℕ) : Prop where
  bound : ∀ W, Allowed D W → r + penalty S W ≤ bill D S W
  attained : ∃ W, LeastBill D S W ∧ r + penalty S W = bill D S W

def Maximum {X : Type*} (f : X → ℕ) (n : ℕ) : Prop :=
  (∀ x, f x ≤ n) ∧ ∃ x, f x = n

lemma Maximum.unique {X : Type*} {f : X → ℕ} {n m : ℕ}
    (h : Maximum f n) (g : Maximum f m) : n = m := by
  obtain ⟨x,rfl⟩ := h.2
  obtain ⟨y,rfl⟩ := g.2
  exact le_antisymm (g.1 x) (h.1 y)

variable {S : J → Finset C} {W U D : Finset (Ch K C)} {r : ℕ}

lemma LeastBill.unique (h : LeastBill D S W) (g : LeastBill D S U) : W = U :=
  Subset.antisymm (h.sub U g.toMinimizes) (g.sub W h.toMinimizes)

lemma LeastBill.loss (h : LeastBill D S W) :
    penalty S W = 1 ↔ ∃ U, Minimizes D S U ∧ ∀ j, exposed (S j) U := by
  rw [penalty,ite_eq_left_iff]
  constructor
  · intro t
    refine ⟨W,h.toMinimizes,?_⟩
    by_contra ne
    exact Nat.zero_ne_one (t ne)
  · rintro ⟨U,q,e⟩ bad
    exact (bad fun j m => e j (cols_mono (h.sub U q) m)).elim

lemma Answer.unique {u : ℕ} (h : Answer D S r) (g : Answer D S u) : r = u := by
  obtain ⟨W,a,e⟩ := h.attained
  obtain ⟨U,b,f⟩ := g.attained
  obtain rfl := a.unique b
  exact Nat.add_right_cancel (e.trans f.symm)

lemma Answer.formula (h : Answer D S r) :
    ∃ W, LeastBill D S W ∧
      r = bill D S W - if ∃ U, Minimizes D S U ∧ ∀ j, exposed (S j) U then 1 else 0 := by
  obtain ⟨W,a,e⟩ := h.attained
  refine ⟨W,a,?_⟩
  split
  · rename_i y
    have := a.loss.mpr y
    omega
  · rename_i y
    have ne := mt a.loss.mp y
    unfold penalty at ne e
    split at e <;> simp_all

lemma Answer.upper (h : Answer D S r) (a : Allowed D W) : r ≤ bill D S W :=
  le_trans (Nat.le_add_right ..) (h.bound W a)

end UnitRank
