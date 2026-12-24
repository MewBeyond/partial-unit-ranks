import Ranks.Action
import Mathlib.Tactic.Abel

/-! Semidirect product labels with the action in embedding order. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

structure Motion (A : Type*) [AddCommGroup A] where
  τ : A ≃+ A
  sq : Function.Involutive τ

namespace Motion

def inversion (A : Type*) [AddCommGroup A] : Motion A where
  τ := AddEquiv.neg A
  sq := neg_neg

def unit (A : Type*) [AddCommGroup A] : Label A := (false,0)

variable (m : Motion A)

lemma invol (x : A) : m.τ (m.τ x) = x := m.sq x

def mul (g h : Label A) : Label A :=
  (xor g.1 h.1,g.2 + if g.1 then m.τ h.2 else h.2)

def inv (g : Label A) : Label A := (g.1,if g.1 then -m.τ g.2 else -g.2)

@[simp] lemma mul_one (g : Label A) : m.mul g (unit A) = g := by
  rcases g with ⟨_|_,a⟩ <;> simp [mul,unit]

@[simp] lemma one_mul (g : Label A) : m.mul (unit A) g = g := by
  rcases g with ⟨_|_,a⟩ <;> simp [mul,unit]

@[simp] lemma inv_mul (g : Label A) : m.mul (m.inv g) g = unit A := by
  rcases g with ⟨_|_,a⟩ <;> simp [mul,unit,inv]

@[simp] lemma mul_inv (g : Label A) : m.mul g (m.inv g) = unit A := by
  rcases g with ⟨_|_,a⟩ <;> simp [mul,unit,inv,m.invol]

lemma assoc (g h k : Label A) :
    m.mul (m.mul g h) k = m.mul g (m.mul h k) := by
  rcases g with ⟨_|_,a⟩ <;> rcases h with ⟨_|_,b⟩ <;> rcases k with ⟨_|_,c⟩ <;>
    simp [mul,m.invol,add_assoc]

lemma left_cancel {g h k : Label A} (e : m.mul g h = m.mul g k) : h = k := by
  simpa only [← m.assoc,m.inv_mul,m.one_mul] using congrArg (m.mul (m.inv g)) e

lemma turn_mul (g h : Label A) (x : A) :
    turn m.τ (m.mul g h) x = turn m.τ h (turn m.τ g x) := by
  rcases g with ⟨_|_,a⟩ <;> rcases h with ⟨_|_,b⟩ <;>
    simp [mul,turn,m.invol,add_assoc]

lemma act_mul (g h : Label A) (v : A → K) :
    act K m.τ (m.mul g h) v = act K m.τ g (act K m.τ h v) := by
  ext x
  exact congrArg v (m.turn_mul g h x)

lemma act_one (v : A → K) : act K m.τ (unit A) v = v := by
  ext x
  exact congrArg v (add_zero x)

end Motion

end UnitRank
