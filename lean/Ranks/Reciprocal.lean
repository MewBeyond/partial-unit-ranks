import Ranks.Frequencies

/-! Signed Laurent exponents and a specialization isolating their unique supplier. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A : Type*} [AddCommGroup A] {K : Type*} [Field K]

def charge (U : Finset (Ch K A)) (ψ : Ch K A) : ℤ :=
  (if ψ ∈ U then 1 else 0) - if -ψ ∈ U then 1 else 0

lemma unique_supplier (U V : Finset (Ch K A)) (card : #V = #U)
    (disj : ∀ ψ ∈ U, -ψ ∉ U) (h : charge V = charge U) : V = U := by
  symm
  apply eq_of_subset_of_card_le _ card.le
  intro ψ m
  have z := congrFun h ψ
  simp only [charge,m,disj ψ m,↓reduceIte] at z
  by_contra b
  simp only [b,↓reduceIte] at z
  split at z <;> omega

abbrev NZ (K A : Type*) [Field K] [AddCommGroup A] := {ψ : Ch K A // ψ ≠ 0}

def switch {M : Type*} [AddCommGroup M] (b : Bool) (x : M) : M :=
  if b then -x else x

lemma switch_sq {M : Type*} [AddCommGroup M] (b : Bool) (x : M) :
    switch b (switch b x) = x := by cases b <;> simp [switch]

lemma switch_flip {M : Type*} [AddCommGroup M] (b : Bool) (x : M) :
    switch (!b) (switch b x) = -x := by cases b <;> simp [switch]

lemma switch_apply (b : Bool) (ψ : Ch K A) (a : A) :
    switch b ψ a = ψ (switch b a) := by cases b <;> rfl

def drow (X : Ch K A → K) (z : Bool × A) (χ : NZ K A) : K :=
  X (switch z.1 χ.val) * switch z.1 χ.val z.2

/-- Kill the selected frequencies on the larger row type. -/
def isolate (b : Bool) (U : Finset (Ch K A)) (ψ : Ch K A) : K :=
  if switch (!b) ψ ∈ U then 0 else 1

lemma isolated_small {b : Bool} {U : Finset (Ch K A)}
    (disj : ∀ ψ ∈ U, -ψ ∉ U) {z : Bool × A} (t : z.1 = b)
    {χ : NZ K A} (hc : χ.val ∈ U) :
    drow (isolate b U) z χ = χ.val (switch b z.2) := by
  rw [drow,isolate,t,switch_flip,if_neg (disj χ.val hc),one_mul,switch_apply]

lemma isolated_big {b : Bool} (U : Finset (Ch K A))
    {z : Bool × A} (t : z.1 = !b) (χ : NZ K A) :
    drow (isolate b U) z χ =
      if χ.val ∈ U then 0 else χ.val (switch (!b) z.2) := by
  rw [drow,isolate,t,switch_sq,switch_apply]
  split <;> simp

end UnitRank
