import Ranks.Gaussian

/-! Descent through the ray kernel and independence of the two cyclic factors. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open scoped ComplexConjugate
variable {h m ℓ r : ℕ} {E : Type*} [Field E] [NumberField E]

namespace GaussianRay
variable (S : GaussianRay ℓ r E) (t : Moduli h m ℓ r)

def send (x : Label (Residue ℓ r)) : Label (ZMod h × ZMod m) := (x.1,t.fold x.2)

lemma send_mul (x y : Label (Residue ℓ r)) :
    send t (concat x y) = (factorMotion h m).mul (send t x) (send t y) := by
  rcases x with ⟨_|_,a⟩ <;> simp [concat,send,Motion.mul,t.equivariant]

lemma ray_eq {x y : Residue ℓ r} (e : S.ray x = S.ray y) : t.fold x = t.fold y := by
  have l : S.ray (x-y) = 1 := mul_right_cancel ((S.diff x y).trans (e.trans (one_mul _).symm))
  have b := S.kernel _ l
  exact sub_eq_zero.mp ((map_sub t.fold x y).symm.trans (t.kills_units _ b.1 b.2))

lemma constant {x y : Label (Residue ℓ r)} (e : S.word x = S.word y) :
    send t x = send t y := by
  rcases x with ⟨_|_,x⟩ <;> rcases y with ⟨_|_,y⟩
  · exact Prod.ext rfl (S.ray_eq t e)
  · exact (S.separate x y e).elim
  · exact (S.separate y x e.symm).elim
  · exact Prod.ext rfl (S.ray_eq t (mul_right_cancel (show S.ray x * S.c = S.ray y * S.c from e)))

def out (g : E ≃ₐ[ℚ] E) := send t (S.onto g).choose

lemma on_word (x : Label (Residue ℓ r)) : S.out t (S.word x) = send t x :=
  S.constant t (S.onto _).choose_spec

def quotient : Presentation (factorMotion h m) E where
  label := S.out t
  onto := by
    rintro ⟨b,x⟩
    obtain ⟨y,rfl⟩ := t.onto x
    exact ⟨_,S.on_word t (b,y)⟩
  law := by
    intro x y
    obtain ⟨a,rfl⟩ := S.onto x
    obtain ⟨b,rfl⟩ := S.onto y
    rw [← S.multiply,S.on_word,S.on_word,S.on_word,send_mul]
  arch := S.arch
  conjAut := S.c
  conjAct := S.conjAct
  conjLabel := by simpa [word,send,S.zero] using S.on_word t (true,0)

end GaussianRay

end UnitRank
