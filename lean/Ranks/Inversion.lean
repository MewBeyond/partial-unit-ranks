import Ranks.Product
import Ranks.Worst

/-! The difference subgroup has index at most two on cyclic inversion quotients. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {A T J K : Type*} [AddCommGroup A] [AddCommGroup T] [AddCommGroup J] [Field K]
  (q : Reflection A) {a : Atlas A T J}

namespace Reflection
variable [Fintype A] [Fintype T] [Fintype J]

omit [Fintype T] [Fintype J] in
lemma small_double [IsAddCyclic A] (n : ∀ x, q.τ x = -x) :
    Fintype.card (A ⧸ q.B) ≤ 2 := by
  let u := Atlas.quotient q.B
  obtain ⟨g,h⟩ := has_cycle (A := A)
  have z : u.out g + u.out g = 0 := by
    rw [← map_add,u.ker]
    have b := q.diff g
    rw [n,sub_neg_eq_add] at b
    exact ⟨⟨_,b⟩,rfl⟩
  have s : Function.Surjective (fun i : Bool => if i then u.out g else 0) := by
    intro x
    obtain ⟨i,t⟩ := h.2 (u.pick x)
    change i.val • g = u.pick x at t
    have v : i.val • u.out g = x := by rw [← map_nsmul,t,u.sect]
    rcases Nat.even_or_odd i.val with ⟨k,e⟩|⟨k,e⟩
    · rw [e,← two_mul,mul_comm,mul_smul,two_smul,z,smul_zero] at v
      exact ⟨false,v⟩
    · rw [e,add_smul,one_smul,mul_comm 2,mul_smul,two_smul,z,smul_zero,zero_add] at v
      exact ⟨true,v⟩
  exact (Fintype.card_le_of_surjective _ s).trans (by decide)

lemma inversion_index (K : Type*) [Field K] [Rooted K]
    [IsAddCyclic A] (h : q.Uses a) (n : ∀ x, q.τ x = -x) :
    Fintype.card J * #(q.dead K a) ≤ 2 := by
  have e := a.size.symm.trans (Atlas.quotient q.B).size
  rw [← q.index_mul K h,← mul_assoc] at e
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos e).le.trans (q.small_double n)

end Reflection

lemma two_index_bound {M f d k b : ℕ} (p : 0 < M) (j : 0 < f) (z : 0 < d)
    (i : f*d ≤ 2) (m : d ≤ M) (cap : k ≤ f*M) (cost : b*2 = f*(M-d)) :
    min k (b+(f-1)) ≤ worst k M d f b := by
  have q : f ≤ 2 := (Nat.le_mul_of_pos_right _ z).trans i
  have t : d ≤ 2 := (Nat.le_mul_of_pos_left _ j).trans i
  unfold worst
  apply le_min
  · rcases show d = 1 ∨ d = 2 by omega with rfl|rfl
    · simp
    · have : f = 1 := by omega
      subst f
      simp only [one_mul] at cost cap
      simp only [show (2:ℕ)-1 = 1 by rfl,one_mul]
      rcases lt_or_eq_of_le cap with l|l
      · rw [Nat.div_eq_of_lt l];omega
      · rw [l,Nat.div_self p];omega
  · by_cases g : k = 0
    · omega
    have w : 0 < ceiling k M := by
      by_contra! h
      have := (ceil_le p).mp h
      simp at this
      contradiction
    omega

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  {K : Type*} [Field K]
  [Fintype A] [Fintype C] [Fintype J] {a : Atlas A C J}
  [Rooted K] [CharZero K]
  (s : Spectrum a K) (S : J → Finset C)

namespace Spectrum

theorem small_index (i : Fintype.card J * #s.D ≤ 2) :
    s.value S = min (seats S) (s.cost + (Fintype.card J - 1)) := by
  have z : 0 < #s.D := card_pos.mpr ⟨0,s.zero⟩
  have d := (Nat.le_mul_of_pos_left (#s.D) Fintype.card_pos).trans i
  exact le_antisymm
    (le_min (s.endpoints S).1 ((s.endpoints S).2.trans
      (Nat.add_le_add_left (min_le_right ..) _)))
    ((two_index_bound Fintype.card_pos Fintype.card_pos z i s.room
       (seats_le S) s.cost_twice).trans (s.lower S d))

end Spectrum

theorem reflected_dihedral [IsAddCyclic A] (q : Reflection A)
    (h : q.Uses a) (n : ∀ x, q.τ x = -x) :
    (q.spectrum K h).value S =
      min (seats S) ((q.spectrum K h).cost + (Fintype.card J - 1)) :=
  (q.spectrum K h).small_index S (q.inversion_index K h n)

end UnitRank
