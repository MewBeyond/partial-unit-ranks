import Ranks.SliceSpan

/-! Dropping the global constant leaves precisely the balanced slice constants. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {J C K : Type*} [Field K] [AddCommGroup C]
  (S : J → Finset C)

def repeatOn : (J → K) →ₗ[K] Rows S K := multBy 1

omit [AddCommGroup C] in
lemma repeat_val (f : J → K) (j : J) : repeatOn S f j = f j • (1 : S j → K) := rfl

variable [Fintype J]

def balanced : Submodule K (Rows S K) where
  carrier := {x | ∃ f : J → K, (∑ j, f j) = 0 ∧ repeatOn S f = x}
  add_mem' := by
    rintro _ _ ⟨f,h,rfl⟩ ⟨g,u,rfl⟩
    exact ⟨f+g,by simp [sum_add_distrib,h,u],map_add ..⟩
  zero_mem' := ⟨0,by simp,map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨f,h,rfl⟩
    exact ⟨c • f,by simp [← mul_sum,h],map_smul ..⟩

lemma absorb [CharZero K] [Nonempty J] (W : Finset (Ch K C)) :
    (1 : Rows S K) ∉ balanced S ⊔ pieces S W ↔ ∀ j, exposed (S j) W := by
  classical
  constructor
  · intro h j bad
    let f : J → K := fun i => 1 - (Pi.single j (Fintype.card J : K) : J → K) i
    have eq : ∑ i, f i = 0 := by simp [f,sum_sub_distrib]
    refine h (Submodule.mem_sup.mpr ⟨repeatOn S f,⟨f,eq,rfl⟩,1-repeatOn S f,
      mem_pieces.mpr ?_,add_sub_cancel ..⟩)
    intro i
    rw [Pi.sub_apply,repeat_val]
    by_cases u : i = j
    · subst i
      exact (cols K (four (S j)) W).sub_mem bad (Submodule.smul_mem _ _ bad)
    · have e : f i = 1 := by simp [f,u]
      rw [e,one_smul]
      exact sub_self (1 : S i → K) |>.symm ▸ (cols K (four (S i)) W).zero_mem
  · intro h hm
    obtain ⟨_,⟨f,hf,rfl⟩,z,hz,e⟩ := Submodule.mem_sup.mp hm
    have he : ∀ j, f j = 1 := by
      intro j
      have a : (1 - f j) • (1 : S j → K) ∈ cols K (four (S j)) W := by
        rw [sub_smul,one_smul,← repeat_val S f]
        have m : repeatOn S f j + z j = 1 := congrFun e j
        rw [← eq_sub_of_add_eq' m]
        exact mem_pieces.mp hz j
      by_contra ne
      exact h j (descaled (sub_ne_zero.mpr (Ne.symm ne)) a)
    simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one] at hf
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card J : K) ≠ 0) hf

namespace Atlas
variable {A : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup J]
    (a : Atlas A C J) [Rooted K] [CharZero K]

def fixed (K : Type*) [Field K] : Finset (Ch K A) :=
  (a.lifts {0}).erase 0

lemma fixed_eq : cols K (a.col S) (a.fixed K) = balanced S := by
  have e (η : Ch K J) : a.col S (a.liftChar η) = repeatOn S (η : J → K) := by
    ext j x
    change η (a.out (a.label j x)) = η j * 1
    rw [a.out_label,mul_one]
  refine le_antisymm (cols_le.mpr fun χ h => ?_) ?_
  · obtain ⟨ne,m⟩ := mem_erase.mp h
    obtain ⟨η,rfl⟩ := a.factor (mem_singleton.mp (a.mem_lifts.mp m))
    exact ⟨η,AddChar.sum_eq_zero_iff_ne_zero.mpr (by rintro rfl;exact ne (map_zero _)),(e η).symm⟩
  · rintro y ⟨f,hf,rfl⟩
    change f ∈ (cols K (a.col S) (a.fixed K)).comap (repeatOn S)
    refine zero_sum_span (fun η hη => ?_) hf
    rw [mem_comap,← e]
    apply col_mem
    refine mem_erase.mpr ⟨?_,by simp⟩
    exact fun h => hη (a.lift_inj (h.trans (map_zero _).symm))

end Atlas

end UnitRank
