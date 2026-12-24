import Ranks.Characters

/-! The rational augmentation after scalar extension. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    {P : Submodule K V} {x : V}

lemma descaled {a : K} (ha : a ≠ 0) (e : a • x ∈ P) : x ∈ P := by
  simpa only [inv_smul_smul₀ ha] using P.smul_mem a⁻¹ e

lemma cols_range (K : Type*) [Field K] [Module K V] (v : α → V) (s : Finset α) :
    cols K v s = span K (Set.range (fun i : s => v i)) := by
  unfold cols
  congr 1
  ext a
  exact ⟨by rintro ⟨i,h,rfl⟩;exact ⟨⟨i,h⟩,rfl⟩,by rintro ⟨i,rfl⟩;exact ⟨i,i.property,rfl⟩⟩

lemma cols_indep {v : α → V} {s : Finset α}
    (h : LinearIndependent K (fun i : s => v i)) : finrank K (cols K v s) = #s := by
  rw [cols_range,finrank_span_eq_card h,Fintype.card_coe]

lemma scaled_congr (v : α → V) (s : Finset α) (a : α → K) (ha : ∀ i ∈ s, a i ≠ 0) :
    cols K (fun i => a i • v i) s = cols K v s := by
  refine le_antisymm (cols_le.mpr fun i hi => Submodule.smul_mem _ _ (col_mem hi)) ?_
  exact cols_le.mpr fun i hi => descaled (ha i hi)
    (col_mem (v := fun j => a j • v j) hi)

variable {A : Type*} [AddCommGroup A] [Fintype A] [CharZero K] [Rooted K]

lemma zero_sum_span {P : Submodule K (A → K)}
    (incl : ∀ χ : Ch K A, χ ≠ 0 → (χ : A → K) ∈ P)
    {v : A → K} (zero : ∑ x, v x = 0) : v ∈ P := by
  let trim : (A → K) →ₗ[K] (A → K) :=
    { toFun := fun f x => (Fintype.card A : K) * f x - ∑ y, f y
      map_add' := by
        intro f g; ext x
        simp only [Pi.add_apply,sum_add_distrib]; ring
      map_smul' := by
        intro c f; ext x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← mul_sum];ring }
  have top : P.comap trim = ⊤ := by
    refine char_expand fun χ => ?_
    change (fun x => (Fintype.card A : K) * χ x - ∑ y, χ y) ∈ P
    by_cases h : χ = 0
    · subst χ
      simp
      exact P.zero_mem
    · simp only [AddChar.sum_eq_zero_iff_ne_zero.mpr h,sub_zero]
      exact P.smul_mem _ (incl χ h)
  have hm : trim v ∈ P := show v ∈ P.comap trim by rw [top]; trivial
  change (fun x => (Fintype.card A : K) * v x - ∑ y, v y) ∈ P at hm
  simp only [zero, sub_zero] at hm
  exact descaled (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card A : K) ≠ 0) hm

def four (s : Finset A) (χ : Ch K A) : (s → K) := fun x => χ x

def pieceRank (s : Finset A) (W : Finset (Ch K A)) : ℕ :=
  finrank K (cols K (four s) W)

def exposed (s : Finset A) (W : Finset (Ch K A)) : Prop :=
  (1 : s → K) ∉ cols K (four s) W

omit [Fintype A] [CharZero K] [Rooted K] in
lemma piece_const (s : Finset A) (W : Finset (Ch K A)) :
    pieceRank s (insert 0 W) = pieceRank s W + if exposed s W then 1 else 0 := by
  rw [pieceRank,pieceRank,cols_insert,sup_comm,dim_sup_line]
  have e : four s (0 : Ch K A) = (1 : s → K) := rfl
  rw [e]
  unfold exposed
  split_ifs <;> rfl

omit [Fintype A] [CharZero K] [Rooted K] in
lemma exposed_ne {s : Finset A} {W : Finset (Ch K A)} (h : exposed s W) : s.Nonempty := by
  by_contra hs
  have eq : (1 : s → K) = 0 := funext fun i => (hs ⟨i,i.property⟩).elim
  exact h (eq.symm ▸ (cols K (four s) W).zero_mem)

end UnitRank
