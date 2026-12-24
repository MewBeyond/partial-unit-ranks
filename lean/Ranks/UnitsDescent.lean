import Ranks.Embeddings

/-! Integral descent from the ambient units to an arbitrary fixed field. -/

noncomputable section
namespace UnitRank

open Finset Module Submodule
open scoped Classical
set_option autoImplicit false

open NumberField
open scoped NumberField
variable {A : Type*} [AddCommGroup A] {m : Motion A} {E : Type*} [Field E]

/-- A basis of the actual ring-of-integers units modulo torsion. -/
structure Fundamental {β : Type*} [Fintype β] (b : β → UnitsOf E) : Prop where
  spans : ∀ u, ∃ c : β → ℤ, tors (u - ∑ i, c i • b i)
  free : ∀ c : β → ℤ, tors (∑ i, c i • b i) → ∀ i, c i = 0

lemma tors_iff {U V : Type*} [AddCommGroup U] [AddCommGroup V] (f : U →+ V)
    (h : Function.Injective f) (u : U) : tors (f u) ↔ tors u := by
  simp only [tors,← map_nsmul,show ∀ v, f v = 0 ↔ v = 0 from
    fun _ => ⟨fun e => h (e.trans (map_zero f).symm),fun e => e ▸ map_zero f⟩]

namespace Frame
variable [NumberField E] (G : Frame m E) (H : Fixer m)

def liftUnit := restrictUnits (G.field H).val.toRingHom

lemma lift_injective : Function.Injective (G.liftUnit H) := by
  intro u v e
  exact faithful_units ((G.field H).val.injective (congrArg underlying e))

def lower (u : UnitsOf E) (h : G.action.fixed H u) : 𝓞 (G.field H) :=
  ⟨⟨underlying u,(G.fixed_units H u).mp h⟩,
    (isIntegral_algebraMap_iff (algebraMap (G.field H) E).injective).mp
      (RingOfIntegers.isIntegral_coe u.toMul.val)⟩

theorem lift_iff (u : UnitsOf E) : G.action.fixed H u ↔ ∃ v, G.liftUnit H v = u := by
  constructor
  · intro h
    have t : G.action.fixed H (-u) := fun z hz => by rw [map_neg,h z hz]
    have b : G.lower H u h * G.lower H (-u) t = 1 := by
      apply RingOfIntegers.ext
      apply (G.field H).val.injective
      change underlying u * underlying (-u) = 1
      rw [← unit_product,add_neg_cancel]
      rfl
    exact ⟨Additive.ofMul ⟨_,_,b,(mul_comm _ _).trans b⟩,faithful_units rfl⟩
  · rintro ⟨v,rfl⟩
    exact (G.fixed_units H _).mpr (underlying v).property

theorem unit_basis {β : Type*} [Fintype β] {b : β → UnitsOf (G.field H)}
    (hb : Fundamental b) : G.action.UnitBasis H (G.liftUnit H ∘ b) where
  fixed i := (G.lift_iff H _).mpr ⟨b i,rfl⟩
  spans u e := by
    obtain ⟨v,rfl⟩ := (G.lift_iff H u).mp e
    obtain ⟨c,hc⟩ := hb.spans v
    exact ⟨c,by simpa only [map_sub,map_sum,map_zsmul,Function.comp_apply] using
      (tors_iff _ (G.lift_injective H) _).mpr hc⟩
  free c h := hb.free c ((tors_iff _ (G.lift_injective H) _).mp (by
    simpa only [map_sum,map_zsmul,Function.comp_apply] using h))

end Frame

end UnitRank
