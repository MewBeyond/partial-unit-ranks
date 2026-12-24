import Ranks.TwoSamples
import Ranks.Projection

/-!
# Ranks of unit logarithms on selected embeddings

Let $`E/\mathbb{Q}`$ be finite Galois with group $`A\rtimes\langle c\rangle`$, where $`A`$ is abelian and complex conjugation $`c`$ has order two. For every subfield and every subset of its embeddings we study the generic rank on the invariant augmentation. The generic results over algebraically closed fields of characteristic zero and the realization of the groups and row sets are unconditional. Equality with actual unit logarithm ranks at a prime $`p`$ assumes only U. For a fixed embedding $`\iota_p\colon\overline{\mathbb{Q}}\hookrightarrow\mathbb{C}_p`$ and the logarithm given by the series near one with $`\log_p p=0`$, U asserts that any finite list of rationally independent logarithms of global units of $`E`$ is algebraically independent over $`\iota_p(\overline{\mathbb{Q}})`$.

When the fixing subgroup meets $`Ac`$, the rank is a minimum of sums of character ranks and a pair count, less a correction of zero or one. The least minimizer detects the correction on all slices simultaneously.

For the field fixed by $`c`$, prime slice order, order one or cyclic interval slices give a closed formula. Every odd composite slice order admits unbounded rank gaps at identical slice sizes as the number of slices grows.

For every reflection subfield we give the exact minimum at each row count, including zero, without a cyclicity restriction. We minimize over embedding sets, which need not be unions of whole places at a prescribed prime.

For cyclic $`A`$ with $`c`$ acting by inversion, every subfield has full possible rank on every embedding set.

All labels use a rotation followed by the indicated power of conjugation.
Characters are additive in the dual index, so index zero is the constant.
The matrices themselves have entries in a field. Maximum means that one
functional attains the bound and every functional satisfies it.

The classical arithmetic data are separate arguments.
* Frame is the specified Galois extension, labelling and complex embedding.
  Fundamental describes a basis of the subfield units modulo torsion.
* Lattice clears denominators in the equivariant Dirichlet isomorphism.
  LocallyFaithful uses injectivity on a small group of principal units.
* LocalData records the product of local fields, its projections and logarithm,
  the image of the rationalized unit closure and the ray exact sequence.
* Progressions, GaussianReciprocity and SplitPrimes serve only the examples.
  The Gaussian ray data precede both cyclic quotients.

The only conjectural argument is Arithmetic.U. It is restricted to global
units in Theorem 1.1 (thm:padic-logarithms), lines 199–211 of
openai/math, preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/build/main.tex
at commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
Git blob aff3fd1bd22cec020fe20724e7f83ce46ab4d414.
The selected-place corollary and proper-minor result are not inputs.
-/

noncomputable section
namespace UnitRank
namespace Article

open Finset Module
open scoped Classical
set_option autoImplicit false

variable {A C J : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup J]
  [Fintype A] [Fintype C] [Fintype J] {m : Motion A}
  (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

variable (H : Fixer m) {x : A} (h : (true,x) ∈ H.group)
  {a : Atlas H.Q C J} (q : (H.mirror h).Uses a)

include q in
theorem one (I : Finset H.Q) :
    let D := (H.mirror h).dead K a
    let S := a.splitRows I
    ∃ W, LeastBill D S W ∧
      (penalty S W = 1 ↔ ∃ U, Minimizes D S U ∧ ∀ j, exposed (S j) U) ∧
      Maximum (H.assess K H.rot I) (bill D S W - penalty S W) := by
  intro D S
  obtain ⟨W,u,e⟩ := (((H.mirror h).spectrum K q).reduction S).attained
  refine ⟨W,u,u.loss,?_⟩
  change _ + _ = bill D S W at e
  rw [← e,Nat.add_sub_cancel]
  exact H.mirror_value h q I

theorem two (m : Motion A) {b : Atlas A C J} (z : m.pivot.Uses b) (I : Finset A)
    (t : Fintype.card C = 1 ∨ (Fintype.card C).Prime ∨
      ∀ j, (b.splitRows I j).Nonempty → Interval (b.splitRows I j)) :
    Maximum (m.central.assess K (fun i => (false,i)) I)
      (min #I (Fintype.card J * (Fintype.card C-1) / 2 +
        min (occupied (b.splitRows I)) (Fintype.card J-1))) := by
  have o : (m.pivot.spectrum K z).D = {0} :=
    m.pivot.dead_small z m.pivot.B.zero_mem
  have v := m.on_center K z I
  rwa [Spectrum.closed _ _ (by rw [o,card_singleton]) t,← b.layout_card,b.layout_split,
    Spectrum.cost,pairsBudget,o,card_singleton] at v

theorem two_gap [IsAddCyclic C] (od : Odd (Fintype.card C)) {d e : ℕ}
    (p : Fintype.card C = d*e) (a : 1 < d) (b : 1 < e) (n : ℕ) :
    ∃ (h : ℕ) (_h : NeZero h) (U V : ZMod h → Finset C),
      let r := (productSystem K (ZMod h) C od).value
      (∀ j, #(U j) = #(V j)) ∧ r V + n < r U :=
  arbitrary_gap K C od p a b n

include q in
theorem three (k : ℕ) (l : k ≤ Fintype.card H.Q) :
    let d := #((H.mirror h).dead K a)
    let f := Fintype.card J
    let M := Fintype.card C
    let b := f*(M-d)/2
    IsLeast {r | ∃ I, #I = k ∧ Maximum (H.assess K H.rot I) r}
      (min (k-(d-1)*k/M) (b + min ((k+M-1)/M) (f-1))) := by
  let s := (H.mirror h).spectrum K q
  have g : Evaluated s (fun I => s.value (a.splitRows I)) := fun _ => rfl
  have d : #s.D ≤ 2 := ((H.mirror h).index K q).elim (fun e => e.le.trans (by decide)) Eq.le
  have v := g.worst_case d k l
  constructor
  · obtain ⟨I,p,e⟩ := v.1
    refine ⟨I,p,?_⟩
    change Maximum _ (worst k (Fintype.card C) #s.D (Fintype.card J) s.cost)
    rw [← e]
    exact H.mirror_value h q I
  · rintro r ⟨I,i,e⟩
    exact v.2 ⟨I,i,(H.mirror_value h q I).unique e⟩

theorem four [IsAddCyclic A] (n : ∀ x, m.τ x = -x) :
    (H.NoFlip ∧ H.Transversal H.liftLabel ∧ H.Complete K H.liftLabel) ∨
    ((∃ x, (true,x) ∈ H.group) ∧ H.Transversal H.rot ∧ H.Complete K H.rot) :=
  H.dihedral K n

omit [IsAlgClosed K] in
/-- Passage to any subset of actual embeddings by an arbitrary transversal. -/
theorem actual {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [NumberField E]
    [IsGalois ℚ E] (P : Arithmetic p E) (G : Frame m E)
    (D : Lattice G.action) (v : LocallyFaithful P.logUnit) (u : P.U)
    {β : Type*} [Fintype β] {b : β → UnitsOf (G.field H)} (hb : Fundamental b)
    {ι : Type*} [Fintype ι] {rep : ι → Label A} (t : H.Transversal rep)
    (I : Finset (G.field H →ₐ[ℚ] ℂ_[p])) :
    ∃ R : Finset ι, R.image (fun i => G.atLabel H P.emb (rep i)) = I ∧
      Maximum (H.assess K rep R) (P.rank b I) := by
  let e := Equiv.ofBijective _ (G.complete_labels H P.emb t)
  obtain ⟨R,rfl⟩ := e.finsetCongr.surjective I
  refine ⟨R,?_,?_⟩
  · exact (Finset.map_eq_image e.toEmbedding R).symm
  · change Maximum _ (P.rank b (R.map e.toEmbedding))
    rw [P.by_labels]
    exact G.peak P H rep D hb v u K R

end Article
end UnitRank
