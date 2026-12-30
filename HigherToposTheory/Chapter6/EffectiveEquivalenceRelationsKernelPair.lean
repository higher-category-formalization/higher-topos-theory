module

public import HigherToposTheory.Chapter6.EffectiveEquivalenceRelationsComplete
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

import all HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import all HigherToposTheory.Chapter6.DiscreteObjectLimits

/-!
# A kernel-pair criterion for HTT Example 6.4.3.3

[HTT Example 6.4.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663)
(April 9, 2017 edition, printed p. 645, PDF p. 663):

> *If `D` is (the nerve of) an ordinary category, then giving a 1-efficient groupoid object `U_•` of
> `D` is equivalent to giving an object `U_0` of `D` and an equivalence relation `U_1` on `U_0`.*

`EffectiveEquivalenceRelationsComplete` identifies the essential image of the extraction functor
`oneEfficientGroupoidToRelation D` with the internal equivalence relations `E` for which the
related tuples of every length are representable (`HasFiniteChainRepresentations E`). This is a
condition on one relation in all degrees.

This file gives the corresponding condition on the category `D`, in degree two only. It follows
the argument described by `@u9lyfish` in
[Hub #3698](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3698#issuecomment-8126850733).
For an internal equivalence relation `E` with projections `s, t : R ⟶ X`, a kernel pair
`K ⇉ R` of `s` is an equivalence relation on `R` (`kernelPairRelation`), and a related
`(n + 2)`-tuple `(x₀, …, x_{n+1})` for `E` is the same as the `(n + 1)`-tuple of its edges
`(x₀, x₁), …, (x₀, x_{n+1})`, which are pairwise related for the new relation
(`RelationChainRep.ofKernelPair`). Induction on the degree, over all relations at once, gives
every degree.

## Main results

For every small category `D`, with no limit hypotheses, the following are equivalent.

* `oneEfficientGroupoidNerveComparison D` is a categorical equivalence
  (`isCategoricalEquivalence_oneEfficientGroupoidNerveComparison_iff`).
* `oneEfficientGroupoidToRelation D` is an equivalence of categories
  (`isEquivalence_oneEfficientGroupoidToRelation_iff`), or just essentially surjective
  (`essSurj_oneEfficientGroupoidToRelation_iff`).
* Every internal equivalence relation of `D` satisfies `HasFiniteChainRepresentations`
  (`forall_hasFiniteChainRepresentations_iff_forall_hasPullback_fst`).
* Every internal equivalence relation of `D` has a representing object for related triples
  (`forall_hasFiniteChainRepresentations_iff_forall_nonempty_relationChainRep_three`).
* For every internal equivalence relation `E` of `D`, the first projection `E.fst` has a kernel
  pair.

The quantifier over all relations matters: the induction applies the hypothesis to the new
relation `kernelPairRelation E h`, not to `E` again. For a single relation, representability of
related triples does not give the higher degrees.

`Examples/EffectiveEquivalenceRelationsKernelPair.lean` checks the criterion in both directions.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.EffectiveEquivalenceRelationsComplete

noncomputable section

variable {D : Type u} [Category.{v} D]

/-! ### Relatedness is an equivalence relation -/

/-- Every morphism into `E.obj` is related to itself. -/
theorem related_refl (E : InternalEquivalenceRelation D) {W : D} (a : W ⟶ E.obj) :
    Related E a a :=
  (E.isHomEquivalenceRelation.2 W).refl a

/-- Relatedness in `E` is symmetric. -/
theorem related_symm (E : InternalEquivalenceRelation D) {W : D} {a b : W ⟶ E.obj}
    (h : Related E a b) : Related E b a :=
  (E.isHomEquivalenceRelation.2 W).symm h

/-- Relatedness in `E` is transitive. -/
theorem related_trans (E : InternalEquivalenceRelation D) {W : D} {a b c : W ⟶ E.obj}
    (h₁ : Related E a b) (h₂ : Related E b c) : Related E a c :=
  (E.isHomEquivalenceRelation.2 W).trans h₁ h₂

/-- A family of morphisms into `E.obj` is pairwise related as soon as one member is related to
all of them. -/
theorem related_of_forall_related (E : InternalEquivalenceRelation D) {W : D} {I : Type}
    (a : I → (W ⟶ E.obj)) (i₀ : I) (h : ∀ i, Related E (a i₀) (a i)) (i j : I) :
    Related E (a i) (a j) :=
  related_trans E (related_symm E (h i)) (h j)

/-! ### The kernel pair of the first projection as a relation on `E.rel` -/

/-- A kernel pair `p₁, p₂ : K ⟶ E.rel` of the first projection `E.fst : E.rel ⟶ E.obj` is an
internal equivalence relation on `E.rel`: two edges of `E` are related when they have the same
first vertex. -/
@[expose] def kernelPairRelation (E : InternalEquivalenceRelation D) {K : D}
    {p₁ p₂ : K ⟶ E.rel} (h : IsKernelPair E.fst p₁ p₂) : InternalEquivalenceRelation D where
  obj := E.rel
  rel := K
  fst := p₁
  snd := p₂
  isHomEquivalenceRelation := isHomEquivalenceRelation_of_isKernelPair h

/-- Two morphisms into `E.rel` are related for `kernelPairRelation E h` exactly when their first
vertices agree. -/
theorem related_kernelPairRelation_iff (E : InternalEquivalenceRelation D) {K : D}
    {p₁ p₂ : K ⟶ E.rel} (h : IsKernelPair E.fst p₁ p₂) {W : D} (a b : W ⟶ E.rel) :
    Related (kernelPairRelation E h) a b ↔ a ≫ E.fst = b ≫ E.fst := by
  constructor
  · rintro ⟨s, rfl, rfl⟩
    exact (Category.assoc s p₁ E.fst).trans
      ((congrArg (s ≫ ·) h.w).trans (Category.assoc s p₂ E.fst).symm)
  · intro w
    exact ⟨h.lift a b w, h.lift_fst a b w, h.lift_snd a b w⟩

namespace RelationChainRep

/-- The `i`-th edge `(x₀, x_{i+1})` of the universal tuple of a chain representation of
`kernelPairRelation E h`, as a morphism into `E.rel`. -/
def ofKernelPairEdge (E : InternalEquivalenceRelation D) {K : D} {p₁ p₂ : K ⟶ E.rel}
    (h : IsKernelPair E.fst p₁ p₂) {I : Type}
    (A : RelationChainRep (kernelPairRelation E h) I) (i : I) : A.pt ⟶ E.rel :=
  A.leg i

/-- All edges of the universal tuple have the same first vertex. -/
theorem ofKernelPairEdge_fst (E : InternalEquivalenceRelation D) {K : D} {p₁ p₂ : K ⟶ E.rel}
    (h : IsKernelPair E.fst p₁ p₂) {I : Type}
    (A : RelationChainRep (kernelPairRelation E h) I) (i j : I) :
    ofKernelPairEdge E h A i ≫ E.fst = ofKernelPairEdge E h A j ≫ E.fst :=
  (related_kernelPairRelation_iff E h _ _).1 (A.rel i j)

/-- **Degree shift.** A representing object for related `(n + 1)`-tuples of the relation
`kernelPairRelation E h` on `E.rel` represents related `(n + 2)`-tuples of `E`. The tuple
`(x₀, …, x_{n+1})` corresponds to its edges `(x₀, x₁), …, (x₀, x_{n+1})`. -/
def ofKernelPair (E : InternalEquivalenceRelation D) {K : D} {p₁ p₂ : K ⟶ E.rel}
    (h : IsKernelPair E.fst p₁ p₂) {n : ℕ}
    (A : RelationChainRep (kernelPairRelation E h) (Fin (n + 1))) :
    RelationChainRep E (Fin (n + 2)) where
  pt := A.pt
  leg := Fin.cases (ofKernelPairEdge E h A 0 ≫ E.fst) (fun i ↦ ofKernelPairEdge E h A i ≫ E.snd)
  rel := by
    refine related_of_forall_related E _ 0 (fun i ↦ ?_)
    induction i using Fin.cases with
    | zero => exact related_refl E _
    | succ i => exact ⟨ofKernelPairEdge E h A i, ofKernelPairEdge_fst E h A i 0, rfl⟩
  uniq f g hfg := by
    refine A.uniq f g (fun i ↦ ?_)
    change f ≫ ofKernelPairEdge E h A i = g ≫ ofKernelPairEdge E h A i
    refine E.isHomEquivalenceRelation.1.right_cancellation _ _ ?_ ?_
    · have h0 : f ≫ ofKernelPairEdge E h A 0 ≫ E.fst = g ≫ ofKernelPairEdge E h A 0 ≫ E.fst :=
        hfg 0
      rw [Category.assoc, Category.assoc, ofKernelPairEdge_fst E h A i 0, h0]
    · have hi : f ≫ ofKernelPairEdge E h A i ≫ E.snd = g ≫ ofKernelPairEdge E h A i ≫ E.snd :=
        hfg i.succ
      rw [Category.assoc, Category.assoc, hi]
  existsLift {W} a ha := by
    choose r hr₁ hr₂ using fun i : Fin (n + 1) ↦ ha 0 i.succ
    obtain ⟨f, hf⟩ := A.existsLift r (fun i j ↦
      (related_kernelPairRelation_iff E h _ _).2 ((hr₁ i).trans (hr₁ j).symm))
    have hf' (i : Fin (n + 1)) : f ≫ ofKernelPairEdge E h A i = r i := hf i
    refine ⟨f, fun i ↦ ?_⟩
    induction i using Fin.cases with
    | zero =>
      change f ≫ ofKernelPairEdge E h A 0 ≫ E.fst = a 0
      rw [← Category.assoc, hf' 0, hr₁ 0]
    | succ i =>
      change f ≫ ofKernelPairEdge E h A i ≫ E.snd = a i.succ
      rw [← Category.assoc, hf' i, hr₂ i]

/-- **Degree two gives a kernel pair.** A representing object for related triples of `E` is a
kernel pair of the first projection `E.fst`, by the edges `(x₀, x₁)` and `(x₀, x₂)` of the
universal triple. -/
theorem exists_isKernelPair_fst {E : InternalEquivalenceRelation D}
    (A : RelationChainRep E (Fin 3)) :
    ∃ p₁ p₂ : A.pt ⟶ E.rel, IsKernelPair E.fst p₁ p₂ ∧
      p₁ ≫ E.fst = A.leg 0 ∧ p₁ ≫ E.snd = A.leg 1 ∧ p₂ ≫ E.snd = A.leg 2 := by
  obtain ⟨p₁, h₁f, h₁s⟩ := A.rel 0 1
  obtain ⟨p₂, h₂f, h₂s⟩ := A.rel 0 2
  have hmono := E.isHomEquivalenceRelation.1
  -- The triple of vertices of two edges with a common first vertex.
  let t {W : D} (a b : W ⟶ E.rel) : Fin 3 → (W ⟶ E.obj) :=
    Fin.cases (a ≫ E.fst) (Fin.cases (a ≫ E.snd) (fun _ ↦ b ≫ E.snd))
  have ht {W : D} (a b : W ⟶ E.rel) (w : a ≫ E.fst = b ≫ E.fst) (i j : Fin 3) :
      Related E (t a b i) (t a b j) := by
    refine related_of_forall_related E _ 0 (fun k ↦ ?_) i j
    fin_cases k
    · exact related_refl E _
    · exact ⟨a, rfl, rfl⟩
    · exact ⟨b, w.symm, rfl⟩
  have hlift {W : D} (a b : W ⟶ E.rel) (w : a ≫ E.fst = b ≫ E.fst) :
      ∃ m : W ⟶ A.pt, m ≫ p₁ = a ∧ m ≫ p₂ = b := by
    obtain ⟨m, hm⟩ := A.existsLift (t a b) (ht a b w)
    have hm0 : m ≫ A.leg 0 = a ≫ E.fst := hm 0
    have hm1 : m ≫ A.leg 1 = a ≫ E.snd := hm 1
    have hm2 : m ≫ A.leg 2 = b ≫ E.snd := hm 2
    refine ⟨m, hmono.right_cancellation _ _ ?_ ?_, hmono.right_cancellation _ _ ?_ ?_⟩
    · rw [Category.assoc, h₁f, hm0]
    · rw [Category.assoc, h₁s, hm1]
    · rw [Category.assoc, h₂f, hm0, w]
    · rw [Category.assoc, h₂s, hm2]
  have hw : p₁ ≫ E.fst = p₂ ≫ E.fst := h₁f.trans h₂f.symm
  refine ⟨p₁, p₂, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun s ↦ (hlift s.fst s.snd s.condition).choose)
    (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec.1)
    (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec.2)
    (fun s m hm₁ hm₂ ↦ ?_)⟩⟩, h₁f, h₁s, h₂s⟩
  obtain ⟨hc₁, hc₂⟩ := (hlift s.fst s.snd s.condition).choose_spec
  refine A.uniq _ _ (fun i ↦ ?_)
  fin_cases i
  · change m ≫ A.leg 0 = _ ≫ A.leg 0
    rw [← h₁f, ← Category.assoc, ← Category.assoc, hm₁, hc₁]
  · change m ≫ A.leg 1 = _ ≫ A.leg 1
    rw [← h₁s, ← Category.assoc, ← Category.assoc, hm₁, hc₁]
  · change m ≫ A.leg 2 = _ ≫ A.leg 2
    rw [← h₂s, ← Category.assoc, ← Category.assoc, hm₂, hc₂]

/-- A representing object for related triples of `E` gives a kernel pair of `E.fst`. -/
theorem hasPullback_fst {E : InternalEquivalenceRelation D} (A : RelationChainRep E (Fin 3)) :
    HasPullback E.fst E.fst := by
  obtain ⟨p₁, p₂, h, -⟩ := A.exists_isKernelPair_fst
  exact h.hasPullback

end RelationChainRep

/-! ### The criterion on the category -/

/-- **HTT Example 6.4.3.3 (kernel pairs suffice).** If the first projection of every internal
equivalence relation of `D` has a kernel pair, then every internal equivalence relation of `D`
has representable related tuples of every length. No other limit of `D` is assumed. -/
theorem hasFiniteChainRepresentations_of_forall_hasPullback_fst
    (hD : ∀ E : InternalEquivalenceRelation D, HasPullback E.fst E.fst)
    (E : InternalEquivalenceRelation D) : HasFiniteChainRepresentations E := by
  suffices h : ∀ (n : ℕ) (E : InternalEquivalenceRelation D),
      Nonempty (RelationChainRep E (Fin (n + 1))) from fun n ↦ h n E
  intro n
  induction n with
  | zero => exact fun E ↦ ⟨RelationChainRep.zero E⟩
  | succ n ih =>
    intro E
    have := hD E
    obtain ⟨A⟩ := ih (kernelPairRelation E (IsKernelPair.of_hasPullback E.fst))
    exact ⟨A.ofKernelPair E _⟩

/-- **HTT Example 6.4.3.3 (uniform criterion).** Every internal equivalence relation of `D` has
representable related tuples of every length if and only if the first projection of every
internal equivalence relation of `D` has a kernel pair. -/
theorem forall_hasFiniteChainRepresentations_iff_forall_hasPullback_fst
    (D : Type u) [Category.{v} D] :
    (∀ E : InternalEquivalenceRelation D, HasFiniteChainRepresentations E) ↔
      ∀ E : InternalEquivalenceRelation D, HasPullback E.fst E.fst :=
  ⟨fun h E ↦ (Classical.choice (h E 2)).hasPullback_fst,
    hasFiniteChainRepresentations_of_forall_hasPullback_fst⟩

/-- **HTT Example 6.4.3.3 (degree two suffices uniformly).** Every internal equivalence relation
of `D` has representable related tuples of every length if and only if every internal equivalence
relation of `D` has representable related triples. -/
theorem forall_hasFiniteChainRepresentations_iff_forall_nonempty_relationChainRep_three
    (D : Type u) [Category.{v} D] :
    (∀ E : InternalEquivalenceRelation D, HasFiniteChainRepresentations E) ↔
      ∀ E : InternalEquivalenceRelation D, Nonempty (RelationChainRep E (Fin 3)) :=
  ⟨fun h E ↦ h E 2, fun h ↦ hasFiniteChainRepresentations_of_forall_hasPullback_fst
    fun E ↦ (Classical.choice (h E)).hasPullback_fst⟩

/-- **HTT Example 6.4.3.3 (essential surjectivity).** Every internal equivalence relation of a
small category `D` comes from a 1-efficient groupoid object of `N(D)` if and only if the first
projection of every internal equivalence relation of `D` has a kernel pair. -/
theorem essSurj_oneEfficientGroupoidToRelation_iff (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidToRelation D).EssSurj ↔
      ∀ E : InternalEquivalenceRelation D, HasPullback E.fst E.fst := by
  rw [← forall_hasFiniteChainRepresentations_iff_forall_hasPullback_fst]
  constructor
  · intro h E
    exact (mem_essImage_oneEfficientGroupoidToRelation_iff E).1 (h.mem_essImage E)
  · intro h
    exact ⟨fun E ↦ (mem_essImage_oneEfficientGroupoidToRelation_iff E).2 (h E)⟩

/-- **HTT Example 6.4.3.3 (equivalence of categories).** For a small category `D`, the functor
from 1-efficient groupoid objects of `N(D)` to internal equivalence relations of `D` is an
equivalence of categories if and only if the first projection of every internal equivalence
relation of `D` has a kernel pair. -/
theorem isEquivalence_oneEfficientGroupoidToRelation_iff (D : Type u) [SmallCategory D] :
    (oneEfficientGroupoidToRelation D).IsEquivalence ↔
      ∀ E : InternalEquivalenceRelation D, HasPullback E.fst E.fst := by
  rw [← essSurj_oneEfficientGroupoidToRelation_iff]
  constructor
  · intro h
    exact h.essSurj
  · intro h
    have := (oneEfficientGroupoidToRelation_fullyFaithful D).full
    have := (oneEfficientGroupoidToRelation_fullyFaithful D).faithful
    exact Functor.IsEquivalence.mk

/-- **HTT Example 6.4.3.3 (exact scope of the comparison of ∞-categories).** For a small category
`D`, the comparison map from the ∞-category of 1-efficient groupoid objects of `N(D)` to the nerve
of the category of internal equivalence relations of `D` is a categorical equivalence if and only
if the first projection of every internal equivalence relation of `D` has a kernel pair. -/
theorem isCategoricalEquivalence_oneEfficientGroupoidNerveComparison_iff
    (D : Type u) [SmallCategory D] :
    SimplicialMap.IsCategoricalEquivalence (oneEfficientGroupoidNerveComparison D) ↔
      ∀ E : InternalEquivalenceRelation D, HasPullback E.fst E.fst := by
  rw [← isEquivalence_oneEfficientGroupoidToRelation_iff]
  constructor
  · intro h
    apply isEquivalence_of_isCategoricalEquivalence_nerveMap
    have h' := SimplicialMap.IsCategoricalEquivalence.comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso (oneEfficientGroupoidSubcomplexIso D).hom) h
    simpa only [oneEfficientGroupoidNerveComparison, Iso.hom_inv_id_assoc] using h'
  · intro h
    dsimp only [oneEfficientGroupoidNerveComparison]
    exact SimplicialMap.IsCategoricalEquivalence.comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
      (isCategoricalEquivalence_nerveMap_of_isEquivalence (oneEfficientGroupoidToRelation D))

end

end HigherToposTheory.EffectiveEquivalenceRelationsComplete
