module

public import HigherToposTheory.Chapter4.OrdinaryCofibrantStrictification
import all HigherToposTheory.Chapter4.SimplicialWeightedDiagramColimit
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import HigherToposTheory.Chapter4.EnrichedChunkPathObject
import HigherToposTheory.Chapter4.StrictDiagramMappingPath
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Natural lifts from the strict weighted diagram

The actual strict weight is projectively cofibrant as a diagram. The
weighted adjunction transfers its lifting property to the strictification,
using the mapping spaces out of the original diagram to test the right map.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedPresheafEmbeddingComplete
open HigherToposTheory.OrdinaryStrictificationWeights
open HigherToposTheory.SimplicialWeightedDiagramColimit
open scoped Simplicial

namespace HigherToposTheory.OrdinaryCofibrantStrictification

universe u a h

noncomputable section

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [SmallCategory I] {A : Type a} [Category.{h} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

local notation "Src" => coherentRealization.obj (nerve I)
local notation "Psh" => SimplicialPresheafCategory Src

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}).toEnrichedCategory

/-- Every natural transformation from the strictification lifts naturally along
a map which induces trivial Kan fibrations on mapping spaces from the original
diagram values. -/
theorem strictification_exists_lift [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    {Q Y : I ⥤ A} (q : Q ⟶ Y)
    (hq : ∀ j x, trivialFibrations SSet.{u}
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)))
    (η : (strictification T R hT F hF).strict ⟶ Y) :
    ∃ l : (strictification T R hT F hF).strict ⟶ Q, l ≫ q = η := by
  let weights := resolution I
  let := weights.model
  let W := DiscreteIndex.forget weights.strict.toEnrichedFunctor
  let L := left T F.toEnrichedFunctor R
  let M := right F.toEnrichedFunctor
  have e : (strictification T R hT F hF).strict = W ⋙ L :=
    strictification_strict T R hT F hF
  let θ : W ⋙ L ⟶ Y := eqToHom e.symm ≫ η
  let adj := (adjunction T F.toEnrichedFunctor R).whiskerRight I
  let p := Functor.whiskerRight q M
  have hp (j : I) : trivialFibrations Psh (p.app j) := by
    constructor
    · rw [weights.fibrations_eq]
      intro x
      change fibrations SSet.{u} (component (M.map (q.app j)) x)
      rw [right_map_component F.toEnrichedFunctor]
      exact (hq j x.unop).1
    · rw [weights.weakEquivalences_eq]
      intro x
      change weakEquivalences SSet.{u} (component (M.map (q.app j)) x)
      rw [right_map_component F.toEnrichedFunctor]
      exact (hq j x.unop).2
  let D := DiscreteIndex.restrictDiagrams (I := I) (A := Psh)
  obtain ⟨Z, hZ, hZ'⟩ := weights.projectiveCofibrations_initial_to_strict
  let h₀ := hZ.isInitialObj D Z
  have hi := (DiscreteIndex.projectiveCofibrations_iff_restrict (hZ.to weights.strict)).1 hZ'
  let θ' : W ⟶ Y ⋙ M := adj.homEquiv W Y θ
  let sq : CommSq (h₀.to (Q ⋙ M)) (D.map (hZ.to weights.strict)) p θ' :=
    ⟨h₀.hom_ext _ _⟩
  let : sq.HasLift := (hi p ⟨fun j ↦ (hp j).1, fun j ↦ (hp j).2⟩).sq_hasLift sq
  let l : W ⋙ L ⟶ Q := (adj.homEquiv W Q).symm sq.lift
  have hl : l ≫ q = θ := by
    apply (adj.homEquiv W Y).injective
    rw [adj.homEquiv_naturality_right]
    change adj.homEquiv W Q ((adj.homEquiv W Q).symm sq.lift) ≫ p = θ'
    rw [Equiv.apply_symm_apply]
    exact sq.fac_right
  refine ⟨eqToHom e ≫ l, ?_⟩
  rw [Category.assoc, hl]
  simp [θ]

/-- The actual boundary cells tested by weighted strictification. At a
vertex of the coherent index, tensor its diagram value with a simplicial
boundary inclusion and take the free ordinary diagram at an ordinary object. -/
def strictificationBoundaryCells [HasCoproducts.{u} A]
    (T : EnrichedTensors SSet.{u} A)
    (F : EnrichedFunctorCategory SSet.{u} Src A) : MorphismProperty (I ⥤ A) :=
  ofHoms (fun (s : I × Src × ℕ) ↦ (evaluationLeftAdjoint A s.1).map
    ((T.tensorParameter (F.toEnrichedFunctor.obj s.2.1)).map (SSet.boundary.{u} s.2.2).ι))

omit [ModelCategory A] in
/-- The prescribed cells are indexed by a small type at the size of the
original index. -/
theorem strictificationBoundaryCells_isSmall [HasCoproducts.{u} A]
    (T : EnrichedTensors SSet.{u} A)
    (F : EnrichedFunctorCategory SSet.{u} Src A) :
    IsSmall.{u} (strictificationBoundaryCells T F) := by
  unfold strictificationBoundaryCells
  exact isSmall_ofHoms _

omit [ModelCategory A] in
/-- Lifting against these free boundary cells is exactly the componentwise
mapping-space test used for the weighted output. -/
theorem strictificationBoundaryCells_rlp_iff [HasCoproducts.{u} A]
    (T : EnrichedTensors SSet.{u} A)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    {Q Y : I ⥤ A} (q : Q ⟶ Y) :
    (strictificationBoundaryCells T F).rlp q ↔
      ∀ j x, trivialFibrations SSet.{u}
        (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)) := by
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  rw [← hI]
  constructor
  · intro h j x U V b hb
    change (ofHoms (fun n ↦ (SSet.boundary.{u} n).ι)) b at hb
    obtain ⟨n⟩ := hb
    have hc : strictificationBoundaryCells T F
        ((evaluationLeftAdjoint A j).map
          ((T.tensorParameter (F.toEnrichedFunctor.obj x)).map (SSet.boundary.{u} n).ι)) := by
      unfold strictificationBoundaryCells
      exact ofHoms.mk (j, x, n)
    exact ((T.tensorParameterAdjunction (F.toEnrichedFunctor.obj x)).hasLiftingProperty_iff _ _).1
      (((evaluationAdjunctionRight A j).hasLiftingProperty_iff _ q).1 (h _ hc))
  · intro h P Q g hg
    unfold strictificationBoundaryCells at hg
    obtain ⟨⟨j, x, n⟩⟩ := hg
    exact ((evaluationAdjunctionRight A j).hasLiftingProperty_iff _ q).2
      (((T.tensorParameterAdjunction (F.toEnrichedFunctor.obj x)).hasLiftingProperty_iff _ _).2
        (h j x _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)))

/-- The initial map to the actual strictification lifts against every map
tested by the prescribed free boundary cells. -/
theorem strictification_initial_llp_boundaryCells [HasColimitsOfSize.{u,u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x)) :
    (strictificationBoundaryCells T F).rlp.llp (initial.to (strictification T R hT F hF).strict) := by
  intro Q Y q hq
  constructor
  intro a η sq
  obtain ⟨l, hl⟩ := strictification_exists_lift T R hT F hF q
    ((strictificationBoundaryCells_rlp_iff T F q).1 hq) η
  exact ⟨⟨l, initialIsInitial.hom_ext _ _, hl⟩⟩

/-- The actual strictification is projectively cofibrant for the ordinary
diagram lifting classes. This uses a lifting property in the plain functor
category. -/
theorem strictification_projectiveCofibrations_initial [HasColimitsOfSize.{u,u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x)) :
    HigherToposTheory.projectiveCofibrations I A
      (initial.to (strictification T R hT F hF).strict) := by
  apply (HigherToposTheory.projectiveCofibrations_iff _).2
  intro Q Y q hf hw
  apply strictification_initial_llp_boundaryCells T R hT F hF q
  apply (strictificationBoundaryCells_rlp_iff T F q).2
  intro j x
  let := hF x
  let := (HigherToposTheory.projectiveFibrations_iff q).1 hf j
  let := (HigherToposTheory.diagramWeakEquivalences_iff q).1 hw j
  exact EnrichedChunkPathObject.post_trivialFibration T R hT _ (q.app j)

/-- Over a pointwise weak fibrant replacement, a pointwise weak cover with
fibrant values needs only the fibration test on the original mapping spaces.
The lift to the cover is pointwise a weak equivalence. -/
theorem strictification_exists_weak_lift [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    {Q Y : I ⥤ A} (q : Q ⟶ Y)
    (hQ : ∀ j, IsFibrant (Q.obj j)) (hY : ∀ j, IsFibrant (Y.obj j))
    (hq : ∀ j, WeakEquivalence (q.app j))
    (hmap : ∀ j x, Fibration
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)))
    (η : (strictification T R hT F hF).strict ⟶ Y)
    (hη : ∀ j, WeakEquivalence (η.app j)) :
    ∃ l : (strictification T R hT F hF).strict ⟶ Q,
      l ≫ q = η ∧ ∀ j, WeakEquivalence (l.app j) := by
  let weights := resolution I
  let := weights.model
  let adj := isQuillenAdjunction T F.toEnrichedFunctor R hT hF
    weights.model weights.fibrations_eq weights.weakEquivalences_eq
  have htriv (j : I) (x : Src) : trivialFibrations SSet.{u}
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (q.app j)) := by
    refine ⟨(fibration_iff _).1 (hmap j x), ?_⟩
    let := hQ j
    let := hY j
    let := hq j
    let := adj.map_fibrant_weakEquivalence (q.app j)
    have hx := (weights.weakEquivalences_eq ▸
      mem_weakEquivalences ((right F.toEnrichedFunctor).map (q.app j))) (Opposite.op x)
    simpa only [right_map_component F.toEnrichedFunctor, Opposite.unop_op] using hx
  obtain ⟨l, hl⟩ := strictification_exists_lift T R hT F hF q htriv η
  refine ⟨l, hl, fun j ↦ ?_⟩
  let := hq j
  let := hη j
  exact weakEquivalence_of_postcomp_of_fac (congrArg (fun s ↦ s.app j) hl)

/-- A pointwise weak map from a fibrant diagram gives a weak lift after
factoring its graph as a pointwise weak equivalence and fibration. This
uses only one instance of fibration-category factorization on strict diagrams. -/
theorem strictification_exists_weak_lift_of_graphFactorization [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    {Q Y P : I ⥤ A} (q : Q ⟶ Y)
    (hQ : ∀ j, IsFibrant (Q.obj j))
    (hq : ∀ j, WeakEquivalence (q.app j))
    (i : Q ⟶ P) (p : P ⟶ Q ⨯ Y) (hfac : i ≫ p = prod.lift (𝟙 Q) q)
    (hi : ∀ j, WeakEquivalence (i.app j)) (hp : ∀ j, Fibration (p.app j))
    (η : (strictification T R hT F hF).strict ⟶ Y)
    (hη : ∀ j, WeakEquivalence (η.app j)) :
    ∃ l : (strictification T R hT F hF).strict ⟶ Q, ∀ j, WeakEquivalence (l.app j) := by
  let p₁ := p ≫ prod.fst
  let p₂ := p ≫ prod.snd
  have h₁ : i ≫ p₁ = 𝟙 Q := by simp [p₁, ← Category.assoc, hfac]
  have h₂ : i ≫ p₂ = q := by simp [p₂, ← Category.assoc, hfac]
  have h₁w (j : I) : WeakEquivalence (p₁.app j) := by
    let := hi j
    exact weakEquivalence_of_precomp_of_fac (congrArg (fun α ↦ α.app j) h₁)
  have h₂w (j : I) : WeakEquivalence (p₂.app j) := by
    let := hi j
    let := hq j
    exact weakEquivalence_of_precomp_of_fac (congrArg (fun α ↦ α.app j) h₂)
  have h₂f (j : I) : Fibration (p₂.app j) := by
    let E := (CategoryTheory.evaluation I A).obj j
    have hterm := terminalIsTerminal.isTerminalObj E (⊤_ (I ⥤ A))
    let square := (IsPullback.of_hasBinaryProduct' Q Y).map E
    have htermFib : Fibration ((terminal.from Q).app j) :=
      (isFibrant_iff_of_isTerminal _ hterm).1 (hQ j)
    let : Fibration ((prod.snd : Q ⨯ Y ⟶ Y).app j) :=
      (fibration_iff _).2 ((fibrations A).of_isPullback square ((fibration_iff _).1 htermFib))
    let := hp j
    change Fibration (p.app j ≫ (prod.snd : Q ⨯ Y ⟶ Y).app j)
    infer_instance
  have htest (j : I) (x : Src) : trivialFibrations SSet.{u}
      (eHomWhiskerLeft SSet.{u} (F.toEnrichedFunctor.obj x) (p₂.app j)) := by
    let := hF x
    let := h₂w j
    let := h₂f j
    exact EnrichedChunkPathObject.post_trivialFibration T R hT _ (p₂.app j)
  obtain ⟨l, hl⟩ := strictification_exists_lift T R hT F hF p₂ htest η
  refine ⟨l ≫ p₁, fun j ↦ ?_⟩
  let := h₂w j
  let := hη j
  let : WeakEquivalence (l.app j) :=
    weakEquivalence_of_postcomp_of_fac (congrArg (fun α ↦ α.app j) hl)
  let := h₁w j
  change WeakEquivalence (l.app j ≫ p₁.app j)
  infer_instance

/-- A weak cover between strict pointwise fibrant diagrams supplies a natural
weak equivalence from the actual strictification to the cover. -/
theorem strictification_exists_weak_lift_of_fibrantCover [HasColimitsOfSize.{u, u} A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (F : EnrichedFunctorCategory SSet.{u} Src A)
    (hF : ∀ x, IsCofibrant (F.toEnrichedFunctor.obj x))
    {Q Y : I ⥤ A} (q : Q ⟶ Y)
    (hQ : ∀ j, IsFibrant (Q.obj j)) (hY : ∀ j, IsFibrant (Y.obj j))
    (hq : ∀ j, WeakEquivalence (q.app j))
    (η : (strictification T R hT F hF).strict ⟶ Y)
    (hη : ∀ j, WeakEquivalence (η.app j)) :
    ∃ l : (strictification T R hT F hF).strict ⟶ Q, ∀ j, WeakEquivalence (l.app j) := by
  obtain ⟨P, i, p, hfac, hi, hp⟩ := StrictDiagramMappingPath.exists_graphFactorization T R hT q hY
  exact strictification_exists_weak_lift_of_graphFactorization T R hT F hF q hQ hq i p hfac hi hp η hη

end

end HigherToposTheory.OrdinaryCofibrantStrictification
