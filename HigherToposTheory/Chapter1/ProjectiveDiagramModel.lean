module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.WeakSaturationMinimality
public import HigherToposTheory.Chapter1.GeometricKanLifting
public import Mathlib.CategoryTheory.Adjunction.Evaluation

import HigherToposTheory.Chapter2.SimplicialFactorizations
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# The projective model structure on diagrams

[HTT Proposition A.2.8.2, projective case](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=848)
(April 9, 2017, printed pp. 830–832). Apply the small object argument to the
images of the two generating families under the left adjoints to evaluation.
The resulting model structure lives on the original functor category.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u v w

namespace HigherToposTheory

noncomputable section

section Generators

variable (J : Type u) [SmallCategory J] {A : Type v} [Category.{w} A]
variable [HasCoproducts.{u} A]

/-- The images of a generating family under all the free diagram functors. -/
def projectiveGenerators (G : MorphismProperty A) : MorphismProperty (J ⥤ A) :=
  ofHoms (fun a : J × G.toSet ↦ (evaluationLeftAdjoint A a.1).map (G.homFamily a.2))

instance (G : MorphismProperty A) [IsSmall.{u} G] :
    IsSmall.{u} (projectiveGenerators J G) := by
  unfold projectiveGenerators
  infer_instance

/-- A diagram map lifts against the free generators exactly when each component
lifts against the original generators. -/
theorem projectiveGenerators_rlp (G : MorphismProperty A) :
    (projectiveGenerators J G).rlp = G.rlp.functorCategory J := by
  unfold projectiveGenerators
  ext X Y p
  constructor
  · intro hp j B C i hi
    exact ((evaluationAdjunctionRight A j).hasLiftingProperty_iff i p).1
      (hp _ (ofHoms.mk ((j, ⟨Arrow.mk i, hi⟩) : J × G.toSet)))
  · intro hp B C i hi
    obtain ⟨⟨j, g⟩⟩ := hi
    exact ((evaluationAdjunctionRight A j).hasLiftingProperty_iff (G.homFamily g) p).2
      (hp j _ g.prop)

end Generators

section Model

variable (J : Type u) [SmallCategory J] (A : Type v) [Category.{w} A]
variable [ModelCategory A] [IsLocallyPresentable.{u} A]

/-- The diagram category has the same local presentability universe as the source. -/
theorem projectiveDiagram_isLocallyPresentable : IsLocallyPresentable.{u} (J ⥤ A) :=
  inferInstance

private theorem projectiveGenerators_rlp_llp_le_objectwiseTrivialCofibrations
    (G : MorphismProperty A) [IsSmall.{u} G] (hG : G.rlp = fibrations A) :
    (projectiveGenerators J G).rlp.llp ≤ (trivialCofibrations A).functorCategory J := by
  have hGen : G ≤ trivialCofibrations A := by
    rw [← fibrations_llp, ← hG]
    exact le_llp_rlp _
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable, ← fibrations_llp]
  let P := (fibrations A).llp
  have : IsWeaklySaturated.{u} (P.functorCategory J) :=
    { isStableUnderCoproductsOfShape _ := inferInstance
      isStableUnderTransfiniteCompositionOfShape _ := inferInstance }
  apply weakSaturation_le
  unfold projectiveGenerators
  rintro _ _ _ ⟨⟨k, g⟩⟩ j B C p hp
  change HasLiftingProperty (Limits.Sigma.map (fun _ : k ⟶ j ↦ G.homFamily g)) p
  have : ∀ _ : k ⟶ j, HasLiftingProperty (G.homFamily g) p :=
    fun _ ↦ hasLiftingProperty_of_wfs _ _ (hGen _ g.prop) hp
  infer_instance

omit [IsLocallyPresentable.{u} A] in
private theorem objectwise_trivialFibrations :
    (trivialFibrations A).functorCategory J =
      projectiveFibrations J A ⊓ diagramWeakEquivalences J A := by
  ext X Y f
  exact forall_and

private theorem projectiveFibrations_llp_eq (G : MorphismProperty A) [IsSmall.{u} G]
    (hG : G.rlp = fibrations A) :
    (projectiveFibrations J A).llp = projectiveCofibrations J A ⊓ diagramWeakEquivalences J A := by
  have hR : (projectiveGenerators J G).rlp = projectiveFibrations J A := by
    rw [projectiveGenerators_rlp, hG]
    rfl
  have hObj : (projectiveFibrations J A).llp ≤
      (trivialCofibrations A).functorCategory J := by
    rw [← hR]
    exact projectiveGenerators_rlp_llp_le_objectwiseTrivialCofibrations J A G hG
  apply le_antisymm
  · exact le_inf (antitone_llp inf_le_left) (fun _ _ i hi j ↦ (hObj i hi j).2)
  · intro X Y i hi
    let := hasFunctorialFactorization_smallObject (projectiveGenerators J G)
    let d := factorizationData (weakSaturation.{u} (projectiveGenerators J G))
      (projectiveGenerators J G).rlp i
    have hLeft : (projectiveFibrations J A).llp d.i := by
      rw [← hR]
      exact weakSaturation_le_llp_rlp _ _ d.hi
    have hp : projectiveFibrations J A d.p := hR ▸ d.hp
    have hw : diagramWeakEquivalences J A d.p := fun j ↦
      (weakEquivalences A).of_precomp _ _ (hObj d.i hLeft j).2
        (by rw [← NatTrans.comp_app, d.fac]; exact hi.2 j)
    have : HasLiftingProperty i d.p := hi.1 _ ⟨hp, hw⟩
    exact ((projectiveFibrations J A).llp).of_retract
      (RetractArrow.ofLeftLiftingProperty d.fac) hLeft

private theorem smallGeneratedWeakFactorizationSystem (K : MorphismProperty (J ⥤ A))
    [IsSmall.{u} K] : IsWeakFactorizationSystem K.rlp.llp K.rlp := by
  have := hasFunctorialFactorization_smallObject K
  refine ⟨rlp_llp_rlp _, rfl, ?_⟩
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  infer_instance

/-- The projective model structure from small generating cofibrations and
small generating trivial cofibrations in the source model category. -/
@[instance_reducible]
def projectiveDiagramModelCategory (I G : MorphismProperty A)
    [IsSmall.{u} I] [IsSmall.{u} G]
    (hI : I.rlp = trivialFibrations A) (hG : G.rlp = fibrations A) :
    ModelCategory (J ⥤ A) := by
  letI : CategoryWithFibrations (J ⥤ A) := ⟨projectiveFibrations J A⟩
  letI : CategoryWithCofibrations (J ⥤ A) := ⟨projectiveCofibrations J A⟩
  letI : CategoryWithWeakEquivalences (J ⥤ A) := ⟨diagramWeakEquivalences J A⟩
  letI : (weakEquivalences (J ⥤ A)).HasTwoOutOfThreeProperty :=
    { comp_mem f g hf hg j := (weakEquivalences A).comp_mem (f.app j) (g.app j) (hf j) (hg j)
      of_precomp f g hf h j := (weakEquivalences A).of_precomp (f.app j) (g.app j) (hf j) (h j)
      of_postcomp f g hg h j := (weakEquivalences A).of_postcomp (f.app j) (g.app j) (hg j) (h j) }
  have hIR : (projectiveGenerators J I).rlp = trivialFibrations (J ⥤ A) := by
    rw [projectiveGenerators_rlp, hI]
    exact objectwise_trivialFibrations J A
  have hGR : (projectiveGenerators J G).rlp = fibrations (J ⥤ A) := by
    rw [projectiveGenerators_rlp, hG]
    rfl
  have hIL : (projectiveGenerators J I).rlp.llp = cofibrations (J ⥤ A) := by
    rw [hIR]
    rfl
  have hGL : (projectiveGenerators J G).rlp.llp = trivialCofibrations (J ⥤ A) := by
    rw [hGR]
    exact projectiveFibrations_llp_eq J A G hG
  letI : IsWeakFactorizationSystem (cofibrations (J ⥤ A)) (trivialFibrations (J ⥤ A)) := by
    rw [← hIL, ← hIR]
    exact smallGeneratedWeakFactorizationSystem J A _
  letI : IsWeakFactorizationSystem (trivialCofibrations (J ⥤ A)) (fibrations (J ⥤ A)) := by
    rw [← hGL, ← hGR]
    exact smallGeneratedWeakFactorizationSystem J A _
  exact ModelCategory.mk' _

variable {J A}

/-- The three classes of the named structure are literally the classes of A.2.8.1. -/
theorem projectiveDiagramModelCategory_classes (I G : MorphismProperty A)
    [IsSmall.{u} I] [IsSmall.{u} G]
    (hI : I.rlp = trivialFibrations A) (hG : G.rlp = fibrations A) :
    letI := projectiveDiagramModelCategory J A I G hI hG
    fibrations (J ⥤ A) = projectiveFibrations J A ∧
      weakEquivalences (J ⥤ A) = diagramWeakEquivalences J A ∧
      cofibrations (J ⥤ A) = projectiveCofibrations J A :=
  ⟨rfl, rfl, rfl⟩

/-- The two free families generate the projective structure on the locally
presentable diagram category. -/
theorem projectiveDiagramModelCategory_generators (I G : MorphismProperty A)
    [IsSmall.{u} I] [IsSmall.{u} G]
    (hI : I.rlp = trivialFibrations A) (hG : G.rlp = fibrations A) :
    letI := projectiveDiagramModelCategory J A I G hI hG
    cofibrations (J ⥤ A) = weakSaturation.{u} (projectiveGenerators J I) ∧
      trivialCofibrations (J ⥤ A) = weakSaturation.{u} (projectiveGenerators J G) := by
  rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable,
    weakSaturation_eq_llp_rlp_of_isLocallyPresentable,
    projectiveGenerators_rlp, projectiveGenerators_rlp, hI, hG]
  refine ⟨?_, (projectiveFibrations_llp_eq J A G hG).symm⟩
  rw [objectwise_trivialFibrations J A]
  rfl

end Model

section KanQuillen

open SSet
open scoped SSet.modelCategoryQuillen

local instance kanQuillenGeometricWeakEquivalences : CategoryWithWeakEquivalences SSet.{u} where
  weakEquivalences := simplicialGeometricWeakEquivalences

private theorem trivialCofibrations_eq_anodyne :
    trivialCofibrations SSet.{u} = anodyneExtensions := by
  ext X Y f
  exact (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences f).symm

private theorem trivialFibrations_eq_boundaryRlp :
    trivialFibrations SSet.{u} = SSet.modelCategoryQuillen.I.rlp := by
  rw [← rlp_monomorphisms]
  ext X Y f
  constructor
  · intro h
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff f).1 h
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2
      ((weakEquivalence_iff f).1 hw)
  · intro h
    let : Fibration f := (SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ h)
    exact (mem_trivialFibrations_iff f).2 ⟨inferInstance, (weakEquivalence_iff f).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 h)⟩

/-- The Kan–Quillen model structure with geometric weak equivalences, using the
base assembly from the Book's HTT 5.4.5.6 work (Hub #2864). -/
@[expose, instance_reducible]
def kanQuillenModelCategory : ModelCategory SSet.{u} where
  cm2 := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  cm3a := by
    change simplicialGeometricWeakEquivalences.IsStableUnderRetracts
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  cm4a i p _ _ hf := by
    have h : trivialCofibrations SSet i := mem_trivialCofibrations i
    rw [trivialCofibrations_eq_anodyne] at h
    exact h p ((modelCategoryQuillen.fibration_iff p).1 hf)
  cm4b i p hc _ _ := by
    have h : trivialFibrations SSet p := mem_trivialFibrations p
    rw [trivialFibrations_eq_boundaryRlp, ← rlp_monomorphisms] at h
    exact h i ((modelCategoryQuillen.cofibration_iff i).1 hc)
  cm5a := by
    rw [trivialCofibrations_eq_anodyne, SSet.anodyneExtensions_eq_llp_rlp,
      modelCategoryQuillen.fibrations_eq]
    infer_instance
  cm5b := by
    rw [trivialFibrations_eq_boundaryRlp, modelCategoryQuillen.cofibrations_eq]
    exact inferInstanceAs (HasFactorization (monomorphisms SSet.{u}) trivialKanFibrations)

/-- The projective Kan–Quillen model structure on simplicial-set diagrams. -/
@[instance_reducible]
def projectiveKanQuillenModelCategory (J : Type u) [SmallCategory J] :
    ModelCategory (J ⥤ SSet.{u}) := by
  letI := kanQuillenModelCategory.{u}
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  exact projectiveDiagramModelCategory J SSet modelCategoryQuillen.I modelCategoryQuillen.J
    trivialFibrations_eq_boundaryRlp.symm modelCategoryQuillen.fibrations_eq.symm

variable (J : Type u) [SmallCategory J]

/-- The fibrations are the componentwise Kan fibrations. -/
theorem projectiveKanQuillenModelCategory_fibrations :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory J
    fibrations (J ⥤ SSet.{u}) = projectiveFibrations J SSet.{u} := by rfl

/-- The projective Kan fibrations lift componentwise against the standard horns. -/
theorem projectiveKanQuillenModelCategory_fibrations_eq_hornRlp :
    letI := projectiveKanQuillenModelCategory J
    fibrations (J ⥤ SSet.{u}) = modelCategoryQuillen.J.rlp.functorCategory J := by
  rw [projectiveKanQuillenModelCategory_fibrations]
  rfl

/-- The weak equivalences are literally the A.2.8.1 diagram weak equivalences. -/
theorem projectiveKanQuillenModelCategory_weakEquivalences :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory J
    weakEquivalences (J ⥤ SSet.{u}) = diagramWeakEquivalences J SSet.{u} := by rfl

/-- The weak equivalences are literally the pointwise geometric weak equivalences. -/
theorem projectiveKanQuillenModelCategory_geometricWeakEquivalences :
    letI := projectiveKanQuillenModelCategory J
    weakEquivalences (J ⥤ SSet.{u}) = simplicialGeometricWeakEquivalences.functorCategory J := by rfl

/-- The cofibrations are literally the A.2.8.1 projective cofibrations. -/
theorem projectiveKanQuillenModelCategory_cofibrations :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory J
    cofibrations (J ⥤ SSet.{u}) = projectiveCofibrations J SSet.{u} := by rfl

end KanQuillen

end

end HigherToposTheory
