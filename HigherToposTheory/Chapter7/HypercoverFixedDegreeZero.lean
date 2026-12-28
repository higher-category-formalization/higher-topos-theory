module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ActualAlignedEndpointComponents
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
public import HigherToposTheory.Chapter7.HypercoverZeroTensorBijectivity
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedZeroTensorSource
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverZeroTensorBijectivity
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ActualAlignedEndpointComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ReplacementComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint

/-!
# Components of the fixed hypercover comparison

For a fixed Kan coefficient, the split hypercover mate in
[Hoyois, Proposition 5.1, (5.2)](https://hoyois.app.uni-regensburg.de/papers/highergalois.pdf#page=13)
induces the public localization map of
[DHI, Theorem 8.6(b)](https://doi.org/10.1017/S0305004103007175) at the point tensor.
The source chart uses the original displayed cocone and its cofinal bounded restriction.
The target chart follows the named endpoint through the same replacement unit and original augmentations.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisDegreeZero

open HypercoverIndex HypercoverFiniteRefinement HypercoverZeroTensor LocalModelStructure
open HypercoverInitiality HoyoisLocalizedComparison StrictHypercoverMapping

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] kanQuillenModelCategory

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u})

/-- The public class enters the actual canonical source along its displayed stage leg. -/
public theorem publicZeroSourceIso_stage (a : Index (ObjectClass.split J X))
    (f : a.obj.left ⟶ originalCoefficient K.obj) :
    (liftedZeroTensorSourceIso K).hom
      (ULift.up (colimit.ι (zeroDiagram (ObjectClass.split J X) (originalCoefficient K.obj))
        (op (of.{u} a)) (zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ f)))) =
      mapπ₀ (spacesHom (originalComponentLeg K a)).hom (π₀.mk (originalComparisonStagePoint K a f)) := by
  rw [liftedZeroTensorSourceIso_stage]
  change (fullSourceComponents K).legs.app (liftedLiteralComponentStageFunctor.obj (op (of.{u} a)))
    ((liftedMappingComponentsIso (originalCoefficient K.obj)).hom.app (op (of.{u} a))
      (ULift.up (coherentComponentStageChart (originalCoefficient K.obj) a
        ((zeroCotensorClassesEquiv a.obj.left _).symm
          (zeroTensorClass (presheafTensorFst a.obj.left Δ[0] ≫ f)))))) = _
  rw [← zeroCotensorClassesEquiv_mk, Equiv.symm_apply_apply]
  exact liftedStageCocone_mk K a f

variable
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))

/-- The canonical native endpoint chart into the original localized Hom. -/
public def publicZeroTargetChart {B : KanCat.{u + 1}}
    (b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B))
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge)) :
    π₀ B.obj ≃ OriginalZeroTarget M K.obj (representableSSet X) :=
  (globalSectionsReplacementComponents X M dM K b hb).trans <|
    (zeroCotensorClassesEquiv (representableSSet X) (originalReplacement M dM K.obj)).trans
      (targetChart M hMcof hMw dM K.obj (representableSSet X))

/-- The chosen canonical mate and given native endpoint induce the public DHI
map on components. Its legs use the literal source cocone. -/
public theorem originalFullDegreeZero_publicComparison {B : KanCat.{u + 1}}
    {b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan B)}
    (t : Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e)
    (z : OriginalZeroSource (ObjectClass.split J X) K.obj) :
    publicZeroTargetChart K M hMcof hMw dM b hb
      (mapπ₀ (spacesHom e).hom ((liftedZeroTensorSourceIso K).hom (ULift.up z))) =
      originalZeroComparison M hMcof hMw dM K.obj (ObjectClass.split J X) z := by
  let D := zeroDiagram (ObjectClass.split J X) (originalCoefficient K.obj)
  obtain ⟨j, c, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) z
  let a : Index (ObjectClass.split J X) := j.unop
  let coord := zeroCotensorClassesEquiv a.obj.left (originalCoefficient K.obj)
  obtain ⟨v, hv⟩ := π₀.mk_surjective (coord.symm c)
  obtain ⟨f, rfl⟩ := (simplicialPresheafMappingVertexEquiv a.obj.left (originalCoefficient K.obj)).surjective v
  let f₀ := presheafTensorFst a.obj.left Δ[0] ≫ f
  have hc : zeroTensorClass f₀ = c :=
    (zeroCotensorClassesEquiv_mk f).symm.trans
      ((congrArg coord hv).trans (Equiv.apply_symm_apply coord c))
  change _ = originalZeroComparison M hMcof hMw dM K.obj (ObjectClass.split J X)
    (colimit.ι D (op (of.{u} a)) c)
  rw [← hc]
  erw [publicZeroSourceIso_stage K a f]
  let G := originalReplacement M dM K.obj
  let E := targetChart M hMcof hMw dM K.obj (representableSSet X)
  let y := globalSectionsReplacementComponents X M dM K b hb
    (mapπ₀ (spacesHom e).hom
      (mapπ₀ (spacesHom (originalComponentLeg K a)).hom (π₀.mk (originalComparisonStagePoint K a f))))
  apply E.symm.injective
  change E.symm (E (zeroCotensorClassesEquiv (representableSSet X) G y)) = _
  rw [Equiv.symm_apply_apply]
  apply (restrict_bijective M hMcof hMw a.property.1 (originalReplacement_fibrant M dM K.obj)).injective
  calc
    _ = zeroCotensorClassesEquiv a.obj.left G
        (mapπ₀ (simplicialPresheafMappingPrecomp G a.obj.hom) y) :=
      zeroCotensorClassesEquiv_precomp a.obj.hom _
    _ = zeroCotensorClassesEquiv a.obj.left G
        (π₀.mk (simplicialPresheafMappingVertexEquiv _ _ (f ≫ originalUnit M dM K.obj))) :=
      congrArg (zeroCotensorClassesEquiv a.obj.left G)
        (originalEndpoint_stageComponents M hMcof hMw dM K hb t a f)
    _ = zeroTensorClass (f₀ ≫ originalUnit M dM K.obj) := by
      rw [zeroCotensorClassesEquiv_mk]
      exact congrArg zeroTensorClass (Category.assoc _ _ _).symm
    _ = _ := (originalZeroComparison_readback M hMcof hMw dM K.obj a f₀).symm

/-- Bijectivity of the canonical endpoint on components uses the public DHI equivalence. -/
public theorem originalFullDegreeZero_publicBijective {B : KanCat.{u + 1}}
    {b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan B)}
    (t : Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e) :
    Function.Bijective (mapπ₀ (spacesHom e).hom) := by
  let S := Equiv.ulift.symm.trans (liftedZeroTensorSourceIso (J := J) (X := X) K).toEquiv
  let T := publicZeroTargetChart K M hMcof hMw dM b hb
  let E := S.symm.trans ((originalZeroComparisonEquiv M hMcof hMw dM K.obj
    (ObjectClass.split J X)).trans T.symm)
  have h : (mapπ₀ (spacesHom e).hom : _ → _) = E := by
    funext x
    obtain ⟨z, rfl⟩ := S.surjective x
    apply T.injective
    calc
      _ = originalZeroComparison M hMcof hMw dM K.obj (ObjectClass.split J X) z :=
        originalFullDegreeZero_publicComparison K M hMcof hMw dM hb t z
      _ = _ := by
        dsimp only [E, Equiv.trans_apply]
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rfl
  rw [h]
  exact E.bijective

/-- The same endpoint comparison, expressed at the apex of the actual
cofinal bounded cone. -/
public theorem originalBoundedDegreeZero_publicComparison {B : KanCat.{u + 1}}
    {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (ObjectClass.split J X)).op}
    (hi : IsCofinal i)
    {b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan B)}
    (t : Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e) :
    IsColimitDiagram (actualOrdinaryCone i K) ∧
      ∀ z : OriginalZeroSource (ObjectClass.split J X) K.obj,
        publicZeroTargetChart K M hMcof hMw dM b hb
          (mapπ₀ (spacesHom (e.ofEq (fullBoundedSourceApex_eq i K) rfl)).hom
            ((fullBoundedSourceComponentsIso i K).hom
              ((liftedZeroTensorSourceIso K).hom (ULift.up z)))) =
          originalZeroComparison M hMcof hMw dM K.obj (ObjectClass.split J X) z := by
  refine ⟨isColimitDiagram_actualOrdinaryCone hi K, fun z => ?_⟩
  rw [fullBoundedSourceComponents_comp]
  exact originalFullDegreeZero_publicComparison K M hMcof hMw dM hb t z

section Native

variable
  (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (heF : SSet.categoricalEquivalences F)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

include dI hF heF in
/-- The canonical split mate at the named global-sections mapping space,
with its original zero-tensor comparison and bijection on components. -/
public theorem exists_namedGlobalSections_degreeZero (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let B := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    IsFinal (Hypersheaves J) x ∧
      ∃ (hB : B.KanComplex)
        (b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan ⟨B, hB⟩))
        (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
        (e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan ⟨B, hB⟩)),
        Nonempty (Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e) ∧
        Function.Bijective (mapπ₀ (spacesHom e).hom) ∧
        ∀ z : OriginalZeroSource (ObjectClass.split J X) K.obj,
          publicZeroTargetChart K M hMcof hMw dM b hb
            (mapπ₀ (spacesHom e).hom ((liftedZeroTensorSourceIso K).hom (ULift.up z))) =
            originalZeroComparison M hMcof hMw dM K.obj (ObjectClass.split J X) z := by
  dsimp only
  obtain ⟨hx, hB, b, hb⟩ :=
    exists_globalSectionsEndpoint M I hMcof hMw hIcof hIw dM dI F hF heF a L ha hL hX haLex hLLex K
  obtain ⟨e, ⟨t⟩, _⟩ :=
    exists_namedOriginalEndpoint_stageComponents M hMcof hMw dM K hX F a L ha hL haLex hLLex hB b hb
  exact ⟨hx, hB, b, hb, e, ⟨t⟩, originalFullDegreeZero_publicBijective K M hMcof hMw dM hb t,
    originalFullDegreeZero_publicComparison K M hMcof hMw dM hb t⟩

end Native

end
end HigherToposTheory.HoyoisDegreeZero
