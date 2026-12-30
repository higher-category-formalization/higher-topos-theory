module

public import HigherToposTheory.Chapter4.OriginalModelSmallColimits
public import HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
public import HigherToposTheory.Chapter4.DiscreteIndexNativeReplacement
public import HigherToposTheory.Chapter4.InjectiveFibrancyUniverseLift
import HigherToposTheory.Chapter4.DerivedConeMappingTests
import all HigherToposTheory.Chapter4.OriginalModelSmallColimits
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
import all HigherToposTheory.Chapter4.OrdinaryEnrichedCoconeRecognition
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase

/-!
# Projective colimits in the actual bifibrant nerve

The forward ordinary-index case of HTT Theorem 4.2.4.1 (printed p. 257).
Restricting the native Hom presheaf recovers the raised contravariant Hom
on the original opposite index, including precomposition with the given legs.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u

namespace DiscreteIndex

open StrictEnrichedCocone

attribute [local instance] kanQuillenModelCategory

variable {I : Type u} [SmallCategory I] {A : Type (u+1)} [Category.{u} A]
  [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]

private theorem raisedWhisker {X Y : BifibrantObject A} (f : X ⟶ Y) (W : BifibrantObject A) :
    eHomWhiskerRight SSet.{u+1} ((liftedBifibrantOrdinary A).map f)
      ((liftedBifibrantOrdinary A).obj W) =
    SSet.uliftFunctor.{u+1,u}.map (eHomWhiskerRight SSet.{u} f.hom W.obj) := by
  let B := ULift.{u} (BifibrantObject A)
  let : EnrichedCategory SSet.{u} B := uliftEnrichment (BifibrantObject A)
  exact SplitUniverseQuillen.whiskerRight_map.{u,u+1} B
    (a := ForgetEnrichment.of SSet.{u} (ULift.up X : B))
    (b := ForgetEnrichment.of SSet.{u} (ULift.up Y : B))
    (ForgetEnrichment.homOf SSet.{u} (eHomEquiv SSet.{u} f.hom))
    (ForgetEnrichment.of SSet.{u} (ULift.up W : B))

variable {F : I ⥤ A} (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j))
  (W : BifibrantObject A)

private def homIso : ordinaryPresheaf.{u,u+1} (homConeTarget
    (F := bifibrantDiagram (pointwiseBifibrantDiagram F h)) ((liftedBifibrantOrdinary A).obj W)) ≅
    (F.op ⋙ (eHomFunctor SSet.{u} A).flip.obj W.obj) ⋙ SSet.uliftFunctor.{u+1,u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {i j} f ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    refine Eq.trans ?_ (raisedWhisker ((pointwiseBifibrantDiagram F h).map f.unop) W)
    simp only [ordinaryPresheaf, homConeTarget, enrichedHomPresheaf_action]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro t
    rfl)

variable (c : Cocone F) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt)

private theorem homLeg (j : Iᵒᵖ) :
    (ordinaryCone.{u,u+1} ((bifibrantCocone (pointwiseBifibrantCocone h c hc)).homStrictCone
      ((liftedBifibrantOrdinary A).obj W))).π.app j =
      SSet.uliftFunctor.{u+1,u}.map (eHomWhiskerRight SSet.{u} (c.ι.app j.unop) W.obj) := by
  refine Eq.trans ?_ (raisedWhisker ((pointwiseBifibrantCocone h c hc).ι.app j.unop) W)
  rfl

/-- The raised Hom family of the supplied cocone passes the ordinary
opposite-index homotopy limit test, including all its precomposition maps. -/
public theorem isHomotopyLimit_ordinaryHomCone_of_projectiveColimit
    [ModelCategory (I ⥤ A)]
    [HasColimitsOfShape I A] (hA : IsSimplicialModelCategory.{u} A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    [IsCofibrant F] [WeakEquivalence (colimit.desc F c)]
    (Z : ForgetEnrichment SSet.{u+1} (bifibrantSimplicialCategory.{u,u+1,u,0} A)) :
    IsHomotopyLimit (ordinaryCone.{u,u+1}
      ((bifibrantCocone (pointwiseBifibrantCocone h c hc)).homStrictCone Z)) := by
  let W : BifibrantObject A := (show ULift.{u} (BifibrantObject A) from Z).down
  let : IsFibrant W.obj := W.property.2
  let : IsCofibrant c.pt := hc.1
  have hm := isHomotopyLimit_contravariantHom_of_projectiveColimit hA hF hW c W.obj
  refine InjectiveLift.homotopyLimit hm (homIso h W) _ (Iso.refl _) ?_
  intro j
  rw [Iso.refl_hom, Category.id_comp]
  exact (Category.comp_id _).trans (homLeg h W c hc j)

/-- The strict projective colimit comparison implies the colimit property
of the supplied simplicial cocone, without replacing it by a new cone. -/
public theorem isColimitDiagram_of_projectiveColimit [ModelCategory (I ⥤ A)]
    [HasColimitsOfShape I A] (hA : IsSimplicialModelCategory.{u} A)
    (hF : fibrations (I ⥤ A) = projectiveFibrations I A)
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    [IsCofibrant F] [WeakEquivalence (colimit.desc F c)] :
    IsColimitDiagram (bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)) := by
  apply (isColimitDiagram_bifibrantCoconeNerve_iff hA _).2
  intro Z
  let := hasTerminal_nativePresheaves (raisedIndex.{u,u+1} I)
  exact nativeComparison_of_isHomotopyLimit.{u,u+1} _
    (isHomotopyLimit_ordinaryHomCone_of_projectiveColimit h c hc hA hF hW Z)

end DiscreteIndex

namespace OriginalModelSmallColimits

open MorphismProperty

/-- Ordinary-index projective recognition for a combinatorial simplicial
model category with the indicated small generating classes. -/
public theorem projectiveColimitNerveTest {A : Type (u+1)} [Category.{u} A] [ModelCategory A]
    [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]
    (hA : IsSimplicialModelCategory.{u} A) (I₀ J₀ : MorphismProperty A)
    [IsSmall.{u} I₀] [IsSmall.{u} J₀] (hI₀ : I₀.rlp = trivialFibrations A)
    (hJ₀ : J₀.rlp = fibrations A) : ProjectiveColimitNerveTest A := by
  intro I _ _ F hP h c hc hw
  let P := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let := P
  obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
  have : IsCofibrant F := (isCofibrant_iff_of_isInitial _
    (Functor.isInitialConst I initialIsInitial)).2 ((cofibration_iff _).2 (hC ▸ hP))
  exact DiscreteIndex.isColimitDiagram_of_projectiveColimit h c hc hA hF hW

open MarkedSSet CatInfinityMarkedModel

public local instance sharp : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} :=
  sharpEnrichedOrdinaryCategory

/-- The forward test for the absolute marked model, with the same classes
and enrichment as `exists_ordinary_colimitDiagram_absoluteModel`. -/
public theorem projectiveColimitNerveTest_sharp [ModelCategory MarkedSSet.{u}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences) :
    letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
    ProjectiveColimitNerveTest SharpEnrichment.{u} := by
  let : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := MarkedSSet.isLocallyPresentable
  obtain ⟨I₀, J₀, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators hC hW
  exact projectiveColimitNerveTest (absoluteMarked_isSimplicialModelCategory hC hW) I₀ J₀ hI₀ hJ₀

end OriginalModelSmallColimits

end

end HigherToposTheory
