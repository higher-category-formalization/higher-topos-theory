module

public import HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality

/-!
# Invertibility of the fixed completed Hom comparison

The actual diagram class is invertible when the completed chart induces
geometric equivalences on the stage and coefficient mapping spaces.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HypercompletePresentation LocalModelStructure SliceClassification
  StrictHypercoverMapping HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private theorem lowerMappingTransformation_isIso {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy (UL.map p ≫ spacesValueUniverseLift.{u})
      (UL.map q ≫ spacesValueUniverseLift.{u})) (h : ∀ k, IsIso (homMk (homEdge H k))) :
    ∀ k, IsIso (homMk (homEdge (lowerMappingTransformation H) k)) := by
  let : (UL.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom T).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (UL.obj ((ihom T).obj spaces.{u})).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((ihom (UL.obj T)).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : IsIso (simplicialULiftExpComparison.{u + 1, u + 2} T spaces.{u}) :=
    isIso_simplicialULiftExpComparison _ _
  have hf : SimplicialMap.IsFullyFaithful (liftedFunctorMap T) :=
    fullyFaithful_comp _ _ (fullyFaithful_of_categorical _ (categoricalEquivalences.of_isIso _))
      (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map spacesValueUniverseLift_isFullyFaithful)
  let ff := Classical.choice hf.ordinary
  let := ff.full
  let := ff.faithful
  let L := lowerMappingTransformation H
  have hH := (natTransHom_isIso_iff H).2 h
  have hL : IsIso ((mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans L)) := by
    change IsIso ((mapHomotopyCategory (liftedFunctorMap T)).map
      (liftedNatTrans (exists_lowerMappingTransformation H).choose))
    rw [(exists_lowerMappingTransformation H).choose_spec]
    infer_instance
  let : IsIso (liftedNatTrans L) :=
    isIso_of_reflects_iso (liftedNatTrans L) (mapHomotopyCategory (liftedFunctorMap T))
  let : (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})).IsEquivalence :=
    (homotopyCategoryULiftEquivalence ((ihom T).obj spaces.{u})).isEquivalence_inverse
  exact (natTransHom_isIso_iff L).1
    (isIso_of_reflects_iso (natTransHom L) (homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u})))


private abbrev nervePairObject (A : SSet.{u}) (k :
    ((SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A)) _⦋0⦌) :=
  (coherentNerveVertexEquiv _) ((twoVarBase A).app (op ⦋0⦌) k.down)

private theorem strictNerveChartAction_isIso_at {A : SmallSimplicialCategory.{u}} {D : SSet.{u}}
    (f : simplicialNerveFunctor.obj A ⟶ D)
    (k : ((SSet.uliftFunctor.{u + 1, u}).obj
      ((simplicialNerveFunctor.obj A).op ⊗ simplicialNerveFunctor.obj A)) _⦋0⦌)
    (h : let z := nervePairObject (simplicialNerveFunctor.obj A) k
      simplicialGeometricWeakEquivalences ((realizationSingularFunctor f).map z.1.unop z.2)) :
    IsIso (homMk (homEdge (strictNerveChartAction f) k)) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let Z := simplicialNerveFunctor.obj A
  let z := nervePairObject Z k
  let g := twoVariableHomComponent (rsKan Z) (rsKan D) (realizationSingularFunctor f) z
  refine isIso_homMk_of_edge_eq _ _ ?_ (isIso_homMk_kanOrdinaryEdge g h)
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda]
  symm
  change lift (SSet.const k) (𝟙 _) ≫
      (U.map (twoVarBase Z) ▷ _) ≫ twoVariableHomPrism (rsKan Z) (rsKan D)
        (realizationSingularFunctor f) = kanOrdinaryIntervalEdge g
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]
  have hz : (U.map (twoVarBase Z)).app (op ⦋0⦌) k =
      ULift.up ((coherentNerveVertexEquiv _).symm z) :=
    congrArg ULift.up (Equiv.symm_apply_apply _ _).symm
  rw [hz, twoVariableHomPrism_vertical]

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev fixedCompletedHomPair (P : Cᵒᵖ ⥤ SSet.{u}) :=
  boundedCompletedHomPair C J X (𝟙 _) (SSet.const (completedCoefficientVertex C P))

/-- Geometric equivalence on each mapping-space pair in the fixed chart. -/
public def FixedChartHomIsGeometric (P : Cᵒᵖ ⥤ SSet.{u}) :=
  ∀ k : (UL.obj (BoundedMappingIndex J X)) _⦋0⦌,
    let z := nervePairObject (oppositeChartSource C)
      ((UL.map (fixedCompletedHomPair J X P)).app (op ⦋0⦌) k)
    simplicialGeometricWeakEquivalences
      ((realizationSingularFunctor (oppositeChart C)).map z.1.unop z.2)

/-- Invertibility of the actual fixed small map reduces to the genuine mapping-space maps
on the stage and coefficient pairs, via the class of the chart comparison. -/
public theorem fixedCompletedHomMap_isIso_of_chartHom (P : Cᵒᵖ ⥤ SSet.{u})
    (h : FixedChartHomIsGeometric J X P) :
    IsIso (natTransHom (fixedCompletedHomMap C J X P)) := by
  let r := UL.map (fixedCompletedHomPair J X P)
  let act := strictNerveChartAction (oppositeChart C)
  let G := mapHomotopyCategory ((MonoidalClosed.pre r).app spaces.{u + 1})
  have hAct : IsIso (natTransHom (homotopyPrecomp r act)) := by
    apply (natTransHom_isIso_iff _).2
    intro k
    rw [homEdge_homotopyPrecomp]
    exact strictNerveChartAction_isIso_at _ _ (h k)
  have hG : IsIso (G.map (natTransHom act)) := by
    have hh := natTransWhiskerLeft_natTransHom r rfl rfl act (homotopyPrecomp r act) rfl
    have hMap : G.map (natTransHom act) =
        eqToHom (functorHomotopyObj_pre r _) ≫ natTransHom (homotopyPrecomp r act) ≫
          eqToHom (functorHomotopyObj_pre r _).symm := by
      rw [← hh]
      simp [natTransWhiskerLeft, G]
    rw [hMap]
    infer_instance
  have hFixed : IsIso (natTransHom (fixedCompletedPresheafHomComparison C J X P)) := by
    rw [fixedCompletedPresheafHomComparison, boundedCompletedHomComparison_class]
    unfold completedPresheafSmallHomClass strictNerveChartHomClass natTransWhiskerLeft
    simp only [Functor.map_comp, Category.assoc]
    change IsIso (_ ≫ G.map _ ≫ G.map (natTransHom act) ≫ G.map _ ≫ _)
    infer_instance
  have hUp : IsIso (natTransHom (fixedCompletedHomLiftedMap C J X P)) := by
    rw [fixedCompletedHomLiftedMap, (exists_natTransHom_eq (fixedCompletedHomLiftedClass C J X P)).choose_spec]
    unfold fixedCompletedHomLiftedClass
    infer_instance
  exact (natTransHom_isIso_iff _).2
    (lowerMappingTransformation_isIso (fixedCompletedHomLiftedMap C J X P)
      ((natTransHom_isIso_iff _).1 hUp))

end
end HigherToposTheory.HoyoisTestSpaceNaturality
