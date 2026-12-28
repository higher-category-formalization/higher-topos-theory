module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMappingComparison
import all HigherToposTheory.Chapter1.EnrichedDiagramHomotopyEvaluation
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter7.NisnevichExcision
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter2.OneSidedFibrationsKanBase
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-! In the opposite Kan enrichment the strict slice at the point
has composition fibrations, by precomposition with the given point. -/

open CategoryTheory Limits Opposite EnrichedCategory MonoidalCategory MonoidalClosed
  HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve EnrichedFunctorCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

private abbrev KOp := simplicialEnrichmentULift.{u,u+1} (KanCat.{u})ᵒᵖ
private abbrev kPoint : KOp.{u} := op onePointSpace.{u}
private abbrev strictPointedKan := strictEnrichedSlice (kPoint.{u})
private abbrev L := SSet.uliftFunctor.{u+1,u}

private instance kanOpp_hom_kan : ∀ x y : KOp.{u}, (x ⟶[SSet.{u+1}] y).KanComplex := by
  intro x y
  change (L.obj ((ihom y.unop.obj).obj x.unop.obj)).KanComplex
  let := x.unop.property
  exact (kanComplex_ulift_iff _).2 inferInstance

private abbrev pointOfStrictSlice (b : strictPointedKan.{u}) :
    onePointSpace.{u} ⟶ (show KanCat.{u} from b.left.unop) :=
  ((eHomEquiv SSet.{u} (C := (KanCat.{u})ᵒᵖ)).symm
    (fullyFaithfulSSetULift.preimage
      ((Functor.Monoidal.εIso L).inv ≫ strictSlicePoint (kPoint.{u}) b))).unop

private theorem pointOfStrictSlice_mono (b : strictPointedKan.{u}) :
    Mono (pointOfStrictSlice b).hom := by
  let : ∀ d, Mono ((pointOfStrictSlice b).hom.app d) := fun d =>
    (mono_iff_injective _).2 (fun x y _ => Subsingleton.elim (α := PUnit.{u+1}) x y)
  exact NatTrans.mono_of_mono_app _

private theorem transportedSlicePoint (b : strictPointedKan.{u}) :
    Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv SSet.{u} (C := (KanCat.{u})ᵒᵖ)
      (pointOfStrictSlice b).op) = strictSlicePoint (kPoint.{u}) b := by
  change (Functor.Monoidal.εIso L).hom ≫ L.map (eHomEquiv SSet.{u} (C := (KanCat.{u})ᵒᵖ)
    ((eHomEquiv SSet.{u} (C := (KanCat.{u})ᵒᵖ)).symm
      (fullyFaithfulSSetULift.preimage
        ((Functor.Monoidal.εIso L).inv ≫ strictSlicePoint (kPoint.{u}) b)))) = _
  rw [Equiv.apply_symm_apply, Functor.FullyFaithful.map_preimage, Iso.hom_inv_id_assoc]

private theorem strictPointedKan_postcompose (a b : strictPointedKan.{u}) :
    enrichedHomPostcompose a.left (strictSlicePoint (kPoint.{u}) b) =
      L.map ((MonoidalClosed.pre (pointOfStrictSlice b).hom).app a.left.unop.obj) := by
  have hh := whiskerLeft_transport L (show (KanCat.{u})ᵒᵖ from a.left) (pointOfStrictSlice b).op
  rw [transportComponent, transportedSlicePoint b] at hh
  let x : KanCat.{u} := (show (KanCat.{u})ᵒᵖ from a.left).unop
  let y : KanCat.{u} := (show (KanCat.{u})ᵒᵖ from b.left).unop
  let f : onePointSpace.{u} ⟶ y := pointOfStrictSlice b
  have h := (whiskerLeft_opposite (V := SSet.{u}) f x).trans
    (NisnevichExcision.eHomWhiskerRight_kanCat f x)
  exact hh.trans (congrArg (fun g : (ihom y.obj).obj x.obj ⟶ _ => L.map g) h)

private instance strictPointedKan_postcompose_fibration (a b : strictPointedKan.{u}) :
    Fibration (enrichedHomPostcompose a.left (strictSlicePoint (kPoint.{u}) b)) := by
  rw [strictPointedKan_postcompose]
  let := a.left.unop.property
  let := pointOfStrictSlice_mono b
  let f := (MonoidalClosed.pre (pointOfStrictSlice b).hom).app a.left.unop.obj
  have hf : Fibration f := inferInstance
  have hLift := leftFibrations_uliftFunctor_map ((isLeftFibration_iff_leftFibrations f).1
    (isLeftFibration_of_fibration hf))
  let : (L.obj ((ihom onePointSpace.{u}.obj).obj a.left.unop.obj)).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  exact fibration_of_isLeftFibration_of_kanComplex _ ((isLeftFibration_iff_leftFibrations _).2 hLift)

private instance strictPointedKan_hom_kan : ∀ a b : strictPointedKan.{u},
    (a ⟶[SSet.{u+1}] b).KanComplex := by
  intro a b
  let : (𝟙_ SSet.{u+1}).KanComplex := (kanComplex_iff_hornFilling _).2 fun _ _ f ↦
    ⟨CartesianMonoidalCategory.isTerminalTensorUnit.from _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩
  change (pullback (enrichedHomPostcompose a.left (strictSlicePoint (kPoint.{u}) b))
    (strictSlicePoint (kPoint.{u}) a)).KanComplex
  let : Fibration (pullback.snd (enrichedHomPostcompose a.left (strictSlicePoint (kPoint.{u}) b))
    (strictSlicePoint (kPoint.{u}) a)) := kanFibration_pullback_snd _ _
  exact isFibrant_of_fibration (pullback.snd _ _)

/-- The ordinary homotopy category of the strict pointed Kan enrichment
embeds fully faithfully by the original strict slice comparison. -/
def originalPointedKanFullyFaithful :
    (mapHomotopyCategory (strictComparison (kPoint.{u}))).FullyFaithful :=
  (strictPointedSphereMappingComparison_ordinary (kPoint.{u})).some

end
end HigherToposTheory.HoyoisEquivalenceRecognition
