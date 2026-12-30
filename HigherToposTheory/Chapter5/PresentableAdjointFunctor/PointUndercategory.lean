module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
public import HigherToposTheory.Chapter5.PresentableCorepresentability.Ambient
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointMappingSmallness
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointValueModels
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.SmallKanValue
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter5.PresentableSmallLimits

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations quasicategory_ulift_iff)
open HigherToposTheory.PresentableCorepresentability
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresentableAdjointFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem fullyFaithful_pointUnderComparison {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (G : C ⟶ D) (hG : SimplicialMap.IsFullyFaithful G) (y : C _⦋0⦌) :
    ∃ m : Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C)) ⟶
      Over.mk (pullback.snd
        (simplicialUndercategoryProjection (SSet.const (G.app (op ⦋0⦌) y) : Δ[0] ⟶ D)) G),
        SimplicialMap.IsCategoricalEquivalence m.left := by
  obtain ⟨⟨m, hm⟩, _⟩ := covariantZigzag_exists_comparison
    (pointUnderComparison_pullback_zigzag G y (𝟙 C) (fun x ↦ by
      change simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap G y x)
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap G).1 hG y x)))
  let p := Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ C))
  let q := Over.mk (simplicialUndercategoryProjection (SSet.const (G.app (op ⦋0⦌) y) : Δ[0] ⟶ D))
  let e := (Over.pullbackId.app p).symm
  let i := ((Over.pullbackComp (𝟙 C) G).app q) ≪≫ Over.pullbackId.app _
  exact ⟨e.hom ≫ m ≫ i.hom, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom.left)
      (categoricalEquivalences.comp_mem _ _ hm (categoricalEquivalences.of_isIso i.hom.left)))⟩

private abbrev A := PresheafAmbient.ambientLift.{u,w}

set_option backward.isDefEq.respectTransparency false in
private theorem ambientLift_pointUnderComparison {B : SSet.{u+1}} (y : B _⦋0⦌) (b : B ⟶ spaces.{u})
    (m : Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B)) ⟶
      Over.mk (pullback.snd pointedSpacesProjection b)) (hm : categoricalEquivalences m.left) :
    ∃ n : Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up y) : Δ[0] ⟶ A.{u,w}.obj B)) ⟶
      ambientClassifierPullback (A.{u,w}.map b),
      SimplicialMap.IsCategoricalEquivalence n.left := by
  let L := A.{u,w}
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L A PresheafAmbient.ambientLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let sq := (IsPullback.of_hasPullback pointedSpacesProjection b).map L
  let d : Over.mk (L.map (pullback.snd pointedSpacesProjection b)) ≅
      ambientClassifierPullback (L.map b) := Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  let e := liftPointUnderIso.{u+1,w} y
  refine ⟨e.inv ≫ (Over.post L).map m ≫ d.hom, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change categoricalEquivalences (e.inv.left ≫ L.map m.left ≫ d.hom.left)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hm)
      (categoricalEquivalences.of_isIso _))

public section

set_option backward.isDefEq.respectTransparency false in
/-- The literal undercategory of a point in the original presentable
quasicategory is classified by a functor with values in the fixed small spaces. -/
theorem ambient_presentable_pointUnder_label
    {D : SSet.{max (u+1) w}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) (y : D _⦋0⦌) :
    ∃ b : D ⟶ (PresheafAmbient.ambientLift.{u,w}).obj spaces.{u},
      ∃ m : Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ D)) ⟶
        ambientClassifierPullback b, SimplicialMap.IsCategoricalEquivalence m.left := by
  obtain ⟨J, _, _, G, _, hG, _⟩ := hD.hasAccessiblePresheafLocalization
  let P := printedPresheaves J
  let L := A.{u,w}
  let : (L.obj P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let y' := G.app (op ⦋0⦌) y
  let z : P _⦋0⦌ := y'.down
  have hSmall (x : (ClassifierBaseLift.obj P) _⦋0⦌) :
      essentialImageProperty spacesValueUniverseLift.{u}
        (SSet.HomotopyCategory.mk ((printedCovariantYonedaRestriction z).app (op ⦋0⦌) x)) := by
    obtain ⟨x, rfl⟩ := ULift.up_surjective x
    have hs : IsEssentiallySmallSpace.{u}
        (simplicialUndercategoryFiber (SSet.const z : Δ[0] ⟶ P) (SSet.const x)) :=
      ⟨_, small_printedPresheafPointUnderFiber J z x, kanComplex_simplicialUndercategoryFiber _ _,
        𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩
    exact essentialImage_smallKanValue _ (point_label_value_essentiallySmall z x hs)
  obtain ⟨b, hb⟩ := exists_small_label_of_essentialImage _ hSmall
  obtain ⟨⟨m, hm⟩, _⟩ := originalPointUnderComparison z b hb
    (fun f hf ↦ original_classifier_reflection.{u+1,u+2} f hf)
  obtain ⟨m', hm'⟩ := ambientLift_pointUnderComparison.{u,w} z b m hm
  let q := simplicialUndercategoryProjection (SSet.const y' : Δ[0] ⟶ L.obj P)
  obtain ⟨r, hr⟩ : ∃ r : Over.mk q ⟶ ambientClassifierPullback (L.map b),
      SimplicialMap.IsCategoricalEquivalence r.left := by
    simpa only [show (ULift.up z : (L.obj P) _⦋0⦌) = y' from ULift.up_down _] using ⟨m', hm'⟩
  obtain ⟨n, hn⟩ := fullyFaithful_pointUnderComparison G hG y
  let sq := IsPullback.of_hasPullback q G
  have hq : IsLeftFibration q := isLeftFibration_simplicialUndercategoryProjection _
  have hClass := (isLeftFibration_iff_leftFibrations _).2
    (leftFibrations_ambientClassifierPullback (L.map b))
  exact ⟨G ≫ L.map b, n ≫ restrictClassifyingComparison sq r,
    hn.comp (categoricalEquivalence_restrictClassifyingComparison sq r
      (quasicategoryIsofibrations_of_isLeftFibration hq)
      (quasicategoryIsofibrations_of_isLeftFibration hClass) hr)⟩

end

end HigherToposTheory.PresentableAdjointFunctor
