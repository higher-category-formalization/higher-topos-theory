module

public import HigherToposTheory.Chapter7.ToposShape.PrintedClassifierProSpaceLimit
public import HigherToposTheory.Chapter7.ToposShape.SpacesSliceClassifier
public import HigherToposTheory.Chapter7.ToposShape.CoherentLocalSystemsAdjunction
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter6.UniversalArrows
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter5.PresentableSubcategories
import all HigherToposTheory.Chapter5.DiagramLinks
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import all HigherToposTheory.Chapter7.ToposShape.CofilteredSliceConeComparison

/-!
# Comparison with the printed local-systems diagram

The original classifier determines a coherent right-adjoint-form diagram.
Comparing it with the chosen family of universal shape arrows uses uniqueness
of the whole family over the base, then transports the cofiltered limit.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

/-- Two certified classifiers of the original target-evaluation fibration
give equivalent coherent diagrams of slice topoi. -/
theorem areHomotopic_sliceFunctors_of_classifiesTargetEval
    {ψ₀ ψ₁ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (h₀ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ₀ ≫ LTop.{u}.ι)))
    (h₁ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ₁ ≫ LTop.{u}.ι))) :
    AreHomotopic (SuppliedRepresentableSliceFunctor.ofLTop ψ₀).toRTop
      (SuppliedRepresentableSliceFunctor.ofLTop ψ₁).toRTop := by
  have h := areHomotopic_of_comp_LTop_ι
    (areHomotopic_oppositeOfClassifier_iff.1 (h₀.areHomotopic h₁))
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (((h.comp_right lTopToRTopOp.{u}).op.comp_right
    (opFunctorCompOpFunctorIso.app (rTop.{u} : SSet.{u + 2})).hom).comp_left
      (opFunctorCompOpFunctorIso.app sliceClassifierSpaces.{u}).inv)

private theorem trivialKanFibrations_coherentShapeFiberFinalProjection :
    trivialKanFibrations (fiberFinalProjection (arrowsFromTarget coherentShapeFunctor.{u})) := by
  let F := coherentShapeFunctor.{u}
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply (isCocartesianFibration_arrowsFromTarget F).trivialKanFibrations_fiberFinalProjection
  intro y
  obtain ⟨ε, hε⟩ :=
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.{u}.exists_isUniversalArrowTo
  let a := SliceClassification.homEdge ε y
  have ha : IsFinal (arrowsInto F y) (arrowsIntoVertex F a) :=
    (isUniversalArrowTo_iff_isFinal F a).1 (hε y)
  let j := simplicialOvercategoryPullbackIsoShared (SSet.const y : Δ[0] ⟶ _) F
  have hz := ha.map_iso j.symm
  let b : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u} := SSet.const y
  let : (pullback (arrowsFromTarget F) b).Quasicategory :=
    HigherToposTheory.quasicategory_fiber F b
  exact ⟨_, (SimplicialMap.isHFinal_iff_isFinal _).2
    (HigherToposTheory.isFinal_relativeLinkToArrowsFromFiber F b hz)⟩

/-- Two coherent universal-arrow families over the same space diagram have
equivalent source diagrams, with the comparison taken over the whole base. -/
theorem RepresentableSliceArrowFamily.areHomotopic_sliceDiagram
    {A : SSet.{u + 2}} {d : A ⟶ spacesLifted.{u}}
    (W₀ W₁ : RepresentableSliceArrowFamily d) :
    AreHomotopic W₀.sliceDiagram W₁.sliceDiagram := by
  let F := coherentShapeFunctor.{u}
  let q := arrowsFromTarget F
  let E := fiberFinalSubcomplex q
  let P := fiberFinalProjection q
  let chooseLift (W : RepresentableSliceArrowFamily d) : A ⟶ (E : SSet.{u + 2}) :=
    Subcomplex.lift W.arrows (range_le_fullSubcategory_of_vertices _ _ W.universal)
  have hLift (W : RepresentableSliceArrowFamily d) : chooseLift W ≫ E.ι = W.arrows :=
    Subcomplex.lift_ι _ _
  have hBase (W : RepresentableSliceArrowFamily d) :
      chooseLift W ≫ P = d ≫ spacesToProSpacesLifted.{u} := by
    rw [show P = E.ι ≫ q from rfl, ← Category.assoc, hLift]
    exact W.target
  have hP : categoricalEquivalences P := SSet.categoricalEquivalence_of_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸
      trivialKanFibrations_coherentShapeFiberFinalProjection.{u})
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (arrowsFrom F).Quasicategory := quasicategory_of_innerFibration q
  let : (E : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨i, hi, _⟩ := (categoricalEquivalences_iff_exists_inverse P).1 hP
  have hId := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hi
  have hKey (W : RepresentableSliceArrowFamily d) :
      AreHomotopic ((d ≫ spacesToProSpacesLifted.{u}) ≫ i) (chooseLift W) := by
    have hW := hId.comp_left (chooseLift W)
    rw [← Category.assoc, hBase W] at hW
    exact (Category.comp_id (chooseLift W)) ▸ hW
  have h := ((hKey W₀).symm.trans (hKey W₁)).comp_right E.ι
  rw [hLift, hLift] at h
  simpa only [RepresentableSliceArrowFamily.sliceDiagram_eq] using
    h.comp_right (pullback.snd (arrowEndpoint proSpacesLifted.{u} 0) F)


private theorem isCofinal_op_liftClassifierRestriction {A B : SSet.{u + 1}} (e : A ⟶ B)
    (he : IsCofinal (opFunctor.map e)) :
    IsCofinal (opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map e)) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have hLift : IsCofinal (U.map (opFunctor.map e)) := (isCofinal_cofinalLift_iff _).2 he
  let i (X : SSet.{u + 1}) : (U.obj X).op ≅ U.obj X.op := Iso.refl _
  change IsCofinal (opFunctor.map (U.map e))
  have hEq : opFunctor.map (U.map e) = (i A).hom ≫ U.map (opFunctor.map e) ≫ (i B).inv := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  rw [hEq]
  exact (isCofinal_of_isIso _).comp (hLift.comp (isCofinal_of_isIso _))

/-- A coherent universal-arrow lift on one certified original classifier
identifies the value of the coherent right adjoint with the limit of the full
printed diagram, for every certified choice of classifier. -/
theorem nonempty_iso_coherentLocalSystems_printedLimit_of_universalArrows
    {ψ ψ' : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    (hψ' : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ' ≫ LTop.{u}.ι)))
    (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u}))
    (hW : W.sliceDiagram = (SuppliedRepresentableSliceFunctor.ofLTop ψ).toRTop)
    {F : spaces.{u} ⟶ spaces.{u}} (hF : IsProSpace F)
    (L : CofilteredRTopLimitCone ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (proSpaceClassifierProjection F) ≫ (SuppliedRepresentableSliceFunctor.ofLTop ψ').toRTop)) :
    Nonempty (HomotopyCategory.mk
      (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up (proVertex F hF))) ≅
      HomotopyCategory.mk L.apex) := by
  obtain ⟨κ, hκ⟩ := hF.isAccessible
  obtain ⟨I, j, q, hI, _, he, _, _, hbase, hlim, _, ht⟩ :=
    hF.exists_small_limitCone_printedClassifier ((isSmallKappaContinuous_iff_isKappaContinuousOfSize F κ).2 hκ)
  let e := j ≫ pullback.fst (proSpaceClassifierProjection F)
    (presentableCompactSubcategory spaces.{u} κ).ι
  let T : CofilteredProSpacePresentation (proVertex F hF) :=
    ⟨I, hI, e ≫ proSpaceClassifierProjection F, simplicialLeftConeFunctor.map e ≫ q, hbase, ht, hlim⟩
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let L' := reindexCofilteredRTopLimitCone (U.map e) (isCofinal_op_liftClassifierRestriction e he) L
  have hSlice := coherentLocalSystemsSliceFamily.{u}.areHomotopic_sliceDiagram W
  rw [hW] at hSlice
  have hFamily := hSlice.trans (areHomotopic_sliceFunctors_of_classifiesTargetEval hψ hψ')
  have hDiagram : AreHomotopic (T.sliceIndex.inducedRTopDiagram
      coherentLocalSystemsSliceFamily.{u}.supplyReceiver) (U.map e ≫ U.map (proSpaceClassifierProjection F) ≫
        (SuppliedRepresentableSliceFunctor.ofLTop ψ').toRTop) := by
    change AreHomotopic (U.map (e ≫ proSpaceClassifierProjection F) ≫
      coherentLocalSystemsSliceFamily.{u}.sliceDiagram)
      (U.map e ≫ U.map (proSpaceClassifierProjection F) ≫
        (SuppliedRepresentableSliceFunctor.ofLTop ψ').toRTop)
    rw [← Category.assoc (U.map e), ← Functor.map_comp]
    exact hFamily.comp_left (U.map (e ≫ proSpaceClassifierProjection F))
  obtain ⟨f⟩ := nonempty_iso_coherentLocalSystems_cofilteredSliceLimit T
  obtain ⟨g⟩ := (receiveCofilteredSliceLimit T.sliceIndex
    coherentLocalSystemsSliceFamily.{u}.supplyReceiver).nonempty_iso_apex_of_areHomotopic_base L' hDiagram
  obtain ⟨k⟩ := nonempty_iso_apex_of_op_cofinal (U.map e)
    (isCofinal_op_liftClassifierRestriction e he) L L'
  exact ⟨f ≪≫ g ≪≫ k.symm⟩

end HigherToposTheory.ToposShape
