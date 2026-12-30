module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.IndObjects
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter5.RightExact
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
# Compact Yoneda objects in Ind-categories

[HTT Remark 5.3.5.2, printed p. 403](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=421)
and [Proposition 5.3.5.5, printed p. 404](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=422).

The representable classifier comes from the original point slice. The Yoneda
embedding therefore lands in the literal full subcategory of Ind-objects.
Its corepresentable is classified by evaluation restricted to this full
subcategory. Pointwise colimits and closure of Ind-objects give small
filtered colimits in Ind-objects and compactness of Yoneda objects.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

private theorem categoricalEquivalences_pointUnderComparison {B D : SSet.{u + 1}}
    [B.Quasicategory] [D.Quasicategory] (q : B ⟶ D) (hq : categoricalEquivalences q)
    (x : B _⦋0⦌) : categoricalEquivalences (pointUnderComparison q x).left := by
  apply categoricalEquivalences_of_leftFibrations_of_vertexFibers (pointUnderComparison q x)
    (leftFibrations_pointUnder x)
    (leftFibrations.pullback_snd _ _ (leftFibrations_pointUnder _))
  intro a
  have ha : a = SSet.const (SSet.yonedaEquiv a) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [ha]
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (geometric_pointUnderComparison_fiber q x _ (geometric_rightMap_of_categorical q hq x _))

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_printedYonedaStrictToPullback {C : SSet.{u}}
    [C.Quasicategory] (x : C _⦋0⦌) : categoricalEquivalences (printedYonedaStrictToPullback x) := by
  let q := printedYonedaPresheafPresentation C
  let a := printedYonedaEvaluationVertex x
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (Lift.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  let B := realizationSingularCategory C
  let hKan (a b : coherentYonedaLift B) : (a ⟶[SSet.{u + 1}] b).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) a.down b.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  have hq : categoricalEquivalences q := by
    apply categoricalEquivalences.comp_mem
    · exact categoricalEquivalences_uliftFunctor_map
        ((categoricalEquivalences_op_iff _).2
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence C).categoricalEquivalences)
    · exact categoricalEquivalences.of_isIso _
  change categoricalEquivalences
    ((pointUnderComparison q a).left ≫ (printedYonedaPresheafPullbackIso x).hom.left)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_pointUnderComparison q hq a)
    (categoricalEquivalences.of_isIso _)

private def oppositeSliceToClassifier {C : SSet.{u}} (x : C _⦋0⦌) :
    simplicialOvercategory (SSet.const (SSet.opObjEquiv.symm (printedYonedaEvaluationVertex x)) :
      Δ[0] ⟶ ((SSet.uliftFunctor.{u + 1, u}).obj C.op).op) ⟶
      (pullback pointedSpacesProjection (printedPresheafMap C (printedYonedaVertex x))).op :=
  (oppositePointOvercategoryIso (printedYonedaEvaluationVertex x)).inv ≫
    SSet.opFunctor.map (printedYonedaStrictToPullback x)

private abbrev originalOvercategory {C : SSet.{u}} (x : C _⦋0⦌) :=
  simplicialOvercategory (SSet.const x : Δ[0] ⟶ C)

set_option backward.isDefEq.respectTransparency false in
private def originalOvercategoryIso {C : SSet.{u}} (x : C _⦋0⦌) :
    Arrow.mk (Lift.map (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C))) ≅
      Arrow.mk (simplicialOvercategoryProjection
        (SSet.const (SSet.opObjEquiv.symm (printedYonedaEvaluationVertex x)) :
          Δ[0] ⟶ (Lift.obj C.op).op)) := by
  let p := (SSet.const (ULift.up x) : Δ[0] ⟶ Lift.obj C)
  let q := (SSet.const (SSet.opObjEquiv.symm (printedYonedaEvaluationVertex x)) :
    Δ[0] ⟶ (Lift.obj C.op).op)
  let b := printedPresheafRightFibrationBaseIso C
  have h : p ≫ b.inv = q := by
    change SSet.const (ULift.up x) ≫ b.inv = SSet.const (SSet.opObjEquiv.symm (printedYonedaEvaluationVertex x))
    rw [SSet.const_comp]
    dsimp [b, printedPresheafRightFibrationBaseIso, SSet.opFunctorCompOpFunctorIso, SSet.opObjEquiv]
    rfl
  let baseChange : Under.mk p ≅ Under.mk q := Under.isoMk b.symm h
  let e := (leftJoinExtensionsArrow (Δ[0] : SSet.{u + 1})).mapIso baseChange
  let l := Lift.mapIso (simplicialOvercategoryIsoShared (SSet.const x : Δ[0] ⟶ C)) ≪≫
    uliftPointOvercategoryIso.{u, u + 1} x
  let a := Arrow.leftFunc.mapIso e
  let j := (simplicialOvercategoryIsoShared q).symm
  refine Arrow.isoMk (l ≪≫ a ≪≫ j) b.symm ?_
  have hw := e.hom.w
  change a.hom ≫ leftJoinExtensionsProjection q = leftJoinExtensionsProjection p ≫ b.inv at hw
  change (l ≪≫ a ≪≫ j).hom ≫ simplicialOvercategoryProjection q =
    Lift.map (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C)) ≫ b.inv
  have hj : j.hom ≫ simplicialOvercategoryProjection q = leftJoinExtensionsProjection q := by
    change (simplicialOvercategoryIsoShared q).inv ≫ simplicialOvercategoryProjection q = _
    rw [← simplicialOvercategoryIsoShared_projection q, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Category.assoc]
  rw [hj, hw]
  simp only [l, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% uliftPointOvercategoryIso_projection x, ← Lift.map_comp_assoc,
    simplicialOvercategoryIsoShared_projection]

/-- The actual overcategory of the original vertex maps to its literal
representable classifier over the lifted original base. -/
def printedYonedaOvercategoryToClassifier {C : SSet.{u}} (x : C _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialOvercategory (SSet.const x : Δ[0] ⟶ C)) ⟶
      (pullback pointedSpacesProjection (printedPresheafMap C (printedYonedaVertex x))).op :=
  (originalOvercategoryIso x).hom.left ≫ oppositeSliceToClassifier x

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem printedYonedaOvercategoryToClassifier_projection {C : SSet.{u}} (x : C _⦋0⦌) :
    printedYonedaOvercategoryToClassifier x ≫ printedPresheafRightFibration C (printedYonedaVertex x) =
      (SSet.uliftFunctor.{u + 1, u}).map (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C)) := by
  let y := printedYonedaEvaluationVertex x
  let b := printedPresheafRightFibrationBaseIso C
  let s := oppositePointOvercategoryIso y
  have hs : s.inv ≫ SSet.opFunctor.map (printedYonedaStrictProjection x) =
      simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : Δ[0] ⟶ (Lift.obj C.op).op) := by
    rw [← oppositePointOvercategoryIso_projection y, Iso.inv_hom_id_assoc]
  have hw := (originalOvercategoryIso x).hom.w
  change (originalOvercategoryIso x).hom.left ≫
    simplicialOvercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : Δ[0] ⟶ (Lift.obj C.op).op) =
      Lift.map (simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C)) ≫ b.inv at hw
  change ((originalOvercategoryIso x).hom.left ≫ s.inv ≫ SSet.opFunctor.map (printedYonedaStrictToPullback x)) ≫
      SSet.opFunctor.map (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)) ≫ b.hom = _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, printedYonedaStrictToPullback_projection, reassoc_of% hs, ← Category.assoc,
    hw, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem categoricalEquivalences_printedYonedaOvercategoryToClassifier {C : SSet.{u}}
    [C.Quasicategory] (x : C _⦋0⦌) :
    categoricalEquivalences (printedYonedaOvercategoryToClassifier x) := by
  let e := Arrow.leftFunc.mapIso (originalOvercategoryIso x)
  change categoricalEquivalences (e.hom ≫ _)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_printedYonedaStrictToPullback x)))

/-- Every original Yoneda presheaf belongs to the literal Ind vertex family. -/
theorem isIndObject_printedYonedaVertex {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) : IsIndObject C κ (printedYonedaVertex x) := by
  let : (originalOvercategory x).Quasicategory := quasicategory_simplicialOvercategory _
  let : (Lift.obj (originalOvercategory x)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let p := printedPresheafRightFibration C (printedYonedaVertex x)
  let : (Lift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : InnerFibration p := (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
    (rightFibrations_printedPresheafRightFibration C (printedYonedaVertex x)))
  let : ((pullback pointedSpacesProjection
      (printedPresheafMap C (printedYonedaVertex x))).op).Quasicategory :=
    quasicategory_of_innerFibration p
  have hs : IsKappaFiltered (Lift.obj (originalOvercategory x)) κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff _ _).2
        ((isKappaFiltered_iff_shared _ _).1 (isKappaFiltered_simplicialOvercategory_point hκ x)))
  exact (isKappaFiltered_iff_of_categoricalEquivalence
    (categoricalEquivalences_printedYonedaOvercategoryToClassifier x)).1 hs

/-- **HTT Remark 5.3.5.2.** The actual printed Yoneda embedding with codomain
restricted to Ind-objects. -/
def printedIndYoneda (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ (indObjects C κ : SSet.{u + 1}) :=
  Subcomplex.lift (printedYonedaEmbedding C)
    (range_le_fullSubcategory_of_vertices
      (fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F)) _ fun ⟨x⟩ ↦
        isIndObject_printedYonedaVertex hκ x)

@[reassoc (attr := simp)]
theorem printedIndYoneda_ι (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    printedIndYoneda C hκ ≫ (indObjects C κ).ι = printedYonedaEmbedding C :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- The factorization is fully faithful via the actual maps of right mapping spaces. -/
theorem printedIndYoneda_isFullyFaithful (C : SSet.{u}) [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) : SimplicialMap.IsFullyFaithful (printedIndYoneda C hκ) := by
  let f := printedIndYoneda C hκ
  let i := (indObjects C κ).ι
  let : (Lift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have hf : SimplicialMap.IsFullyFaithful (f ≫ i) :=
    (printedIndYoneda_ι C hκ).symm ▸ printedYonedaEmbedding_isFullyFaithful C
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let f₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y
  let i₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap i
    (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  let : IsIso i₁ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    (f ≫ i)).1 hf x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hm
  exact (hasSimplicialHomotopyInverse_comp_isIso_iff f₁ i₁).1 hm

/-- The image of an original vertex under the factorization. -/
abbrev printedIndYonedaVertex {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) : (indObjects C κ : SSet.{u + 1}) _⦋0⦌ :=
  (printedIndYoneda C hκ).app (op ⦋0⦌) (ULift.up x)

/-- Evaluation at the original vertex, restricted along the literal inclusion. -/
abbrev printedIndEvaluation {C : SSet.{u}} (κ : Cardinal.{v}) (x : C _⦋0⦌) :
    (indObjects C κ : SSet.{u + 1}) ⟶ spaces.{u} :=
  (indObjects C κ).ι ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}

theorem printedIndYonedaVertex_ι {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    (indObjects C κ).ι.app (op ⦋0⦌) (printedIndYonedaVertex hκ x) = printedYonedaVertex x := by
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) (ULift.up x)) (printedIndYoneda_ι C hκ)

/-- On the Yoneda image, restriction to Ind has exactly the original
evaluation map, including its action on simplices. -/
theorem printedIndYoneda_evaluation {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    printedIndYoneda C hκ ≫ printedIndEvaluation κ x =
      printedYonedaEmbedding C ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u} := by
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (printedIndYoneda_ι C hκ))

private abbrev indYonedaPoint {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    (Δ[0] : SSet.{u + 1}) ⟶ (indObjects C κ : SSet.{u + 1}) :=
  SSet.const (printedIndYonedaVertex hκ x)

set_option backward.isDefEq.respectTransparency false in
/-- The actual Ind point undercategory is classified by evaluation at the original
vertex. The pullback square is the fully faithful full-subcategory comparison. -/
theorem printedIndEvaluation_corepresentable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (printedIndYonedaVertex hκ x) : Δ[0] ⟶ (indObjects C κ : SSet.{u + 1}))))
      (Over.mk (pullback.snd pointedSpacesProjection (printedIndEvaluation κ x))) := by
  let i := (indObjects C κ).ι
  let z := indYonedaPoint hκ x
  let y := (SSet.const (printedYonedaVertex x) : Δ[0] ⟶ printedPresheaves C)
  let e := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let P := Over.mk pointedSpacesProjection.{u}
  have hz : z ≫ i = y := (SSet.const_comp _ _).trans (congrArg SSet.const (printedIndYonedaVertex_ι hκ x))
  have square := isPullback_simplicialUndercategory_fullSubcategory _ z
  let ei : Over.mk (simplicialUndercategoryProjection z) ≅
      (Over.pullback i).obj (Over.mk (simplicialUndercategoryProjection (z ≫ i))) :=
    Over.isoMk square.isoPullback square.isoPullback_hom_snd
  have hs := LeftFibrationCovariantZigzag.of_iso ei
    (leftFibrations.pullback_snd _ _ ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection (z ≫ i))))
  have he : leftFibrations ((Over.pullback (i ≫ e)).obj P).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have h := zigzag_pullback i (printedYonedaEvaluation_corepresentable x)
  change LeftFibrationCovariantZigzag ((Over.pullback i).obj
    (Over.mk (simplicialUndercategoryProjection y))) ((Over.pullback i).obj ((Over.pullback e).obj P)) at h
  rw [← hz] at h
  exact Relation.EqvGen.trans _ _ _ hs (Relation.EqvGen.trans _ _ _ h
    (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp i e).app P).symm he))

private abbrev indProperty (C : SSet.{u}) (κ : Cardinal.{v}) :
    ObjectProperty (printedPresheaves C).HomotopyCategory :=
  fun F ↦ IsIndObject C κ (SSet.HomotopyCategory.objEquiv F)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_ambientColimit_lift {C : SSet.{u}} [C.Quasicategory]
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{v}}
    (hI : IsKappaFiltered I κ) (p : I ⟶ (indObjects C κ : SSet.{u + 1})) :
    ∃ a : (simplicialUndercategory p) _⦋0⦌, IsInfinityColimit p a ∧
      IsInfinityColimit (p ≫ (indObjects C κ).ι)
        ((simplicialUndercategoryPostcomp p (indObjects C κ).ι).app (op ⦋0⦌) a) := by
  let i := (indObjects C κ).ι
  have he : ∃ c : simplicialRightCone I ⟶ printedPresheaves C,
      simplicialRightConeDiagram.app I ≫ c = p ≫ i ∧ IsColimitDiagram c :=
    exists_colimitDiagram_functorSpaces (p ≫ i)
  obtain ⟨c, hb, hc⟩ := he
  let a := (simplicialUndercategoryVertexEquiv (p ≫ i)).symm ⟨c, hb⟩
  have ha : (simplicialUndercategoryVertexEquiv (p ≫ i) a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcol : IsInfinityColimit (p ≫ i) a :=
    (isInfinityColimit_iff_isColimitDiagram _ a).2 (ha ▸ hc)
  have hapex : (simplicialUndercategoryProjection (p ≫ i)).app (op ⦋0⦌) a =
      SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) := by
    have he : SSet.yonedaEquiv.symm a ≫ simplicialUndercategoryProjection (p ≫ i) =
        simplicialRightConePoint.app I ≫ c := by
      rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg (simplicialRightConePoint.app I ≫ ·) ha
    rw [← he, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hm : indProperty C κ (SSet.HomotopyCategory.mk
      ((simplicialUndercategoryProjection (p ≫ i)).app (op ⦋0⦌) a)) := by
    change IsIndObject C κ _
    rw [hapex]
    exact (mem_indObjects_obj_zero _ _ _).1 (mem_indObjects_colimitApex hI p c hb hc)
  obtain ⟨a', ha', ha'col⟩ := exists_isInfinityColimit_of_fullSubcategory (indProperty C κ) p a hcol hm
  exact ⟨a', ha'col, ha'.symm ▸ hcol⟩

/-- The full subcategory of Ind-objects admits all original small `κ`-filtered colimits. -/
theorem hasSmallKappaFilteredColimits_indObjects (C : SSet.{u}) [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) κ where
  quasicategory := inferInstance
  isRegular := hκ
  exists_colimit hK p := by
    obtain ⟨a, ha, _⟩ := exists_ambientColimit_lift hK p
    exact ⟨(simplicialUndercategoryVertexEquiv p a).val,
      (simplicialUndercategoryVertexEquiv p a).property,
      (isInfinityColimit_iff_isColimitDiagram p a).1 ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- The literal full inclusion preserves any supplied small filtered colimit cone. -/
theorem isColimitDiagram_indObjects_inclusion {C : SSet.{u}} [C.Quasicategory]
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{v}}
    (hI : IsKappaFiltered I κ) (c : simplicialRightCone I ⟶ (indObjects C κ : SSet.{u + 1}))
    (hc : IsColimitDiagram c) : IsColimitDiagram (c ≫ (indObjects C κ).ι) := by
  let i := (indObjects C κ).ι
  let p := simplicialRightConeDiagram.app I ≫ c
  let a := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have ha : (simplicialUndercategoryVertexEquiv p a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hac : IsInfinityColimit p a := (isInfinityColimit_iff_isColimitDiagram _ _).2 (ha ▸ hc)
  obtain ⟨b, hb, hb'⟩ := exists_ambientColimit_lift hI p
  let post := simplicialUndercategoryPostcomp p i
  obtain ⟨hInitA⟩ := ((isInfinityColimit_iff_isHInitial p a).1 hac).isInitial_homotopyCategory
  obtain ⟨hInitB⟩ := ((isInfinityColimit_iff_isHInitial p b).1 hb).isInitial_homotopyCategory
  let iso : SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) b) ≅
      SSet.HomotopyCategory.mk (post.app (op ⦋0⦌) a) :=
    (SSet.hoFunctor.map post).toFunctor.mapIso (hInitB.uniqueUpToIso hInitA)
  have h : IsInfinityColimit (p ≫ i) (post.app (op ⦋0⦌) a) :=
    (isInfinityColimit_iff_isHInitial _ _).2
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso iso).1
        ((isInfinityColimit_iff_isHInitial _ _).1 hb'))
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, ha] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the supplied Ind colimit cone is a colimit at the original vertex. -/
theorem isColimitDiagram_printedIndEvaluation {C : SSet.{u}} [C.Quasicategory]
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] {κ : Cardinal.{v}}
    (hI : IsKappaFiltered I κ) (c : simplicialRightCone I ⟶ (indObjects C κ : SSet.{u + 1}))
    (hc : IsColimitDiagram c) (x : C _⦋0⦌) : IsColimitDiagram (c ≫ printedIndEvaluation κ x) := by
  change IsColimitDiagram (c ≫ (indObjects C κ).ι ≫
    evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
  rw [← Category.assoc]
  exact (isColimitDiagram_functorSpaces_iff _).1
    (isColimitDiagram_indObjects_inclusion hI c hc) (printedYonedaEvaluationVertex x)

private abbrev LargeLift := SSet.uliftFunctor.{u + 2, u + 1}

private theorem leftFibrations_largeLift {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : leftFibrations p) : leftFibrations (LargeLift.map p) :=
  (leftFibrations_iff_op_rightFibrations _).2
    (rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp))

set_option backward.isDefEq.respectTransparency false in
private theorem zigzag_largeLift {S : SSet.{u + 1}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag ((Over.post LargeLift).obj P) ((Over.post LargeLift).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.post LargeLift).map f)
      (leftFibrations_largeLift hp) (leftFibrations_largeLift hq) fun v ↦ ?_
    let e := uliftStdIso.{u + 1, u + 2} ⦋0⦌
    let a : (Δ[0] : SSet.{u + 1}) ⟶ S :=
      fullyFaithfulSSetULift.{u + 1, u + 2}.preimage (e.hom ≫ v)
    have ha : LargeLift.map a = e.hom ≫ v := Functor.FullyFaithful.map_preimage _ _
    let : PreservesLimitsOfShape WalkingCospan LargeLift := by
      unfold LargeLift SSet.uliftFunctor
      infer_instance
    have square (R : Over S) :
        IsPullback (LargeLift.map (pullback.fst R.hom a))
          (LargeLift.map (pullback.snd R.hom a) ≫ e.hom) (LargeLift.map R.hom) v := by
      apply ((IsPullback.of_hasPullback R.hom a).map LargeLift).of_iso
        (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      · simp
      · simp
      · simp
      · simpa only [Iso.refl_hom, Category.comp_id] using ha
    let m := ((Over.pullback a).map f).left
    let n := ((Over.pullback v).map ((Over.post LargeLift).map f)).left
    have hmap : (square P).isoPullback.hom ≫ n = LargeLift.map m ≫ (square Q).isoPullback.hom := by
      apply pullback.hom_ext
      · change (square P).isoPullback.hom ≫ n ≫ pullback.fst (LargeLift.map Q.hom) v =
          (LargeLift.map m ≫ (square Q).isoPullback.hom) ≫ pullback.fst (LargeLift.map Q.hom) v
        have hn : n ≫ pullback.fst (LargeLift.map Q.hom) v =
            pullback.fst (LargeLift.map P.hom) v ≫ LargeLift.map f.left := pullback.lift_fst _ _ _
        rw [hn, IsPullback.isoPullback_hom_fst_assoc, Category.assoc, IsPullback.isoPullback_hom_fst]
        rw [← LargeLift.map_comp, ← LargeLift.map_comp]
        simp [m, Over.pullback_map_left]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change simplicialGeometricWeakEquivalences n
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (square P).isoPullback.hom,
      hmap, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso,
      simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf a

/-- The space-valued corepresentable obtained from the actual Ind point
undercategory in the universe of the Ind-category. -/
def printedIndCorepresentable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (indObjects C κ : SSet.{u + 1}) ⟶ spaces.{u + 1} :=
  smallLeftFibrationDiagram (simplicialUndercategoryProjection (indYonedaPoint hκ x))

set_option backward.isDefEq.respectTransparency false in
/-- The large corepresentable and the lifted evaluation classify the same
left fibration over the lifted Ind-category. -/
theorem printedIndCorepresentable_equivalent_evaluation {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (printedIndCorepresentable hκ x)))
      (Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (printedIndEvaluation κ x) ≫ spacesValueUniverseLift))) := by
  let p := simplicialUndercategoryProjection (indYonedaPoint hκ x)
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (indYonedaPoint hκ x))
  have hc := smallLeftFibration_classification p hp
  have h := zigzag_largeLift (printedIndEvaluation_corepresentable hκ x)
  let e := pointedSpacesValueUniverseLiftPullbackIso (printedIndEvaluation κ x)
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc)
    (Relation.EqvGen.trans _ _ _ h
      (LeftFibrationCovariantZigzag.of_iso e
        (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection)))

set_option backward.isDefEq.respectTransparency false in
private def liftedConePullbackIso {I D E : SSet.{u + 1}} (p : E ⟶ D)
    (c : simplicialRightCone I ⟶ D) :
    Over.mk (uliftRightConeProjection.{u + 1, u + 2} (pullback.snd p c)) ≅
      (Over.pullback ((uliftJoinStdIso.{u + 1, u + 2} I ⦋0⦌).inv ≫ LargeLift.map c)).obj
        (Over.mk (LargeLift.map p)) := by
  let e := uliftJoinStdIso.{u + 1, u + 2} I ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan LargeLift := by
    unfold LargeLift SSet.uliftFunctor
    infer_instance
  have sq := ((IsPullback.of_hasPullback p c).map LargeLift).of_iso
    (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm (Category.id_comp _).symm
    (show LargeLift.map c ≫ 𝟙 _ = e.hom ≫ (e.inv ≫ LargeLift.map c) by simp)
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_printedIndYoneda_cone {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : C _⦋0⦌) {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] (hI : IsKappaFiltered I κ)
    (c : simplicialRightCone I ⟶ (indObjects C κ : SSet.{u + 1})) (hc : IsColimitDiagram c) :
    simplicialGeometricWeakEquivalences (pullback.fst
      (pullback.snd (simplicialUndercategoryProjection (indYonedaPoint hκ x)) c)
      (simplicialRightConeDiagram.app I)) := by
  let p := simplicialUndercategoryProjection (indYonedaPoint hκ x)
  let q := printedIndEvaluation κ x
  let V := Over.mk pointedSpacesProjection.{u}
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (indYonedaPoint hκ x))
  have hp' : leftFibrations (pullback.snd p c) := leftFibrations.pullback_snd _ _ hp
  have hq : leftFibrations ((Over.pullback (c ≫ q)).obj V).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have hs := zigzag_pullback c (printedIndEvaluation_corepresentable hκ x)
  have hs' : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd p c)) (Over.mk (pullback.snd pointedSpacesProjection (c ≫ q))) :=
    Relation.EqvGen.trans _ _ _ hs
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c q).app V).symm hq)
  exact ((classifiedLeftFibrationColimitConditions_tfae (c ≫ q) _ hp' hs').out 1 3).1
    (isColimitDiagram_printedIndEvaluation hI c hc x)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.5.5.** Every original Yoneda vertex is a `κ`-compact
object of `Indκ(C)` with respect to the canonical compactness predicate. -/
theorem isKappaCompactObject_printedIndYonedaVertex {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    IsKappaCompactObject.{u + 1, v, u} κ (printedIndYonedaVertex hκ x) :=
  ⟨hasSmallKappaFilteredColimits_indObjects C hκ, fun hI c hc ↦
    (isColimitDiagram_compactTestCone_iff (printedIndYonedaVertex hκ x) c).2
      (geometric_printedIndYoneda_cone hκ x hI c hc)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.5.5.** The actual corepresentable of a Yoneda
vertex in Ind preserves every original small `κ`-filtered colimit cone.
The filter cardinal has its own universe and the original smallness bound
is the universe of `C`. The lifted cone is the canonical change of universe
for the large space-valued corepresentable. -/
theorem printedIndYoneda_isKappaCompact {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (hI : IsKappaFiltered I κ) (c : simplicialRightCone I ⟶ (indObjects C κ : SSet.{u + 1}))
    (hc : IsColimitDiagram c) :
    IsColimitDiagram ((uliftJoinStdIso.{u + 1, u + 2} I ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map c ≫ printedIndCorepresentable hκ x) := by
  let p := simplicialUndercategoryProjection (indYonedaPoint hκ x)
  let r := printedIndCorepresentable hκ x
  let t := (uliftJoinStdIso.{u + 1, u + 2} I ⦋0⦌).inv ≫ LargeLift.map c
  let W := Over.mk pointedSpacesProjection.{u + 1}
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (indYonedaPoint hκ x))
  have hp' : leftFibrations (pullback.snd p c) := leftFibrations.pullback_snd _ _ hp
  have hr : leftFibrations ((Over.pullback (t ≫ r)).obj W).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have hl := zigzag_pullback t (smallLeftFibration_classification p hp)
  have hl' : LeftFibrationCovariantZigzag
      (Over.mk (uliftRightConeProjection.{u + 1, u + 2} (pullback.snd p c)))
      (Over.mk (pullback.snd pointedSpacesProjection (t ≫ r))) :=
    Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso (liftedConePullbackIso p c)
        (leftFibrations.pullback_snd _ _ (leftFibrations_largeLift hp)))
      (Relation.EqvGen.trans _ _ _ hl
        (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp t r).app W).symm hr))
  rw [← Category.assoc]
  exact ((classifiedLeftFibrationColimitConditions_native_tfae.{u + 1, u + 1}
    (t ≫ r) _ hp' hl').out 1 3).2 (geometric_printedIndYoneda_cone hκ x hI c hc)

end
end HigherToposTheory
