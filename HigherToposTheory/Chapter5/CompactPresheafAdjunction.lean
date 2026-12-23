module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter5.CompactPresheafInd
import HigherToposTheory.Chapter4.StrongRetractionColimit
import HigherToposTheory.Chapter4.StrongRetractionRightKan
public import HigherToposTheory.Chapter5.CompactPresheaves
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import all HigherToposTheory.Chapter3.EnrichedHomWordComparison
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import all HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all HigherToposTheory.Chapter5.IndEquivalenceCriterion
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import all HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.TruncatedObjects
import LeanFormalizations.Quasicategories.CocartesianComposition
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
# The left adjoint to compact Yoneda

[HTT Proposition 5.3.4.18, printed pp. 402–403](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=420).
The actual compact-presheaf corestriction has a left adjoint exactly when the original
small idempotent-complete quasicategory admits κ-small colimits. The forward proof
compares the actual large corepresentables by coherent enriched Hom transformations
and uses the retract of the supplied Yoneda-stage colimit. The converse carries the
presheaf colimit through the given adjunction and recovers the original diagram using
the actual counit.
-/

public section

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall fullyFaithfulSSetULift
  isKappaSmall_ulift_iff quasicategory_ulift_iff uliftJoinStdIso)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Compactness as a property of the actual presheaf vertices. -/
abbrev printedCompactPresheafProperty (A : SSet.{u}) (κ : Cardinal.{v}) :
    ObjectProperty (printedPresheaves A).HomotopyCategory :=
  fun X ↦ IsSmallKappaCompact.{u+1,v,u}
    (SSet.const (SSet.HomotopyCategory.objEquiv X)) κ

/-- Yoneda, corestricted to the original compact presheaf subcategory. -/
def printedCompactYoneda (A : SSet.{u}) (κ : Cardinal.{v}) :
    (SSet.uliftFunctor.{u+1,u}).obj A ⟶ (printedCompactPresheaves A κ : SSet.{u+1}) :=
  Subcomplex.lift (printedYonedaEmbedding A) (by
    apply range_le_fullSubcategory_of_vertices
    intro a
    exact isSmallKappaCompact_printedYonedaVertex a.down κ)

@[reassoc, simp]
theorem printedCompactYoneda_ι (A : SSet.{u}) (κ : Cardinal.{v}) :
    printedCompactYoneda A κ ≫ (printedCompactPresheaves A κ).ι = printedYonedaEmbedding A :=
  Subcomplex.lift_ι _ _

private instance printedPresheaves_quasicategory (A : SSet.{u}) : (printedPresheaves A).Quasicategory :=
  functorSimplicialSet_quasicategory _ spaces.{u}

set_option backward.isDefEq.respectTransparency false in
theorem printedCompactYoneda_isFullyFaithful (A : SSet.{u}) [A.Quasicategory]
    (κ : Cardinal.{v}) : SimplicialMap.IsFullyFaithful (printedCompactYoneda A κ) := by
  let : ((SSet.uliftFunctor.{u+1,u}).obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let J := printedCompactYoneda A κ
  let i := (printedCompactPresheaves A κ).ι
  let hJ : SimplicialMap.IsFullyFaithful (J ≫ i) := printedCompactYoneda_ι A κ ▸
    printedYonedaEmbedding_isFullyFaithful A
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let f₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap J x y
  let i₁ := LeanFormalizations.Quasicategories.rightMappingSpaceMap i
    (J.app (op ⦋0⦌) x) (J.app (op ⦋0⦌) y)
  let : IsIso i₁ := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    (J ≫ i)).1 hJ x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hm
  exact (hasSimplicialHomotopyInverse_comp_isIso_iff f₁ i₁).1 hm

set_option backward.isDefEq.respectTransparency false in
private theorem lift_colimit_to_fullSubcategory {K B : SSet.{w}} [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory)
    (d : K ⟶ (fullSubcategory B P : SSet.{w}))
    (q : simplicialRightCone K ⟶ B)
    (hq : simplicialRightConeDiagram.app K ≫ q = d ≫ (fullSubcategory B P).ι)
    (hcol : IsColimitDiagram q)
    (hApex : P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)))) :
    ∃ c : simplicialRightCone K ⟶ (fullSubcategory B P : SSet.{w}),
      simplicialRightConeDiagram.app K ≫ c = d ∧ c ≫ (fullSubcategory B P).ι = q ∧ IsColimitDiagram c := by
  let i := (fullSubcategory B P).ι
  let z := (simplicialUndercategoryVertexEquiv (d ≫ i)).symm ⟨q, hq⟩
  have hz : (simplicialUndercategoryVertexEquiv (d ≫ i) z).val = q :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hzcol := (isInfinityColimit_iff_isColimitDiagram _ z).2 (hz ▸ hcol)
  have hpoint : (simplicialUndercategoryProjection (d ≫ i)).app (op ⦋0⦌) z =
      SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q) := by
    have h : SSet.yonedaEquiv.symm z ≫ simplicialUndercategoryProjection (d ≫ i) =
        simplicialRightConePoint.app K ≫ q := by
      rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg (simplicialRightConePoint.app K ≫ ·) hz
    rw [← h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨b, hb, hbcol⟩ := exists_isInfinityColimit_of_fullSubcategory P d z hzcol (hpoint.symm ▸ hApex)
  refine ⟨(simplicialUndercategoryVertexEquiv d b).val,
    (simplicialUndercategoryVertexEquiv d b).property, ?_,
    (isInfinityColimit_iff_isColimitDiagram d b).1 hbcol⟩
  rw [← simplicialUndercategoryVertexEquiv_postcomp, hb]
  exact hz

set_option backward.isDefEq.respectTransparency false in
theorem exists_colimitCone_printedCompactPresheaves (A : SSet.{u})
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaSmall K κ)
    (d : K ⟶ (printedCompactPresheaves A κ : SSet.{u+1})) :
    ∃ q : simplicialRightCone K ⟶ printedPresheaves A,
      simplicialRightConeDiagram.app K ≫ q = d ≫ (printedCompactPresheaves A κ).ι ∧
      IsColimitDiagram q ∧
      ∃ c : simplicialRightCone K ⟶ (printedCompactPresheaves A κ : SSet.{u+1}),
        simplicialRightConeDiagram.app K ≫ c = d ∧
        c ≫ (printedCompactPresheaves A κ).ι = q ∧ IsColimitDiagram c := by
  let i := (printedCompactPresheaves A κ).ι
  obtain ⟨q, hq, hcol⟩ := exists_colimitDiagram_functorSpaces (d ≫ i)
  have hVertex (x : K _⦋0⦌) : IsSmallKappaCompact.{u+1,v,u}
      ((SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ K) ≫ simplicialRightConeDiagram.app K ≫ q) κ := by
    rw [hq, ← Category.assoc, SSet.const_comp]
    exact (mem_fullSubcategory_obj_zero (printedCompactPresheafProperty A κ)
      (i.app (op ⦋0⦌) (d.app (op ⦋0⦌) x))).1 (d.app (op ⦋0⦌) x).property
  have hApex := @isSmallKappaCompact_colimitConePoint.{u+1,v,u} K (printedPresheaves A) inferInstance κ hκ
    (hasSmallKappaFilteredColimits_printedPresheaves A κ) hK q hcol hVertex
  have hep : simplicialRightConePoint.app K ≫ q =
      SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  exact ⟨q, hq, hcol, lift_colimit_to_fullSubcategory _ d q hq hcol (hep ▸ hApex)⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_original_colimit_of_printedCompactYoneda_adjoint (A : SSet.{u})
    [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {L : (printedCompactPresheaves A κ : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj A}
    (hAdj : IsQuasicategoryLeftAdjoint L (printedCompactYoneda A κ))
    {K : SSet.{u}} (hK : IsKappaSmall K κ) (p : K ⟶ A) :
    ∃ (q : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ printedPresheaves A)
      (c : simplicialRightCone ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶
        (printedCompactPresheaves A κ : SSet.{u+1})),
      c ≫ (printedCompactPresheaves A κ).ι = q ∧
      simplicialRightConeDiagram.app _ ≫ c =
        (SSet.uliftFunctor.{u+1,u}).map p ≫ printedCompactYoneda A κ ∧
      IsColimitDiagram q ∧ IsColimitDiagram c ∧ IsColimitDiagram (c ≫ L) ∧
      ∃ r : simplicialRightCone K ⟶ A,
        simplicialRightConeDiagram.app K ≫ r = p ∧ IsColimitDiagram r := by
  let U := SSet.uliftFunctor.{u+1,u}
  let J := printedCompactYoneda A κ
  let : FunctorToTypes.Small.{u} (U.obj K) := fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u+1} _))
  have hK' := (isKappaSmall_ulift_iff K κ).2 hK
  obtain ⟨q, _, hqcol, c, hc, hi, hccol⟩ := exists_colimitCone_printedCompactPresheaves A hκ hK' (U.map p ≫ J)
  obtain ⟨hL, _, _, E, _, _, _, hE, hEcol⟩ := hAdj.localizationColimit
    (printedCompactYoneda_isFullyFaithful A κ) (U.map p) c hc hccol
  let e := uliftJoinStdIso.{u,u+1} K ⦋0⦌
  let ff := fullyFaithfulSSetULift.{u,u+1}
  let r := ff.preimage (e.hom ≫ ι₁ ≫ E)
  have hr : IndAmbient.liftCone.{u,u+1} r = ι₁ ≫ E := by
    change e.inv ≫ U.map r = _
    rw [ff.map_preimage, Iso.inv_hom_id_assoc]
  have hp : simplicialRightConeDiagram.app K ≫ r = p := by
    apply ff.map_injective
    rw [← IndAmbient.liftCone_diagram, hr]
    exact hE
  exact ⟨q, c, hi, hc, hqcol, hccol, hL, r, hp,
    (IndAmbient.isColimitDiagram_liftCone_iff r).1 (hr.symm ▸ hEcol)⟩

end

end HigherToposTheory

end

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift comp_lift)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

/-- The coherent family of large corepresentables restricted along the given
actual simplicial map. -/
private def restrictedCovariantYoneda {B C : SSet.{u}} (f : B ⟶ C) :
    (SSet.uliftFunctor.{u+1,u}).obj C.op ⟶ (ihom ((SSet.uliftFunctor.{u+1,u}).obj B)).obj spaces.{u} :=
  printedYonedaEmbedding C.op ≫
    (pre ((SSet.uliftFunctor.{u+1,u}).map (f ≫ (opFunctorCompOpFunctorIso.app C).inv))).app spaces.{u}

private theorem pre_comp_evalAtVertex {B C D : SSet.{w}} (f : B ⟶ C) (x : B _⦋0⦌) :
    (pre f).app D ≫ evalAtVertex x D = evalAtVertex (f.app (op ⦋0⦌) x) D := by
  have hpre : uncurry ((pre f).app D) = (f ▷ ((ihom C).obj D)) ≫ (ihom.ev C).app D := by
    rw [← Category.id_comp ((pre f).app D), uncurry_pre_app, uncurry_id_eq_ev]
  rw [comp_evalAtVertex, hpre, evalAtVertex, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_postcompose_pre {B C D K : SSet.{w}} [D.Quasicategory]
    (f : B ⟶ C) (q : simplicialLeftCone K ⟶ (ihom C).obj D)
    (hq : ∀ c : C _⦋0⦌, IsLimitDiagram (q ≫ evalAtVertex c D)) :
    IsLimitDiagram (q ≫ (pre f).app D) := by
  refine limitDiagram_of_pointwise _ fun x ↦ ?_
  rw [Category.assoc, pre_comp_evalAtVertex]
  exact hq _

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the literal large corepresentable family preserves every
supplied limit cone from the lifted opposite. -/
private theorem isLimitDiagram_restrictedCovariantYoneda {B C : SSet.{u}} [C.Quasicategory]
    (f : B ⟶ C) {K : SSet.{u+1}}
    (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u+1,u}).obj C.op)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ restrictedCovariantYoneda f) := by
  let : C.op.Quasicategory := quasicategory_op
  let U := SSet.uliftFunctor.{u+1,u}
  let J : U.obj B ⟶ U.obj C.op.op := U.map (f ≫ (opFunctorCompOpFunctorIso.app C).inv)
  change IsLimitDiagram (q ≫ printedYonedaEmbedding C.op ≫ (pre J).app spaces.{u})
  rw [← Category.assoc]
  refine isLimitDiagram_postcompose_pre J _ fun x ↦ ?_
  rw [Category.assoc]
  exact isLimitDiagram_printedYoneda_evaluation (A := C.op) q hq x

set_option backward.isDefEq.respectTransparency false in
/-- On the actual vertex, the coherent family is the restriction of its
literal large corepresentable. -/
private theorem restrictedCovariantYoneda_vertex {B C : SSet.{u}} (f : B ⟶ C) (a : C _⦋0⦌) :
    (restrictedCovariantYoneda f).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm a)) =
      functionSpaceVertexEquiv ((SSet.uliftFunctor.{u+1,u}).obj B) spaces.{u}
        ((SSet.uliftFunctor.{u+1,u}).map f ≫ corepresentingSpaces (SSet.const a)) := by
  let U := SSet.uliftFunctor.{u+1,u}
  let e := (opFunctorCompOpFunctorIso.app C).inv
  let x := opObjEquiv.symm a
  let t : U.obj B ⟶ U.obj C.op.op := U.map (f ≫ e)
  let T := U.obj C.op.op
  let D := spaces.{u}
  let z : ((ihom T).obj D) _⦋0⦌ := (printedYonedaEmbedding C.op).app (op ⦋0⦌) (ULift.up x)
  change ((pre t).app D).app (op ⦋0⦌) z = _
  rw [← (functionSpaceVertexEquiv T D).apply_symm_apply z, functionSpaceVertexEquiv_pre]
  refine congrArg (functionSpaceVertexEquiv (U.obj B) D) ?_
  change t ≫ (functionSpaceVertexEquiv T D).symm
    ((curry (Functor.LaxMonoidal.μ U C.op.op C.op ≫ printedYonedaMap C.op)).app
      (op ⦋0⦌) (ULift.up x)) = _
  rw [curry_vertex, corepresentingSpaces, SSet.yonedaEquiv_const, printedCovariantYonedaRestriction]
  let g : U.obj B ⟶ U.obj C := U.map f
  let μ := Functor.LaxMonoidal.μ U C.op.op C.op
  have heq : (t ≫ lift (𝟙 T) (SSet.const (ULift.up x))) ≫ μ =
      g ≫ U.map (lift e (SSet.const x)) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro s
    change μ.app d ⟨t.app d s, (SSet.const (ULift.up x)).app d s⟩ = _
    change (Functor.LaxMonoidal.μ U C.op.op C.op).app d ⟨_, _⟩ = _
    rw [liftedProduct_apply]
    rfl
  simp only [← Category.assoc]
  exact congrArg (· ≫ printedYonedaMap C.op) heq

end

end HigherToposTheory

end

section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace IndDensityClassifierComparison

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- A pointwise equivalence of the actual enriched presheaf diagrams gives a
coherent homotopy of their opposite universe classifier maps. -/
private theorem coherent_classifier_areHomotopic_of_pointwise_equivalence {B : SmallSimplicialCategory.{u}}
    {P Q : SimplicialPresheaf B}
    (hp : ∀ x, (P.value x).KanComplex) (hq : ∀ x, (Q.value x).KanComplex)
    (α : P.Transformation Q) (hα : ∀ x, simplicialGeometricWeakEquivalences (α.mapValue x)) :
    AreHomotopic
      (opFunctor.map (diagramNerve P hp ≫ (simplicialNerveOppositeIso KanCat.{u}).inv))
      (opFunctor.map (diagramNerve Q hq ≫ (simplicialNerveOppositeIso KanCat.{u}).inv)) := by
  let e := (simplicialNerveOppositeIso KanCat.{u}).inv
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : spaces.{u}.op.op.Quasicategory := quasicategory_op
  apply areHomotopic_opposite_of_pointwise_invertible_cylinder (diagramLabelCylinder hp hq α ≫ e)
  · rw [← Category.assoc, diagramLabelCylinder_zero]
  · rw [← Category.assoc, diagramLabelCylinder_one]
  · intro y
    let x : B := coherentNerveVertexEquiv B y.down
    have hy : ULift.up ((coherentNerveVertexEquiv B).symm x) = y := by
      exact congrArg ULift.up ((coherentNerveVertexEquiv B).symm_apply_apply y.down)
    rw [← hy, ← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨i⟩ := diagramLabelCylinder_vertical_invertible hp hq α x (hα x)
    exact ⟨(i.map e).ofEq rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Apply the original enriched map to the Homs with target the specified
object, or equivalently compare its corepresentables after taking opposites. -/
private def hom_presheaf_map_transformation {B D : SmallSimplicialCategory.{u}} (f : B ⟶ D) (a : B) :
    (enrichedHomPresheaf (𝟙 B) a).Transformation (enrichedHomPresheaf f (f.obj a)) :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ f.map x a) fun x y ↦ by
    rw [enrichedHomPresheaf_action, enrichedHomPresheaf_action]
    change ((𝟙 (x ⟶[SSet.{u}] y)) ▷ (y ⟶[SSet.{u}] a)) ≫ eComp SSet.{u} x y a ≫ f.map x a =
      (x ⟶[SSet.{u}] y) ◁ f.map y a ≫ f.map x y ▷ (f.obj y ⟶[SSet.{u}] f.obj a) ≫
        eComp SSet.{u} (f.obj x) (f.obj y) (f.obj a)
    rw [id_whiskerRight, Category.id_comp, f.map_comp, tensorHom_def', Category.assoc]

@[simp]
private theorem hom_presheaf_map_transformation_value {B D : SmallSimplicialCategory.{u}}
    (f : B ⟶ D) (a x : B) :
    (hom_presheaf_map_transformation f a).mapValue x = f.map x a := by
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private abbrev L := SSet.uliftFunctor.{u+1,u}

set_option backward.isDefEq.respectTransparency false in
private theorem corepresentingSpaces_op_as_actual_hom_diagram {C : SSet.{u}} (a : C _⦋0⦌) :
    opFunctor.map (corepresentingSpaces (SSet.const a : Δ[0] ⟶ C)) =
      L.map (topologicalCoherentRealizationAdjunction.unit.app C.op) ≫
        diagramNerve (enrichedHomPresheaf (𝟙 (realizationSingularCategory C.op))
          (realizationSingularCovariantObject a))
          (fun x ↦ realizationSingularCategory_kan C.op x _) ≫
        (simplicialNerveOppositeIso KanCat.{u}).inv := by
  apply (cancel_mono (simplicialNerveOppositeIso KanCat.{u}).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [corepresentingSpaces, SSet.yonedaEquiv_const, printedCovariantYonedaRestriction_eq,
    realizationSingularCovariantYoneda, coherentCovariantYonedaDiagram_op,
    realizationSingularCovariantPresentation_op, Category.assoc]
  refine congrArg (L.map (topologicalCoherentRealizationAdjunction.unit.app C.op) ≫ ·) ?_
  exact liftedSimplicialNerveMap_transport
    (coherentKanPresheafLabel (enrichedHomPresheaf (𝟙 (realizationSingularCategory C.op))
      (realizationSingularCovariantObject a)) (fun x ↦ realizationSingularCategory_kan C.op x _))

private abbrev realizationSingularMap {C D : SSet.{u}} (f : C ⟶ D) :
    realizationSingularCategory C ⟶ realizationSingularCategory D :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map f)

set_option backward.isDefEq.respectTransparency false in
private theorem realizationSingularMap_covariantObject {C D : SSet.{u}} (f : C ⟶ D)
    (a : C _⦋0⦌) :
    (realizationSingularMap (opFunctor.map f)).obj (realizationSingularCovariantObject a) =
      realizationSingularCovariantObject (f.app (op ⦋0⦌) a) := by
  change (coherentRealization.map (opFunctor.map f)).obj
    (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
      (opObjEquiv.symm a)) = _
  rw [RightMappingComparison.vertex_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem diagramNerve_hom_presheaf_comp {B D : SmallSimplicialCategory.{u}} (f : B ⟶ D)
    (a : D) (h : ∀ x : D, (x ⟶[SSet.{u}] a).KanComplex) :
    diagramNerve (enrichedHomPresheaf f a) (fun x ↦ h (f.obj x)) =
      L.map (simplicialNerveFunctor.map f) ≫
        diagramNerve (enrichedHomPresheaf (𝟙 D) a) h := by
  rw [diagramNerve_precomp]
  apply congrArg (fun p : EnrichedFunctor SSet.{u} B KanCat.{u}ᵒᵖ ↦ liftedSimplicialNerveMap p)
  refine EnrichedFunctor.ext SSet.{u}
    (F := coherentKanPresheafLabel (enrichedHomPresheaf f a) (fun x ↦ h (f.obj x)))
    (G := f.comp SSet.{u} (coherentKanPresheafLabel (enrichedHomPresheaf (𝟙 D) a) h))
    (fun _ ↦ rfl) ?_
  intro x y
  simp only [eqToHom_refl]
  change (coherentKanPresheafLabel (enrichedHomPresheaf f a) (fun x ↦ h (f.obj x))).map x y =
    f.map x y ≫ (coherentKanPresheafLabel (enrichedHomPresheaf (𝟙 D) a) h).map (f.obj x) (f.obj y)
  change (enrichedHomPresheaf f a).map (op y) (op x) =
    f.map x y ≫ (enrichedHomPresheaf (𝟙 D) a).map (op (f.obj y)) (op (f.obj x))
  change curry ((β_ (f.obj y ⟶[SSet.{u}] a) (x ⟶[SSet.{u}] y)).hom ≫
      f.map x y ▷ (f.obj y ⟶[SSet.{u}] a) ≫ eComp SSet.{u} (f.obj x) (f.obj y) a) =
    f.map x y ≫ curry ((β_ (f.obj y ⟶[SSet.{u}] a) (f.obj x ⟶[SSet.{u}] f.obj y)).hom ≫
      (𝟙 (f.obj x ⟶[SSet.{u}] f.obj y)) ▷ (f.obj y ⟶[SSet.{u}] a) ≫
      eComp SSet.{u} (f.obj x) (f.obj y) a)
  rw [id_whiskerRight, Category.id_comp, ← curry_natural_left]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem realizationsSingularMap_unit_naturality {C D : SSet.{u}} (f : C ⟶ D) :
    L.map (topologicalCoherentRealizationAdjunction.unit.app C) ≫
      L.map (simplicialNerveFunctor.map (realizationSingularMap f)) =
      L.map f ≫ L.map (topologicalCoherentRealizationAdjunction.unit.app D) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact L.congr_map (topologicalCoherentRealizationAdjunction.unit.naturality f).symm

set_option backward.isDefEq.respectTransparency false in
private theorem corepresentingSpaces_classifier_equivalence {C D : SSet.{u}} (f : C ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful (opFunctor.map f)) (a : C _⦋0⦌) :
    AreHomotopic (corepresentingSpaces (SSet.const a : Δ[0] ⟶ C))
      (L.map f ≫ corepresentingSpaces (SSet.const (f.app (op ⦋0⦌) a))) := by
  let g := realizationSingularMap (opFunctor.map f)
  let b := realizationSingularCovariantObject a
  let hC (x : realizationSingularCategory C.op) := realizationSingularCategory_kan C.op x b
  let hD (x : realizationSingularCategory D.op) := realizationSingularCategory_kan D.op x (g.obj b)
  let α := hom_presheaf_map_transformation g b
  have hff := (TopologicalCategory.isFullyFaithful_iff_singular
    (topologicalCoherentRealization.map (opFunctor.map f))).1
    ((SimplicialMap.isFullyFaithful_iff_topological _).1 hf)
  have hg : ∀ x, simplicialGeometricWeakEquivalences (g.map x b) := by
    intro x
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
      ((SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 hff x b)
  have h := coherent_classifier_areHomotopic_of_pointwise_equivalence hC (fun x ↦ hD (g.obj x)) α
    (fun x ↦ (hom_presheaf_map_transformation_value g b x).symm ▸ hg x)
  rw [diagramNerve_hom_presheaf_comp g (g.obj b) hD] at h
  let unitC := L.map (topologicalCoherentRealizationAdjunction.unit.app C.op)
  let unitD := L.map (topologicalCoherentRealizationAdjunction.unit.app D.op)
  let fromD := diagramNerve (enrichedHomPresheaf (𝟙 (realizationSingularCategory D.op)) (g.obj b)) hD
  let e := (simplicialNerveOppositeIso KanCat.{u}).inv
  have hR : unitC ≫ (L.map (simplicialNerveFunctor.map g) ≫ fromD) ≫ e =
      L.map (opFunctor.map f) ≫ unitD ≫ fromD ≫ e := by
    rw [Category.assoc (L.map (simplicialNerveFunctor.map g)), ← Category.assoc unitC,
      realizationsSingularMap_unit_naturality, Category.assoc]
  have h' := h.comp_left (opFunctor.map unitC)
  rw [← Functor.map_comp, ← Functor.map_comp, hR] at h'
  have hV := realizationSingularMap_covariantObject f a
  change g.obj b = _ at hV
  have hP : unitC ≫
      diagramNerve (enrichedHomPresheaf (𝟙 (realizationSingularCategory C.op)) b) hC ≫
      (simplicialNerveOppositeIso KanCat.{u}).inv =
      opFunctor.map (corepresentingSpaces (SSet.const a : Δ[0] ⟶ C)) :=
    (corepresentingSpaces_op_as_actual_hom_diagram a).symm
  rw [hP] at h'
  have hQ :
      L.map (topologicalCoherentRealizationAdjunction.unit.app D.op) ≫
        diagramNerve (enrichedHomPresheaf (𝟙 (realizationSingularCategory D.op)) (g.obj b)) hD ≫
        (simplicialNerveOppositeIso KanCat.{u}).inv =
      opFunctor.map (corepresentingSpaces (SSet.const (f.app (op ⦋0⦌) a) : Δ[0] ⟶ D)) := by
    refine (congrArg (fun w : realizationSingularCategory D.op ↦
      unitD ≫ diagramNerve (enrichedHomPresheaf (𝟙 (realizationSingularCategory D.op)) w)
        (fun x ↦ realizationSingularCategory_kan D.op x w) ≫ e) hV).trans ?_
    exact (corepresentingSpaces_op_as_actual_hom_diagram (f.app (op ⦋0⦌) a)).symm
  rw [hQ] at h'
  have hQ' : L.map (opFunctor.map f) = opFunctor.map (L.map f) := rfl
  rw [hQ', ← Functor.map_comp] at h'
  have h'' := (h'.comp_left (opFunctorCompOpFunctorIso.app (L.obj C)).inv).comp_right
    (opFunctorCompOpFunctorIso.app spaces.{u}).hom
  have hDouble (m : L.obj C ⟶ spaces.{u}) :
      (opFunctorCompOpFunctorIso.app (L.obj C)).inv ≫
        opFunctor.map (opFunctor.map m) ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom = m := by
    have hm := opFunctorCompOpFunctorIso.hom.naturality m
    change opFunctor.map (opFunctor.map m) ≫ (opFunctorCompOpFunctorIso.app spaces.{u}).hom =
      (opFunctorCompOpFunctorIso.app (L.obj C)).hom ≫ m at hm
    rw [hm, Iso.inv_hom_id_assoc]
  simp only [Category.assoc, hDouble] at h''
  exact h''

private theorem isFullyFaithful_actualOpposite {C D : SSet.{u}} (f : C ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsFullyFaithful (opFunctor.map f) := by
  let e := NativeCoherentOpposite.coherentRealizationOpIso.app C
  let e' := NativeCoherentOpposite.coherentRealizationOpIso.app D
  let F := coherentRealization.map (opFunctor.map f)
  let G := NativeCoherentOpposite.enrichedOp.map (coherentRealization.map f)
  have w : F ≫ e'.hom = e.hom ≫ G :=
    NativeCoherentOpposite.coherentRealizationOpIso.hom.naturality f
  have hG : SimplicialFunctor.IsFullyFaithful G := by
    intro x y
    exact hf y.unop x.unop
  have h₁ := SimplicialFunctor.precomp_geometricEquivalence_iff e.hom G
    (EnrichedHomWordComparison.iso_isGeometricEquivalence e)
  have h₂ := SimplicialFunctor.postcomp_geometricEquivalence_iff F e'.hom
    (EnrichedHomWordComparison.iso_isGeometricEquivalence e')
  have he : SimplicialFunctor.IsFullyFaithful (e.hom ≫ G) := h₁.1.2 hG
  rw [← w] at he
  exact h₂.1.1 he

/-- Restriction along a fully faithful original map identifies the actual large
corepresentable of an image vertex with the actual large corepresentable of
the original vertex, by a coherent enriched-cylinder comparison. -/
private theorem corepresentingSpaces_areHomotopic_comp_of_fullyFaithful {C D : SSet.{u}}
    (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f) (a : C _⦋0⦌) :
    AreHomotopic (corepresentingSpaces (SSet.const a : Δ[0] ⟶ C))
      (L.map f ≫ corepresentingSpaces (SSet.const (f.app (op ⦋0⦌) a))) :=
  corepresentingSpaces_classifier_equivalence f (isFullyFaithful_actualOpposite f hf) a

end

end IndDensityClassifierComparison
end HigherToposTheory

end

section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd fullyFaithfulSSetULift)
open scoped Simplicial

universe u v

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- Splitting the original coherent idempotent and reversing its specified
extension splits the given coherent idempotent in the opposite. -/
private theorem isIdempotentComplete_op_of_isIdempotentComplete {C : SSet.{u}} (h : IsIdempotentComplete C) :
    IsIdempotentComplete C.op := by
  intro E
  let ff : opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let F : Idempotent C := ff.preimage (idemOppositeIso.hom ≫ E)
  obtain ⟨G, hG⟩ := h F
  refine ⟨idemPlusOppositeIso.inv ≫ opFunctor.map G, ?_⟩
  change idemToIdemPlus ≫ idemPlusOppositeIso.inv ≫ opFunctor.map G = E
  have hi : idemToIdemPlus.{u} ≫ idemPlusOppositeIso.{u}.inv =
      idemOppositeIso.{u}.inv ≫ opFunctor.map idemToIdemPlus.{u} := by
    rw [Iso.comp_inv_eq, Category.assoc, idemOppositeIso_inclusion, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hi, Category.assoc, ← Functor.map_comp, hG, ff.map_preimage,
    Iso.inv_hom_id_assoc]

private def changeRetractUniverse :
    @CategoryTheory.Functor WalkingRetract WalkingRetract.instCategory.{u}
      WalkingRetract WalkingRetract.instCategory.{v} where
  obj := id
  map {a b} f := match a, b with
    | .X, .X => ULift.up f.down
    | .X, .Y => PUnit.unit
    | .Y, .X => PUnit.unit
    | .Y, .Y => PUnit.unit
  map_id := by rintro (_ | _) <;> rfl
  map_comp := by rintro (_ | _) (_ | _) (_ | _) <;> intros <;> rfl

private def changeIdemUniverse : WalkingIdempotent.{u} ⥤ WalkingIdempotent.{v} where
  obj := id
  map f := ULift.up f.down
  map_id _ := rfl
  map_comp _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem changeRetractUniverse_inv :
    changeRetractUniverse.{u,v} ⋙ changeRetractUniverse.{v,u} =
      @CategoryTheory.Functor.id WalkingRetract WalkingRetract.instCategory.{u} := by
  refine @CategoryTheory.Functor.ext WalkingRetract WalkingRetract.instCategory.{u}
    WalkingRetract WalkingRetract.instCategory.{u} _ _ (fun _ ↦ rfl) ?_
  intro a b f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  cases a <;> cases b <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem changeIdemUniverse_inv :
    changeIdemUniverse.{u,v} ⋙ changeIdemUniverse.{v,u} = 𝟭 WalkingIdempotent.{u} := by
  apply CategoryTheory.Functor.ext (fun _ ↦ rfl)

private def liftRetractIso :
    (SSet.uliftFunctor.{v,u}).obj IdemPlus.{u} ≅ IdemPlus.{max u v} :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun a ↦ (changeRetractUniverse.{u,max u v}.mapComposableArrows n.unop.len).obj a.down
      invFun := fun a ↦ ULift.up ((changeRetractUniverse.{max u v,u}.mapComposableArrows n.unop.len).obj a)
      left_inv := fun a ↦ by
        apply ULift.ext
        change ((changeRetractUniverse.{u,max u v} ⋙ changeRetractUniverse.{max u v,u}).mapComposableArrows
          n.unop.len).obj a.down = a.down
        rw [changeRetractUniverse_inv]
        rfl
      right_inv := fun a ↦ by
        change ((changeRetractUniverse.{max u v,u} ⋙ changeRetractUniverse.{u,max u v}).mapComposableArrows
          n.unop.len).obj a = a
        rw [changeRetractUniverse_inv]
        rfl }) (fun _ ↦ rfl)

private def liftIdemIso :
    (SSet.uliftFunctor.{v,u}).obj (Idem : SSet.{u}) ≅ (Idem : SSet.{max u v}) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun a ↦ (changeIdemUniverse.{u,max u v}.mapComposableArrows n.unop.len).obj a.down
      invFun := fun a ↦ ULift.up ((changeIdemUniverse.{max u v,u}.mapComposableArrows n.unop.len).obj a)
      left_inv := fun a ↦ by
        apply ULift.ext
        change ((changeIdemUniverse.{u,max u v} ⋙ changeIdemUniverse.{max u v,u}).mapComposableArrows
          n.unop.len).obj a.down = a.down
        rw [changeIdemUniverse_inv]
        rfl
      right_inv := fun a ↦ by
        change ((changeIdemUniverse.{max u v,u} ⋙ changeIdemUniverse.{u,max u v}).mapComposableArrows
          n.unop.len).obj a = a
        rw [changeIdemUniverse_inv]
        rfl }) (fun _ ↦ rfl)

private theorem idemToIdemPlus_lift :
    (SSet.uliftFunctor.{v,u}).map idemToIdemPlus.{u} ≫ liftRetractIso.{u,v}.hom =
      liftIdemIso.{u,v}.hom ≫ idemToIdemPlus.{max u v} := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Splitting after reindexing through the actual lift of the two finite
walking categories preserves the specified idempotent extension equation. -/
private theorem isIdempotentComplete_ulift_of_isIdempotentComplete {C : SSet.{u}} (h : IsIdempotentComplete C) :
    IsIdempotentComplete ((SSet.uliftFunctor.{v,u}).obj C) := by
  intro E
  let U := SSet.uliftFunctor.{v,u}
  let ff := fullyFaithfulSSetULift.{u,v}
  let F : Idempotent C := ff.preimage (liftIdemIso.hom ≫ E)
  obtain ⟨G, hG⟩ := h F
  refine ⟨liftRetractIso.inv ≫ U.map G, ?_⟩
  change idemToIdemPlus ≫ liftRetractIso.inv ≫ U.map G = E
  have hi : idemToIdemPlus.{max u v} ≫ liftRetractIso.{u,v}.inv =
      liftIdemIso.{u,v}.inv ≫ U.map idemToIdemPlus.{u} := by
    rw [Iso.comp_inv_eq, Category.assoc, idemToIdemPlus_lift, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hi, Category.assoc, ← CategoryTheory.Functor.map_comp, hG, ff.map_preimage,
    Iso.inv_hom_id_assoc]

end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem has_final_vertex_op_iff_of_covariant_comparison {S : SSet.{u}} [S.Quasicategory]
    {X Y : Over S} (f : X ⟶ Y) (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)
    (hf : covariantHEquivalences S f) :
    (∃ x : X.left.op _⦋0⦌, IsFinal X.left.op x) ↔
      ∃ y : Y.left.op _⦋0⦌, IsFinal Y.left.op y := by
  let : InnerFibration X.hom := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hX)
  let : InnerFibration Y.hom := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hY)
  let : X.left.Quasicategory := quasicategory_of_innerFibration X.hom
  let : Y.left.Quasicategory := quasicategory_of_innerFibration Y.hom
  let : X.left.op.Quasicategory := quasicategory_op
  let : Y.left.op.Quasicategory := quasicategory_op
  apply IntervalCorrespondence.exists_final_iff_of_categoricalEquivalences
    (f := opFunctor.map f.left)
  apply (SSet.categoricalEquivalences_op_iff _).2
  apply categoricalEquivalences_of_leftFibrations_of_vertexFibers f hX hY
  intro v
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    ((covariantHEquivalences_iff_geometric_vertexFibres f hX hY).1 hf v)

/-- Passing between coherent left-fibration classifiers preserves whether the
opposite of the original total simplicial set has a final vertex. -/
private theorem LeftFibrationCovariantZigzag.has_final_vertex_op_iff {S : SSet.{u}} [S.Quasicategory]
    {X Y : Over S} (h : LeftFibrationCovariantZigzag X Y) :
    (∃ x : X.left.op _⦋0⦌, IsFinal X.left.op x) ↔
      ∃ y : Y.left.op _⦋0⦌, IsFinal Y.left.op y := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    exact has_final_vertex_op_iff_of_covariant_comparison f hp hq hf
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem has_initial_iso_iff {X Y : SSet.{u}} (e : X ≅ Y) :
    (∃ x : X _⦋0⦌, IsInitial X x) ↔ ∃ y : Y _⦋0⦌, IsInitial Y y :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, isInitial_map_iso hx e⟩, fun ⟨_, hy⟩ ↦ ⟨_, isInitial_map_iso hy e.symm⟩⟩

private theorem has_initial_iff_has_final_op {X : SSet.{u}} :
    (∃ x : X _⦋0⦌, IsInitial X x) ↔ ∃ x : X.op _⦋0⦌, IsFinal X.op x := by
  refine ⟨fun ⟨_, hx⟩ ↦ ⟨_, hx⟩, fun ⟨x, hx⟩ ↦ ⟨opObjEquiv x, ?_⟩⟩
  change IsFinal X.op (opObjEquiv.symm (opObjEquiv x))
  simpa only [Equiv.symm_apply_apply] using hx

set_option backward.isDefEq.respectTransparency false in
private theorem has_initial_lifted_corepresenting_iff {C D : SSet.{u}} (J : C ⟶ D) (y : D _⦋0⦌) :
    (∃ x : (corepresentingLeftFibration (liftCorepresentingPoint (SSet.const y))
      ((SSet.uliftFunctor.{u+1,u}).map J)).left _⦋0⦌, IsInitial _ x) ↔
      ∃ x : (corepresentingLeftFibration (SSet.const y) J).left _⦋0⦌, IsInitial _ x := by
  let U := SSet.uliftFunctor.{u+1,u}
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const y
  let F := (corepresentingLeftFibration p J).left
  let e : U.obj F ≅ (corepresentingLeftFibration (liftCorepresentingPoint p) (U.map J)).left := by
    change U.obj (pullback (simplicialUndercategoryProjection p) J) ≅
      pullback (simplicialUndercategoryProjection (liftCorepresentingPoint p)) (U.map J)
    simpa only [Iso.refl_inv, Category.id_comp] using
      (liftedCorepresentingSquare p J (Iso.refl (U.obj C))).isoPullback
  rw [← has_initial_iso_iff e]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.down, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨ULift.up x, ?_⟩⟩
  · exact (IndAmbient.isInitial_lift_iff x.down).1 hx
  · exact (IndAmbient.isInitial_lift_iff x).2 hx

set_option backward.isDefEq.respectTransparency false in
private noncomputable def actualOppositePointPullbackIso {C D : SSet.{u}} (J : C ⟶ D) (y : D _⦋0⦌) :
    (corepresentingLeftFibration (SSet.const y) J).left.op ≅
      pullback (simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ D.op))
        (opFunctor.map J) := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ D)
  let e := oppositePointOvercategoryIso y
  let pb := (IsPullback.of_hasPullback p J).map opFunctor
  have hp := oppositePointOvercategoryIso_projection y
  exact (pb.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm (Category.id_comp _).symm (by simpa only [Iso.refl_hom, Category.comp_id] using hp.symm)
    (by simp)).isoPullback

set_option backward.isDefEq.respectTransparency false in
/-- A coherent comparison to an original large corepresentable gives
representability of the actual opposite point-slice pullback, before lifting. -/
private theorem oppositePointPullback_representable_of_corepresentingSpaces {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (J : C ⟶ D) (y : D _⦋0⦌) (a : C _⦋0⦌)
    (h : AreHomotopic (corepresentingSpaces (SSet.const a : Δ[0] ⟶ C))
      ((SSet.uliftFunctor.{u+1,u}).map J ≫ corepresentingSpaces (SSet.const y))) :
    IsRepresentableRightFibration (pullback.snd
      (simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ D.op))
      (opFunctor.map J)) := by
  let U := SSet.uliftFunctor.{u+1,u}
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : D.op.Quasicategory := quasicategory_op
  let p := simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ D.op)
  refine ⟨(isRightFibration_iff_rightFibrations _).2
    (rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations p).1
      (isRightFibration_simplicialOvercategoryProjection _))), ?_⟩
  have ha : ∃ v : (corepresentingLeftFibration (SSet.const a) (𝟙 C)).left _⦋0⦌, IsInitial _ v := by
    let P := simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ C)
    let e : pullback P (𝟙 C) ≅ simplicialUndercategory (SSet.const a : Δ[0] ⟶ C) :=
      asIso (pullback.fst P (𝟙 C))
    refine (has_initial_iso_iff e).2 ⟨
      (simplicialUndercategoryIsoShared (SSet.const a : Δ[0] ⟶ C)).inv.app
        (op ⦋0⦌) (pointUndercategoryIdentity a), ?_⟩
    exact isInitial_map_iso (isInitial_pointUndercategoryIdentity a) (simplicialUndercategoryIsoShared _).symm
  have hl := (has_initial_lifted_corepresenting_iff (𝟙 C) a).2 ha
  rw [show U.map (𝟙 C) = 𝟙 (U.obj C) from U.map_id C] at hl
  have hca := corepresentingSpaces_classifies (SSet.const a : Δ[0] ⟶ C) (𝟙 (U.obj C))
  let z : U.obj C ⟶ spaces.{u} := corepresentingSpaces (SSet.const a)
  let PB : (U.obj C ⟶ spaces.{u}) → Over (U.obj C) :=
    fun t ↦ Over.mk (pullback.snd pointedSpacesProjection t)
  have he := congrArg PB (Category.id_comp z)
  change LeftFibrationCovariantZigzag _ (PB (𝟙 (U.obj C) ≫ z)) at hca
  rw [he] at hca
  have hcy := corepresentingSpaces_classifies (SSet.const y : Δ[0] ⟶ D) (U.map J)
  have hz := Relation.EqvGen.trans _ _ _ hca
    (Relation.EqvGen.trans _ _ _ (pointedSpacesPullback_zigzag_of_areHomotopic h)
      (Relation.EqvGen.symm _ _ hcy))
  have hFinal := (LeftFibrationCovariantZigzag.has_final_vertex_op_iff hz).1 (has_initial_iff_has_final_op.1 hl)
  obtain ⟨z, hz⟩ := has_initial_iff_has_final_op.1
    ((has_initial_lifted_corepresenting_iff J y).1 (has_initial_iff_has_final_op.2 hFinal))
  exact ⟨_, hz.map_iso (actualOppositePointPullbackIso J y)⟩

end HigherToposTheory

end

section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The full essential image of a fully faithful functor from an idempotent-complete
quasicategory contains every retract of one of its vertices. -/
private theorem mem_essentialImage_of_retract_of_isIdempotentComplete {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f)
    (hC : IsIdempotentComplete C) (x : C _⦋0⦌) (y : D _⦋0⦌)
    (r : Retract (SSet.HomotopyCategory.mk y)
      (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x))) :
    (SSet.mapHomotopyCategory f).essImage (SSet.HomotopyCategory.mk y) := by
  obtain ⟨w, hy, hx, _, _⟩ := exists_weakRetractionDiagram_of_retract r
  obtain ⟨R, hR⟩ := exists_strongRetractionDiagram_extending w
  let d := idemToIdemPlus.{u} ≫ R
  let E := fullVertexImage f
  let j := toFullVertexImage f
  have hRange : Subcomplex.range d ≤ E := by
    apply range_le_fullSubcategory_of_vertices
    intro a
    refine ⟨x, ?_⟩
    have ha : idemToIdemPlus.{u}.app (op ⦋0⦌) a = nerveVertex WalkingRetract.X := by
      apply ComposableArrows.ext₀
      rfl
    change f.app (op ⦋0⦌) x = R.app (op ⦋0⦌) (idemToIdemPlus.{u}.app (op ⦋0⦌) a)
    rw [ha, ← hx, ← hR]
    rfl
  let de := Subcomplex.lift d hRange
  have hj := (isCategoricalEquivalence_toFullVertexImage_iff f).2 hf
  obtain ⟨g, _, hgj⟩ := (SSet.categoricalEquivalences_iff_exists_inverse j).1 hj.categoricalEquivalences
  have hinv : AreHomotopic (g ≫ j) (𝟙 (E : SSet.{u})) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgj
  have h : AreHomotopic ((de ≫ g) ≫ f) d := by
    have h' := (hinv.comp_left de).comp_right E.ι
    have hdi : de ≫ E.ι = d := Subcomplex.lift_ι _ _
    have hji : j ≫ E.ι = f := toFullVertexImage_ι f
    simpa only [Category.comp_id, Category.assoc, hji, hdi] using h'
  obtain ⟨S, hS⟩ := hC (de ≫ g)
  let c := strongRetractionCone.{u} ≫ S
  let q := strongRetractionCone.{u} ≫ R
  have hc := isColimitDiagram_strongRetractionCone (S ≫ f)
  rw [← Category.assoc] at hc
  have hq := isColimitDiagram_strongRetractionCone R
  have hBase : AreHomotopic (simplicialRightConeDiagram.app _ ≫ (c ≫ f))
      (simplicialRightConeDiagram.app _ ≫ q) := by
    change AreHomotopic
      (simplicialJoinInl Idem Δ[0] ≫ ((strongRetractionCone ≫ S) ≫ f))
      (simplicialJoinInl Idem Δ[0] ≫ strongRetractionCone ≫ R)
    rw [← Category.assoc, ← Category.assoc, strongRetractionCone_inl, hS,
      ← Category.assoc, strongRetractionCone_inl]
    exact h
  obtain ⟨i⟩ := colimitApex_iso_of_baseHomotopy (c ≫ f) q hc hq hBase
  have hLeft : colimitConeApex (c ≫ f) = f.app (op ⦋0⦌) (colimitConeApex c) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫ c ≫ f) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  have hRight : colimitConeApex q = y := by
    change SSet.yonedaEquiv (simplicialJoinInr Idem Δ[0] ≫ strongRetractionCone ≫ R) = _
    rw [← Category.assoc, strongRetractionCone_inr, SSet.const_comp, SSet.yonedaEquiv_const, ← hy,
      ← hR]
    rfl
  exact (essImage_vertex f y).2 ⟨colimitConeApex c, ⟨hLeft ▸ hRight ▸ i⟩⟩

private abbrev actualLimitConeApex {K D : SSet.{u}} (q : simplicialLeftCone K ⟶ D) :=
  SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q)

private theorem limit_apex_eq_projection {D I : SSet.{u}} (d : I ⟶ D)
    (x : (simplicialOvercategory d) _⦋0⦌) :
    actualLimitConeApex (simplicialOvercategoryVertexEquiv d x).val =
      (simplicialOvercategoryProjection d).app (op ⦋0⦌) x := by
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) I ≫
    (simplicialOvercategoryHomEquiv d _ (SSet.yonedaEquiv.symm x)).val) = _
  rw [← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem limitApex_iso_of_baseHomotopy {D I : SSet.{u}} [D.Quasicategory]
    (c c' : simplicialLeftCone I ⟶ D) (hc : IsLimitDiagram c) (hc' : IsLimitDiagram c')
    (h : AreHomotopic (simplicialLeftConeDiagram.app I ≫ c) (simplicialLeftConeDiagram.app I ≫ c')) :
    Nonempty (HomotopyCategory.mk (actualLimitConeApex c) ≅ HomotopyCategory.mk (actualLimitConeApex c')) := by
  let := coherentIso_kanComplex.{u}
  let i := simplicialLeftConeDiagram.app I
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ (i ≫ c) (i ≫ c')).1 h
  let endpoint (t : (coherentIso : SSet.{u}) _⦋0⦌) :=
    CartesianMonoidalCategory.lift (𝟙 I) (SSet.const t)
  let j₀ := simplicialOvercategoryChange (r := i ≫ c) H (endpoint coherentIso.x₀) (𝟙 D) ((Category.comp_id _).trans h₀)
  let j₁ := simplicialOvercategoryChange (r := i ≫ c') H (endpoint coherentIso.x₁) (𝟙 D) ((Category.comp_id _).trans h₁)
  have hj (t : (coherentIso : SSet.{u}) _⦋0⦌) (d : I ⟶ D) (hd : endpoint t ≫ H = d) :
      trivialKanFibrations (simplicialOvercategoryChange H (endpoint t) (𝟙 D)
        (by rw [Category.comp_id, hd])) := by
    subst d
    simpa only [simplicialOvercategoryRestrict] using
      Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      (p := H) (endpoint t) (leftAnodyneExtensions_coherentEndpoint I t) rfl
  obtain ⟨r, hr⟩ := exists_section_of_trivialKanFibrations (hj _ _ h₀)
  let v := (simplicialOvercategoryVertexEquiv (i ≫ c)).symm ⟨c, rfl⟩
  let z := r.app (op ⦋0⦌) v
  have hz : j₀.app (op ⦋0⦌) z = v :=
    ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) v
  let v' := (simplicialOvercategoryVertexEquiv (i ≫ c')).symm ⟨c', rfl⟩
  have hv : IsInfinityLimit (i ≫ c) v := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hc
  have hv' : IsInfinityLimit (i ≫ c') v' := by
    rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hc'
  have hzcol : IsInfinityLimit H z :=
    (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _ (hj _ _ h₀) z).2 (hz.symm ▸ hv)
  have hv₁ : IsInfinityLimit (i ≫ c') (j₁.app (op ⦋0⦌) z) :=
    (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _ (hj _ _ h₁) z).1 hzcol
  have hproj₀ : j₀ ≫ simplicialOvercategoryProjection (i ≫ c) = simplicialOvercategoryProjection H := by
    rw [simplicialOvercategoryChange_projection, Category.comp_id]
  have hproj₁ : j₁ ≫ simplicialOvercategoryProjection (i ≫ c') = simplicialOvercategoryProjection H := by
    rw [simplicialOvercategoryChange_projection, Category.comp_id]
  have hA : (simplicialOvercategoryProjection (i ≫ c)).app (op ⦋0⦌) v =
      (simplicialOvercategoryProjection (i ≫ c')).app (op ⦋0⦌) (j₁.app (op ⦋0⦌) z) := by
    rw [← hz]
    exact ConcreteCategory.congr_hom (congr_app (hproj₀.trans hproj₁.symm) (op ⦋0⦌)) z
  obtain ⟨hI₁⟩ := ((isInfinityLimit_iff_isHFinal _ _).1 hv₁).isTerminal_homotopyCategory
  obtain ⟨hI₂⟩ := ((isInfinityLimit_iff_isHFinal _ _).1 hv').isTerminal_homotopyCategory
  have hL := limit_apex_eq_projection (i ≫ c) v
  have hR := limit_apex_eq_projection (i ≫ c') v'
  rw [Equiv.apply_symm_apply] at hL hR
  change actualLimitConeApex c = _ at hL
  change actualLimitConeApex c' = _ at hR
  rw [hL, hR, hA]
  exact ⟨(mapHomotopyCategory (simplicialOvercategoryProjection (i ≫ c'))).mapIso (hI₁.uniqueUpToIso hI₂)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual limit of a diagram in the full essential image of a fully faithful
functor lies in that image when the source has and the functor preserves that
diagram shape. -/
private theorem mem_essentialImage_of_isLimitDiagram {C D K : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (hf : SimplicialMap.IsFullyFaithful f)
    (hSource : ∀ d : K ⟶ C, ∃ c : simplicialLeftCone K ⟶ C,
      simplicialLeftConeDiagram.app K ≫ c = d ∧ IsLimitDiagram c)
    (hPres : ∀ c : simplicialLeftCone K ⟶ C, IsLimitDiagram c → IsLimitDiagram (c ≫ f))
    (q : simplicialLeftCone K ⟶ D) (hq : IsLimitDiagram q)
    (hVertex : ∀ a : K _⦋0⦌, (SSet.mapHomotopyCategory f).essImage
      (SSet.HomotopyCategory.mk ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) a))) :
    (SSet.mapHomotopyCategory f).essImage (SSet.HomotopyCategory.mk (actualLimitConeApex q)) := by
  let P := (mapHomotopyCategory f).essImage
  let E := fullSubcategory D P
  let d := simplicialLeftConeDiagram.app K ≫ q
  let d' := Subcomplex.lift d (range_le_fullSubcategory_of_vertices P d hVertex)
  let j := Subcomplex.lift f (range_le_fullSubcategory_of_vertices P f
    (fun x ↦ ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩))
  have hj : j ≫ E.ι = f := Subcomplex.lift_ι _ _
  have hffJ : SimplicialMap.IsFullyFaithful j := by
    apply (fullyFaithful_iff_geometric j).2
    intro x y
    have h := (fullyFaithful_iff_geometric _).1 hf x y
    rw [← hj, rightMappingSpaceMap_comp_book] at h
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _
      ((fullyFaithful_iff_geometric E.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _) h
  have hEss : (mapHomotopyCategory j).EssSurj := ⟨by
    intro z
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨x, ⟨e⟩⟩ := (essImage_vertex f y.val).1 ((mem_fullSubcategory_obj_zero P _).1 y.property)
    let J := mapHomotopyCategory E.ι
    obtain ⟨hI⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
    let := hI.full
    let := hI.faithful
    exact ⟨HomotopyCategory.mk x, ⟨J.preimageIso e⟩⟩⟩
  have hEquiv := (isCategoricalEquivalence_iff_ff_essSurj j).2 ⟨hffJ, hEss⟩
  obtain ⟨g, _, hg⟩ := (SSet.categoricalEquivalences_iff_exists_inverse j).1 hEquiv.categoricalEquivalences
  have hcomp := (((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg).comp_left d').comp_right E.ι
  have hd' : d' ≫ E.ι = d := Subcomplex.lift_ι _ _
  rw [Category.comp_id, hd', ← Category.assoc, Category.assoc (d' ≫ g), hj] at hcomp
  obtain ⟨c, hbase, hc⟩ := hSource (d' ≫ g)
  have hBase : AreHomotopic (simplicialLeftConeDiagram.app K ≫ (c ≫ f)) d := by
    rwa [← Category.assoc, hbase]
  obtain ⟨i⟩ := limitApex_iso_of_baseHomotopy (c ≫ f) q (hPres c hc) hq hBase
  have hi : actualLimitConeApex (c ≫ f) = f.app (op ⦋0⦌) (actualLimitConeApex c) := by
    change SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c ≫ f) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact (essImage_vertex f _).2 ⟨actualLimitConeApex c, ⟨hi ▸ i⟩⟩

end

end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_op isCocartesianEdge_comp)
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- If the actual opposite point slices restrict to representables, the given
original functor is right adjoint via its strict Cartesian correspondence. -/
private theorem exists_leftAdjoint_of_op_pointPullbacks {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (J : D ⟶ C)
    (h : ∀ y : C.op _⦋0⦌, IsRepresentableRightFibration
      (pullback.snd (simplicialOvercategoryProjection
        (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C.op)) (opFunctor.map J))) :
    ∃ L : C ⟶ D, IsQuasicategoryLeftAdjoint L J := by
  let M := CartesianIntervalCorrespondence.correspondence J
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : IsIso M.source := CartesianIntervalCorrespondence.correspondence_source_isIso J
  let : IsIso M.target := CartesianIntervalCorrespondence.correspondence_target_isIso J
  let : IsIso M.opposite.source := by
    change IsIso (opFunctor.map M.target ≫ (IntervalCorrespondence.oppositeFiberIso M.projection 1).hom)
    infer_instance
  let : IsIso M.opposite.target := by
    change IsIso (opFunctor.map M.source ≫ (IntervalCorrespondence.oppositeFiberIso M.projection 0).hom)
    infer_instance
  have hc := CartesianIntervalCorrespondence.isCartesianFibration_correspondence J
  let : InnerFibration M.projection := hc.innerFibration
  let : InnerFibration M.opposite.projection :=
    inferInstanceAs (InnerFibration (oppositeIntervalProjection M.projection))
  let H := CartesianIntervalCorrespondence.associatedRightCylinder J
  let H' : M.opposite.Cylinder M.opposite.sourceInclusion (opFunctor.map J ≫ M.opposite.targetInclusion) :=
    ⟨H.opposite.hom, H.opposite.over,
      by simpa only [IntervalCorrespondence.opposite_sourceInclusion] using H.opposite.atSource,
      by simpa only [Functor.map_comp, IntervalCorrespondence.opposite_targetInclusion]
        using H.opposite.atTarget⟩
  have hh (y : D.op _⦋0⦌) :
      IsCocartesianEdge M.opposite.projection (IntervalCorrespondence.intervalEdge y ≫ H'.hom) := by
    change IsCocartesianEdge (IntervalCorrespondence.oppositeProjection M.projection)
      (IntervalCorrespondence.intervalEdge y ≫ H.opposite.hom)
    rw [H.opposite_edge]
    have he := (isCartesianEdge_iff_isCocartesianEdge_op M.projection _).1
      (CartesianIntervalCorrespondence.associatedRightCylinder_edge_isCartesian J (SSet.opObjEquiv y))
    rw [isCocartesianEdge_iff_shared] at he ⊢
    exact LeanFormalizations.Quasicategories.isCocartesianEdge_comp _ _ _ he
      (LeanFormalizations.Quasicategories.isCocartesianEdge_of_leftFibrations _ (rlp_of_isIso _ _) _)
  have ho :=
    (IntervalCorrespondence.isCartesianFibration_iff_preservesRepresentableRightFibrations M.opposite H' hh).2
      ((preservesRepresentableRightFibrations_iff_pointOvercategories (opFunctor.map J)).2 h)
  exact (M.isCocartesianFibration_iff_exists_leftAdjoint hc
    (CartesianIntervalCorrespondence.isAssociatedRight J)).1 (M.isCartesianFibration_opposite_iff.1 ho)

end HigherToposTheory

end

section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev U₁ := SSet.uliftFunctor.{u+1,u}
private abbrev U₂ := SSet.uliftFunctor.{u+2,u+1}
private abbrev U := U₁.{u} ⋙ U₂.{u}

/-- Every original κ-small diagram admits an original colimit cone. -/
@[expose] def admits_original_kappa_small_colimits (A : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ (K : SSet.{u}), IsKappaSmall K κ → ∀ p : K ⟶ A,
    ∃ c : simplicialRightCone K ⟶ A,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_limitCone_lifted_op_of_admits_original_kappa_small_colimits (A : SSet.{u})
    {κ : Cardinal.{v}} (hA : admits_original_kappa_small_colimits A κ)
    {K : SSet.{u}} (hK : IsKappaSmall K κ) (d : (U.obj K).op ⟶ U₂.obj (U₁.obj A).op) :
    ∃ c : simplicialLeftCone (U.obj K).op ⟶ U₂.obj (U₁.obj A).op,
      simplicialLeftConeDiagram.app _ ≫ c = d ∧ IsLimitDiagram c := by
  let ff := fullyFaithfulSSetULift.{u,u+1}.comp fullyFaithfulSSetULift.{u+1,u+2}
  let fo : opFunctor.{u+2}.FullyFaithful := opEquivalence.fullyFaithfulFunctor
  let d'' : opFunctor.obj (U.obj K) ⟶ opFunctor.obj (U.obj A) := d
  let d' : U.obj K ⟶ U.obj A := fo.preimage d''
  let p : K ⟶ A := ff.preimage d'
  obtain ⟨c, hp, hc⟩ := hA K hK p
  let c' := IndAmbient.liftCone.{u+1,u+2} (IndAmbient.liftCone.{u,u+1} c)
  have hc' : IsColimitDiagram c' :=
    (IndAmbient.isColimitDiagram_liftCone_iff _).2 ((IndAmbient.isColimitDiagram_liftCone_iff _).2 hc)
  refine ⟨oppositeCoconeDiagram c', ?_, (isColimitDiagram_iff_isLimitDiagram_opposite c').1 hc'⟩
  change simplicialJoinInr Δ[0] (U.obj K).op ≫ oppositeCoconeDiagram c' = d
  rw [oppositeCoconeDiagram_restrict]
  have hBase : simplicialRightConeDiagram.app _ ≫ c' = d' := by
    rw [IndAmbient.liftCone_diagram, IndAmbient.liftCone_diagram, hp]
    exact ff.map_preimage d'
  exact (congrArg opFunctor.map hBase).trans (fo.map_preimage d'')

private def homotopyRetract_op {C : SSet.{u}} {a b : C _⦋0⦌}
    (r : Retract (HomotopyCategory.mk a) (HomotopyCategory.mk b)) :
    Retract (HomotopyCategory.mk (opObjEquiv.symm a)) (HomotopyCategory.mk (opObjEquiv.symm b)) := by
  have s := r.map (homotopyCategoryToOp C)
  rw [homotopyCategoryToOp_obj_mk, homotopyCategoryToOp_obj_mk] at s
  exact ⟨s.r.unop, s.i.unop, congrArg Quiver.Hom.unop s.retract⟩

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCoconeDiagram_apex {K C : SSet.{u}} (c : simplicialRightCone K ⟶ C) :
    actualLimitConeApex (oppositeCoconeDiagram c) = opObjEquiv.symm (colimitConeApex c) := by
  change SSet.yonedaEquiv (simplicialJoinInl Δ[0] K.op ≫
    (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map c) = _
  rw [← Category.assoc]
  have he := oppositeUnderJoinSimplexIso_free K ⦋0⦌
  change opFunctor.map (simplicialJoinInr K Δ[0]) ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).hom =
    (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInl Δ[0] K.op at he
  have he' : simplicialJoinInl Δ[0] K.op ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr K Δ[0]) := by
    rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
  rw [he', Category.assoc, ← Functor.map_comp, yonedaEquiv_map_op]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isFullyFaithful_restrictedCovariantYoneda_id (C : SSet.{u}) [C.Quasicategory] :
    SimplicialMap.IsFullyFaithful (restrictedCovariantYoneda (𝟙 C)) := by
  let : C.op.Quasicategory := quasicategory_op
  let e := (SSet.uliftFunctor.{u+1,u}).mapIso (opFunctorCompOpFunctorIso.app C).symm
  let p : (ihom (U₁.obj C.op.op)).obj spaces.{u} ≅ (ihom (U₁.obj C)).obj spaces.{u} :=
    { hom := (pre e.hom).app spaces.{u}
      inv := (pre e.inv).app spaces.{u}
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id, pre_id, NatTrans.id_app]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, e.hom_inv_id, pre_id, NatTrans.id_app]; rfl }
  have hJ := printedYonedaEmbedding_isFullyFaithful (A := C.op)
  let : IsIso p.hom := p.isIso_hom
  have hIso := (SimplicialMap.IsCategoricalEquivalence.of_isIso p.hom).categoricalEquivalences
  change SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C.op ≫
    (pre ((SSet.uliftFunctor.{u+1,u}).map (𝟙 C ≫ (opFunctorCompOpFunctorIso.app C).inv))).app spaces.{u})
  rw [Category.id_comp]
  exact fullyFaithful_comp _ _ hJ (fullyFaithful_of_categorical _ hIso)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_retract_lift {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (r : Retract (HomotopyCategory.mk a) (HomotopyCategory.mk b)) :
    Nonempty (Retract (HomotopyCategory.mk (X := U₁.obj C) (ULift.up a))
      (HomotopyCategory.mk (X := U₁.obj C) (ULift.up b))) := by
  obtain ⟨w, ha, hb, _, _⟩ := exists_weakRetractionDiagram_of_retract r
  let s := weakRetractionDiagramEquiv C w
  let t : WeakRetractionSimplex (U₁.obj C) :=
    ⟨ULift.up s.simplex, ULift.up s.vertexY, congrArg ULift.up s.longEdge_eq⟩
  let v := (weakRetractionDiagramEquiv (U₁.obj C)).symm t
  have hV : weakRetractionDiagramEquiv (U₁.obj C) v = t := Equiv.apply_symm_apply _ _
  have hy := weakRetractionDiagram_objY_eq v
  have hx := weakRetractionDiagram_objX_eq v
  have hsY := weakRetractionDiagram_objY_eq w
  have hsX := weakRetractionDiagram_objX_eq w
  rw [hV] at hy hx
  change v.objY = ULift.up s.vertexY at hy
  change v.objX = ULift.up (C.δ (0 : Fin 2) (C.δ (2 : Fin 3) s.simplex)) at hx
  rw [← hsY, ha] at hy
  rw [← hsX, hb] at hx
  exact ⟨hy ▸ hx ▸ v.retractInHomotopyCategory⟩

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedCovariantYoneda_mem_image_of_image_vertex {B C : SSet.{u}}
    (f : B ⟶ C) (hf : SimplicialMap.IsFullyFaithful f) (a : B _⦋0⦌) :
    (mapHomotopyCategory (restrictedCovariantYoneda (𝟙 B))).essImage
      (HomotopyCategory.mk ((restrictedCovariantYoneda f).app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm (f.app (op ⦋0⦌) a))))) := by
  let z : (U₁.obj B.op) _⦋0⦌ := ULift.up (opObjEquiv.symm a)
  apply (essImage_vertex (restrictedCovariantYoneda (𝟙 B)) _).2
  refine ⟨z, ?_⟩
  simp only [z, restrictedCovariantYoneda_vertex]
  have h := IndDensityClassifierComparison.corepresentingSpaces_areHomotopic_comp_of_fullyFaithful f hf a
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  exact h

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compact_presheaf_restriction_corepresentable (A : SSet.{u}) [A.Quasicategory]
    (hIdem : IsIdempotentComplete A) {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hA : admits_original_kappa_small_colimits A κ) (X : (printedPresheaves A) _⦋0⦌)
    (hX : IsSmallKappaCompact.{u+1,v,u} (SSet.const X) κ) :
    ∃ a : (U₁.obj A) _⦋0⦌,
      AreHomotopic (corepresentingSpaces (SSet.const a))
        (U₂.map (printedYonedaEmbedding A) ≫ corepresentingSpaces (SSet.const X)) := by
  let P := printedPresheaves A
  let B := U₁.obj A
  let j : B ⟶ P := printedYonedaEmbedding A
  let T := (ihom (U₂.obj B)).obj spaces.{u+1}
  let F : U₂.obj B.op ⟶ T := restrictedCovariantYoneda (𝟙 B)
  let R : U₂.obj P.op ⟶ T := restrictedCovariantYoneda j
  let : B.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : B.op.Quasicategory := quasicategory_op
  let : (U₂.obj B.op).Quasicategory := (quasicategory_ulift_iff B.op).2 inferInstance
  let : T.Quasicategory := functorSimplicialSet_quasicategory _ spaces.{u+1}
  obtain ⟨K, p, q, hK, hq, hp, ⟨r⟩⟩ := (isSmallKappaCompact_printedPresheaf_iff_exists_small_diagram
    A X hκ).1 hX
  let q' := IndAmbient.liftCone.{u+1,u+2} q
  let c : simplicialLeftCone (U.obj K).op ⟶ U₂.obj P.op := oppositeCoconeDiagram q'
  have hq' : IsColimitDiagram q' := (IndAmbient.isColimitDiagram_liftCone_iff q).2 hq
  have hc : IsLimitDiagram c := (isColimitDiagram_iff_isLimitDiagram_opposite q').1 hq'
  have hR : IsLimitDiagram (c ≫ R) := isLimitDiagram_restrictedCovariantYoneda j c hc
  have hff : SimplicialMap.IsFullyFaithful F := isFullyFaithful_restrictedCovariantYoneda_id B
  have hBase : simplicialLeftConeDiagram.app (U.obj K).op ≫ c =
      opFunctor.map (U₂.map (U₁.map p ≫ j)) := by
    change simplicialJoinInr Δ[0] (U.obj K).op ≫ oppositeCoconeDiagram q' = _
    rw [oppositeCoconeDiagram_restrict]
    apply congrArg opFunctor.map
    change simplicialRightConeDiagram.app (IndAmbient.lift.obj (U₁.obj K)) ≫
      IndAmbient.liftCone q = _
    rw [IndAmbient.liftCone_diagram, hp]
  have hVerts (t : (U.obj K).op _⦋0⦌) :
      (mapHomotopyCategory F).essImage (HomotopyCategory.mk
        ((simplicialLeftConeDiagram.app _ ≫ (c ≫ R)).app (op ⦋0⦌) t)) := by
    rw [← Category.assoc, hBase]
    exact restrictedCovariantYoneda_mem_image_of_image_vertex j
      (printedYonedaEmbedding_isFullyFaithful A) ((U₁.map p).app (op ⦋0⦌) (opObjEquiv t).down)
  have hApex : (mapHomotopyCategory F).essImage (HomotopyCategory.mk (actualLimitConeApex (c ≫ R))) :=
    mem_essentialImage_of_isLimitDiagram F hff
      (exists_limitCone_lifted_op_of_admits_original_kappa_small_colimits A hA hK)
      (isLimitDiagram_restrictedCovariantYoneda (𝟙 B)) (c ≫ R) hR hVerts
  obtain ⟨r'⟩ := exists_retract_lift r
  have hqPoint : colimitConeApex q' = ULift.up (colimitConeApex q) := by
    change SSet.yonedaEquiv (simplicialJoinInr (IndAmbient.lift.obj (U₁.obj K)) Δ[0] ≫
      IndAmbient.liftCone q) = _
    rw [IndAmbient.liftCone_point]
    have ep : simplicialJoinInr (U₁.obj K) Δ[0] ≫ q =
        SSet.const (colimitConeApex q) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    rw [ep, IndAmbient.lift_const, SSet.yonedaEquiv_const]
  have hqOpp : actualLimitConeApex c = ULift.up (opObjEquiv.symm (colimitConeApex q)) :=
    (oppositeCoconeDiagram_apex q').trans (congrArg opObjEquiv.symm hqPoint)
  have hPoint : actualLimitConeApex (c ≫ R) = R.app (op ⦋0⦌) (actualLimitConeApex c) := by
    change SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c ≫ R) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  let x : (U₂.obj P.op) _⦋0⦌ := ULift.up (opObjEquiv.symm X)
  have r'' : Retract (HomotopyCategory.mk (R.app (op ⦋0⦌) x))
      (HomotopyCategory.mk (actualLimitConeApex (c ≫ R))) := by
    rw [hPoint, hqOpp]
    exact (homotopyRetract_op r').map (mapHomotopyCategory R)
  have hIdem' : IsIdempotentComplete (U₂.obj B.op) :=
    isIdempotentComplete_ulift_of_isIdempotentComplete
      (isIdempotentComplete_op_of_isIdempotentComplete
        (isIdempotentComplete_ulift_of_isIdempotentComplete hIdem))
  obtain ⟨w, ⟨i⟩⟩ := (essImage_vertex F _).1 hApex
  have r₀ : Retract (HomotopyCategory.mk (R.app (op ⦋0⦌) x))
      (HomotopyCategory.mk (F.app (op ⦋0⦌) w)) :=
    ⟨r''.i ≫ i.inv, i.hom ≫ r''.r, by simp [Category.assoc]⟩
  obtain ⟨z, ⟨e⟩⟩ := (essImage_vertex F _).1
    (mem_essentialImage_of_retract_of_isIdempotentComplete F hff hIdem' _ _ r₀)
  refine ⟨opObjEquiv z.down, ?_⟩
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  have hz : z = ULift.up (opObjEquiv.symm (opObjEquiv z.down)) := by
    apply ULift.ext
    exact (Equiv.symm_apply_apply _ _).symm
  rw [hz] at e
  change HomotopyCategory.mk ((restrictedCovariantYoneda (𝟙 B)).app _ _) ≅
    HomotopyCategory.mk ((restrictedCovariantYoneda j).app _ (ULift.up (opObjEquiv.symm X))) at e
  simp only [restrictedCovariantYoneda_vertex] at e
  exact ⟨e⟩

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_leftAdjoint_printedCompactYoneda_of_admits_original_kappa_small_colimits
    (A : SSet.{u}) [A.Quasicategory] (hIdem : IsIdempotentComplete A)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hA : admits_original_kappa_small_colimits A κ) :
    ∃ L : (printedCompactPresheaves A κ : SSet.{u+1}) ⟶ U₁.obj A,
      IsQuasicategoryLeftAdjoint L (printedCompactYoneda A κ) := by
  let B := U₁.obj A
  let C : SSet.{u+1} := printedCompactPresheaves A κ
  let P := printedPresheaves A
  let J : B ⟶ C := printedCompactYoneda A κ
  let i : C ⟶ P := (printedCompactPresheaves A κ).ι
  let : B.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : C.Quasicategory := inferInstanceAs ((printedCompactPresheaves A κ : SSet.{u+1}).Quasicategory)
  apply exists_leftAdjoint_of_op_pointPullbacks J
  intro y
  let Y := opObjEquiv y
  let X := i.app (op ⦋0⦌) Y
  have hX : IsSmallKappaCompact.{u+1,v,u} (SSet.const X) κ :=
    (mem_fullSubcategory_obj_zero (printedCompactPresheafProperty A κ) X).1 Y.property
  obtain ⟨a, ha⟩ := compact_presheaf_restriction_corepresentable A hIdem hκ hA X hX
  have hi : SimplicialMap.IsFullyFaithful i :=
    isFullyFaithful_fullSubcategory_ι (printedCompactPresheafProperty A κ)
  have hh := IndDensityClassifierComparison.corepresentingSpaces_areHomotopic_comp_of_fullyFaithful i hi Y
  have hRoute := hh.comp_left (U₂.map J)
  rw [← Category.assoc, ← Functor.map_comp, show J ≫ i = printedYonedaEmbedding A from
    printedCompactYoneda_ι A κ] at hRoute
  have hRepresentable := oppositePointPullback_representable_of_corepresentingSpaces J Y a
    (ha.trans hRoute.symm)
  let R (z : C.op _⦋0⦌) : Prop := IsRepresentableRightFibration
    (pullback.snd (simplicialOvercategoryProjection (SSet.const z : Δ[0] ⟶ C.op)) (opFunctor.map J))
  exact (congrArg R (Equiv.symm_apply_apply opObjEquiv y)).mp hRepresentable

/-- **HTT Proposition 5.3.4.18.** The actual Yoneda corestriction to the full
subcategory of κ-compact presheaves is right adjoint exactly when every
original κ-small diagram in the small idempotent-complete category has a
colimit. -/
theorem admits_original_kappa_small_colimits_iff_exists_leftAdjoint_printedCompactYoneda
    (A : SSet.{u}) [A.Quasicategory] (hIdem : IsIdempotentComplete A)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    admits_original_kappa_small_colimits A κ ↔
      ∃ L : (printedCompactPresheaves A κ : SSet.{u+1}) ⟶ (SSet.uliftFunctor.{u+1,u}).obj A,
        IsQuasicategoryLeftAdjoint L (printedCompactYoneda A κ) := by
  refine ⟨exists_leftAdjoint_printedCompactYoneda_of_admits_original_kappa_small_colimits A hIdem hκ, ?_⟩
  rintro ⟨L, hL⟩ K hK d
  obtain ⟨_, _, _, _, _, _, _, r, hr, hr'⟩ :=
    exists_original_colimit_of_printedCompactYoneda_adjoint A hκ hL hK d
  exact ⟨r, hr, hr'⟩

end

end HigherToposTheory

end
