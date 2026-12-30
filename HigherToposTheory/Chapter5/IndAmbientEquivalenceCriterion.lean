module

public import HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
public import HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import all HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion

/-!
# The Ind equivalence criterion in a common ambient universe

The original Ind category, its Yoneda map and its comma density cones lift together.
The smallness bound on filtered shapes stays in the original universe.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff uliftJoinStdIso fullyFaithfulSSetULift)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.IndAmbient

noncomputable section

/-- The degreewise lift preserves and reflects compactness at the original
smallness bound. -/
theorem isKappaCompactVertex_lift_iff {B : SSet.{u + 1}} [B.Quasicategory]
    (κ : Cardinal.{v}) (x : B _⦋0⦌) :
    IsKappaCompactVertex.{u, v, max (u + 1) w} κ
      (D := lift.{u + 1, w}.obj B) (ULift.up x) ↔ IsKappaCompactVertex.{u, v, u + 1} κ x := by
  constructor
  · intro h I hsmall hI c hc
    let : FunctorToTypes.Small.{u} (lift.{u + 1, w}.obj I) := small_lift I
    have hI' : IsKappaFiltered (lift.{u + 1, w}.obj I) κ :=
      (isKappaFiltered_iff_shared _ _).2
        ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff I κ).2
          ((isKappaFiltered_iff_shared _ _).1 hI))
    apply (geometric_restriction_iff _ _ _).1
    exact (geometric_restriction_liftCone_iff x c).1
      ((geometric_restriction_iff _ _ _).2 (h hI' (liftCone c) ((isColimitDiagram_liftCone_iff c).2 hc)))
  intro hx
  apply IsKappaCompactVertex.ulift_of_colimitCone_descent hx
  intro I hsmall c hc
  let hI : FunctorToTypes.Small.{u + 1} I :=
    fun n ↦ _root_.small_lift.{max (u + 1) w, u + 1, u} (I.obj n)
  let J := FunctorToTypes.shrink.{u + 1} I
  let e : lift.{u + 1, w}.obj J ≅ I := shrinkLiftIso.{u + 1, w} I
  let r := simplicialRightConeFunctor.map e.hom ≫ c
  let c₀ := descendCone.{u + 1, w} r
  let : (lift.{u + 1, w}.obj B).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hr : IsColimitDiagram r :=
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
  have h₀ : IsColimitDiagram (liftCone.{u + 1, w} c₀) :=
    (liftCone_descendCone r).symm ▸ hr
  exact ⟨J, c₀, e, (isColimitDiagram_liftCone_iff c₀).1 h₀, (liftCone_descendCone r).symm⟩

/-- Compactness of the actual Yoneda vertex in the lifted Ind-category. -/
theorem ambientIndYoneda_compactVertex {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    IsKappaCompactVertex.{u, v, max (u + 1) w} κ
      (D := lift.{u + 1, w}.obj (indObjects C κ : SSet.{u + 1}))
      (ULift.up (printedIndYonedaVertex hκ x)) :=
  (isKappaCompactVertex_lift_iff κ _).2 (printedIndYoneda_compactVertex hκ x)

/-- The actual lifted Ind-category admits colimits of all small filtered shapes. -/
theorem ambientInd_admitsSmallKappaFilteredColimits (C : SSet.{u}) [C.Quasicategory] (κ : Cardinal.{v}) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u}
      (lift.{u + 1, w}.obj (indObjects C κ : SSet.{u + 1})) κ := by
  intro I hsmall hI d
  let hI' : FunctorToTypes.Small.{u + 1} I :=
    fun n ↦ _root_.small_lift.{max (u + 1) w, u + 1, u} (I.obj n)
  let J := FunctorToTypes.shrink.{u + 1} I
  let e : lift.{u + 1, w}.obj J ≅ I := shrinkLiftIso.{u + 1, w} I
  let B := (indObjects C κ : SSet.{u + 1})
  let L := lift.{u + 1, w}
  let ff := fullyFaithfulSSetULift.{u + 1, w}
  let a : J ⟶ B := ff.preimage (e.hom ≫ d)
  have ha : L.map a = e.hom ≫ d := ff.map_preimage _
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective (f := fun t : J.obj n ↦ e.hom.app n (ULift.up t))
      ((e.app n).toEquiv.injective.comp ULift.up_injective)
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
        ((isKappaFiltered_iff_shared _ _).1 ((isKappaFiltered_iff_of_iso e κ).2 hI)))
  obtain ⟨q, hq, hcol⟩ := admitsSmallKappaFilteredColimits_ind κ hJ a
  let q' := liftCone.{u + 1, w} q
  let r := simplicialRightConeFunctor.map e.inv ≫ q'
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstanceAs B.Quasicategory
  have hcol' : IsColimitDiagram q' := (isColimitDiagram_liftCone_iff q).2 hcol
  refine ⟨r, ?_, (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) q').1 hcol'⟩
  change simplicialRightConeDiagram.app I ≫ simplicialRightConeFunctor.map e.inv ≫ q' = d
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, liftCone_diagram,
    hq, ha, Functor.id_map, Iso.inv_hom_id_assoc]

private theorem ambientYoneda_fullyFaithful {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    SimplicialMap.IsFullyFaithful (ambientYoneda.{u, v, w} (A := C) hκ) := by
  let j := ambientToRepresentables.{u, v, w} (A := C) hκ
  let Q := ambientRepresentables.{u, v, w} (A := C) hκ
  let : (ambientSource.{u, w} C).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff C).2 inferInstance)
  let : (ambientInd.{u, v, w} C κ).Quasicategory := (quasicategory_ulift_iff
    (indObjects C κ : SSet.{u + 1})).2 inferInstance
  have hj : SimplicialMap.IsCategoricalEquivalence j :=
    .of_categoricalEquivalences j (categoricalEquivalences_ambientToRepresentables (A := C) hκ)
  have hi : SimplicialMap.IsFullyFaithful Q.ι := isFullyFaithful_fullSubcategory_ι _
  rw [← ambientToRepresentables_inclusion (A := C) hκ]
  refine (fullyFaithful_iff_geometric (j ≫ Q.ι)).2 fun x y ↦ ?_
  rw [rightMappingSpaceMap_comp_book]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((fullyFaithful_iff_geometric j).1 ((SimplicialMap.isGeometricEquivalence_iff j).1 hj).1 x y)
    ((fullyFaithful_iff_geometric Q.ι).1 hi _ _)

private theorem ambientInd_hasSmallKappaFilteredPresentation {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : (ambientInd.{u, v, w} C κ) _⦋0⦌) :
    HasSmallKappaFilteredPresentation.{u, v, max (u + 1) w} (ambientYoneda hκ) κ x := by
  let j := ambientYoneda.{u, v, w} (A := C) hκ
  let σ : Δ[0] ⟶ ambientInd.{u, v, w} C κ := SSet.const x
  refine ⟨ambientComma hκ x, ambientComma_small hκ x, ambientComma_filtered hκ x,
    linkProjection j σ, linkEvaluation j σ, linkEvaluation_inl j σ,
    isColimitDiagram_ambientComma hκ x, ?_⟩
  change SSet.yonedaEquiv (simplicialRightConePoint.app (ambientComma hκ x) ≫ linkEvaluation j σ) = x
  rw [ambientComma_apex hκ x, SSet.yonedaEquiv_const]

/-- HTT Proposition 5.3.5.11 in any ambient universe containing the original
Ind-category. The small indexing universe is kept fixed, and the criteria
apply to the given functor and its literal Yoneda restriction. -/
theorem printedInd_equivalenceCriterion_in_ambient {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {D : SSet.{max (u + 1) w}} [D.Quasicategory]
    (F : ambientInd.{u, v, w} C κ ⟶ D)
    (_hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} D κ)
    (hF : PreservesSmallKappaFilteredColimits.{max (u + 1) w, v, u} F κ) :
    let f := ambientYoneda hκ ≫ F
    let compact := ∀ a : (ambientSource.{u, w} C) _⦋0⦌,
      IsKappaCompactVertex.{u, v, max (u + 1) w} κ (f.app (op ⦋0⦌) a)
    (SimplicialMap.IsFullyFaithful f → compact → SimplicialMap.IsFullyFaithful F) ∧
      (SimplicialMap.IsCategoricalEquivalence F ↔
        SimplicialMap.IsFullyFaithful f ∧ compact ∧
          GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} f κ) := by
  let : (ambientSource.{u, w} C).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff C).2 inferInstance)
  let : (ambientInd.{u, v, w} C κ).Quasicategory := (quasicategory_ulift_iff
    (indObjects C κ : SSet.{u + 1})).2 inferInstance
  exact equivalenceCriterion_of_smallKappaFilteredPresentations (ambientYoneda hκ) F κ
    (ambientYoneda_fullyFaithful hκ) (fun a ↦ ambientIndYoneda_compactVertex hκ a.down.down)
    (ambientInd_admitsSmallKappaFilteredColimits C κ) hF (ambientInd_hasSmallKappaFilteredPresentation hκ)

end

end HigherToposTheory.IndAmbient
