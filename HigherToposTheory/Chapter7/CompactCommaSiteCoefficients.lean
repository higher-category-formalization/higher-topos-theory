module

public import HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
import all HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
public import HigherToposTheory.Chapter7.CompactCommaRepresentedCoefficientFamily
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import all HigherToposTheory.Chapter7.CoherentCovariantClassifierSmallFibres

/-! A printed Yoneda representative on the original base descends to the
literal small coefficient on the standard presheaf site. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the standard site of a presheaf adjunction identifies
the printed Yoneda presheaf with the universe lift of the literal right-adjoint
coefficient. -/
theorem areHomotopic_printedYonedaPresheaf_canonicalPresheafSite
    (A : SSet.{u}) [A.Quasicategory] {Y : SSet.{u + 1}} [Y.Quasicategory]
    {L : printedPresheaves A ⟶ Y} {R : Y ⟶ printedPresheaves A}
    (h : IsQuasicategoryLeftAdjoint L R) (x : Y _⦋0⦌) :
    let T := (SSet.uliftFunctor.{u + 1, u}).obj A
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    AreHomotopic
      (U.map (opFunctor.map (printedYonedaEmbedding A ≫ L)) ≫ printedYonedaPresheaf x)
      (U.map (functorSimplicialSetVertexEquiv T.op spaces.{u} (R.app (op ⦋0⦌) x)) ≫
        spacesValueUniverseLift.{u}) := by
  intro T U
  let y := printedYonedaEmbedding A
  let f := U.map (opFunctor.map y)
  let z := R.app (op ⦋0⦌) x
  have hL := (h.areHomotopic_printedYonedaPresheaf x).comp_left f
  have hz := (areHomotopic_presheafYonedaRestriction A).nonempty_vertex_iso (ULift.up z)
  have hPrinted : ((printedYonedaEmbedding (printedPresheaves A) ≫
      (MonoidalClosed.pre f).app spaces.{u + 1}).app (op ⦋0⦌)) (ULift.up z) =
      (SSet.functionSpaceVertexEquiv _ _) (f ≫ printedYonedaPresheaf z) := by
    have hVertex : (printedYonedaEmbedding (printedPresheaves A)).app (op ⦋0⦌) (ULift.up z) =
        SSet.functionSpaceVertexEquiv _ _ (printedYonedaPresheaf z) := printedYonedaPresheaf_asVertex z
    exact (congrArg (((MonoidalClosed.pre f).app spaces.{u + 1}).app (op ⦋0⦌)) hVertex).trans
      (functionSpaceVertexEquiv_pre _ _)
  have hValue : (presheavesValueLift T).app (op ⦋0⦌) (ULift.up z) =
      (SSet.functionSpaceVertexEquiv _ _)
        (U.map (functorSimplicialSetVertexEquiv T.op spaces.{u} z) ≫ spacesValueUniverseLift.{u}) := by
    let b := functorSimplicialSetVertexEquiv T.op spaces.{u} z
    have hb : functionSpaceVertexEquiv T.op spaces.{u} b = z := by
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact Equiv.symm_apply_apply _ _
    have h' := (congrArg (((ihom (U.obj T.op)).map spacesValueUniverseLift.{u}).app (op ⦋0⦌))
      (simplicialULiftExpComparison_vertex b)).trans (functionSpaceVertexEquiv_post _ _)
    rw [hb] at h'
    exact h'
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  have hV : AreHomotopic (f ≫ printedYonedaPresheaf z)
      (U.map (functorSimplicialSetVertexEquiv T.op spaces.{u} z) ≫ spacesValueUniverseLift.{u}) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    obtain ⟨e⟩ := hz
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hPrinted).symm ≪≫ e ≪≫
      eqToIso (congrArg HomotopyCategory.mk hValue)⟩
  exact hL.trans hV

set_option backward.isDefEq.respectTransparency false in
/-- A printed representative of an original degree provides the literal small
coefficient after restriction to the canonical site, once the site degree core
is compared to the pullback of that original degree. -/
theorem exists_canonicalPresheafSiteCoefficient_of_printedYonedaRepresentative
    (A : SSet.{u}) [A.Quasicategory] {Y : SSet.{u + 1}} [Y.Quasicategory]
    {L : printedPresheaves A ⟶ Y} {R : Y ⟶ printedPresheaves A}
    (h : IsQuasicategoryLeftAdjoint L R)
    (P : Over Y.op) (hP : leftFibrations P.hom)
    (hRep : HasPrintedYonedaRepresentative P) :
    let S := ((SSet.uliftFunctor.{u + 1, u}).obj A).op
    let ε := opFunctorCompOpFunctorIso.app S
    let a := ε.hom ≫ opFunctor.map (printedYonedaEmbedding A ≫ L)
    ∀ Q : Over S.op.op, LeftFibrationCovariantZigzag Q ((Over.pullback a).obj P) →
    ∃ x : Y _⦋0⦌,
      LeftFibrationCovariantZigzag Q
        (Over.mk (pullback.snd pointedSpacesProjection
          (ε.hom ≫ functorSimplicialSetVertexEquiv S spaces.{u} (R.app (op ⦋0⦌) x)))) := by
  intro S ε a Q hCompare
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨x, hx⟩ := hRep
  let c := ε.hom ≫ functorSimplicialSetVertexEquiv S spaces.{u} (R.app (op ⦋0⦌) x)
  let t := (Over.pullback a).obj P
  have ht : leftFibrations t.hom := leftFibrations_pullbackObject _ _ hP
  have hc : leftFibrations (pullback.snd pointedSpacesProjection c) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hA := classified_of_isPullback (IsPullback.of_hasPullback P.hom a) hP (printedYonedaPresheaf x) hx
  have hB := (areHomotopic_printedYonedaPresheaf_canonicalPresheafSite A h x).comp_left (U.map ε.hom)
  have hB' : AreHomotopic (U.map a ≫ printedYonedaPresheaf x) (U.map c ≫ spacesValueUniverseLift.{u}) := by
    simpa only [a, c, Functor.map_comp, Category.assoc] using hB
  have hC := pointedSpacesPullback_zigzag_of_areHomotopic hB'
  have hD := LeftFibrationCovariantZigzag.of_iso (pointedSpacesValueUniverseLiftPullbackIso c)
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  have hZ := Relation.EqvGen.trans _ _ _ hA
    (Relation.EqvGen.trans _ _ _ hC (Relation.EqvGen.symm _ _ hD))
  refine ⟨x, Relation.EqvGen.trans _ _ _ hCompare ?_⟩
  exact covariantZigzag_of_liftedSmallBase ht hc hZ

end HigherToposTheory
