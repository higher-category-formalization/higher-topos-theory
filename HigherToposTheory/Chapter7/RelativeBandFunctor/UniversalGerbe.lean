module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.PointedUniversalGerbe
import HigherToposTheory.Chapter7.RelativeBandFunctor.MarkedGerbeResolution
import HigherToposTheory.Chapter7.RelativeBandFunctor.UnbandedGerbeResolution
import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMappingDescent
public import HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
public import HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.StrongFinality
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import HigherToposTheory.Chapter5.RightFibrationPresheaves

/-! # The universal abelian-banded gerbe in degrees at least two

The self-cover of a gerbe gives a Čech diagram of pointed gerbes. First
realize the underlying Cartesian arrows, then recover the marking on the
realization from degree zero. This reduces finality to the pointed calculation.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open HigherToposTheory
open scoped Simplicial
universe u
open Opposite SSet
namespace HigherToposTheory.RelativeBandFunctor

private theorem sliceComparisonOfContractibleMaps {E X : SSet.{u}} [X.Quasicategory] (p : E ⟶ X)
    (hp : IsRightFibration p) (v : E _⦋0⦌) (K : X _⦋0⦌)
    (hk : p.app (op ⦋0⦌) v = K)
    (h : ∀ w : E _⦋0⦌, IsWeaklyContractible (leftMappingSpace w v)) :
    let a := (SSet.const v : (Δ[0] : SSet.{u}) ⟶ E)
    let b := (SSet.const K : (Δ[0] : SSet.{u}) ⟶ X)
    IsFinal _ v ∧ IsRepresentableRightFibration p ∧
    trivialKanFibrations (simplicialOvercategoryProjection a) ∧
    ∃ q : simplicialOvercategory a ⟶ simplicialOvercategory b,
      trivialKanFibrations q ∧ q ≫ simplicialOvercategoryProjection b =
        simplicialOvercategoryProjection a ≫ p := by
  intro a b
  let : SSet.InnerFibration p := hp.innerFibration
  let : E.Quasicategory := SSet.quasicategory_of_innerFibration p
  have hv : IsFinal E v := by
    apply (isFinal_iff_rlp_monomorphisms_rightMappingSpace v).mpr
    intro w
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w v
    exact rlp_monomorphisms_terminal_from_of_isWeaklyContractible _
      ((ClosedComplementLocality.isWeaklyContractible_leftMappingSpace_iff_rightMappingSpace w v).mp (h w))
  refine ⟨hv, ⟨hp, v, hv⟩, (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection v).mp hv, ?_⟩
  have hab : a ≫ p = b := by rw [show a = SSet.const v from rfl, SSet.const_comp, hk]
  rw [← hab]
  exact ⟨simplicialOvercategoryPostcomp a p, trivialKanFibrations_pointOvercategoryPostcomp hp a,
    simplicialOvercategoryPostcomp_projection a p⟩
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.RelativeBandFunctor HigherToposTheory.GerbeCohomologyClassification

/-- HTT Theorem 7.2.2.26 for n = m + 2. The vertex lies over the specified
Eilenberg–Mac Lane point. The two trivial Kan fibrations compare the projection
over the original base with the slice over K(A, m + 3). -/
public theorem representable_bandedGerbesTarget {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, p.app (op ⦋0⦌) v = K ∧
      (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      IsFinal _ v ∧ IsRepresentableRightFibration p ∧
      trivialKanFibrations (simplicialOvercategoryProjection a) ∧
      ∃ q : simplicialOvercategory a ⟶ simplicialOvercategory b,
        trivialKanFibrations q ∧ q ≫ simplicialOvercategoryProjection b =
          simplicialOvercategoryProjection a ≫ p := by
  intro χ φ p E K
  obtain ⟨v, hv, ha, hpoint⟩ := exists_pointedUniversalGerbe hX ht m A
  refine ⟨v, hv, ha, ?_⟩
  have hp : IsRightFibration p := isRightFibration_bandedGerbes hX ht A m
  apply sliceComparisonOfContractibleMaps p hp v K hv
  intro f
  refine isWeaklyContractible_bandedGerbeMappingSpace_of_cechDescent hX χ φ hp f v ?_ hpoint
  intro W _ hcech hr
  refine isSimplicialResolution_bandedGerbes hX ht A m W hcech ⟨W ≫ p, hcech, hr⟩ ?_
  apply isSimplicialResolution_unbandedGerbes hX
  rw [Category.assoc]
  exact hr

end HigherToposTheory.RelativeBandFunctor
