module

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeClass
import HigherToposTheory.Chapter7.RelativeBandFunctor.CircleGerbeDescent
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.ConnectedPointedObjects
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeFixedBandBridge
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.UniversalGerbe

private instance : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory

private instance : HasFiniteProducts spaces.{0}.HomotopyCategory :=
  ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

private theorem surjective_of_emSliceComparison (n : ℕ)
    (A : CommGrp (discreteObjectsCategory spaces.{0}))
    {E : SSet.{1}} (p : E ⟶ spaces.{0}) (v : E _⦋0⦌) :
    let a := SSet.const (X := Δ[0]) v
    let b := SSet.const (X := Δ[0]) (abelianEMTarget isInfinityTopos_spaces n A)
    ∀ q : simplicialOvercategory a ⟶ simplicialOvercategory b,
      trivialKanFibrations q → q ≫ simplicialOvercategoryProjection b =
        simplicialOvercategoryProjection a ≫ p → Function.Surjective (p.app (op ⦋0⦌)) := by
  intro a b q hq comm x
  let hX := isInfinityTopos_spaces.{0}
  have ht := (isEilenbergMacLaneObject_iff.mp
    (isEilenbergMacLaneObject_abelianEMObject hX n A)).1
  obtain ⟨e⟩ := exists_edge_to_isFinal ht x
  let z := e.comp (arrowVertexEdge (abelianEMObject hX n A).val)
  obtain ⟨w, hw⟩ := trivialKanFibrations_surjective_app hq (op ⦋0⦌) (overcategoryVertex z)
  refine ⟨(simplicialOvercategoryProjection (SSet.const v)).app (op ⦋0⦌) w, ?_⟩
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app comm.symm (op ⦋0⦌)) w
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hw] at eq
  exact eq.trans (simplicialOvercategoryProjection_overcategoryVertex z)

/-- A band with two distinct global sections gives a universal 2-gerbe over the
specified K(A, 3). The comparison lifts the zero class over every space, so the
projection of the banded gerbes takes every space as a value. -/
theorem exists_universalTwoGerbe_surjective :
    let hX := isInfinityTopos_spaces.{0}
    ∃ A : CommGrp (discreteObjectsCategory spaces.{0}),
      Nontrivial (abelianCohomologySet hX (spaces.ofKan onePointSpace) 0 A) ∧
      let χ := relativeBandFunctor hX 0
      let φ := fixedBandForget hX isFinal_onePointSpace A
      let p := bandedGerbesTarget 2 χ φ
      let K := abelianEMTarget hX 3 A
      ∃ v : (bandedGerbes hX isFinal_onePointSpace A 0) _⦋0⦌,
        p.app (op ⦋0⦌) v = K ∧
        (bandedGerbesIncl 2 χ φ).app (op ⦋0⦌) v = (abelianEMObject hX 3 A).val ∧
        let a := SSet.const (X := Δ[0]) v
        let b := SSet.const (X := Δ[0]) K
        (∃ q : simplicialOvercategory a ⟶ simplicialOvercategory b,
          trivialKanFibrations q ∧ q ≫ simplicialOvercategoryProjection b =
            simplicialOvercategoryProjection a ≫ p) ∧
        Function.Surjective (p.app (op ⦋0⦌)) := by
  intro hX
  obtain ⟨A, hA⟩ : ∃ A : CommGrp (discreteObjectsCategory spaces.{0}),
      Nontrivial (abelianCohomologySet hX (spaces.ofKan onePointSpace) 0 A) := by
    by_contra! h
    apply not_hasAbelianCohomologicalDimensionLE_bot_spaces isFinal_onePointSpace.{0}
    rintro (_ | k) _ B
    · exact h B
    · exact hasAbelianCohomologicalDimensionLE_zero_spaces isFinal_onePointSpace
        (k + 1) (WithBot.coe_lt_coe.mpr (Nat.succ_pos k)) B
  obtain ⟨v, hv, hi, -, -, -, q, hq, comm⟩ :=
    representable_bandedGerbesTarget hX isFinal_onePointSpace 0 A
  refine ⟨A, hA, v, hv, hi, ⟨q, hq, comm⟩, ?_⟩
  exact surjective_of_emSliceComparison 3 A _ v q hq comm

/-- The same nontrivial band works in degrees one and two. The universal
one-gerbe carries a genuine banding on its actual circle mark, and both
projections admit lifts over every space. -/
theorem exists_universalCircleGerbe_surjective :
    let hX := isInfinityTopos_spaces.{0}
    ∃ A : CommGrp (discreteObjectsCategory spaces.{0}),
      Nontrivial (abelianCohomologySet hX (spaces.ofKan onePointSpace) 0 A) ∧
      Function.Surjective ((bandedGerbesTarget 2 (relativeBandFunctor hX 0)
        (fixedBandForget hX isFinal_onePointSpace A)).app (op ⦋0⦌)) ∧
      let B := HomotopyCategory.objEquiv A.X
      letI := grpObjOfDiscreteIso hX B A.toGrp (Iso.refl _)
      let c := HomotopyCategory.mk B.val
      let χ := relativeCircleMarkingClassifier hX
      let U := pullback.fst χ (nerveMap (Over.forget c))
      let p := circleBandedGerbesTarget hX A
      ∃ v : (circleBandedGerbes hX A : SSet.{1}) _⦋0⦌,
        p.app (op ⦋0⦌) v = abelianEMTarget hX 2 A ∧
        (bandedGerbesIncl 1 χ (Over.forget c)).app (op ⦋0⦌) v.val =
          (abelianEMObject hX 2 A).val ∧
        IsCircleBanding hX B (U.app (op ⦋0⦌) v.val) (relativeCircleMarkOfVertex hX c v.val) ∧
        Function.Surjective (p.app (op ⦋0⦌)) := by
  intro hX
  obtain ⟨A, hA, -, -, -, -, hs⟩ := exists_universalTwoGerbe_surjective
  obtain ⟨v, hv, hi, -, -, -, q, hq, comm⟩ := representable_circleBandedGerbesTarget hX A
  refine ⟨A, hA, hs, v, hv, hi, ?_, surjective_of_emSliceComparison 2 A _ v q hq comm⟩
  have h := v.property
  unfold circleBandedGerbes at h
  rw [mem_fullSubcategory_obj_zero] at h
  exact h

/-- HTT Remark 7.2.2.28 for the nontrivial band of the universal two-gerbe.
Lifting a representative of zero in H³ gives a banded two-gerbe over the point
whose total space admits a global section. -/
theorem exists_twoGerbe_section_and_zeroClass :
    let hX := isInfinityTopos_spaces.{0}
    let t := spaces.ofKan onePointSpace
    ∃ A : CommGrp (discreteObjectsCategory spaces.{0}),
      Nontrivial (abelianCohomologySet hX t 0 A) ∧
      letI := abelianCohomologyAddCommGroup hX t 3 A
      let χ := relativeBandFunctor hX 0
      let φ := fixedBandForget hX isFinal_onePointSpace A
      let p := bandedGerbesTarget 2 χ φ
      let i := bandedGerbesIncl 2 χ φ
      let E := bandedGerbes hX isFinal_onePointSpace A 0
      ∃ v : E _⦋0⦌, IsFinal E v ∧
        i.app (op ⦋0⦌) v = (abelianEMObject hX 3 A).val ∧
        ∃ (hv : p.app (op ⦋0⦌) v = abelianEMTarget hX 3 A)
          (z : E _⦋0⦌) (hz : p.app (op ⦋0⦌) z = t) (f : Edge z v),
          Nonempty (Edge t ((arrowEndpoint spaces 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ∧
          Additive.ofMul ((abelianCohomologySetEquivHom hX t 3 A).symm
            (HomotopyCategory.homMk ((f.map p).ofEq hz hv))) = 0 := by
  intro hX t
  obtain ⟨A, hA, -⟩ := exists_universalTwoGerbe_surjective
  obtain ⟨v, hv, hi, hfinal, -⟩ :=
    representable_bandedGerbesTarget hX isFinal_onePointSpace 0 A
  let := abelianCohomologyAddCommGroup hX t 3 A
  let H := abelianCohomologySetEquivHom hX t 3 A
  obtain ⟨a, ha⟩ := exists_edge_of_homotopyCategory_hom
    (H (Additive.toMul (0 : Additive (abelianCohomologySet hX t 3 A))))
  have hp := isRightFibration_bandedGerbes hX isFinal_onePointSpace A 0
  have hc := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hp).1
  obtain ⟨z, f, hz, hf, -⟩ := hc.exists_cartesian_edge (z := v)
    (Edge.mk a.edge a.src_eq (a.tgt_eq.trans hv.symm))
  refine ⟨A, hA, v, hfinal, hi, hv, z, hz, f, ?_⟩
  have criterion := hasSection_iff_bandedGerbeClass_eq_zero hX isFinal_onePointSpace 0 A
    v hv hi z hz f
  suffices h : Additive.ofMul (H.symm (HomotopyCategory.homMk
      ((f.map _).ofEq hz hv))) = 0 by
    obtain ⟨s⟩ := criterion.mpr h
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom s
    exact ⟨⟨e⟩, h⟩
  have projected : (f.map _).ofEq hz hv = a := Edge.ext hf
  have image := (congrArg HomotopyCategory.homMk projected).trans ha
  exact congrArg Additive.ofMul ((congrArg H.symm image).trans (H.symm_apply_apply _))

end HigherToposTheory.Examples.UniversalGerbe
