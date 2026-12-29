module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbeMark
import all HigherToposTheory.Chapter7.RelativeBandFunctor.LocalGerbeSplitting
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialSourceFinality
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter5.RightAdjointEssentiallyLocallySmall
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.GerbeObstruction.ExistenceAndPullback
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMarkFromBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection
import Mathlib.CategoryTheory.EqToHom
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandIdentityProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter7.HeytingVanishing
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import HigherToposTheory.Chapter6.CartesianConeTransport
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalGerbeClass
import all HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbe
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import all HigherToposTheory.Chapter7.ToposCohomologyGroups
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndReadback
import all HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.RightMappingSpaces
import HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeClass
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSectionEvaluation
import HigherToposTheory.Chapter7.RelativeBandFunctor.PointedUniversalGerbe
import HigherToposTheory.Chapter7.RelativeBandFunctor.MarkedGerbeResolution
import HigherToposTheory.Chapter7.RelativeBandFunctor.UnbandedGerbeResolution
import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMappingDescent
import HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter7.ClosedComplementLocality
import HigherToposTheory.Chapter4.CategoryOfSimplicesComma
import LeanFormalizations.Quasicategories.RightMappingSpaceFinality
import HigherToposTheory.Chapter5.RightFibrationPresheaves

/-! # Classification with the specified band (HTT 7.2.2.27)

Use the supplied band to mark the Eilenberg–Mac Lane arrow. The component
comparison and the section test retain this vertex and both span maps.
-/

section
open HigherToposTheory.BandedGerbeLemma72225
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
abbrev EMBand :=
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    BandedRelativeGerbe hX ht m A (abelianEMTarget hX (m+3) A)
      (overcategoryVertex (evaluatedEdge (abelianEMObject hX (m+3) A).val))

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
def MarksBand (R : EMBand hX ht m A) (v : (bandedGerbes hX ht A m) _⦋0⦌) : Prop :=
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let A₀ := HomotopyCategory.objEquiv A.X
    let χ := relativeBandFunctor hX m
    let c := finalBandObject hX ht A
    ∃ (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌),
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let g := unbandedGerbeSliceVertex f
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    ∃ (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X)
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      (pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S)
      (rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val)
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hB : B.val = overcategoryVertex pS),
    letI : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S)
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const g) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      (p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) g)
      (r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val)
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
      (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) (m + 1)
        g B hq hl hp hr)
      (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c),
    let D := gerbeBandDescentData hX m f
    let β := (D.markingOfBanding hq hl hp hr bnd).hom ≫ eqToHom (congrArg HomotopyCategory.mk hB)
    let coeff := homotopyCategoryMap (simplicialOvercategoryProjection (SSet.const S)) β ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex pS)) ≫
      homMk rS
    let μ' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ
    (bandedGerbesIncl (m + 2) χ (Over.forget c)).app (op ⦋0⦌) v =
      (abelianEMObject hX (m + 3) A).val ∧
    (bandedGerbesTarget (m + 2) χ (Over.forget c)).app (op ⦋0⦌) v =
      abelianEMTarget hX (m + 3) A ∧
    (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v = f ∧
    ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0 = Over.mk μ' ∧
    fixedBandMarkCoefficientMap hX ht A (Iso.refl _) μ = coeff ∧
    (∃ (r₀ : BandedRelativeGerbe hX ht m A S g) (_ : HEq r₀ R)
        (hd : nativeSphere hX ht m A r₀ = bnd.piData),
      let H := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S)) ⋙
        SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))
      H.map (eqToHom (congrArg (fun d => HomotopyCategory.mk d.t) hd) ≫ bnd.iso.hom) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (sliceCoefficientProjection p r ≫ eqToHom (congrArg HomotopyCategory.mk hB)) ≫
          sliceCoefficientProjection pS rS = homMk r₀.pA) ∧
    ∀ ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c,
      fixedBandMarkCoefficientMap hX ht A (Iso.refl _) ν = coeff → ν = μ

end
end HigherToposTheory.RelativeBandFunctor
end

section
open CategoryTheory
namespace HigherToposTheory.RelativeBandFunctor
theorem markComposite {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : C ⥤ D) (G : D ⥤ E)
    {w x y z : C} {v a b : D} {c : E}
    (t : w ⟶ x) (r : x ⟶ y) (t' : w ⟶ y) (p : y ⟶ z)
    (δ : J.obj w ⟶ v) (β : v ⟶ a) (κ : J.obj z ⟶ a) (γ : a ⟶ b)
    (k : G.obj b ⟶ c) (ρ : G.obj (J.obj x) ⟶ c) (μ : G.obj v ⟶ c)
    (ht : t ≫ r = t')
    (hd : δ ≫ β = J.map (t' ≫ p) ≫ κ)
    (hr : (J ⋙ G).map (r ≫ p) ≫ G.map (κ ≫ γ) ≫ k = ρ)
    (hm : μ = G.map (β ≫ γ) ≫ k) :
    G.map δ ≫ μ = (J ⋙ G).map t ≫ ρ := by
  rw [hm, ← Category.assoc, ← G.map_comp, ← Category.assoc δ, hd, ← ht, ← hr]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]

theorem transportedMap {C : Type*} [Category* C] {I : Type*}
    (F : I → C) {w : C} (t : ∀ i, w ⟶ F i) {i j} (e : i = j) :
    t i ≫ eqToHom (congrArg F e) = t j := by
  subst j
  simp
end HigherToposTheory.RelativeBandFunctor
end

section
open HigherToposTheory.BandedGerbeLemma72225
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
theorem uniqueMarkTrace (R : EMBand hX ht m A) (v : (bandedGerbes hX ht A m) _⦋0⦌)
    (hv : MarksBand hX ht m A R v) :
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let A₀ := HomotopyCategory.objEquiv A.X
    let χ := relativeBandFunctor hX m
    let c := finalBandObject hX ht A
    ∃ (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌),
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let g := unbandedGerbeSliceVertex f
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    ∃ (r₀ : BandedRelativeGerbe hX ht m A S g) (_ : HEq r₀ R)
      (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c),
    let D := gerbeBandDescentData hX m f
    let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S))
    let G := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let μ' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ
    (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v = f ∧
    ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0 = Over.mk μ' ∧
    let expected :=
      (J ⋙ G).map (homMk ((nativeSphere hX ht m A r₀).transportedTruncation D.hq D.hlim)) ≫
        homMk r₀.pA
    G.map (homMk D.totalTruncationEdge) ≫ fixedBandMarkCoefficientMap hX ht A (Iso.refl _) μ = expected ∧
    ∀ ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c,
      G.map (homMk D.totalTruncationEdge) ≫ fixedBandMarkCoefficientMap hX ht A (Iso.refl _) ν =
        expected → ν = μ := by
  obtain ⟨f,qS,hqS,hlS,pS,rS,hpS,hrS,B,hB,q,hq,hl,p,r,hp,hr,bnd,μ,_,_,hf,hv',hμ,
    ⟨r₀,hr₀,hd,he⟩,hu⟩ := hv
  refine ⟨f,r₀,hr₀,μ,hf,hv',?_⟩
  let D := gerbeBandDescentData hX m f
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
  let g := unbandedGerbeSliceVertex f
  let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S))
  let G := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let := sliceHomotopyCart hX S
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX (HomotopyCategory.objEquiv A.X) A.toGrp (Iso.refl _)
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
  have law := transportedMap (fun d : SphereHomotopyGroupData (isInfinityTopos_simplicialOvercategory hX S) (m + 1) g => HomotopyCategory.mk d.t)
    (fun d => homMk (d.transportedTruncation D.hq D.hlim)) hd
  intro expected
  have eqn := markComposite J G
    (homMk ((nativeSphere hX ht m A r₀).transportedTruncation D.hq D.hlim))
    (eqToHom (congrArg (fun d => HomotopyCategory.mk d.t) hd))
    (homMk (bnd.piData.transportedTruncation D.hq D.hlim)) bnd.iso.hom (homMk D.totalTruncationEdge)
    (D.markingOfBanding hq hl hp hr bnd).hom (sliceCoefficientProjection p r)
    (eqToHom (congrArg HomotopyCategory.mk hB)) (sliceCoefficientProjection pS rS)
    (homMk r₀.pA) (fixedBandMarkCoefficientMap hX ht A (Iso.refl _) μ) law
    (D.markingOfBanding_totalTruncation hq hl hp hr bnd) he hμ
  refine ⟨eqn, ?_⟩
  intro ν hν
  apply hu
  refine Eq.trans ?_ hμ
  have hA := (mem_fullSubcategory_obj_zero _ _).1 (HomotopyCategory.objEquiv A.X).property
  exact injective_comp_projected_zeroTruncation hX hA D.totalTruncationEdge
    D.isLocalizationMorphism_totalTruncationEdge (hν.trans eqn.symm)
end
end HigherToposTheory.RelativeBandFunctor
end

section
open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.CartesianConeTransport
universe u

namespace HigherToposTheory.RelativeBandFunctor

open SSet.HomotopyCategory (homMk)
set_option maxHeartbeats 1200000 in
def classifies
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) (D : EMBand hX ht m A) : Prop :=
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, MarksBand hX ht m A D v ∧ IsFinal E v ∧ i.app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let P := simplicialOvercategoryProjection a
      let Q := simplicialOvercategoryProjection b
      let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let M := pullback (P ≫ p) j
      ∃ (hv : p.app (op ⦋0⦌) v = K) (h : a ≫ p = b) (l : M ⟶ pullback p j) (r : M ⟶ rightMappingSpace t K),
        trivialKanFibrations l ∧ trivialKanFibrations r ∧
        l ≫ pullback.fst p j = pullback.fst (P ≫ p) j ≫ P ∧
        r ≫ pullback.fst Q j = pullback.fst (P ≫ p) j ≫
          simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
        ∃ e : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
          (∀ x : π₀ M, e (mapπ₀ r x) = mapπ₀ l x) ∧
          (∀ e' : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
            (∀ x : π₀ M, e' (mapπ₀ r x) = mapπ₀ l x) → e' = e) ∧
          ∀ a₀ : (pullback p j) _⦋0⦌,
          let z := (pullback.fst p j).app (op ⦋0⦌) a₀
          (∃ (hz : p.app (op ⦋0⦌) z = t) (d : Edge z v),
            abelianCohomologySetEquivHom hX t (m + 3) A (e.symm (π₀.mk a₀)) =
              homMk ((d.map p).ofEq hz hv)) ∧
          (Nonempty (HomotopyCategory.mk t ⟶
            HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔
            (Additive.ofMul (e.symm (π₀.mk a₀)) :
              Additive (abelianCohomologySet hX t (m + 3) A)) = 0)
end HigherToposTheory.RelativeBandFunctor
end

section
open HigherToposTheory.BandedGerbeLemma72225
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem fromSuppliedSection (R : EMBand hX ht m A) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let U := pullback.fst χ (nerveMap φ)
    let p := bandedGerbesTarget (m + 2) χ φ
    ∃ v : (bandedGerbes hX ht A m) _⦋0⦌,
      MarksBand hX ht m A R v ∧
      p.app (op ⦋0⦌) v = abelianEMTarget hX (m + 3) A ∧
      (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      ∀ z : (bandedGerbes hX ht A m) _⦋0⦌,
        Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) z)))
          (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) z))) →
        IsWeaklyContractible (leftMappingSpace z v) := by
  intro χ φ U p
  obtain ⟨g₀, qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂, A_Y, hAY,
    qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂, bandg, v, ν,
    hArrow, hv, hg₁, hg₂, hν, hρ, huniq⟩ := markFromBand hX ht m A R
  refine ⟨v, ?_, hv, hArrow, ?_⟩
  · exact ⟨g₀, qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂, A_Y, hAY,
      qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂, bandg, ν,
      hArrow, hv, hg₁, hg₂, hν, hρ, huniq⟩
  intro z ⟨s⟩
  obtain ⟨e, he, _⟩ := higherSectionEvaluation hX ht m A z v s
  refine contractible_of_finalTotal hX χ (finalBandObject hX ht A) ?_ e he
  rw [overcategoryArrow_unbandedGerbeSliceVertex]
  have hfinal := (isEilenbergMacLaneObject_abelianEMObject hX (m + 3) A).1
  rw [← hArrow] at hfinal
  exact hfinal
end
end HigherToposTheory.RelativeBandFunctor
open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open HigherToposTheory
open scoped Simplicial

open Opposite SSet
namespace HigherToposTheory.RelativeBandFunctor

open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.RelativeBandFunctor HigherToposTheory.GerbeCohomologyClassification

/- HTT Theorem 7.2.2.26 for n = m + 2. The vertex lies over the specified
Eilenberg–Mac Lane point. The two trivial Kan fibrations compare the projection
over the original base with the slice over K(A, m + 3). -/
set_option maxHeartbeats 800000 in
theorem representableAtSection {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) (R : EMBand hX ht m A) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, MarksBand hX ht m A R v ∧ p.app (op ⦋0⦌) v = K ∧
      (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      IsFinal _ v ∧ IsRepresentableRightFibration p ∧
      trivialKanFibrations (simplicialOvercategoryProjection a) ∧
      ∃ q : simplicialOvercategory a ⟶ simplicialOvercategory b,
        trivialKanFibrations q ∧ q ≫ simplicialOvercategoryProjection b =
          simplicialOvercategoryProjection a ≫ p := by
  intro χ φ p E K
  obtain ⟨v, hm, hv, ha, hpoint⟩ := fromSuppliedSection hX ht m A R
  refine ⟨v, hm, hv, ha, ?_⟩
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

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.CartesianConeTransport

namespace HigherToposTheory.RelativeBandFunctor

open SSet.HomotopyCategory (homMk)
set_option maxHeartbeats 1200000 in
theorem directClassification
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) (D : EMBand hX ht m A) :
    classifies hX ht m A D := by
  unfold classifies
  intro χ φ p i E K
  let := abelianCohomologyAddCommGroup hX t (m + 3) A
  obtain ⟨v, hm, hv, hi, hf, _⟩ := representableAtSection hX ht m A D
  refine ⟨v, hm, hf, hi, ?_⟩
  intro a b P Q j M
  have h : a ≫ p = b := (SSet.const_comp v p).trans (congrArg (fun k ↦ SSet.const k) hv)
  obtain ⟨l, r, hl, hr, h₁, _, h₂, _⟩ :=
    canonicalFibreSpan (isRightFibration_bandedGerbes hX ht A m) hf t b h
  let L := Equiv.ofBijective (mapπ₀ l) (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hl))
  let R := Equiv.ofBijective (mapπ₀ r) (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hr))
  have acts (x) : (R.symm.trans L) (R x) = L x := congrArg L (R.symm_apply_apply x)
  refine ⟨hv, h, l, r, hl, hr, h₁, h₂, R.symm.trans L, acts, ?_, fun a₀ ↦ ?_⟩
  · intro e' he
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := R.surjective y
    exact (he x).trans (acts x).symm
  obtain ⟨x, rfl⟩ := trivialKanFibrations_surjective_app hl (op ⦋0⦌) a₀
  have hclass : (R.symm.trans L).symm (π₀.mk (l.app (op ⦋0⦌) x)) =
      π₀.mk (r.app (op ⦋0⦌) x) := by
    apply (Equiv.symm_apply_eq _).2
    exact (acts (π₀.mk x)).symm
  intro z
  have hz : p.app (op ⦋0⦌) z = t := fibre_projection p t (l.app (op ⦋0⦌) x)
  let y := r.app (op ⦋0⦌) x
  obtain ⟨e, he⟩ := fibre_edge p t K v hv h
    ((pullback.fst (P ≫ p) j).app (op ⦋0⦌) x) z hz y
    (ConcreteCategory.congr_hom (congr_app h₁ _) x)
    (ConcreteCategory.congr_hom (congr_app h₂ _) x)
  have hc : (abelianCohomologySetEquivHom hX t (m + 3) A).symm
      (homMk ((e.map p).ofEq hz hv)) = π₀.mk y := by
    apply (Equiv.symm_apply_eq _).2
    exact (congrArg homMk he.symm).trans
      (ToposCohomologyGroups.cohomologySetEquivHom_mk t K y).symm
  refine ⟨⟨hz, e, (congrArg (abelianCohomologySetEquivHom hX t (m + 3) A) hclass).trans ((Equiv.symm_apply_eq _).mp hc).symm⟩, ?_⟩
  exact (hasSection_iff_bandedGerbeClass_eq_zero hX ht m A v hv hi z hz e).trans
    (by rw [hc]; exact iff_of_eq (congrArg (fun a : abelianCohomologySet hX t (m + 3) A => (Additive.ofMul a : Additive (abelianCohomologySet hX t (m + 3) A)) = 0) hclass.symm))

end HigherToposTheory.RelativeBandFunctor
end

section
open HigherToposTheory.BandedGerbeLemma72225
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))

set_option maxHeartbeats 1900000 in
set_option backward.isDefEq.respectTransparency false in
def determinesMark (R : EMBand hX ht m A) (v : (bandedGerbes hX ht A m) _⦋0⦌)
    : Prop :=
    letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let A₀ := HomotopyCategory.objEquiv A.X
    let χ := relativeBandFunctor hX m
    let c := finalBandObject hX ht A
    ∃ (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌),
    let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f
    let g := unbandedGerbeSliceVertex f
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    ∃ (r₀ : BandedRelativeGerbe hX ht m A S g) (_ : HEq r₀ R)
      (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c),
    let D := gerbeBandDescentData hX m f
    let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ sliceAt X S))
    let G := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let μ' := eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f))
      (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ
    (pullback.fst χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v = f ∧
    ((pullback.snd χ (nerveMap (Over.forget c))).app (op ⦋0⦌) v).obj 0 = Over.mk μ' ∧
    let expected :=
      (J ⋙ G).map (homMk ((nativeSphere hX ht m A r₀).transportedTruncation D.hq D.hlim)) ≫
        homMk r₀.pA
    G.map (homMk D.totalTruncationEdge) ≫ fixedBandMarkCoefficientMap hX ht A (Iso.refl _) μ = expected ∧
    ∀ ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c,
      G.map (homMk D.totalTruncationEdge) ≫ fixedBandMarkCoefficientMap hX ht A (Iso.refl _) ν =
        expected → ν = μ
end
set_option maxHeartbeats 1200000 in
theorem markedClassification
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) (D : EMBand hX ht m A) (h : classifies hX ht m A D) :
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, MarksBand hX ht m A D v ∧ determinesMark hX ht m A D v ∧ IsFinal E v ∧ i.app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let P := simplicialOvercategoryProjection a
      let Q := simplicialOvercategoryProjection b
      let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let M := pullback (P ≫ p) j
      ∃ (hv : p.app (op ⦋0⦌) v = K) (h : a ≫ p = b) (l : M ⟶ pullback p j) (r : M ⟶ rightMappingSpace t K),
        trivialKanFibrations l ∧ trivialKanFibrations r ∧
        l ≫ pullback.fst p j = pullback.fst (P ≫ p) j ≫ P ∧
        r ≫ pullback.fst Q j = pullback.fst (P ≫ p) j ≫
          simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
        ∃ e : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
          (∀ x : π₀ M, e (mapπ₀ r x) = mapπ₀ l x) ∧
          (∀ e' : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
            (∀ x : π₀ M, e' (mapπ₀ r x) = mapπ₀ l x) → e' = e) ∧
          ∀ a₀ : (pullback p j) _⦋0⦌,
          let z := (pullback.fst p j).app (op ⦋0⦌) a₀
          (∃ (hz : p.app (op ⦋0⦌) z = t) (d : Edge z v),
            abelianCohomologySetEquivHom hX t (m + 3) A (e.symm (π₀.mk a₀)) =
              homMk ((d.map p).ofEq hz hv)) ∧
          (Nonempty (HomotopyCategory.mk t ⟶
            HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔
            (Additive.ofMul (e.symm (π₀.mk a₀)) :
              Additive (abelianCohomologySet hX t (m + 3) A)) = 0) := by
  obtain ⟨v, hv, rest⟩ := h
  exact ⟨v, hv, uniqueMarkTrace hX ht m A D v hv, rest⟩
end HigherToposTheory.RelativeBandFunctor
end

section
open HigherToposTheory.BandedGerbeLemma72225
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
def markedResult
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) (D : EMBand hX ht m A) : Prop :=
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, MarksBand hX ht m A D v ∧ determinesMark hX ht m A D v ∧ IsFinal E v ∧ i.app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let P := simplicialOvercategoryProjection a
      let Q := simplicialOvercategoryProjection b
      let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let M := pullback (P ≫ p) j
      ∃ (hv : p.app (op ⦋0⦌) v = K) (h : a ≫ p = b) (l : M ⟶ pullback p j) (r : M ⟶ rightMappingSpace t K),
        trivialKanFibrations l ∧ trivialKanFibrations r ∧
        l ≫ pullback.fst p j = pullback.fst (P ≫ p) j ≫ P ∧
        r ≫ pullback.fst Q j = pullback.fst (P ≫ p) j ≫
          simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
        ∃ e : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
          (∀ x : π₀ M, e (mapπ₀ r x) = mapπ₀ l x) ∧
          (∀ e' : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
            (∀ x : π₀ M, e' (mapπ₀ r x) = mapπ₀ l x) → e' = e) ∧
          ∀ a₀ : (pullback p j) _⦋0⦌,
          let z := (pullback.fst p j).app (op ⦋0⦌) a₀
          (∃ (hz : p.app (op ⦋0⦌) z = t) (d : Edge z v),
            abelianCohomologySetEquivHom hX t (m + 3) A (e.symm (π₀.mk a₀)) =
              homMk ((d.map p).ofEq hz hv)) ∧
          (Nonempty (HomotopyCategory.mk t ⟶
            HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔
            (Additive.ofMul (e.symm (π₀.mk a₀)) :
              Additive (abelianCohomologySet hX t (m + 3) A)) = 0)
set_option maxHeartbeats 1200000 in
theorem directMarkedResult
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) (D : EMBand hX ht m A) :
    markedResult hX ht m A D :=
  markedClassification hX ht m A D (directClassification hX ht m A D)
end HigherToposTheory.RelativeBandFunctor
end
