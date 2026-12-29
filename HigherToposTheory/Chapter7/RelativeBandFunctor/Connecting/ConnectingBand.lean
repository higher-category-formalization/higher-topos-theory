module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.CoefficientRealization
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SphereFibreComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests
import HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import HigherToposTheory.Foundations.NaturalMonoidStructures
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter6.RelativeHomotopyOriginalBoundary
import HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter6.SlicePullbackSquares
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter7.GerbeObstruction.ExistenceAndPullback
import Mathlib.CategoryTheory.EqToHom

/-!
# The band of the Eilenberg–Mac Lane arrow

Transport the coefficient along the connecting isomorphism of HTT
Remark 6.5.1.5, retaining the sphere, unit and coefficient projection
of the resulting band as in the proof of Theorem 7.2.2.26.
-/

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
open AbelianSheafCohomology
variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]

variable [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal]
open GerbeObstructionConstruction
open RelativeHomotopyActionReconciliation
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem bandMul {x y : X _⦋0⦌} (f : Edge x y)
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    {m : ℕ} (t : SphereTruncation (overcategoryVertex f) (m+2))
    {w : (pointSlice X x) _⦋0⦌} [T : GrpObj (HomotopyCategory.mk w)]
    (k : (sphereSliceProjection f).app (op ⦋0⦌) t.object = w)
    (A : CommGrp (discreteObjectsCategory X))
    (p : (mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).obj
      (HomotopyCategory.mk w) ≅ HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val)
    (R : pointSlice (pointSlice X y) (overcategoryVertex f) ⟶ X)
    (hR : sphereSliceProjection f ≫ simplicialOvercategoryProjection (pointClass x) = R) :
    let Q := sphereSliceProjection f
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))
    letI := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t Q
      (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
    letI := π.monObjObj (HomotopyCategory.mk w)
    letI := commGrpUnderlyingGrpObj A
    IsMonHom (homMk (t.unit.map Q) ≫ eqToHom (congrArg HomotopyCategory.mk k)) →
    IsMonHom p.hom →
    have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX y)
      (overcategoryVertex f)).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (pointSlice (pointSlice X y) (overcategoryVertex f)).HomotopyCategory :=
      .ofHasFiniteProducts
    letI := sphereEvaluationGrpObj t.cone_restrict t.isLimit
    ∃ (v : Edge (cotensorEvaluation t.cone t.cone_restrict (boundaryLastVertex (m+2))) t.object)
      (r : (mapHomotopyCategory R).obj (HomotopyCategory.mk t.object) ≅
        HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val),
      v.edge = t.unit.edge ∧
      r.hom = eqToHom (congrArg (fun q : pointSlice (pointSlice X y) (overcategoryVertex f) ⟶ X =>
        (mapHomotopyCategory q).obj (HomotopyCategory.mk t.object)) hR.symm) ≫
        π.map (eqToHom (congrArg HomotopyCategory.mk k)) ≫ p.hom ∧
      ∀ W (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation t.cone t.cone_restrict (boundaryLastVertex (m+2)))),
        (mapHomotopyCategory R).map ((a*b) ≫ homMk v) ≫ r.hom =
          ((mapHomotopyCategory R).map (a ≫ homMk v) ≫ r.hom) *
          ((mapHomotopyCategory R).map (b ≫ homMk v) ≫ r.hom) := by
  subst R
  intro Q π ht hp hprod
  let : CartesianMonoidalCategory (pointSlice (pointSlice X y) (overcategoryVertex f)).HomotopyCategory :=
    .ofHasFiniteProducts
  have := preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f
  let : (mapHomotopyCategory Q).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  have h := (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation t).symm
  let v := t.unit.ofEq h.symm rfl
  let r := π.mapIso (eqToIso (congrArg HomotopyCategory.mk k)) ≪≫ p
  refine ⟨v,r,rfl,?_,?_⟩
  · erw [eqToHom_refl,Category.id_comp]
    rfl
  · let := commGrpUnderlyingGrpObj A
    exact postMul Q (simplicialOvercategoryProjection (pointClass x)) h v t.unit rfl k p.hom
      (G := sphereEvaluationGrpObj t.cone_restrict t.isLimit) (H := T) (Z := HomotopyCategory.mk
        (HomotopyCategory.objEquiv A.X).val) ht hp
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
open AbelianSheafCohomology
variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]

variable [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal]
open GerbeObstructionConstruction
open RelativeHomotopyActionReconciliation
open LowDegreeNonabelianCohomologyDim (IsGerbe)
set_option backward.isDefEq.respectTransparency false in
-- The band record retains the projected sphere, localization unit and coefficient edge together.
set_option maxHeartbeats 1600000 in
theorem bandAt {x y : X _⦋0⦌} (f : Edge x y)
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    {m : ℕ} (t : SphereTruncation (overcategoryVertex f) (m+2))
    {w : (pointSlice X x) _⦋0⦌} [T : GrpObj (HomotopyCategory.mk w)]
    (k : (sphereSliceProjection f).app (op ⦋0⦌) t.object = w)
    (A : CommGrp (discreteObjectsCategory X))
    (p : (mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).obj
      (HomotopyCategory.mk w) ≅ HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val)
    {z : X _⦋0⦌} (ht : IsFinal X z) (hx : IsFinal X x)
    (hg : IsGerbe (m+2) (overcategoryVertex f)) :
    let Q := sphereSliceProjection f
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))
    letI := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t Q
      (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
    letI := π.monObjObj (HomotopyCategory.mk w)
    letI := commGrpUnderlyingGrpObj A
    IsMonHom (homMk (t.unit.map Q) ≫ eqToHom (congrArg HomotopyCategory.mk k)) →
    IsMonHom p.hom →
    let R := simplicialOvercategoryProjection (pointClass (overcategoryVertex f)) ≫
      simplicialOvercategoryProjection (pointClass y)
    let hR : Q ≫ simplicialOvercategoryProjection (pointClass x) = R :=
      pointSliceMapTo_projection _ (pointProjection_vertex f)
    ∃ (B : BandedRelativeGerbe hX ht m A y (overcategoryVertex f))
      (e : Edge (R.app (op ⦋0⦌) t.object) (HomotopyCategory.objEquiv A.X).val),
      B.q = t.cone ∧ B.t_g = t.object ∧ B.τ.edge = t.unit.edge ∧ B.pA.edge = e.edge ∧
      homMk e = eqToHom (congrArg (fun q : pointSlice (pointSlice X y) (overcategoryVertex f) ⟶ X =>
        (mapHomotopyCategory q).obj (HomotopyCategory.mk t.object)) hR.symm) ≫
        π.map (eqToHom (congrArg HomotopyCategory.mk k)) ≫ p.hom := by
  intro Q π hu hp R hR
  obtain ⟨v,r,hv,hr,hm⟩ := bandMul hX f t k A p R hR hu hp
  let πE := simplicialOvercategoryProjection (pointClass y)
  let g_p := overcategoryVertex f
  let G_v := πE.app (op ⦋0⦌) g_p
  have hG_final : IsFinal X G_v := by rw [show G_v = x from pointProjection_vertex f]; exact hx
  let A_v := (HomotopyCategory.objEquiv A.X).val
  let t_p := t.object
  obtain ⟨pA,hpA⟩ := exists_edge_of_homotopyCategory_hom (show HomotopyCategory.mk (R.app (op ⦋0⦌) t.object) ⟶
    HomotopyCategory.mk A_v from r.hom)
  have hi : IsIso (homMk pA) := by rw [hpA]; exact inferInstanceAs (IsIso r.hom)
  obtain ⟨uG⟩ := exists_edge_of_isFinal ht G_v
  obtain ⟨uA⟩ := exists_edge_of_isFinal ht A_v
  have huG_iso : IsIso (homMk uG) := by
    have hT1 := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hG_final)).isTerminal_homotopyCategory.some
    have hT2 := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
    have hEq : homMk uG = (hT1.uniqueUpToIso hT2).hom := hT2.hom_ext _ _
    rw [hEq]; infer_instance
  have hcomm_sA : homMk ((overVertexEdgeStruct g_p t_p).map πE) ≫ homMk uG =
      homMk pA ≫ homMk uA := by
    have hT := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
    exact hT.hom_ext _ _
  obtain ⟨sA, hSqA⟩ := SliceClassification.exists_square_of_comp_eq
    ((overVertexEdgeStruct g_p t_p).map πE) pA uG uA hcomm_sA
  have hsA : IsPullbackSquare sA := by
    refine UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical sA ?_ ?_
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sA)
      rw [← hSqA.top]
      exact BandedRelativeGerbe.isEquivalenceEdge_of_isIso pA
        hi
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sA)
      rw [← hSqA.bottom]
      exact BandedRelativeGerbe.isEquivalenceEdge_of_isIso uG huG_iso
  have hvloc : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm v.edge) := by
    rw [hv]
    exact t.isLocalization
  refine ⟨⟨hg,t.cone,t.cone_restrict,t.isLimit,t.object,v,hvloc,pA,uG,uA,sA,hsA,hSqA,?_⟩,
    pA,rfl,rfl,hv,rfl,hpA.trans hr⟩
  dsimp only
  intro W a b
  rw [hpA]
  exact hm W a b
end
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
open AbelianSheafCohomology
open GerbeObstructionConstruction
open LowDegreeNonabelianCohomologyDim (IsGerbe)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
set_option backward.isDefEq.respectTransparency false in
theorem emGerbe {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    (m : ℕ) (p : ((ihom (Δ[1] : SSet.{u+1})).obj X) _⦋0⦌)
    (hp : IsEilenbergMacLaneObject (m+3) p) :
    IsGerbe (m+2) (overcategoryVertex (evaluatedEdge p)) := by
  let ep := evaluatedEdge p
  have hEM_arr : IsEilenbergMacLaneObject ((m + 2) + 1) (LeanFormalizations.Quasicategories.arrowVertexOfEdge ep) := by
    have hp_eq : LeanFormalizations.Quasicategories.arrowVertexOfEdge ep = p := by
      apply arrowVertex_ext
      have h1 := BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge ep
      have h2 := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p
      have h3 := arrowVertexEdge_edge_eq p
      exact h1.trans (h2.trans h3.symm)
    rwa [hp_eq]
  have hrel := GerbeCohomologyClassification.isRelativeNGerbe_of_isEilenbergMacLaneObject hX (m + 2) ep hEM_arr
  rw [LowDegreeNonabelianCohomologyDim.isGerbe_overcategoryVertex_iff hX ep]
  let ep' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm ep.edge))
  have hedge : ep'.edge = ep.edge := Equiv.apply_symm_apply SSet.yonedaEquiv ep.edge
  have hhom : AreHomotopic (SSet.yonedaEquiv.symm ep'.edge) (SSet.yonedaEquiv.symm ep.edge) := by
    rw [hedge]; exact AreHomotopic.refl _
  exact ⟨(isTruncatedMorphism_iff_of_areHomotopic hhom).1 hrel.2,
    (isNConnective_iff_of_areHomotopic hhom ((m + 2 : ℕ) : WithBot (WithTop ℕ))).1 hrel.1⟩
end
end HigherToposTheory
end

section
open CategoryTheory
namespace HigherToposTheory
theorem rigidComposite {C D : Type*} [Category* C] [Category* D]
    (π : C ⥤ D) {a b c : C} {x y z : D}
    (h : x = π.obj a) (k : a = b) (J : c ≅ b) (j : y ≅ π.obj c) (l : y = z)
    (f : x ⟶ z) (hf : f = eqToHom h ≫ π.map (eqToHom k) ≫ π.map J.inv ≫ j.inv ≫ eqToHom l) :
    ∀ u : z ⟶ z, f ≫ u = (eqToHom h ≫ π.map (eqToHom k) ≫ π.map J.inv ≫ j.inv ≫ eqToHom l) ↔
      u = 𝟙 _ := by
  have : IsIso f := by rw [hf]; infer_instance
  intro u
  rw [← hf]
  exact ⟨fun hu => (cancel_epi f).mp (hu.trans (Category.comp_id f).symm),
    fun hu => by rw [hu, Category.comp_id]⟩
end HigherToposTheory
end

section
open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section
open RelativeHomotopyBoundary
attribute [local instance] quasicategory_simplicialOvercategory
open LeanFormalizations.Quasicategories
open AbelianSheafCohomology

variable {X : SSet.{u+1}} [X.Quasicategory] (hX : IsInfinityTopos.{u,u+1} X)
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]

variable [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal]

set_option backward.isDefEq.respectTransparency false in
theorem emFactor {x y : X _⦋0⦌} {f : Edge x y} (hx : IsFinal X x)
    [CartesianMonoidalCategory (pointSlice X y).HomotopyCategory]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    [P.fibreFunctor.Monoidal] (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    {a t : (pointSlice X y) _⦋0⦌} (v : Edge a t)
    (hv : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm v.edge))
    [GrpObj (HomotopyCategory.mk a)] [GrpObj (HomotopyCategory.mk t)]
    (hm : IsMonHom (homMk v)) :
    let B := (eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m).obj
        (HomotopyCategory.mk (abelianEMObject hX (m+2) A))
    letI := (discreteObjectsInclusion X).monObjObj A.X
    letI := (discreteObjectsInclusion X).monObjObj B.X
    letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk a)
    letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
    ∀ (i : (discreteObjectsInclusion X).obj B.X ≅ P.fibreFunctor.obj (HomotopyCategory.mk a)),
      IsMonHom i.hom →
      ∃ j : (discreteObjectsInclusion X).obj A.X ≅ P.fibreFunctor.obj (HomotopyCategory.mk t),
        j.hom = (coefficientUnderlying hX m A).hom ≫ i.hom ≫ P.fibreFunctor.map (homMk v) ∧
          IsMonHom j.hom := by
  intro B i hi
  let := (discreteObjectsInclusion X).monObjObj A.X
  let := (discreteObjectsInclusion X).monObjObj B.X
  let := P.fibreFunctor.monObjObj (HomotopyCategory.mk a)
  let := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
  obtain ⟨j, hj, hmon⟩ := throughUnit hX hx P B v hv hm i hi
  exact ⟨coefficientUnderlying hX m A ≪≫ j, congrArg ((coefficientUnderlying hX m A).hom ≫ ·) hj,
    isMonHom_comp (coefficientAtMon hX m A) hmon⟩

set_option backward.isDefEq.respectTransparency false in
def emInput {x y : X _⦋0⦌} {f : Edge x y}
    [CartesianMonoidalCategory (pointSlice X y).HomotopyCategory]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    [P.fibreFunctor.Monoidal] (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (he : (arrowVertexEdge (abelianEMObject hX (m+2) A).val).edge = f.edge)
    (s : SphereTruncation y (m+2)) :
    let B := (eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m).obj
        (HomotopyCategory.mk (abelianEMObject hX (m+2) A))
    letI := sphereEvaluationGrpObj s.cone_restrict s.isLimit
    letI := (discreteObjectsInclusion X).monObjObj B.X
    letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk
      (cotensorEvaluation s.cone s.cone_restrict (boundaryLastVertex (m+2))))
    { i : (discreteObjectsInclusion X).obj B.X ≅ P.fibreFunctor.obj (HomotopyCategory.mk
      (cotensorEvaluation s.cone s.cone_restrict (boundaryLastVertex (m+2)))) // IsMonHom i.hom } :=
  familyIso hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 m (abelianEMObject hX (m+2) A)
    he P s.cone_restrict s.isLimit

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem emSource {x y : X _⦋0⦌} {f : Edge x y}
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (hx : IsFinal X x) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (he : (arrowVertexEdge (abelianEMObject hX (m+2) A).val).edge = f.edge)
    (s : SphereTruncation y (m+2))
    (hU : PreservesFiniteProducts (mapHomotopyCategory P.functor))
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (s.unit.map P.functor).edge))
    [T : GrpObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) s.object))] :
    letI := projectedGroup hX s P.functor hU
    IsMonHom (homMk (s.unit.map P.functor)) →
    have := (isInfinityTopos_simplicialOvercategory hX y).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (pointSlice X y).HomotopyCategory := .ofHasFiniteProducts
    have := P.preservesFiniteProducts_fibreFunctor hX.connectivityAmbient.admitsFiniteColimits_op hx
    letI : P.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let i := (emInput hX P m A he s).val
    letI := (discreteObjectsInclusion X).monObjObj A.X
    letI : GrpObj (P.fibreFunctor.obj (HomotopyCategory.mk s.object)) :=
      (mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).grpObjObj
        (G := HomotopyCategory.mk (P.functor.app (op ⦋0⦌) s.object))
    ∃ (v : Edge (cotensorEvaluation s.cone s.cone_restrict (boundaryLastVertex (m+2))) s.object)
      (j : (discreteObjectsInclusion X).obj A.X ≅
        P.fibreFunctor.obj (HomotopyCategory.mk s.object)),
      v.edge = s.unit.edge ∧
      j.hom = (coefficientUnderlying hX m A).hom ≫ i.hom ≫ P.fibreFunctor.map (homMk v) ∧
      IsMonHom j.hom := by
  intro ht hp hpres i
  let : CartesianMonoidalCategory (pointSlice X y).HomotopyCategory := .ofHasFiniteProducts
  let : P.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  obtain ⟨G, v, hv, hG, h⟩ := sourceFibre hX P hx s hU hL (T := T) ht
  let := sphereEvaluationGrpObj s.cone_restrict s.isLimit
  have hloc : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm v.edge) := by
    rw [hv]
    exact s.isLocalization
  obtain ⟨j, hj, hmon⟩ := emFactor hX hx P m A v hloc hG i (emInput hX P m A he s).property
  refine ⟨v, j, hv, hj, ?_⟩
  erw [← h]
  exact hmon

section SourceAndReturnChart

variable {x y : X _⦋0⦌} {f : Edge x y}
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (hx : IsFinal X x) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (he : (arrowVertexEdge (abelianEMObject hX (m+2) A).val).edge = f.edge)
    (s : SphereTruncation y (m+2))
    (U : pointSlice X y ⟶ pointSlice X x)
    (hP : P.functor = U)
    (hU : PreservesFiniteProducts (mapHomotopyCategory U))
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (s.unit.map U).edge))
    (T : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)))
    (ht : letI := projectedGroup hX s U hU
          letI := T
          IsMonHom (homMk (s.unit.map U)))

include hX P hx m A he s U hP hU hL T ht in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem sourceChart :
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))
    letI := T
    letI := (discreteObjectsInclusion X).monObjObj A.X
    letI := π.grpObjObj (G := HomotopyCategory.mk (U.app (op ⦋0⦌) s.object))
    have := (isInfinityTopos_simplicialOvercategory hX y).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (pointSlice X y).HomotopyCategory := .ofHasFiniteProducts
    have := P.preservesFiniteProducts_fibreFunctor hX.connectivityAmbient.admitsFiniteColimits_op hx
    letI : P.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let i := (emInput hX P m A he s).val
    let c : P.fibreFunctor.obj (HomotopyCategory.mk s.object) =
        π.obj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)) :=
      congrArg (fun q : pointSlice X y ⟶ pointSlice X x =>
        π.obj (HomotopyCategory.mk (q.app (op ⦋0⦌) s.object))) hP
    ∃ (v : Edge (cotensorEvaluation s.cone s.cone_restrict (boundaryLastVertex (m+2))) s.object)
      (j : (discreteObjectsInclusion X).obj A.X ≅
        π.obj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object))),
      v.edge = s.unit.edge ∧
      j.hom = (coefficientUnderlying hX m A).hom ≫ i.hom ≫ P.fibreFunctor.map (homMk v) ≫
        eqToHom c ∧
      IsMonHom j.hom := by
  subst U
  intro π hp hpres i c
  obtain ⟨v, j, hv, hj, hmon⟩ := emSource hX P hx m A he s hU hL (T := T) ht
  refine ⟨v, j, hv, ?_, hmon⟩
  erw [eqToHom_refl, Category.comp_id]
  exact hj

open GerbeObstructionConstruction

include hX P hx m A he s U hP hU hL T ht in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem returnChart {w : (pointSlice X x) _⦋0⦌}
    [G : GrpObj (HomotopyCategory.mk w)]
    (J : HomotopyCategory.mk (U.app (op ⦋0⦌) s.object) ≅ HomotopyCategory.mk w)
    (hJ : letI := T
          IsMonHom J.inv) :
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))
    letI := π.monObjObj (HomotopyCategory.mk w)
    letI := commGrpUnderlyingGrpObj A
    let j := (sourceChart hX P hx m A he s U hP hU hL T ht).choose_spec.choose
    ∃ p : π.obj (HomotopyCategory.mk w) ≅ HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val,
      p.hom = π.map J.inv ≫ j.inv ≫ eqToHom (congrArg (discreteObjectsInclusion X).obj
        (HomotopyCategory.objEquiv.symm_apply_apply A.X).symm) ∧ IsMonHom p.hom := by
  intro π j
  let := T
  exact markedReturn π J hJ A j
    (sourceChart hX P hx m A he s U hP hU hL T ht).choose_spec.choose_spec.2.2

end SourceAndReturnChart

section ConnectingBand

variable {x y : X _⦋0⦌} {f : Edge x y}
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    (hx : IsFinal X x) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (he : (arrowVertexEdge (abelianEMObject hX (m+3) A).val).edge = f.edge)
    (s : SphereTruncation y (m+3))
    (U : pointSlice X y ⟶ pointSlice X x)
    (hP : P.functor = U)
    (hU : PreservesFiniteProducts (mapHomotopyCategory U))
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (s.unit.map U).edge))
    (T : GrpObj (HomotopyCategory.mk (U.app (op ⦋0⦌) s.object)))
    (ht : letI := projectedGroup hX s U hU
          letI := T
          IsMonHom (homMk (s.unit.map U)))

open GerbeObstructionConstruction
open LowDegreeNonabelianCohomologyDim (IsGerbe)
open RelativeHomotopyActionReconciliation

include hX P hx m A he s U hP hU hL T ht in
set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
theorem bandFromConnecting {w : (pointSlice X x) _⦋0⦌}
    [G : GrpObj (HomotopyCategory.mk w)]
    (J : HomotopyCategory.mk (U.app (op ⦋0⦌) s.object) ≅ HomotopyCategory.mk w)
    (hJ : letI := T
          IsMonHom J.inv)
    (t : SphereTruncation (overcategoryVertex f) (m+2))
    (k : (sphereSliceProjection f).app (op ⦋0⦌) t.object = w)
    {z : X _⦋0⦌} (hz : IsFinal X z) (hg : IsGerbe (m+2) (overcategoryVertex f)) :
    let Q := sphereSliceProjection f
    let π := mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))
    letI := projectedGroup (isInfinityTopos_simplicialOvercategory hX y) t Q
      (preservesFiniteProducts_mapHomotopyCategory_sphereSliceProjection hX f)
    IsMonHom (homMk (t.unit.map Q) ≫ eqToHom (congrArg HomotopyCategory.mk k)) →
    let j := (sourceChart hX P hx (m+1) A he s U hP hU hL T ht).choose_spec.choose
    let R := simplicialOvercategoryProjection (pointClass (overcategoryVertex f)) ≫
      simplicialOvercategoryProjection (pointClass y)
    let hR : Q ≫ simplicialOvercategoryProjection (pointClass x) = R :=
      pointSliceMapTo_projection _ (pointProjection_vertex f)
    ∃ (B : BandedRelativeGerbe hX hz m A y (overcategoryVertex f))
      (e : Edge (R.app (op ⦋0⦌) t.object) (HomotopyCategory.objEquiv A.X).val),
      B.q = t.cone ∧ B.t_g = t.object ∧ B.τ.edge = t.unit.edge ∧ B.pA.edge = e.edge ∧
      homMk e = eqToHom (congrArg (fun q : pointSlice (pointSlice X y) (overcategoryVertex f) ⟶ X =>
        (mapHomotopyCategory q).obj (HomotopyCategory.mk t.object)) hR.symm) ≫
        π.map (eqToHom (congrArg HomotopyCategory.mk k)) ≫
          π.map J.inv ≫ j.inv ≫ eqToHom (congrArg (discreteObjectsInclusion X).obj
            (HomotopyCategory.objEquiv.symm_apply_apply A.X).symm) := by
  intro Q π hu j R hR
  obtain ⟨p, hp, hm⟩ := returnChart hX P hx (m+1) A he s U hP hU hL T ht J hJ
  obtain ⟨B, e, hq, ho, hv, ha, heq⟩ := bandAt hX f t k A p hz hx hg hu hm
  rw [hp] at heq
  exact ⟨B, e, hq, ho, hv, ha, heq⟩

end ConnectingBand

end
end HigherToposTheory
end
