module

public import HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes

import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.SpherePullbackTests

/-!
# Coefficients of the Eilenberg–Mac Lane arrow

Identify the band of the arrow in HTT Corollary 7.2.2.27 using the connecting
map of Remark 6.5.1.5.

- `coefficientCounit` fixes a single global homotopy-category counit before quantifying over `A`.
- `coefficientAt`, `coefficientUnderlying`, and `coefficientAtMon` evaluate that global counit at
  `A` and transport it to `X.HomotopyCategory`.
- `sourceFibre` identifies the fibre group of the source sphere truncation with the projected group.
- `throughUnit` transports an isomorphism from a discrete group object across a `0`-truncation edge
  in the slice pullback fibre.
- `markedReturn` returns the inverse connecting isomorphism to the underlying vertex of `A` with
  `commGrpUnderlyingGrpObj A`.
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

open RelativeHomotopyBoundary
open LeanFormalizations.Quasicategories
open AbelianSheafCohomology
open GerbeObstructionConstruction

attribute [local instance] quasicategory_simplicialOvercategory

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]

/-! ### Global counit and pointwise coefficient identification (`EmCounit`) -/

/-- A single global homotopy-category counit isomorphism for the Eilenberg–Mac Lane equivalence
in degree `m + 2`, chosen once before quantifying over the coefficient `A`. -/
@[expose] public def coefficientCounit (m : ℕ) :
    mapHomotopyCategory (eilenbergMacLaneCommGrpInverse hX m ≫ eilenbergMacLaneToCommGrp
      hX.connectivityAmbient (SiteSheafUniversalProperty.giraud hX).2.2.2 m) ≅
      mapHomotopyCategory (𝟙 (nerve (CommGrp (discreteObjectsCategory X)))) :=
  (areHomotopic_eilenbergMacLaneCommGrpInverse_comp hX m).nonempty_mapHomotopyCategory_iso.some

/-- Pointwise coefficient isomorphism obtained by evaluating the global `coefficientCounit hX m`
at `A`. -/
public def coefficientAt (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    A ≅ (eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m).obj
        (HomotopyCategory.mk (abelianEMObject hX (m + 2) A)) := by
  let F := (nerveAdjunction.counit.app (Cat.of (CommGrp (discreteObjectsCategory X)))).toFunctor
  have h (v : (nerve (CommGrp (discreteObjectsCategory X))) _⦋0⦌) :
      F.obj (HomotopyCategory.mk v) = nerveEquiv v :=
    (congrArg (fun w ↦ F.obj (HomotopyCategory.mk w))
      (nerveEquiv.symm_apply_apply v).symm).trans (counit_obj_nerveVertex _)
  let p := abelianEMObject hX (m + 2) A
  let t := eilenbergMacLaneToCommGrp hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 m
  exact (eqToIso (counit_obj_nerveVertex A)).symm ≪≫
    F.mapIso ((coefficientCounit hX m).app (HomotopyCategory.mk (nerveVertex A))).symm ≪≫
    eqToIso (h (t.app (op ⦋0⦌) p)) ≪≫
    (eqToIso (eilenbergMacLaneCommGrpFunctor_obj hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m p)).symm

/-! ### Source fibre group identification (`SourceFibre`) -/

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
theorem sourceFibre {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {x y : X _⦋0⦌} {f : Edge x y}
    [CartesianMonoidalCategory (pointSlice X x).HomotopyCategory]
    [(mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).Monoidal]
    (P : SlicePullback (pointClass x) (pointClass y) (SSet.yonedaEquiv.symm f.edge))
    (hx : IsFinal X x)
    {m : ℕ} (s : SphereTruncation y (m + 1))
    (hU : PreservesFiniteProducts (mapHomotopyCategory P.functor))
    (hL : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (s.unit.map P.functor).edge))
    [T : GrpObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) s.object))] :
    letI := projectedGroup hX s P.functor hU
    IsMonHom (homMk (s.unit.map P.functor)) →
    have := (isInfinityTopos_simplicialOvercategory hX y).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (pointSlice X y).HomotopyCategory := .ofHasFiniteProducts
    have := P.preservesFiniteProducts_fibreFunctor
      hX.connectivityAmbient.admitsFiniteColimits_op hx
    letI : P.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := sphereEvaluationGrpObj s.cone_restrict s.isLimit
    ∃ (G : GrpObj (HomotopyCategory.mk s.object))
      (v : Edge (cotensorEvaluation s.cone s.cone_restrict (boundaryLastVertex (m + 1))) s.object),
      letI := G
      v.edge = s.unit.edge ∧ IsMonHom (homMk v) ∧
      P.fibreFunctor.grpObjObj (G := HomotopyCategory.mk s.object) =
        (mapHomotopyCategory (simplicialOvercategoryProjection (pointClass x))).grpObjObj
          (G := HomotopyCategory.mk (P.functor.app (op ⦋0⦌) s.object)) := by
  intro ht hp hpres
  let : CartesianMonoidalCategory (pointSlice X y).HomotopyCategory := .ofHasFiniteProducts
  let : (mapHomotopyCategory P.functor).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  obtain ⟨G, v, hv, hG, h⟩ := imageTruncation hX (isInfinityTopos_simplicialOvercategory hX x)
    s P.functor hU hL (T := T) ht
  let : P.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : (mapHomotopyCategory (P.functor ≫
      simplicialOvercategoryProjection (pointClass x))).Monoidal :=
    inferInstanceAs P.fibreFunctor.Monoidal
  exact ⟨G, v, hv, hG, imageCompose P.functor (simplicialOvercategoryProjection (pointClass x))
    (x := s.object) (G := G) (H := T) h⟩

/-! ### Transport through the truncation unit and underlying coefficient (`ThroughUnit`) -/

variable [CartesianMonoidalCategory X.HomotopyCategory] [(discreteObjectsInclusion X).Monoidal]

set_option backward.isDefEq.respectTransparency false in
include hX in
public theorem throughUnit {x y : X _⦋0⦌} {f : Edge x y} (hx : IsFinal X x)
    [CartesianMonoidalCategory (pointSlice X y).HomotopyCategory]
    (P : SlicePullback (SSet.const x) (SSet.const y) (SSet.yonedaEquiv.symm f.edge))
    [P.fibreFunctor.Monoidal] (A : CommGrp (discreteObjectsCategory X))
    {a t : (pointSlice X y) _⦋0⦌} (v : Edge a t)
    (hv : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm v.edge))
    [GrpObj (HomotopyCategory.mk a)] [GrpObj (HomotopyCategory.mk t)]
    (hm : IsMonHom (homMk v))
    (i : (discreteObjectsInclusion X).obj A.X ≅ P.fibreFunctor.obj (HomotopyCategory.mk a)) :
    letI := (discreteObjectsInclusion X).monObjObj A.X
    letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk a)
    letI := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
    IsMonHom i.hom →
    ∃ j : (discreteObjectsInclusion X).obj A.X ≅ P.fibreFunctor.obj (HomotopyCategory.mk t),
      j.hom = i.hom ≫ P.fibreFunctor.map (homMk v) ∧ IsMonHom j.hom := by
  intro hi
  have hiso : IsIso (P.fibreFunctor.map (homMk v)) := by
    have h := isLocalizationMorphism_arrow hX hx P hv
    refine isIso_homMk_of_isLocalizationMorphism_zero h ?_
    exact isTruncatedObject_of_iso_discrete _ i
  let := P.fibreFunctor.monObjObj (HomotopyCategory.mk a)
  let := P.fibreFunctor.monObjObj (HomotopyCategory.mk t)
  let := (discreteObjectsInclusion X).monObjObj A.X
  have h : IsMonHom (P.fibreFunctor.map (homMk v)) := inferInstance
  exact ⟨i ≪≫ @asIso _ _ _ _ _ hiso, rfl, isMonHom_comp hi h⟩

@[expose] public def coefficientUnderlying (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    (discreteObjectsInclusion X).obj A.X ≅ (discreteObjectsInclusion X).obj
      ((eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m).obj
          (HomotopyCategory.mk (abelianEMObject hX (m + 2) A))).X :=
  (discreteObjectsInclusion X).mapIso ((CommGrp.forget _).mapIso (coefficientAt hX m A))

omit [X.Quasicategory] in
public theorem coefficientAtMon (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    let B := (eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
      (SiteSheafUniversalProperty.giraud hX).2.2.2 m).obj
        (HomotopyCategory.mk (abelianEMObject hX (m + 2) A))
    letI := (discreteObjectsInclusion X).monObjObj A.X
    letI := (discreteObjectsInclusion X).monObjObj B.X
    IsMonHom (coefficientUnderlying hX m A).hom := by
  let B := (eilenbergMacLaneCommGrpFunctor hX.connectivityAmbient
    (SiteSheafUniversalProperty.giraud hX).2.2.2 m).obj
      (HomotopyCategory.mk (abelianEMObject hX (m + 2) A))
  let := (discreteObjectsInclusion X).monObjObj A.X
  let := (discreteObjectsInclusion X).monObjObj B.X
  exact ((discreteObjectsInclusion X).mapGrp.map
    ((CommGrp.forget₂Grp _).map (coefficientAt hX m A).hom)).hom.isMonHom_hom

/-! ### Inverse return to the underlying coefficient vertex (`MarkedReturn`) -/

public theorem markedReturn {D : Type*} [Category D] [CartesianMonoidalCategory D]
    (π : D ⥤ X.HomotopyCategory) [π.Monoidal] {v w : D} [GrpObj v] [GrpObj w]
    (J : v ≅ w) (hJ : IsMonHom J.inv) (A : CommGrp (discreteObjectsCategory X))
    (j : (discreteObjectsInclusion X).obj A.X ≅ π.obj v) :
    letI := (discreteObjectsInclusion X).monObjObj A.X
    letI := π.monObjObj v
    letI := π.monObjObj w
    letI := commGrpUnderlyingGrpObj A
    IsMonHom j.hom →
    ∃ p : π.obj w ≅ HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val,
      p.hom = π.map J.inv ≫ j.inv ≫ eqToHom (congrArg (discreteObjectsInclusion X).obj
        (HomotopyCategory.objEquiv.symm_apply_apply A.X).symm) ∧ IsMonHom p.hom := by
  intro hj
  let := (discreteObjectsInclusion X).monObjObj A.X
  let := π.monObjObj v
  let := π.monObjObj w
  let := commGrpUnderlyingGrpObj A
  let c : (discreteObjectsInclusion X).obj A.X ≅
      HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val :=
    eqToIso (congrArg (discreteObjectsInclusion X).obj
      (HomotopyCategory.objEquiv.symm_apply_apply A.X).symm)
  have hc : IsMonHom c.hom := isMonHom_ofIso c
  have hi : IsMonHom j.inv := inferInstance
  have hm : IsMonHom (π.map J.inv) := inferInstance
  exact ⟨π.mapIso J.symm ≪≫ j.symm ≪≫ c, rfl, isMonHom_comp hm (isMonHom_comp hi hc)⟩

end

end HigherToposTheory
