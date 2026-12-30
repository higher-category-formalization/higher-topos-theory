module

import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.NerveTriangleLifts
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import all HigherToposTheory.Chapter7.GerbeCohomologyClassification
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Descent
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence

/-! # Sphere cotensors over a fixed arrow

Comparison of the slice cotensors with cotensors of arrows over a prescribed base edge.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    boundaryLastVertex componentSubcomplex componentSubcomplexMap componentSubcomplexMap_ι
    componentSubcomplex_kanComplex cylinderMappingFiberComponentsEquiv_mk
    cylinderMappingFiberHomEquiv cylinderMappingFiberVertexEquiv
    cylinderToPrefixPointJoin_zero_comp_std exists_edge_of_homotopyCategory_hom
    factors_componentSubcomplex_iff hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    leftMappingSpace leftMappingSpaceHomEquiv leftMappingSpaceHomEquiv_naturality
    leftMappingSpaceMap leftMappingSpaceMap_comp leftMappingSpaceMap_homEquiv
    leftMappingSpaceMap_id leftMappingSpaceToCylinderFiber
    leftMappingSpaceToCylinderFiber_computation leftMappingSpace_kanComplex
    mem_componentSubcomplex_iff mem_componentSubcomplex_obj_zero rightFibrations)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the iterated-slice comparison to the second join factor is the projection
from the double slice to the first slice. -/
private theorem iteratedOvercategoryJoinIso_comp_restrictInr {K L C : SSet.{u}}
    (p : L ⟶ C) (k : K ⟶ simplicialOvercategory p) :
    (iteratedOvercategoryJoinIso p k).hom ≫
      simplicialOvercategoryRestrict (simplicialJoinInr K L) (simplicialJoinInr_overcategoryJoinDiagram p k) =
        simplicialOvercategoryProjection k := by
  apply (simplicialOvercategoryHomEquiv p _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  have h := iteratedProbe_val p k (𝟙 (simplicialOvercategory k))
  change simplicialJoinBifunctor.map (𝟙 _ ×ₘ simplicialJoinInr K L) ≫
      overcategoryJoinDiagram _ (iteratedProbe p k _ (𝟙 _)) = _
  rw [h, ← Category.assoc]
  have hAssoc : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory k) ×ₘ simplicialJoinInr K L) ≫
      (joinAssoc (simplicialOvercategory k) K L).inv =
      simplicialJoinBifunctor.map (simplicialJoinInl (simplicialOvercategory k) K ×ₘ 𝟙 L) := by
    apply (cancel_mono (joinAssoc (simplicialOvercategory k) K L).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator _ _ _).symm
  rw [hAssoc, ← overcategoryJoinDiagram_comp]
  have hProjection := (simplicialJoinInl_overcategoryJoinDiagram k (𝟙 _)).trans (Category.id_comp _)
  exact congrArg (overcategoryJoinDiagram p) hProjection

set_option backward.isDefEq.respectTransparency false in
/-- The iterated-slice comparison sends a cone vertex to the vertex of its ambient cone. -/
private theorem iteratedOvercategoryJoinIso_app_coneSliceVertex {K L C : SSet.{u}}
    (p : L ⟶ C) {k : K ⟶ simplicialOvercategory p}
    (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory p)
    (hq : simplicialJoinInr _ _ ≫ q = k) :
    (iteratedOvercategoryJoinIso p k).hom.app (op ⦋0⦌) (coneSliceVertex q hq) =
      coneSliceVertex (overcategoryAmbientCone p q)
        (by rw [simplicialJoinInr_overcategoryAmbientCone, hq]) := by
  apply (simplicialOvercategoryVertexEquiv (overcategoryJoinDiagram p k)).injective
  apply Subtype.ext
  conv_rhs => rw [coneSliceVertex, Equiv.apply_symm_apply]
  dsimp only
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    overcategoryAmbientCone_eq]
  change overcategoryJoinDiagram (overcategoryJoinDiagram p k)
    (SSet.yonedaEquiv.symm (coneSliceVertex q hq) ≫ (iteratedOvercategoryJoinIso p k).hom) = _
  rw [overcategoryJoinDiagram_iteratedOvercategoryJoinIso]
  apply congrArg (_ ≫ ·)
  apply congrArg (overcategoryJoinDiagram p)
  have hv : (simplicialOvercategoryVertexEquiv k (coneSliceVertex q hq)).val = q := by
    rw [coneSliceVertex, Equiv.apply_symm_apply]
  rw [simplicialOvercategoryVertexEquiv_apply_val] at hv
  exact hv


private theorem quasicategory_fixedTargetArrowFiber {C : SSet.{u}} [C.Quasicategory]
    (p : (Δ[0] : SSet.{u}) ⟶ C) : (fixedTargetArrowFiber p).Quasicategory := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  have : InnerFibration (pullback.snd (arrowEndpoint C 1) p) :=
    ⟨SSet.innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (SSet.mem_innerFibrations _)⟩
  have : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  exact SSet.quasicategory_of_innerFibration (pullback.snd (arrowEndpoint C 1) p)

private abbrev FixedArrow {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) : SSet.{u + 1} :=
  fixedTargetArrowFiber
    (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) :
      (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)

private theorem ihom_map_comp_arrowEndpoint {C D : SSet.{u}} (F : C ⟶ D) (i : Fin 2) :
    (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint D i = arrowEndpoint C i ≫ F := by
  rw [← curry_uncurry ((ihom (Δ[1] : SSet.{u})).map F),
    LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have h1 : uncurry ((ihom (Δ[1] : SSet.{u})).map F) =
      uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj C)) ≫ F := by
    rw [← Category.id_comp ((ihom (Δ[1] : SSet.{u})).map F), uncurry_natural_right]
  rw [h1, ← Category.assoc]
  congr 1

private def fixedArrowEndpoint {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y)
    (i : Fin 2) {Z : X _⦋0⦌}
    (hEv : (arrowEndpoint X i).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = Z) :
    FixedArrow e ⟶ fixedTargetArrowFiber (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  pullback.lift
    (pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X i))
    (pullback.snd _ _)
    (by
      rw [Category.assoc, ihom_map_comp_arrowEndpoint, ← Category.assoc, pullback.condition,
        Category.assoc, SSet.const_comp, hEv])

private theorem overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint {X : SSet.{u + 1}}
    {S Y : X _⦋0⦌} (e : Edge S Y) (i : Fin 2) {Z : X _⦋0⦌}
    (hEv : (arrowEndpoint X i).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) = Z) :
    overcategoryToFixedTargetArrowFiber
        (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) ≫
      fixedArrowEndpoint e i hEv =
    (pointSliceMap (arrowEndpoint X i) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
      (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
        hEv)).hom) ≫
      overcategoryToFixedTargetArrowFiber (SSet.const Z) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowEndpoint, pullback.lift_fst, ← Category.assoc]
    conv_rhs => rw [Category.assoc, Category.assoc]
    change overcategoryArrow (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X i) =
      pointSliceMap (arrowEndpoint X i) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hEv)).hom ≫
        overcategoryArrow (SSet.const Z)
    have hEq : ∀ {a b : X _⦋0⦌} (hab : a = b),
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hab)).hom ≫ overcategoryArrow (SSet.const b) = overcategoryArrow (SSet.const a) := by
      intro a b hab; subst hab; simp
    exact (SliceClassification.pointSliceMap_overcategoryArrow
      (U := LeanFormalizations.Quasicategories.arrowVertexOfEdge e) (arrowEndpoint X i)).symm.trans
      (congrArg (pointSliceMap (arrowEndpoint X i)
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫ ·) (hEq hEv).symm)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def fixedArrowSwap {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    FixedArrow e ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry (lift (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ snd (FixedArrow e) Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ fst (FixedArrow e) Δ[1])) ≫
    uncurry (uncurry (pullback.fst (arrowEndpoint ((ihom (Δ[1] : SSet.{u + 1})).obj X) 1)
      (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)))))

private theorem fixedArrowSwap_target {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    fixedArrowSwap e ≫ arrowEndpoint X 1 = snd (FixedArrow e) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [fixedArrowSwap, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := FixedArrow e ⊗ Δ[1]) 1 ≫
      lift (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ snd (FixedArrow e) Δ[1])
        (lift (fst (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ fst (FixedArrow e) Δ[1])) =
      lift (snd (FixedArrow e) Δ[1])
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (FixedArrow e) Δ[1])) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [← Category.assoc, h1]
  have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (FixedArrow e) Δ[1]) ≫
      uncurry (pullback.fst (arrowEndpoint ((ihom (Δ[1] : SSet.{u + 1})).obj X) 1)
        (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))) =
      SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) := by
    have hfac : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (FixedArrow e) Δ[1]) =
        fst (FixedArrow e) Δ[1] ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := FixedArrow e) 1 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    rw [hfac, Category.assoc]
    change fst (FixedArrow e) Δ[1] ≫
      pullback.fst _ _ ≫ arrowEndpoint _ 1 = _
    rw [pullback.condition, SSet.comp_const, SSet.comp_const]
  have h3 : lift (snd (FixedArrow e) Δ[1])
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (FixedArrow e) Δ[1])) ≫
      uncurry (uncurry (pullback.fst _ _)) =
      lift (snd (FixedArrow e) Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) := by
    have hfac : lift (snd (FixedArrow e) Δ[1])
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (fst (FixedArrow e) Δ[1])) =
        lift (snd (FixedArrow e) Δ[1]) (𝟙 (FixedArrow e ⊗ Δ[1])) ≫
          ((Δ[1] : SSet.{u + 1}) ◁
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (fst (FixedArrow e) Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hfac, Category.assoc, ← uncurry_natural_left, h2]
    have hconst : (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) :
        FixedArrow e ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
        stdSimplex.isTerminalObj₀.from _ ≫
          SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hconst, uncurry_natural_left, ← Category.assoc]
    congr 1
  rw [h3, uncurry_yonedaEquiv_symm_arrowVertexOfEdge, lift_fst_assoc]

private def fixedArrowToArrowsOver {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    FixedArrow e ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver e :=
  pullback.lift (fixedArrowSwap e) (snd (FixedArrow e) Δ[1]) (fixedArrowSwap_target e)

private def fixedTargetOfSource {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    fixedTargetArrowFiber (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ ArrowsOver e :=
  pullback.lift (pullback.fst (arrowEndpoint X 1) (SSet.const S))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (by
      rw [pullback.condition, SSet.comp_const]
      have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          fixedTargetArrowFiber (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm e.edge = SSet.const S := by
        rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) (stdSimplex.obj₀Equiv.symm 0),
          Category.assoc, ← stdSimplex.δ_one_eq_const, e.δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      exact h0.symm)

private def fixedTargetOfTarget {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    fixedTargetArrowFiber (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ ArrowsOver e :=
  pullback.lift (pullback.fst (arrowEndpoint X 1) (SSet.const Y))
    (SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (by
      rw [pullback.condition, SSet.comp_const]
      have h1 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
          fixedTargetArrowFiber (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm e.edge = SSet.const Y := by
        rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from _) (stdSimplex.obj₀Equiv.symm 1),
          Category.assoc, ← stdSimplex.δ_zero_eq_const, e.δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      exact h1.symm)

private theorem overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource {X : SSet.{u + 1}}
    {S Y : X _⦋0⦌} (e : Edge S Y) :
    overcategoryToFixedTargetArrowFiber (SSet.const S) ≫ fixedTargetOfSource e =
      ArrowsOver.ofSource e := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedTargetOfSource, pullback.lift_fst, ArrowsOver.ofSource_toArrow]
  · rw [Category.assoc, fixedTargetOfSource, pullback.lift_snd, SSet.comp_const,
      ArrowsOver.ofSource_toInterval]

private theorem overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget {X : SSet.{u + 1}}
    {S Y : X _⦋0⦌} (e : Edge S Y) :
    overcategoryToFixedTargetArrowFiber (SSet.const Y) ≫ fixedTargetOfTarget e =
      ArrowsOver.ofTarget e := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedTargetOfTarget, pullback.lift_fst, ArrowsOver.ofTarget_toArrow]
  · rw [Category.assoc, fixedTargetOfTarget, pullback.lift_snd, SSet.comp_const,
      ArrowsOver.ofTarget_toInterval]

private theorem overcategoryToFixedTargetArrowFiber_comp_fixedArrowToArrowsOver {X : SSet.{u + 1}}
    {S Y : X _⦋0⦌} (e : Edge S Y) :
    (overcategoryToFixedTargetArrowFiber
        (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e)) ⊗ₘ
      𝟙 (Δ[1] : SSet.{u + 1})) ≫ fixedArrowToArrowsOver e =
    BandedGerbeEMAdapter.arrowSliceNatural e := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_fst,
      BandedGerbeEMAdapter.arrowSliceNatural, pullback.lift_fst, fixedArrowSwap,
      BandedGerbeEMAdapter.swapArrow, ← curry_natural_left]
    congr 1
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_snd,
      BandedGerbeEMAdapter.arrowSliceNatural, pullback.lift_snd]
    simp

private theorem ι₀_fixedArrowToArrowsOver {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    SSet.ι₀ ≫ fixedArrowToArrowsOver e =
      fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e) ≫
        fixedTargetOfSource e := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_fst, Category.assoc,
      fixedTargetOfSource, pullback.lift_fst, fixedArrowEndpoint, pullback.lift_fst,
      fixedArrowSwap, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_right, ← Category.assoc]
    have h1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ snd (FixedArrow e) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ fst (FixedArrow e) Δ[1])) =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := Δ[1] ⊗ FixedArrow e) 0 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [SSet.ι₀, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [h1]
    change uncurry (pullback.fst _ _) ≫ arrowEndpoint X 0 = _
    rw [← uncurry_natural_right]
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_snd, Category.assoc,
      fixedTargetOfSource, pullback.lift_snd, SSet.ι₀_snd, SSet.comp_const]

private theorem ι₁_fixedArrowToArrowsOver {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y) :
    SSet.ι₁ ≫ fixedArrowToArrowsOver e =
      fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e) ≫
        fixedTargetOfTarget e := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_fst, Category.assoc,
      fixedTargetOfTarget, pullback.lift_fst, fixedArrowEndpoint, pullback.lift_fst,
      fixedArrowSwap, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_right, ← Category.assoc]
    have h1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ snd (FixedArrow e) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ fst (FixedArrow e) Δ[1])) =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := Δ[1] ⊗ FixedArrow e) 1 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [SSet.ι₁, LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [h1]
    change uncurry (pullback.fst _ _) ≫ arrowEndpoint X 1 = _
    rw [← uncurry_natural_right]
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_snd, Category.assoc,
      fixedTargetOfTarget, pullback.lift_snd, SSet.ι₁_snd, SSet.comp_const]

private def fixedArrowEdge {X : SSet.{u + 1}} {S Y : X _⦋0⦌} (e : Edge S Y)
    (a : (FixedArrow e) _⦋0⦌) :
    Edge ((fixedTargetOfSource e).app (op ⦋0⦌)
        ((fixedArrowEndpoint e 0
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌) a))
      ((fixedTargetOfTarget e).app (op ⦋0⦌)
        ((fixedArrowEndpoint e 1
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌) a)) :=
  Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫ fixedArrowToArrowsOver e))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SlicePullback.δ_one_intervalEdge,
        Category.assoc, ι₀_fixedArrowToArrowsOver, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SlicePullback.δ_zero_intervalEdge,
        Category.assoc, ι₁_fixedArrowToArrowsOver, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)

private theorem fixedArrowEdge_naturality {X : SSet.{u + 1}} [X.Quasicategory]
    {S Y : X _⦋0⦌} (e : Edge S Y) {a b : (FixedArrow e) _⦋0⦌} (σ : Edge a b) :
    homMk (fixedArrowEdge e a) ≫
        homMk ((σ.map (fixedArrowEndpoint e 1
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e))).map
            (fixedTargetOfTarget e)) =
      homMk ((σ.map (fixedArrowEndpoint e 0
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e))).map
            (fixedTargetOfSource e)) ≫
        homMk (fixedArrowEdge e b) := by
  let σ' : (Δ[1] : SSet.{u + 1}) ⟶ FixedArrow e := SSet.yonedaEquiv.symm σ.edge
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ArrowsOver e :=
    lift (snd _ _ ≫ σ') (fst _ _) ≫ fixedArrowToArrowsOver e
  have hfst (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s =
        IntervalCorrespondence.intervalEdge (σ'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫
          fixedArrowToArrowsOver e := by
    rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
  refine homMk_comp_eq_of_square (s := s) ?_ ?_ ?_ ?_
  · rw [hfst, SlicePullback.edge_app_zero]
    exact Equiv.symm_apply_apply _ _
  · rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc, ← ι₀_fixedArrowToArrowsOver, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc, ← ι₁_fixedArrowToArrowsOver, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [hfst, SlicePullback.edge_app_one]
    exact Equiv.symm_apply_apply _ _

private theorem simplicialJoinInr_comp_associator_hom (A U D : SSet.{u}) :
    LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin A U) D ≫
        (LeanFormalizations.Quasicategories.simplicialJoinAssociator A U D).hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr U D ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr A
          (LeanFormalizations.Quasicategories.simplicialJoin U D) := by
  calc
    _ = (LeanFormalizations.Quasicategories.simplicialJoinInr U D ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
            (LeanFormalizations.Quasicategories.simplicialJoinInr A U ×ₘ 𝟙 D)) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinAssociator A U D).hom :=
      congrArg (· ≫ (LeanFormalizations.Quasicategories.simplicialJoinAssociator A U D).hom)
        (by rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp])
    _ = _ := by
      rw [Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Unified `FixedArrow` comparison lemma.**
Given a cone `c : Δ[0] ⋆ ∂Δ[m+3] ⟶ FixedArrow e` on the constant vertex of `sArr` whose endpoints
`fixedArrowEndpoint e 0` and `fixedArrowEndpoint e 1` agree with limit cones `q₀` in `X_{/S}` and
`q₁` in `X_{/Y}` (composed with `overcategoryToFixedTargetArrowFiber`), the apex edge of `c` in
`h(ArrowsOver e)` coincides with `rightConeOverEdgeOfCone` of any pointwise limit cone `R` on
`arrowEdgeRightDiagram m sArr`, conjugated by `rightConeSliceIso`s. -/
private theorem rightConeOverEdge_of_fixedArrowCone {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ}
    {S Y : X _⦋0⦌} {e : Edge S Y}
    {sArr : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hs_tgt : sArr ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
    (hd₀ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (sphereRightConeVertex m) = S)
    (hd₁ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (sphereRightConeVertex m) = Y)
    {R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hR : simplicialJoinInr _ _ ≫ R = arrowEdgeRightDiagram m sArr)
    (hlimR : IsLimitDiagram R)
    (hlimR₀ : IsLimitDiagram (R ≫ arrowEndpoint X 0))
    (hlimR₁ : IsLimitDiagram (R ≫ arrowEndpoint X 1))
    {v₀ : (sliceAt X S) _⦋0⦌} {v₁ : (sliceAt X Y) _⦋0⦌}
    {q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X S}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const v₀) (hlimq₀ : IsLimitDiagram q₀)
    {q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const v₁) (hlimq₁ : IsLimitDiagram q₁)
    (hEnd₀ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 =
      overcategoryJoinDiagram (SSet.const S) (SSet.const v₀))
    (hEnd₁ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 =
      overcategoryJoinDiagram (SSet.const Y) (SSet.const v₁))
    (c : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e)
    {v_s : (FixedArrow e) _⦋0⦌}
    (hc_base : simplicialJoinInr _ _ ≫ c = SSet.const v_s)
    (hv_s_fst : (pullback.fst (arrowEndpoint ((ihom (Δ[1] : SSet.{u + 1})).obj X) 1)
        (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))).app (op ⦋0⦌) v_s =
      SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) ((ihom (Δ[1] : SSet.{u + 1})).obj X)
        (curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr)))
    (hc₀ : c ≫ fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e) =
      q₀ ≫ overcategoryToFixedTargetArrowFiber (SSet.const S))
    (hc₁ : c ≫ fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e) =
      q₁ ≫ overcategoryToFixedTargetArrowFiber (SSet.const Y)) :
    have h0a : (fixedTargetOfSource e).app (op ⦋0⦌)
        ((fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌)
          (limitConeApex c)) =
        (ArrowsOver.ofSource e).app (op ⦋0⦌) (limitConeApex q₀) := by
      have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ u)) hc₀
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
      change ((fixedArrowEndpoint e 0 _).app (op ⦋0⦌) (limitConeApex c)) =
        (overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌) (limitConeApex q₀) at h1
      rw [h1]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _
    have h1a : (fixedTargetOfTarget e).app (op ⦋0⦌)
        ((fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌)
          (limitConeApex c)) =
        (ArrowsOver.ofTarget e).app (op ⦋0⦌) (limitConeApex q₁) := by
      have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ u)) hc₁
      rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
      change ((fixedArrowEndpoint e 1 _).app (op ⦋0⦌) (limitConeApex c)) =
        (overcategoryToFixedTargetArrowFiber (SSet.const Y)).app (op ⦋0⦌) (limitConeApex q₁) at h1
      rw [h1]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _
    have hr0_q0 : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const S) q₀ =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by
      rw [hEnd₀, simplicialJoinInr_overcategoryAmbientCone, hq₀]
    have hr1_q1 : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Y) q₁ =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by
      rw [hEnd₁, simplicialJoinInr_overcategoryAmbientCone, hq₁]
    have hv0_eq : rightConeSliceVertex hd₀ hr0_q0 = limitConeApex q₀ := by
      have h := rightConeSliceVertex_overcategoryAmbientCone (m := m) q₀ hq₀
      exact (rightConeSliceVertex_eq hEnd₀ hd₀ _ hr0_q0 _ rfl).trans h
    have hv1_eq : rightConeSliceVertex hd₁ hr1_q1 = limitConeApex q₁ := by
      have h := rightConeSliceVertex_overcategoryAmbientCone (m := m) q₁ hq₁
      exact (rightConeSliceVertex_eq hEnd₁ hd₁ _ hr1_q1 _ rfl).trans h
    homMk ((fixedArrowEdge e (limitConeApex c)).ofEq h0a h1a) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (eqToHom (congrArg HomotopyCategory.mk hv1_eq.symm) ≫
            (rightConeSliceIso hd₁ hr1_q1
              ((isLimitDiagram_overcategory_iff (SSet.const Y) q₁).1 hlimq₁)
              (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
              hlimR₁).hom) =
      homotopyCategoryMap (ArrowsOver.ofSource e)
          (eqToHom (congrArg HomotopyCategory.mk hv0_eq.symm) ≫
            (rightConeSliceIso hd₀ hr0_q0
              ((isLimitDiagram_overcategory_iff (SSet.const S) q₀).1 hlimq₀)
              (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
              hlimR₀).hom) ≫
        homMk (rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁) := by
  intro h0a h1a hr0_q0 hr1_q1 hv0_eq hv1_eq
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let v_e := LeanFormalizations.Quasicategories.arrowVertexOfEdge e
  let : (BandedGerbeEMAdapter.arrowSlice e).Quasicategory := quasicategory_simplicialOvercategory _
  let : (FixedArrow e).Quasicategory := quasicategory_fixedTargetArrowFiber _
  let : (fixedTargetArrowFiber (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_fixedTargetArrowFiber _
  let : (fixedTargetArrowFiber (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_fixedTargetArrowFiber _
  let F_e := overcategoryToFixedTargetArrowFiber (SSet.const v_e)
  let F_S := overcategoryToFixedTargetArrowFiber (SSet.const S)
  let F_Y := overcategoryToFixedTargetArrowFiber (SSet.const Y)
  have hR_inr : simplicialJoinInr (simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}))
      (Δ[0] : SSet.{u + 1}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).hom ≫ R = SSet.const v_e := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr
        (LeanFormalizations.Quasicategories.simplicialJoin _ _) _ ≫
      (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).hom ≫ R = SSet.const v_e
    rw [← Category.assoc, simplicialJoinInr_comp_associator_hom, Category.assoc]
    change simplicialJoinInr _ _ ≫ simplicialJoinInr _ _ ≫ R = SSet.const v_e
    rw [hR, ← const_sphereRightConeVertex, SSet.const_comp, arrowEdgeRightDiagram_vertex hs_tgt]
  let R_slice : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      BandedGerbeEMAdapter.arrowSlice e :=
    (simplicialOvercategoryHomEquiv (SSet.const v_e) _).symm ⟨_, hR_inr⟩
  have hR_amb : overcategoryAmbientCone (SSet.const v_e) R_slice = R := by
    rw [overcategoryAmbientCone_eq]
    change (LeanFormalizations.Quasicategories.simplicialJoinAssociator _ _ _).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const v_e) _ R_slice).1 = R
    dsimp only [R_slice]
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hlim_Rslice : IsLimitDiagram R_slice :=
    (isLimitDiagram_overcategory_iff (SSet.const v_e) R_slice).2 (hR_amb.symm ▸ hlimR)
  let R_fixed := R_slice ≫ F_e
  have hlim_Rfixed : IsLimitDiagram R_fixed :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const v_e)) R_slice).2
      hlim_Rslice
  -- Identify `simplicialJoinInr _ _ ≫ R_slice = SSet.const w_s` and `F_e w_s = v_s`.
  let sSwap : (Δ[1] : SSet.{u + 1}) ⟶ Arr :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry sArr)
  have hsSwap_tgt : stdSimplex.δ (0 : Fin 2) ≫ sSwap = SSet.const v_e := by
    have h1 := congrArg ((SSet.const (sphereRightConeVertex m) :
        (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone m) ≫ ·)
      (show arrowEdgeRightDiagram m sArr = sphereRightConeProj m ≫ sSwap from rfl)
    rw [← Category.assoc, sphereRightCone_const_vertex_comp_proj] at h1
    rw [← h1, SSet.const_comp, arrowEdgeRightDiagram_vertex hs_tgt]
  have hws_join : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
      (simplicialJoinStdIso 0 0).hom ≫ sSwap = SSet.const v_e := by
    rw [← Category.assoc, simplicialJoinInr_zero_zero_comp_stdIso, hsSwap_tgt]
  let w_s : (BandedGerbeEMAdapter.arrowSlice e) _⦋0⦌ :=
    (simplicialOvercategoryVertexEquiv (SSet.const v_e)).symm ⟨(simplicialJoinStdIso 0 0).hom ≫ sSwap, hws_join⟩
  have hRslice_base : simplicialJoinInr _ _ ≫ R_slice = SSet.const w_s := by
    apply (simplicialOvercategoryHomEquiv (SSet.const v_e) _).injective
    apply Subtype.ext
    change overcategoryJoinDiagram (SSet.const v_e) (simplicialJoinInr _ _ ≫ R_slice) =
      overcategoryJoinDiagram (SSet.const v_e) (SSet.const w_s)
    rw [← simplicialJoinInr_overcategoryAmbientCone, hR_amb, hR, overcategoryJoinDiagram_const_eq]
    dsimp only [arrowEdgeRightDiagram]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv sSwap = SSet.yonedaEquiv (overVertexEdge v_e w_s)
    dsimp only [overVertexEdge, w_s]
    rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hFe_ws : F_e.app (op ⦋0⦌) w_s = v_s := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hv_s_fst]
      apply congrArg SSet.yonedaEquiv.symm
      apply (arrowVertexEquiv Arr).injective
      apply SSet.yonedaEquiv.injective
      rw [arrowVertexEquiv_functionSpaceVertexEquiv]
      change (arrowVertexEdge ((overcategoryArrow (SSet.const v_e)).app (op ⦋0⦌) w_s)).edge =
        SSet.yonedaEquiv sSwap
      rw [arrowVertexEdge_overcategoryArrow]
      change SSet.yonedaEquiv (overVertexEdge v_e w_s) = SSet.yonedaEquiv sSwap
      dsimp only [overVertexEdge, w_s]
      rw [Equiv.apply_symm_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRfixed_base : simplicialJoinInr _ _ ≫ R_fixed = SSet.const v_s := by
    dsimp only [R_fixed]
    rw [← Category.assoc, hRslice_base, SSet.const_comp, hFe_ws]
  -- Obtain a cone morphism `κ : c ⟶ R_fixed` in `(FixedArrow e)_{/const v_s}` from terminality of `R_fixed`.
  have : (simplicialOvercategory (SSet.const v_s : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have tFixed := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim_Rfixed hRfixed_base))).isTerminal_homotopyCategory.some
  obtain ⟨κ, hκ⟩ := exists_edge_of_homMk_target (tFixed.from (HomotopyCategory.mk (coneSliceVertex c hc_base)))
  let σ : Edge (limitConeApex c) (limitConeApex R_fixed) :=
    (κ.map (simplicialOvercategoryProjection (SSet.const v_s))).ofEq
      (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex c hc_base)
      (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_fixed hRfixed_base)
  have hNat := fixedArrowEdge_naturality e σ
  -- Step 1: Identify `fixedArrowEdge e (limitConeApex R_fixed)` with `rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁`.
  let restArr : simplicialOvercategory (arrowEdgeRightDiagram m sArr) ⟶
      BandedGerbeEMAdapter.arrowSlice e :=
    simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
      (by rw [SSet.const_comp, arrowEdgeRightDiagram_vertex hs_tgt])
  have hApexRslice : limitConeApex R_slice = restArr.app (op ⦋0⦌) (coneSliceVertex R hR) := by
    apply (simplicialOvercategoryVertexEquiv (SSet.const v_e)).injective
    apply Subtype.ext
    dsimp only [limitConeApex, restArr]
    rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
      simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
    change overcategoryJoinDiagram (SSet.const v_e) (simplicialJoinInl _ _ ≫ R_slice) = _
    rw [overcategoryJoinDiagram_comp, const_sphereRightConeVertex]
    dsimp only [overcategoryJoinDiagram, R_slice]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    congr 1
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinAssociator
      (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})).inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h1 := (LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator
      (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
    exact (Iso.eq_comp_inv _).2 h1
  have hApexRfixed : limitConeApex R_fixed = F_e.app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) := by
    dsimp only [R_fixed, limitConeApex]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← hApexRslice]
  have hEdgeR : (fixedArrowEdge e (limitConeApex R_fixed)).edge =
      (rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁).edge := by
    rw [← rightConeOverEdgeOfCone_edge_eq hs_tgt hd₀ hd₁ hR]
    change SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge (limitConeApex R_fixed) ≫
        fixedArrowToArrowsOver e) =
      SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)) ≫
        BandedGerbeEMAdapter.arrowSliceNatural e)
    rw [hApexRfixed, ← overcategoryToFixedTargetArrowFiber_comp_fixedArrowToArrowsOver e,
      ← Category.assoc]
    apply congrArg (fun u ↦ SSet.yonedaEquiv (u ≫ fixedArrowToArrowsOver e))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, tensorHom_fst,
        lift_fst_assoc, lift_fst, SSet.const_comp]; rfl
    · change IntervalCorrespondence.intervalEdge _ ≫ snd _ _ =
        IntervalCorrespondence.intervalEdge _ ≫ (F_e ⊗ₘ 𝟙 Δ[1]) ≫ snd _ _
      rw [tensorHom_snd, Category.comp_id]
      simp only [IntervalCorrespondence.intervalEdge, lift_snd]
  have hSideSource (i : Fin 2) {Z : X _⦋0⦌}
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌) v_e = Z)
      {qZ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
      (hcZ : c ≫ fixedArrowEndpoint e i hEv = qZ ≫ overcategoryToFixedTargetArrowFiber (SSet.const Z)) :
      (fixedArrowEndpoint e i hEv).app (op ⦋0⦌) (limitConeApex c) =
        (overcategoryToFixedTargetArrowFiber (SSet.const Z)).app (op ⦋0⦌) (limitConeApex qZ) := by
    have h1 := congrArg (fun u ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ u)) hcZ
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
    exact h1
  have hSideTarget (i : Fin 2) {Z : X _⦋0⦌}
      (hdZ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌) v_e = Z) :
      (fixedArrowEndpoint e i hEv).app (op ⦋0⦌) (limitConeApex R_fixed) =
        (overcategoryToFixedTargetArrowFiber (SSet.const Z)).app (op ⦋0⦌)
          (rightConeSliceVertex hdZ
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e i hEv) (op ⦋0⦌))
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))
    rw [hApexRfixed]
    exact h1.trans (congrArg ((overcategoryToFixedTargetArrowFiber (SSet.const Z)).app (op ⦋0⦌))
      (rightConeOverEdgeOfCone_side_vertex hs_tgt i hdZ hEv hR))
  -- Step 2: Identify the two side edges of `hNat` with `rightConeSliceIso`s.
  have hSide (i : Fin 2) {Z : X _⦋0⦌}
      (hdZ : (arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i).app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
      (hEv : (arrowEndpoint X i).app (op ⦋0⦌) v_e = Z)
      {vZ : (sliceAt X Z) _⦋0⦌}
      {qZ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z}
      (hqZ : simplicialJoinInr _ _ ≫ qZ = SSet.const vZ)
      (hlimqZ : IsLimitDiagram qZ)
      (hlimRZ : IsLimitDiagram (R ≫ arrowEndpoint X i))
      (hEndZ : arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i =
        overcategoryJoinDiagram (SSet.const Z) (SSet.const vZ))
      (hcZ : c ≫ fixedArrowEndpoint e i hEv = qZ ≫ overcategoryToFixedTargetArrowFiber (SSet.const Z))
      (hrZ_qZ : simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X i)
      (hvZ_eq : rightConeSliceVertex hdZ hrZ_qZ = limitConeApex qZ) :
      let FZ := overcategoryToFixedTargetArrowFiber (SSet.const Z)
      let : (fixedTargetArrowFiber (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_fixedTargetArrowFiber _
      have hsrc := hSideSource i hEv hcZ
      have htgt := hSideTarget i hdZ hEv
      homMk ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt) =
        homotopyCategoryMap FZ
          (eqToHom (congrArg HomotopyCategory.mk hvZ_eq.symm) ≫
            (rightConeSliceIso hdZ hrZ_qZ
              ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
              (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])
              hlimRZ).hom) := by
    intro FZ _ hsrc htgt
    let GZ : BandedGerbeEMAdapter.arrowSlice e ⟶ sliceAt X Z :=
      pointSliceMap (arrowEndpoint X i) v_e ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hEv)).hom
    let R_Z : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z :=
      R_slice ≫ GZ
    have hRZ_amb : overcategoryAmbientCone (SSet.const Z) R_Z = R ≫ arrowEndpoint X i := by
      have hEq : ∀ {a b : X _⦋0⦌} (hab : a = b) (T : SSet.{u + 1}) (k : T ⟶ sliceAt X a),
          (simplicialOvercategoryHomEquiv (SSet.const b) T
            (k ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
              hab)).hom)).val =
          (simplicialOvercategoryHomEquiv (SSet.const a) T k).val := by
        intro a b hab T k; subst hab; simp
      rw [overcategoryAmbientCone_eq]
      dsimp only [overcategoryJoinDiagram, R_Z, GZ]
      rw [← Category.assoc, hEq hEv, pointSliceMap, simplicialOvercategoryHomEquiv_change,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc]
      change overcategoryAmbientCone (SSet.const v_e) R_slice ≫ arrowEndpoint X i = _
      rw [hR_amb]
    have hRZ_base : simplicialJoinInr _ _ ≫ R_Z = SSet.const vZ := by
      apply (simplicialOvercategoryHomEquiv (SSet.const Z) _).injective
      apply Subtype.ext
      change overcategoryJoinDiagram (SSet.const Z) (simplicialJoinInr _ _ ≫ R_Z) =
        overcategoryJoinDiagram (SSet.const Z) (SSet.const vZ)
      rw [← simplicialJoinInr_overcategoryAmbientCone, hRZ_amb, ← Category.assoc, hR, hEndZ]
    have hlim_RZ : IsLimitDiagram R_Z :=
      (isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).2 (hRZ_amb.symm ▸ hlimRZ)
    have hRZ_FZ : R_fixed ≫ fixedArrowEndpoint e i hEv = R_Z ≫ FZ := by
      dsimp only [R_fixed, R_Z, GZ, FZ, F_e]
      rw [Category.assoc, overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e i hEv,
        ← Category.assoc]
    have hvZ_fixed : (fixedArrowEndpoint e i hEv).app (op ⦋0⦌) v_s = FZ.app (op ⦋0⦌) vZ := by
      have h1 := congrArg (fun u ↦ (u.app (op ⦋0⦌)) (boundaryLastVertex (m + 2)))
        (show SSet.const v_s ≫ fixedArrowEndpoint e i hEv = SSet.const vZ ≫ FZ by
          rw [← hc_base, Category.assoc, hcZ, ← Category.assoc, hqZ])
      simpa [const_app_zero] using h1
    let chEnd : simplicialOvercategory (SSet.const v_s : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e) ⟶
        simplicialOvercategory (SSet.const (FZ.app (op ⦋0⦌) vZ) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber (SSet.const Z)) :=
      simplicialOvercategoryChange (SSet.const v_s) (𝟙 _) (fixedArrowEndpoint e i hEv)
        (by rw [Category.id_comp, SSet.const_comp, hvZ_fixed])
    let chFZ : simplicialOvercategory (SSet.const vZ : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z) ⟶
        simplicialOvercategory (SSet.const (FZ.app (op ⦋0⦌) vZ) :
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber (SSet.const Z)) :=
      simplicialOvercategoryChange (SSet.const vZ) (𝟙 _) FZ
        (by rw [Category.id_comp, SSet.const_comp])
    have : (simplicialOvercategory (SSet.const vZ : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have : (simplicialOvercategory (SSet.const (FZ.app (op ⦋0⦌) vZ) :
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ fixedTargetArrowFiber (SSet.const Z))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have hlim_RZFZ : IsLimitDiagram (R_Z ≫ FZ) :=
      (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const Z)) R_Z).2 hlim_RZ
    have hRZFZ_base : simplicialJoinInr _ _ ≫ (R_Z ≫ FZ) = SSet.const (FZ.app (op ⦋0⦌) vZ) := by
      rw [← Category.assoc, hRZ_base, SSet.const_comp]
    have hqZFZ_base : simplicialJoinInr _ _ ≫ (qZ ≫ FZ) = SSet.const (FZ.app (op ⦋0⦌) vZ) := by
      rw [← Category.assoc, hqZ, SSet.const_comp]
    have hChEndV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ FixedArrow e)
        (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const v_s)
        (q'' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
          fixedTargetArrowFiber (SSet.const Z))
        (hq'' : simplicialJoinInr _ _ ≫ q'' = SSet.const (FZ.app (op ⦋0⦌) vZ))
        (heq : q' ≫ fixedArrowEndpoint e i hEv = q'') :
        chEnd.app (op ⦋0⦌) (coneSliceVertex q' hq') = coneSliceVertex q'' hq'' := by
      apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
      dsimp only [chEnd]
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply, heq]
    have hChFZV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
        (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const vZ) :
        chFZ.app (op ⦋0⦌) (coneSliceVertex q' hq') =
          coneSliceVertex (q' ≫ FZ) (by rw [← Category.assoc, hq', SSet.const_comp]) := by
      apply (simplicialOvercategoryVertexEquiv _).injective; apply Subtype.ext
      dsimp only [chFZ]
      rw [coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    obtain ⟨emZ, hemZ⟩ := exists_edge_of_homMk_target (limitConeIso hqZ hlimqZ hRZ_base hlim_RZ).hom
    have tZ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2
        (isFinal_coneSliceVertex hlim_RZFZ hRZFZ_base))).isTerminal_homotopyCategory.some
    have hConeEq :
        homMk ((κ.map chEnd).ofEq (hChEndV c hc_base (qZ ≫ FZ) hqZFZ_base hcZ)
          (hChEndV R_fixed hRfixed_base (R_Z ≫ FZ) hRZFZ_base hRZ_FZ)) =
        homMk ((emZ.map chFZ).ofEq (hChFZV qZ hqZ) (hChFZV R_Z hRZ_base)) :=
      tZ.hom_ext _ _
    -- Project `hConeEq` to `fixedTargetArrowFiber (SSet.const Z)`.
    have hProj1 : chEnd ≫ simplicialOvercategoryProjection _ =
        simplicialOvercategoryProjection _ ≫ fixedArrowEndpoint e i hEv := by
      dsimp only [chEnd]
      exact simplicialOvercategoryChange_projection _ _ _ _
    have hProj2 : chFZ ≫ simplicialOvercategoryProjection _ =
        simplicialOvercategoryProjection _ ≫ FZ := by
      dsimp only [chFZ]
      exact simplicialOvercategoryChange_projection _ _ _ _
    have hRZ_v : limitConeApex R_Z = rightConeSliceVertex hdZ
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR]) :=
      (rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base).symm.trans
        (rightConeSliceVertex_eq hEndZ.symm _ hdZ _ _ hRZ_amb)
    have hApexEq : homMk ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt) =
        homotopyCategoryMap FZ ((limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
          eqToHom (congrArg HomotopyCategory.mk hRZ_v)) := by
      have hP := congrArg (homotopyCategoryMap (simplicialOvercategoryProjection _)) hConeEq
      have hTgtEq : (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (R_Z ≫ FZ) hRZFZ_base) =
          FZ.app (op ⦋0⦌) (rightConeSliceVertex hdZ
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])) := by
        rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex, ← hRZ_v]
        dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hSrcEq : (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (qZ ≫ FZ) hqZFZ_base) =
          FZ.app (op ⦋0⦌) (limitConeApex qZ) := by
        rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex]
        dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp]
      have hLHS : homotopyCategoryMap (simplicialOvercategoryProjection _)
          (homMk ((κ.map chEnd).ofEq (hChEndV c hc_base (qZ ≫ FZ) hqZFZ_base hcZ)
            (hChEndV R_fixed hRfixed_base (R_Z ≫ FZ) hRZFZ_base hRZ_FZ))) =
          eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
          homMk ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq.symm) := by
        rw [homotopyCategoryMap_homMk]
        have hEdge : (((κ.map chEnd).ofEq (hChEndV c hc_base (qZ ≫ FZ) hqZFZ_base hcZ)
            (hChEndV R_fixed hRfixed_base (R_Z ≫ FZ) hRZFZ_base hRZ_FZ)).map
            (simplicialOvercategoryProjection _)).edge =
            ((σ.map (fixedArrowEndpoint e i hEv)).ofEq hsrc htgt).edge := by
          change ((chEnd ≫ simplicialOvercategoryProjection _).app (op ⦋1⦌)) κ.edge =
            ((simplicialOvercategoryProjection _ ≫ fixedArrowEndpoint e i hEv).app (op ⦋1⦌)) κ.edge
          rw [hProj1]
        have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (fixedTargetArrowFiber (SSet.const Z)) _⦋0⦌}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
            f₁.edge = f₂.edge →
            homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
        exact hEqKey hSrcEq hTgtEq _ _ hEdge
      have hRHS : homotopyCategoryMap (simplicialOvercategoryProjection _)
          (homMk ((emZ.map chFZ).ofEq (hChFZV qZ hqZ) (hChFZV R_Z hRZ_base))) =
          eqToHom (congrArg HomotopyCategory.mk hSrcEq) ≫
          homotopyCategoryMap FZ ((limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
            eqToHom (congrArg HomotopyCategory.mk hRZ_v)) ≫
          eqToHom (congrArg HomotopyCategory.mk hTgtEq.symm) := by
        rw [homotopyCategoryMap_homMk, homotopyCategoryMap_comp]
        have hApexEm : (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom =
            homMk ((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)) := by
          dsimp only [BandedGerbeCompatibility.limitConeApexIso,
            BandedGerbeCompatibility.homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
          rw [← hemZ, homotopyCategoryMap_homMk, homMk_ofEq_aux]
        rw [hApexEm, homotopyCategoryMap_homMk]
        have hEdge : (((emZ.map chFZ).ofEq (hChFZV qZ hqZ) (hChFZV R_Z hRZ_base)).map
            (simplicialOvercategoryProjection _)).edge =
            (((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)).map FZ).edge := by
          change ((chFZ ≫ simplicialOvercategoryProjection _).app (op ⦋1⦌)) emZ.edge =
            ((simplicialOvercategoryProjection _ ≫ FZ).app (op ⦋1⦌)) emZ.edge
          rw [hProj2]
        have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (fixedTargetArrowFiber (SSet.const Z)) _⦋0⦌}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
            f₁.edge = f₂.edge →
            homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
        have h1 := hEqKey
          (show (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (qZ ≫ FZ) hqZFZ_base) =
            FZ.app (op ⦋0⦌) (limitConeApex qZ) by
            rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex]
            dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp])
          (show (simplicialOvercategoryProjection _).app (op ⦋0⦌) (coneSliceVertex (R_Z ≫ FZ) hRZFZ_base) =
            FZ.app (op ⦋0⦌) (limitConeApex R_Z) by
            rw [BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex]
            dsimp only [limitConeApex]; rw [← Category.assoc, SSet.yonedaEquiv_comp])
          _ _ hEdge
        rw [h1]
        have hMapEq : ∀ {a b : (sliceAt X Z) _⦋0⦌} (h : a = b),
            homotopyCategoryMap FZ (eqToHom (congrArg HomotopyCategory.mk h)) =
              eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (FZ.app (op ⦋0⦌) v)) h) := by
          intro a b h; subst h; exact homotopyCategoryMap_id_law FZ a
        rw [hMapEq hRZ_v]
        simp only [Category.assoc, eqToHom_trans]
      rw [hLHS, hRHS] at hP
      have hCancelL := (cancel_epi (eqToHom _)).1 hP
      exact (cancel_mono (eqToHom _)).1 hCancelL
    rw [hApexEq]
    congr 1
    -- Finally identify `(limitConeApexIso qZ R_Z).hom ≫ eqToHom _` with `eqToHom hvZ_eq.symm ≫ rightConeSliceIso`.
    have hAmbIso :
        (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
          eqToHom (congrArg HomotopyCategory.mk
            ((rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base).symm.trans
              (rightConeSliceVertex_eq hEndZ.symm _ hdZ _ _ hRZ_amb))) =
        eqToHom (congrArg HomotopyCategory.mk hvZ_eq.symm) ≫
          (rightConeSliceIso hdZ hrZ_qZ
            ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])
            hlimRZ).hom := by
      let I := (iteratedOvercategoryJoinIso (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
        (SSet.const vZ : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)).hom
      let dAmb := overcategoryJoinDiagram (SSet.const Z : (Δ[0] : SSet.{u + 1}) ⟶ X)
        (SSet.const vZ : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
      have : (simplicialOvercategory dAmb).Quasicategory := quasicategory_simplicialOvercategory _
      have hdAmb : dAmb.app (op ⦋0⦌) (sphereRightConeVertex m) = Z := by
        dsimp only [dAmb]; rw [← hEndZ]; exact hdZ
      let restZ : simplicialOvercategory dAmb ⟶ sliceAt X Z :=
        simplicialOvercategoryRestrict (SSet.const (sphereRightConeVertex m))
          (by rw [SSet.const_comp, hdAmb])
      have hI_rest : I ≫ restZ = simplicialOvercategoryProjection (SSet.const vZ) := by
        have hRest (a : (Δ[0] : SSet.{u + 1}) ⟶ sphereRightCone.{u} m)
            (ha : a ≫ dAmb = SSet.const Z)
            (h : a = simplicialJoinInr _ _) :
            simplicialOvercategoryRestrict a ha =
              simplicialOvercategoryRestrict (simplicialJoinInr _ _)
                (simplicialJoinInr_overcategoryJoinDiagram (SSet.const Z) (SSet.const vZ)) := by
          subst a
          rfl
        dsimp only [restZ, I]
        rw [hRest _ _ (const_sphereRightConeVertex m)]
        exact iteratedOvercategoryJoinIso_comp_restrictInr (SSet.const Z) (SSet.const vZ)
      have hIV (q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ sliceAt X Z)
          (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const vZ) :
          I.app (op ⦋0⦌) (coneSliceVertex q' hq') =
            coneSliceVertex (overcategoryAmbientCone (SSet.const Z) q')
              (by rw [simplicialJoinInr_overcategoryAmbientCone, hq']) :=
        iteratedOvercategoryJoinIso_app_coneSliceVertex (SSet.const Z) q' hq'
      have hTermAmb :
          homMk ((emZ.map I).ofEq (hIV qZ hqZ) (hIV R_Z hRZ_base)) =
          (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hqZ])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) R_Z = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)).hom := by
        have tA := ((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2
            (isFinal_coneSliceVertex ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)
              (by rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])))).isTerminal_homotopyCategory.some
        exact tA.hom_ext _ _
      have hPush := congrArg (homotopyCategoryMap restZ) hTermAmb
      have hPushL : homotopyCategoryMap restZ (homMk ((emZ.map I).ofEq (hIV qZ hqZ) (hIV R_Z hRZ_base))) =
          eqToHom (congrArg HomotopyCategory.mk (rightConeSliceVertex_overcategoryAmbientCone (m := m) qZ hqZ)) ≫
          (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom ≫
          eqToHom (congrArg HomotopyCategory.mk (rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base).symm) := by
        rw [homotopyCategoryMap_homMk]
        have hApexEm : (limitConeApexIso hqZ hlimqZ hRZ_base hlim_RZ).hom =
            homMk ((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)) := by
          dsimp only [BandedGerbeCompatibility.limitConeApexIso,
            BandedGerbeCompatibility.homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
          rw [← hemZ, homotopyCategoryMap_homMk, homMk_ofEq_aux]
        rw [hApexEm]
        have hEdge : (((emZ.map I).ofEq (hIV qZ hqZ) (hIV R_Z hRZ_base)).map restZ).edge =
            ((emZ.map (simplicialOvercategoryProjection _)).ofEq
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex qZ hqZ)
              (BandedGerbeCompatibility.simplicialOvercategoryProjection_coneSliceVertex R_Z hRZ_base)).edge := by
          change ((I ≫ restZ).app (op ⦋1⦌)) emZ.edge =
            ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) emZ.edge
          rw [hI_rest]
        have hEqKey : ∀ {a₁ a₂ b₁ b₂ : (sliceAt X Z) _⦋0⦌}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (f₁ : Edge a₁ b₁) (f₂ : Edge a₂ b₂),
            f₁.edge = f₂.edge →
            homMk f₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk f₂ ≫
              eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
          intro a₁ a₂ b₁ b₂ ha hb f₁ f₂ hf; subst ha hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext hf]
        exact hEqKey (rightConeSliceVertex_overcategoryAmbientCone (m := m) qZ hqZ)
          (rightConeSliceVertex_overcategoryAmbientCone (m := m) R_Z hRZ_base) _ _ hEdge
      have hPushR : homotopyCategoryMap restZ
          (limitConeIso (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hqZ])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) R_Z = dAmb by
              rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])
            ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)).hom =
          (rightConeSliceIso hdAmb _ ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
            _ ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ)).hom := rfl
      have hTrans : ∀ {d₁ d₂ : sphereRightCone.{u} m ⟶ X} (hdEq : d₁ = d₂)
          (hZ₁ : d₁.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
          (hZ₂ : d₂.app (op ⦋0⦌) (sphereRightConeVertex m) = Z)
          {rA rB₁ rB₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶ X}
          (hrA₁ : simplicialJoinInr _ _ ≫ rA = d₁) (hrA₂ : simplicialJoinInr _ _ ≫ rA = d₂)
          (hlA : IsLimitDiagram rA)
          (hrB₁ : simplicialJoinInr _ _ ≫ rB₁ = d₁) (hrB₂ : simplicialJoinInr _ _ ≫ rB₂ = d₂)
          (hlB₁ : IsLimitDiagram rB₁) (hlB₂ : IsLimitDiagram rB₂) (hB : rB₁ = rB₂),
          eqToHom (congrArg HomotopyCategory.mk (rightConeSliceVertex_eq hdEq.symm hZ₂ hZ₁ hrA₂ hrA₁ rfl)) ≫
            (rightConeSliceIso hZ₁ hrA₁ hlA hrB₁ hlB₁).hom ≫
            eqToHom (congrArg HomotopyCategory.mk (rightConeSliceVertex_eq hdEq hZ₁ hZ₂ hrB₁ hrB₂ hB)) =
          (rightConeSliceIso hZ₂ hrA₂ hlA hrB₂ hlB₂).hom := by
        intro d₁ d₂ hdEq hZ₁ hZ₂ rA rB₁ rB₂ hrA₁ hrA₂ hlA hrB₁ hrB₂ hlB₁ hlB₂ hB
        subst hdEq hB; simp
      rw [hPushL, hPushR] at hPush
      have h2 := hTrans hEndZ.symm hdAmb hdZ
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) qZ = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hqZ])
        hrZ_qZ ((isLimitDiagram_overcategory_iff (SSet.const Z) qZ).1 hlimqZ)
        (show simplicialJoinInr _ _ ≫ overcategoryAmbientCone (SSet.const Z) R_Z = dAmb by
          rw [simplicialJoinInr_overcategoryAmbientCone, hRZ_base])
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X i) = _ by rw [← Category.assoc, hR])
        ((isLimitDiagram_overcategory_iff (SSet.const Z) R_Z).1 hlim_RZ) hlimRZ hRZ_amb
      rw [← h2, ← hPush]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hAmbIso]
  -- Combine Step 1 and Step 2 inside `hNat`!
  have hS0 := congrArg (homotopyCategoryMap (fixedTargetOfSource e))
    (hSide 0 hd₀ (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)
      hq₀ hlimq₀ hlimR₀ hEnd₀ hc₀ hr0_q0 hv0_eq)
  have hS1 := congrArg (homotopyCategoryMap (fixedTargetOfTarget e))
    (hSide 1 hd₁ (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)
      hq₁ hlimq₁ hlimR₁ hEnd₁ hc₁ hr1_q1 hv1_eq)
  have hComp0 : homotopyCategoryMap (fixedTargetOfSource e)
      (homotopyCategoryMap F_S (eqToHom (congrArg HomotopyCategory.mk hv0_eq.symm) ≫
        (rightConeSliceIso hd₀ hr0_q0 ((isLimitDiagram_overcategory_iff (SSet.const S) q₀).1 hlimq₀)
          (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
          hlimR₀).hom)) =
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _)) ≫
      homotopyCategoryMap (ArrowsOver.ofSource e)
        (eqToHom (congrArg HomotopyCategory.mk hv0_eq.symm) ≫
          (rightConeSliceIso hd₀ hr0_q0 ((isLimitDiagram_overcategory_iff (SSet.const S) q₀).1 hlimq₀)
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])
            hlimR₀).hom) ≫
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _).symm) := by
    rw [← homotopyCategoryMap_comp_eq_law (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  have hComp1 : homotopyCategoryMap (fixedTargetOfTarget e)
      (homotopyCategoryMap F_Y (eqToHom (congrArg HomotopyCategory.mk hv1_eq.symm) ≫
        (rightConeSliceIso hd₁ hr1_q1 ((isLimitDiagram_overcategory_iff (SSet.const Y) q₁).1 hlimq₁)
          (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
          hlimR₁).hom)) =
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _)) ≫
      homotopyCategoryMap (ArrowsOver.ofTarget e)
        (eqToHom (congrArg HomotopyCategory.mk hv1_eq.symm) ≫
          (rightConeSliceIso hd₁ hr1_q1 ((isLimitDiagram_overcategory_iff (SSet.const Y) q₁).1 hlimq₁)
            (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])
            hlimR₁).hom) ≫
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _).symm) := by
    rw [← homotopyCategoryMap_comp_eq_law (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hComp0, homotopyCategoryMap_homMk] at hS0
  rw [hComp1, homotopyCategoryMap_homMk] at hS1
  have hFinal : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : (ArrowsOver e) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      (f₁ : Edge a₁ c₁) (f₂ : Edge a₂ c₂) (hf : f₁.edge = f₂.edge)
      (g₁ : Edge b₁ d₁) (g₂ : Edge b₂ d₂) (hg : g₁.edge = g₂.edge)
      (p : Edge a₁ b₁) (q : Edge c₁ d₁)
      (hsq : homMk f₁ ≫ homMk q = homMk p ≫ homMk g₁)
      {p' : HomotopyCategory.mk a₂ ⟶ HomotopyCategory.mk b₂}
      {q' : HomotopyCategory.mk c₂ ⟶ HomotopyCategory.mk d₂}
      (hp : homMk (p.ofEq ha hb) = p') (hq : homMk (q.ofEq hc hd) = q'),
      homMk f₂ ≫ q' = p' ≫ homMk g₂ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha hb hc hd f₁ f₂ hf g₁ g₂ hg p q hsq p' q' hp hq
    subst ha hb hc hd
    rw [← hp, ← hq, ← Edge.ext hf, ← Edge.ext hg]
    exact hsq
  have h0b : (fixedTargetOfSource e).app (op ⦋0⦌)
      ((fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌)
        (limitConeApex R_fixed)) =
      (ArrowsOver.ofSource e).app (op ⦋0⦌) (rightConeSliceVertex hd₀
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) = _ by rw [← Category.assoc, hR])) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e 0
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)) (op ⦋0⦌))
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))
    rw [hApexRfixed]
    change (fixedTargetOfSource e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const v_e) ≫
        fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e)).app (op ⦋0⦌)
        (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))) = _
    rw [h1]
    change (fixedTargetOfSource e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const S)).app (op ⦋0⦌)
        ((pointSliceMap (arrowEndpoint X 0) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
          (eqToIso _).hom).app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))) = _
    dsimp only [restArr]
    rw [rightConeOverEdgeOfCone_side_vertex hs_tgt 0 hd₀
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e) hR]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) _
  have h1b : (fixedTargetOfTarget e).app (op ⦋0⦌)
      ((fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌)
        (limitConeApex R_fixed)) =
      (ArrowsOver.ofTarget e).app (op ⦋0⦌) (rightConeSliceVertex hd₁
        (show simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) = _ by rw [← Category.assoc, hR])) := by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedArrowEndpoint e 1
        (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)) (op ⦋0⦌))
      (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))
    rw [hApexRfixed]
    change (fixedTargetOfTarget e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const v_e) ≫
        fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e)).app (op ⦋0⦌)
        (restArr.app (op ⦋0⦌) (coneSliceVertex R hR))) = _
    rw [h1]
    change (fixedTargetOfTarget e).app (op ⦋0⦌)
      ((overcategoryToFixedTargetArrowFiber (SSet.const Y)).app (op ⦋0⦌)
        ((pointSliceMap (arrowEndpoint X 1) (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) ≫
          (eqToIso _).hom).app (op ⦋0⦌) (restArr.app (op ⦋0⦌) (coneSliceVertex R hR)))) = _
    dsimp only [restArr]
    rw [rightConeOverEdgeOfCone_side_vertex hs_tgt 1 hd₁
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e) hR]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) _
  refine hFinal h0a h0b h1a h1b (fixedArrowEdge e (limitConeApex c))
    ((fixedArrowEdge e (limitConeApex c)).ofEq h0a h1a) rfl
    (fixedArrowEdge e (limitConeApex R_fixed))
    (rightConeOverEdgeOfCone hs_tgt hR hd₀ hd₁) hEdgeR _ _ hNat ?_ ?_
  · let hEv := LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e
    have hRside : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 0) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 0 := by rw [← Category.assoc, hR]
    have hEq : (((σ.map (fixedArrowEndpoint e 0 hEv)).map (fixedTargetOfSource e)).ofEq h0a h0b) =
        (((σ.map (fixedArrowEndpoint e 0 hEv)).ofEq (hSideSource 0 hEv hc₀)
          (hSideTarget 0 hd₀ hEv)).map (fixedTargetOfSource e)).ofEq
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌)) (limitConeApex q₀))
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfSource e) (op ⦋0⦌))
            (rightConeSliceVertex hd₀ hRside)) := by
      apply Edge.ext; rfl
    rw [hEq, homMk_ofEq_aux, hS0]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  · let hEv := LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e
    have hRside : simplicialJoinInr _ _ ≫ (R ≫ arrowEndpoint X 1) =
        arrowEdgeRightDiagram m sArr ≫ arrowEndpoint X 1 := by rw [← Category.assoc, hR]
    have hEq : (((σ.map (fixedArrowEndpoint e 1 hEv)).map (fixedTargetOfTarget e)).ofEq h1a h1b) =
        (((σ.map (fixedArrowEndpoint e 1 hEv)).ofEq (hSideSource 1 hEv hc₁)
          (hSideTarget 1 hd₁ hEv)).map (fixedTargetOfTarget e)).ofEq
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌)) (limitConeApex q₁))
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (overcategoryToFixedTargetArrowFiber_comp_fixedTargetOfTarget e) (op ⦋0⦌))
            (rightConeSliceVertex hd₁ hRside)) := by
      apply Edge.ext; rfl
    rw [hEq, homMk_ofEq_aux, hS1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]

/-! #### Applications of `rightConeOverEdge_of_fixedArrowCone` to `P.overEdge` and `Q_ι` -/

private def slicePullbackToFixedArrow {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge)) :
    sliceAt X Y ⟶ FixedArrow e :=
  pullback.lift
    (curry (curry (lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y) ≫ fst Δ[1] (sliceAt X Y))
        (lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y) ≫ snd Δ[1] (sliceAt X Y))
          (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y))) ≫
      uncurry P.square)))
    (stdSimplex.isTerminalObj₀.from _)
    (by
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, SSet.comp_const]
      have h1 : ((Δ[1] : SSet.{u + 1}) ◁
          LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := sliceAt X Y) 1) ≫
          lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y) ≫ fst Δ[1] (sliceAt X Y))
            (lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y) ≫ snd Δ[1] (sliceAt X Y))
              (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y))) =
          lift (fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y)) (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y)) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (lift (snd _ _) (fst _ _)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
        · apply CartesianMonoidalCategory.hom_ext <;>
            simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      rw [← Category.assoc, h1, Category.assoc]
      have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          (lift (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y)) (fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y))) ≫
          uncurry P.square =
          fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y) ≫ SSet.yonedaEquiv.symm e.edge := by
        have hfac : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
            (lift (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y)) (fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y))) =
            lift (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y)) (fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y)) ≫
              LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := sliceAt X Y ⊗ Δ[1]) 1 := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
        rw [hfac, Category.assoc]
        change lift (snd _ _) (fst _ _) ≫ P.square ≫ arrowEndpoint X 1 = _
        rw [P.square_target, ← Category.assoc, lift_snd]
      rw [h2, ← Category.assoc, lift_fst]
      have hconst : (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) :
          sliceAt X Y ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
          stdSimplex.isTerminalObj₀.from _ ≫
            SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge e) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hconst, uncurry_natural_left, uncurry_yonedaEquiv_symm_arrowVertexOfEdge,
        ← Category.assoc, whiskerLeft_fst])

private theorem slicePullbackToFixedArrow_endpoint_zero {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge)) :
    slicePullbackToFixedArrow P ≫
        fixedArrowEndpoint e 0 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_zero e) =
      P.functor ≫ overcategoryToFixedTargetArrowFiber (SSet.const S) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowEndpoint, pullback.lift_fst, ← Category.assoc,
      slicePullbackToFixedArrow, pullback.lift_fst]
    change _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X 0) =
      P.functor ≫ overcategoryArrow (SSet.const S)
    rw [← P.square_zero]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_natural_left, ← Category.assoc]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem slicePullbackToFixedArrow_endpoint_one {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge)) :
    slicePullbackToFixedArrow P ≫
        fixedArrowEndpoint e 1 (LeanFormalizations.Quasicategories.arrowVertexOfEdge_endpoint_one e) =
      overcategoryToFixedTargetArrowFiber (SSet.const Y) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowEndpoint, pullback.lift_fst, ← Category.assoc,
      slicePullbackToFixedArrow, pullback.lift_fst]
    change _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X 1) = overcategoryArrow (SSet.const Y)
    rw [← P.square_one]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_natural_left, ← Category.assoc]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem slicePullbackToFixedArrow_toArrowsOver {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge)) :
    (slicePullbackToFixedArrow P ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ fixedArrowToArrowsOver e =
      P.overMap := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_fst, SlicePullback.overMap,
      pullback.lift_fst, fixedArrowSwap, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, ← Category.assoc]
    have h2 : ((Δ[1] : SSet.{u + 1}) ◁ (slicePullbackToFixedArrow P ⊗ₘ 𝟙 Δ[1])) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ snd (FixedArrow e) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (FixedArrow e ⊗ Δ[1]) ≫ fst (FixedArrow e) Δ[1])) =
        lift (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y ⊗ Δ[1]) ≫ snd (sliceAt X Y) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y ⊗ Δ[1]) ≫ fst (sliceAt X Y) Δ[1])) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ slicePullbackToFixedArrow P)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h2, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left,
      slicePullbackToFixedArrow, pullback.lift_fst, uncurry_curry, uncurry_curry, ← Category.assoc]
    have h3 : lift (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y ⊗ Δ[1]) ≫ snd (sliceAt X Y) Δ[1])
        (lift (fst (Δ[1] : SSet.{u + 1}) (sliceAt X Y ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u + 1}) (sliceAt X Y ⊗ Δ[1]) ≫ fst (sliceAt X Y) Δ[1])) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y) ≫ fst Δ[1] (sliceAt X Y))
          (lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y) ≫ snd Δ[1] (sliceAt X Y))
            (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ sliceAt X Y))) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h3, Category.id_comp]
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_snd, SlicePullback.overMap,
      pullback.lift_snd]
    simp

private def arrowOfSliceToFixedId {X : SSet.{u + 1}} (S : X _⦋0⦌) :
    (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S) ⟶ FixedArrow (Edge.id S) :=
  pullback.lift
    (curry (curry (lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ (ihom Δ[1]).obj (sliceAt X S)) ≫
          fst Δ[1] ((ihom Δ[1]).obj (sliceAt X S)))
        (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ (ihom Δ[1]).obj (sliceAt X S)))
          (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ (ihom Δ[1]).obj (sliceAt X S)) ≫
            snd Δ[1] ((ihom Δ[1]).obj (sliceAt X S))) ≫
          uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)))) ≫
      uncurry (overcategoryArrow (SSet.const S)))))
    (stdSimplex.isTerminalObj₀.from _)
    (by
      rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, SSet.comp_const]
      have h1 : ((Δ[1] : SSet.{u + 1}) ◁
          LeanFormalizations.Quasicategories.leftCylinderEndpoint
            (T := (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)) 1) ≫
          lift (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ (ihom Δ[1]).obj (sliceAt X S)) ≫
              fst Δ[1] ((ihom Δ[1]).obj (sliceAt X S)))
            (lift (fst (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ (ihom Δ[1]).obj (sliceAt X S)))
              (snd (Δ[1] : SSet.{u + 1}) (Δ[1] ⊗ (ihom Δ[1]).obj (sliceAt X S)) ≫
                snd Δ[1] ((ihom Δ[1]).obj (sliceAt X S))) ≫
              uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)))) =
          (uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)))) ≫
            LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := sliceAt X S) 1 := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
        · dsimp only [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
          rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id, ← Category.assoc]
          apply congrArg (· ≫ uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S))))
          apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [← Category.assoc, h1, Category.assoc]
      change uncurry (𝟙 _) ≫ overcategoryArrow (SSet.const S) ≫ arrowEndpoint X 1 = _
      rw [overcategoryArrow_arrowEndpoint_one_law, SSet.comp_const]
      have hconst : (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id S)) :
          (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
          stdSimplex.isTerminalObj₀.from _ ≫
            SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id S)) := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hconst, uncurry_natural_left, uncurry_yonedaEquiv_symm_arrowVertexOfEdge]
      have hId : SSet.yonedaEquiv.symm (Edge.id S).edge = SSet.const S := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, Edge.id_edge]
        have h2 : (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X) = stdSimplex.σ (0 : Fin 1) ≫ SSet.const S :=
          (SSet.comp_const _ _).symm
        rw [h2, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rw [hId, SSet.comp_const, SSet.comp_const])

private theorem arrowOfSliceToFixedId_endpoint {X : SSet.{u + 1}} (S : X _⦋0⦌) (i : Fin 2)
    (hEv : (arrowEndpoint X i).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id S)) = S) :
    arrowOfSliceToFixedId S ≫ fixedArrowEndpoint (Edge.id S) i hEv =
      arrowEndpoint (sliceAt X S) i ≫ overcategoryToFixedTargetArrowFiber (SSet.const S) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowEndpoint, pullback.lift_fst, ← Category.assoc,
      arrowOfSliceToFixedId, pullback.lift_fst]
    change _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map (arrowEndpoint X i) =
      arrowEndpoint (sliceAt X S) i ≫ overcategoryArrow (SSet.const S)
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, LeanFormalizations.Quasicategories.curry_arrowEndpoint,
      uncurry_natural_left, ← Category.assoc]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 500000 in
private theorem arrowOfSliceToFixedId_toArrowsOver {X : SSet.{u + 1}} (S : X _⦋0⦌) :
    (arrowOfSliceToFixedId S ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 1})) ≫ fixedArrowToArrowsOver (Edge.id S) =
      pullback.lift
        (curry (lift (fst (Δ[1] : SSet.{u + 1}) ((ihom Δ[1]).obj (sliceAt X S) ⊗ Δ[1]))
            (lift (snd (Δ[1] : SSet.{u + 1}) ((ihom Δ[1]).obj (sliceAt X S) ⊗ Δ[1]) ≫
                snd ((ihom Δ[1]).obj (sliceAt X S)) Δ[1])
              (snd (Δ[1] : SSet.{u + 1}) ((ihom Δ[1]).obj (sliceAt X S) ⊗ Δ[1]) ≫
                fst ((ihom Δ[1]).obj (sliceAt X S)) Δ[1]) ≫
              uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)))) ≫
          uncurry (overcategoryArrow (SSet.const S))))
        (snd _ _)
        (by
          rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
          have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint
                (T := (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S) ⊗ Δ[1]) 1 ≫
              lift (fst _ _) (lift (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _) ≫ uncurry (𝟙 _)) =
              (lift (snd _ _) (fst _ _) ≫ uncurry (𝟙 _)) ≫
                LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := sliceAt X S) 1 := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
            · dsimp only [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
              rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id, ← Category.assoc]
              apply congrArg (· ≫ uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S))))
              apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [← Category.assoc, h1, Category.assoc]
          change _ ≫ overcategoryArrow (SSet.const S) ≫ arrowEndpoint X 1 = _
          rw [overcategoryArrow_arrowEndpoint_one_law, SSet.comp_const]
          have hId : SSet.yonedaEquiv.symm (Edge.id S).edge = SSet.const S := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, Edge.id_edge]
            have h2 : (SSet.const S : (Δ[1] : SSet.{u + 1}) ⟶ X) = stdSimplex.σ (0 : Fin 1) ≫ SSet.const S :=
              (SSet.comp_const _ _).symm
            rw [h2, stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
          rw [hId, SSet.comp_const]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_fst, pullback.lift_fst,
      fixedArrowSwap, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_curry, ← Category.assoc]
    have h2 : ((Δ[1] : SSet.{u + 1}) ◁ (arrowOfSliceToFixedId S ⊗ₘ 𝟙 Δ[1])) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (FixedArrow (Edge.id S) ⊗ Δ[1]) ≫ snd _ Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (FixedArrow (Edge.id S) ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (FixedArrow (Edge.id S) ⊗ Δ[1]) ≫ fst _ Δ[1])) =
        lift (snd (Δ[1] : SSet.{u + 1}) ((ihom Δ[1]).obj (sliceAt X S) ⊗ Δ[1]) ≫ snd _ Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) ((ihom Δ[1]).obj (sliceAt X S) ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) ((ihom Δ[1]).obj (sliceAt X S) ⊗ Δ[1]) ≫ fst _ Δ[1])) ≫
          ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ arrowOfSliceToFixedId S)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h2, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left,
      arrowOfSliceToFixedId, pullback.lift_fst, uncurry_curry, uncurry_curry, ← Category.assoc]
    apply congrArg (· ≫ uncurry (overcategoryArrow (SSet.const S)))
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, ← Category.assoc]
      apply congrArg (· ≫ uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S))))
      apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, fixedArrowToArrowsOver, pullback.lift_snd, pullback.lift_snd]
    simp

end

end HigherToposTheory.RelativeBandFunctor
