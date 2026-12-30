module

import all HigherToposTheory.Chapter6.OriginalHemisphereSphereInterval
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereFirstEdgeCylinder
import all HigherToposTheory.Chapter6.OriginalHemisphereMarkedProductPrism
import all HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport

/-!
# Retained data for the original hemisphere transport

HTT Remark 6.5.1.5 (printed p. 660) compares the transported hemisphere
source with the evaluation of the original product. The earlier interfaces
return the transported source point, the mate component and the replacement
square as bare existentials. This file keeps them as data:

* the transported source point together with the first-edge cylinder `W`,
  the last-vertex cylinder and the hemisphere cylinders whose final ends are
  its lower and sphere coordinates;
* the projected product isomorphism for an explicit mate component, with the
  old selection as a special case;
* the replacement square read from a specified associated cylinder, which is
  the same cylinder whose component gives the Cartesian source triangle.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section MateComponent

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration q] {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
  (B : OriginalTriangleBoundary σ τ P υ F)
  (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
  (hJ' : J' ≫ triangleBoundaryProjection σ = CX)

include hJ' in
/-- The source of the mate component at the strict upper cotensor apex is
the projected strict source product. -/
theorem strictMateComponent_source :
    (nervePullback p ≫ CX).app _ (sliceVertex (strictEvaluatedSphere q i)) =
      (triangleBoundaryProjection σ).app _ (strictChartVertex J' (strictSourceProduct p q i)) := by
  have hv : (nervePullback p).app _ (sliceVertex (strictEvaluatedSphere q i)) =
      sliceVertex (strictSourceProduct p q i) := by
    apply (coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice X))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    change (kanPullback p).obj ((sliceVertex (strictEvaluatedSphere q i)).obj _) = _
    rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  change CX.app _ ((nervePullback p).app _ (sliceVertex (strictEvaluatedSphere q i))) =
    (J' ≫ triangleBoundaryProjection σ).app _ (sliceVertex _)
  rw [hJ', hv]

include hJ' in
/-- The projected product isomorphism for an explicit component of the
pullback mate at the strict upper cotensor apex. -/
def strictProductProjectionIsoOf
    (η : HomotopyCategory.mk ((nervePullback p ≫ CX).app _ (sliceVertex (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app _
      (strictChartVertex J' (strictSourceProduct p q i))) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation)) :=
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  (eqToIso (congrArg HomotopyCategory.mk (strictMateComponent_source σ p q CX J' hJ').symm) ≪≫ η) ≪≫
    (mapHomotopyCategory F).mapIso sphere ≪≫ (asIso (HomotopyCategory.homMk B.comparison)).symm

/-- The selected projected product isomorphism is the one for the chosen
component of the mate homotopy. -/
theorem strictProductProjectionIso_eq_of
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere =
      strictProductProjectionIsoOf σ p q B CX CY J' hJ'
        (Arrow.leftFunc.mapIso (arrow_iso_of_areHomotopic mate
          (Edge.id (sliceVertex (strictEvaluatedSphere q i)))).some) sphere :=
  rfl

/-- The explicit form of the projected product isomorphism. -/
theorem strictProductProjectionIsoOf_hom
    (η : HomotopyCategory.mk ((nervePullback p ≫ CX).app _ (sliceVertex (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
    (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom =
      eqToHom (congrArg HomotopyCategory.mk (strictMateComponent_source σ p q CX J' hJ').symm) ≫
        η.hom ≫ (mapHomotopyCategory F).map sphere.hom ≫ inv (HomotopyCategory.homMk B.comparison) := by
  simp only [strictProductProjectionIsoOf, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Iso.symm_hom, asIso_inv, Category.assoc]

/-- Changing the mate component changes the projected product class by the
corresponding automorphism of the projected strict source product. -/
theorem strictProductProjectionIsoOf_hom_change
    (η η' : HomotopyCategory.mk ((nervePullback p ≫ CX).app _ (sliceVertex (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let c := eqToIso (congrArg HomotopyCategory.mk (strictMateComponent_source σ p q CX J' hJ').symm)
    (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η' sphere).hom =
      (c ≪≫ η' ≪≫ η.symm ≪≫ c.symm).hom ≫ (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom := by
  simp only [strictProductProjectionIsoOf, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Two mate components give the same projected product class exactly when
they are equal. -/
theorem strictProductProjectionIsoOf_hom_eq_iff
    (η η' : HomotopyCategory.mk ((nervePullback p ≫ CX).app _ (sliceVertex (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η' sphere).hom =
        (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ↔ η' = η := by
  constructor
  · intro h
    rw [strictProductProjectionIsoOf_hom_change σ p q B CX CY J' hJ' η η' sphere] at h
    have h₁ := (cancel_mono (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom).1
      (h.trans (Category.id_comp _).symm)
    apply Iso.ext
    let c := eqToIso (congrArg HomotopyCategory.mk
      (strictMateComponent_source σ p q (i := i) CX J' hJ').symm)
    calc η'.hom = c.inv ≫ (c ≪≫ η' ≪≫ η.symm ≪≫ c.symm).hom ≫ c.hom ≫ η.hom := by
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
            Iso.inv_hom_id, Category.comp_id]
      _ = c.inv ≫ c.hom ≫ η.hom := by rw [h₁, Category.id_comp]
      _ = η.hom := Iso.inv_hom_id_assoc _ _
  · rintro rfl
    rfl

end MateComponent

section MateTransport

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
  (B : OriginalTriangleBoundary σ τ P υ F)
  (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
  (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
  (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
    HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)

omit [Fibration p] in
include hJ' in
/-- The mate component at the strict upper cotensor apex determined by an
isomorphism `γ` of projected products, for the fixed boundary record and
sphere identification. -/
def transportMateComponent
    (γ : HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ cσ) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))) :
    HomotopyCategory.mk ((nervePullback p ≫ CX).app _ (sliceVertex (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))) :=
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  eqToIso (congrArg HomotopyCategory.mk (strictMateComponent_source σ p q CX J' hJ')) ≪≫ γ ≪≫
    asIso (HomotopyCategory.homMk B.comparison) ≪≫ (mapHomotopyCategory F).mapIso sphere.symm

omit [Fibration p] in
/-- The mate component determined by `γ` has projected product class `γ`. -/
theorem strictProductProjectionIsoOf_transportMateComponent
    (γ : HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ cσ) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))) :
    (strictProductProjectionIsoOf σ p q B CX CY J' hJ'
      (transportMateComponent σ p q i B CX CY J' hJ' sphere γ) sphere).hom = γ.hom := by
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  simp only [strictProductProjectionIsoOf, transportMateComponent, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, Functor.mapIso_hom, asIso_hom, asIso_inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
    IsIso.hom_inv_id, Category.comp_id]

/-- With the boundary record and the sphere identification fixed, some mate
component has a projected product class carrying the fixed sphere transport
of `s` exactly when the transport class is invertible. -/
theorem exists_mateComponent_with_fixedSphereTransport_iff
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i) :
    (∃ (η : HomotopyCategory.mk ((nervePullback p ≫ CX).app _
          (sliceVertex (strictEvaluatedSphere q i))) ≅
          HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))))
        (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation)),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ∧
        HasFixedSphereTransport σ p q i J' product m s) ↔
      IsIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s) := by
  constructor
  · rintro ⟨η, m, hm, hs⟩
    rw [← projectedClass_eq_fixedSphereTransportClass σ p q i J' product hp s m hs, hm]
    infer_instance
  · intro hγ
    refine ⟨transportMateComponent σ p q i B CX CY J' hJ' sphere
      (asIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s)), ?_⟩
    rw [exists_hasFixedSphereTransport_with_class_iff σ p q i J' product hp s,
      strictProductProjectionIsoOf_transportMateComponent, asIso_hom]

/-- A mate component whose projected product class carries the fixed sphere
transport of `s` is unique. -/
theorem mateComponent_eq_of_fixedSphereTransport
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (η η' : HomotopyCategory.mk ((nervePullback p ≫ CX).app _
        (sliceVertex (strictEvaluatedSphere q i))) ≅
        HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i))))
    (m m' : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (hm : projectedRepresentedClass Qσ m =
      (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom)
    (hm' : projectedRepresentedClass Qσ m' =
      (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η' sphere).hom)
    (hs : HasFixedSphereTransport σ p q i J' product m s)
    (hs' : HasFixedSphereTransport σ p q i J' product m' s) : η = η' :=
  (strictProductProjectionIsoOf_hom_eq_iff σ p q B CX CY J' hJ' η' η sphere).1
    (hm.symm.trans ((fixedSphereTransport_class_unique σ p q i J' product hp m m' s hs hs').trans hm'))

/-- For an invertible transport class, the selected projected product class
of a mate component is the transport class exactly when the component is
the transport mate component. -/
theorem fixedSphereTransportClass_eq_iff_mateComponent
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    [IsIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s)]
    (η : HomotopyCategory.mk ((nervePullback p ≫ CX).app _
        (sliceVertex (strictEvaluatedSphere q i))) ≅
        HomotopyCategory.mk ((CY ≫ F).app _ (sliceVertex (strictEvaluatedSphere q i)))) :
    fixedSphereTransportClass σ p q i J' (P := P) product hp s =
        (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ↔
      η = transportMateComponent σ p q i B CX CY J' hJ' sphere
        (asIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s)) := by
  rw [← strictProductProjectionIsoOf_hom_eq_iff σ p q B CX CY J' hJ'
    (transportMateComponent σ p q i B CX CY J' hJ' sphere
      (asIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s))) η sphere,
    strictProductProjectionIsoOf_transportMateComponent, asIso_hom]
  exact eq_comm

end MateTransport

section Hemisphere

variable {C : SSet.{u}} [C.Quasicategory] {x₀ y₀ x y : C _⦋0⦌}

omit [C.Quasicategory] in
set_option maxHeartbeats 1200000 in
/-- The final end of a hemisphere transport over the specified last-vertex
cylinder is a fat source point at the literal identity of `a`. Its lower and
sphere coordinates are the two final ends. -/
theorem exists_fatHemisphereSource_of_transport (e : Edge x y) (i : ℕ)
    (a : (boundarySlice e) _⦋0⦌) (W : edge ⊗ interval ⟶ C)
    (hW₁ : transportEnd edge SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e.edge)
    (V : fatJoin pt edge ⊗ interval ⟶ C)
    (hV₁ : transportEnd (fatJoin pt edge) SSet.coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt
        (pointClass a ≫ fatBoundaryBaseMap e)).val)
    (H : fatJoin pt (Lower i ⊗ edge) ⊗ interval ⟶ C)
    (G : fatJoin pt (Sphere i) ⊗ interval ⟶ C)
    (Hj : (fatJoin.map (𝟙 pt) (lowerLastEdge i) ▷ interval) ≫ H = V)
    (Gj : (fatJoin.map (𝟙 pt) (lowerSphere i) ▷ interval) ≫ G =
      (fatJoin.map (𝟙 pt) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ edge) ▷ interval) ≫ H)
    (Hb : (fatJoinInr pt (Lower i ⊗ edge) ▷ interval) ≫ H = (snd (Lower i) edge ▷ interval) ≫ W)
    (Gb : (fatJoinInr pt (Sphere i) ▷ interval) ≫ G =
      ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ interval) ≫ W) :
    ∃ s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i,
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt lower).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ H ∧
      (fatOvercategoryHomEquiv (SSet.const y : Sphere i ⟶ C) pt sphere).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ G ∧
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphere ≫ sphereUp (y := y) i := by
  let K := Lower.{u} i ⊗ edge
  let R := Sphere.{u} i
  let H₁ := transportEnd (fatJoin pt K) SSet.coherentIso.x₁ ≫ H
  let G₁ := transportEnd (fatJoin pt R) SSet.coherentIso.x₁ ≫ G
  have Hb₁ : fatJoinInr pt K ≫ H₁ = cylinderDiagram e (Lower i) := by
    dsimp only [H₁]
    rw [← transportEnd_natural_assoc, Hb, transportEnd_natural_assoc, hW₁]
    rfl
  have Gb₁ : fatJoinInr pt R ≫ G₁ = SSet.const y := by
    dsimp only [G₁]
    rw [← transportEnd_natural_assoc, Gb, transportEnd_natural_assoc, hW₁, Category.assoc,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let lower := (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt).symm ⟨H₁, Hb₁⟩
  let sphere := (fatOvercategoryHomEquiv (SSet.const y : R ⟶ C) pt).symm ⟨G₁, Gb₁⟩
  have hlower : (fatOvercategoryHomEquiv _ _ lower).val = H₁ := by
    dsimp only [lower]
    rw [Equiv.apply_symm_apply]
  have hsphere : (fatOvercategoryHomEquiv _ _ sphere).val = G₁ := by
    dsimp only [sphere]
    rw [Equiv.apply_symm_apply]
  have hcompat : sphere ≫ sphereLow i = lower ≫ fatCylinderTop e (Lower i) := by
    apply (fatOvercategoryHomEquiv (SSet.const y : Lower i ⟶ C) pt).injective
    apply Subtype.ext
    rw [sphereLow, fatCylinderTop, fatRestrict_probe, fatRestrict_probe, hsphere, hlower]
    dsimp only [H₁, G₁]
    rw [← transportEnd_natural_assoc, ← transportEnd_natural_assoc, Gj]
  have heval : lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
      pointClass a ≫ fatBoundaryBaseMap e := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt).injective
    apply Subtype.ext
    rw [fatCylinderEvaluation_cone, hlower, ← hV₁]
    dsimp only [H₁]
    rw [← transportEnd_natural_assoc, Hj]
  let src := pullback.lift sphere lower hcompat
  have hsrc : src ≫ fatHemisphereSourceEvaluation e i = pointClass a ≫ fatBoundaryBaseMap e := by
    rw [fatHemisphereSourceEvaluation, ← Category.assoc, pullback.lift_snd]
    exact heval
  let s := liftToClassifierPullback (fatBoundaryBaseMap e) (Over.mk (pointClass a))
    (Over.mk (fatHemisphereSourceEvaluation e i)) src hsrc
  refine ⟨s, ?_⟩
  have hs : s.left = pullback.lift src (pointClass a) hsrc := rfl
  have hsl : s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i = lower := by
    rw [hs]
    change pullback.lift src (pointClass a) hsrc ≫ pullback.fst _ _ ≫ pullback.snd _ _ = lower
    rw [pullback.lift_fst_assoc]
    exact pullback.lift_snd _ _ _
  have hsg : s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i = sphere := by
    rw [hs]
    change pullback.lift src (pointClass a) hsrc ≫ pullback.fst _ _ ≫ pullback.fst _ _ = sphere
    rw [pullback.lift_fst_assoc]
    exact pullback.lift_fst _ _ _
  have ht : (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i =
      s.left ≫ fatSourceUnbased e i ≫ fatHemisphereRestriction e i := by
    rw [Over.comp_left, Category.assoc]
    change s.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst]
    rfl
  dsimp only
  rw [hsl, hsg]
  refine ⟨hlower, hsphere, heval, ?_, ?_⟩
  · rw [← Category.assoc, ht, Category.assoc, Category.assoc]
    change s.left ≫ fatSourceUnbased e i ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, ← reassoc_of% hsl]
  · rw [← Category.assoc, ht, Category.assoc, Category.assoc]
    change s.left ≫ fatSourceUnbased e i ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst, ← reassoc_of% hsg]

/-- The hemisphere transport at the literal identity, retaining the two
base equations of both cylinders on the specified last-vertex cylinder `W`. -/
theorem exists_fatHemisphereTransport_atIdentity_retained (e₀ : Edge x₀ y₀) (e : Edge x y) (i : ℕ)
    (s₀ : pt ⟶ fatHemisphereSource e₀ i) (a : (boundarySlice e) _⦋0⦌)
    (W : edge ⊗ interval ⟶ C)
    (hW₀ : transportEnd edge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (hW₁ : transportEnd edge SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e.edge)
    (V : fatJoin pt edge ⊗ interval ⟶ C)
    (hVbase : (fatJoinInr pt edge ▷ interval) ≫ V = W)
    (hV₀ : transportEnd (fatJoin pt edge) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) pt
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val)
    (hV₁ : transportEnd (fatJoin pt edge) SSet.coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt
        (pointClass a ≫ fatBoundaryBaseMap e)).val) :
    ∃ (H : fatJoin pt (Lower i ⊗ edge) ⊗ interval ⟶ C)
      (G : fatJoin pt (Sphere i) ⊗ interval ⟶ C)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i),
      transportEnd _ SSet.coherentIso.x₀ ≫ H =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) pt (s₀ ≫ fatSourceLower e₀ i)).val ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const y₀ : Sphere i ⟶ C) pt (s₀ ≫ fatSourceSphere e₀ i)).val ∧
      (fatJoin.map (𝟙 pt) (lowerLastEdge i) ▷ interval) ≫ H = V ∧
      (fatJoin.map (𝟙 pt) (lowerSphere i) ▷ interval) ≫ G =
        (fatJoin.map (𝟙 pt) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ edge) ▷ interval) ≫ H ∧
      (fatJoinInr pt (Lower i ⊗ edge) ▷ interval) ≫ H = (snd (Lower i) edge ▷ interval) ≫ W ∧
      (fatJoinInr pt (Sphere i) ▷ interval) ≫ G =
        ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ interval) ≫ W ∧
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt lower).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ H ∧
      (fatOvercategoryHomEquiv (SSet.const y : Sphere i ⟶ C) pt sphere).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ G ∧
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphere ≫ sphereUp (y := y) i := by
  obtain ⟨H, G, H₀, G₀, Hj, Gj, Hb, Gb⟩ := exists_fatHemisphereTransport e₀ i s₀ W hW₀ V hVbase hV₀
  obtain ⟨s, hs⟩ := exists_fatHemisphereSource_of_transport e i a W hW₁ V hV₁ H G Hj Gj Hb Gb
  exact ⟨H, G, s, H₀, G₀, Hj, Gj, Hb, Gb, hs⟩

end Hemisphere

section Replacement

open MonoidalClosed

/-- The replacement square read from a specified associated cylinder `H` at
the point `b` of the target slice. Its curried form is the component of `H`
at `b` followed by the pullback projection to the arrow quasicategory. -/
def replacementSquareOf {D : SSet.{u}} [D.Quasicategory] {x y : D _⦋0⦌} (f : Edge x y)
    {F : simplicialOvercategory (edgeEndpointPoint (edgeMap f) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap f) 0)}
    (H : (slicePullbackCorrespondence (edgeMap f)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap f)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap f)).targetInclusion)
    (b : (Δ[0] : SSet.{u}) ⟶ pointSlice D y) : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D :=
  uncurry (IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv (b ≫
    eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm))) ≫
      H.hom ≫ pullback.fst (arrowEndpoint D 1) (edgeMap f))

/-- At a vertex, the replacement square of `H` is the uncurried component
of `H` which is the right lift of the Cartesian source triangle in
`OriginalCartesianSourceClass`. -/
theorem replacementSquareOf_pointClass {D : SSet.{u}} [D.Quasicategory] {x y : D _⦋0⦌}
    (f : Edge x y)
    {F : simplicialOvercategory (edgeEndpointPoint (edgeMap f) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap f) 0)}
    (H : (slicePullbackCorrespondence (edgeMap f)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap f)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap f)).targetInclusion)
    (a : (pointSlice D y) _⦋0⦌) :
    replacementSquareOf f H (pointClass a) = uncurry (pullbackCylinderComponent f F H a) :=
  rfl

set_option maxHeartbeats 1800000 in
/-- The replacement square of a specified Cartesian associated cylinder has
the four properties used for the first-edge comparison: its bottom and top
are the legs of the pulled back and of the given point, its right side is
the edge, and its left side is an equivalence. -/
theorem replacementSquareOf_spec {D : SSet.{u}} [D.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint D 1))
    {x y : D _⦋0⦌} (f : Edge x y) (hf : IsIso (HomotopyCategory.homMk f))
    {F : simplicialOvercategory (edgeEndpointPoint (edgeMap f) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap f) 0)}
    (H : (slicePullbackCorrespondence (edgeMap f)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap f)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap f)).targetInclusion)
    (hH : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap f)).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom))
    (b : (Δ[0] : SSet.{u}) ⟶ pointSlice D y) :
    SSet.ι₀ ≫ replacementSquareOf f H b = pointLeg (b ≫ typedSlicePullback f F) ∧
      SSet.ι₁ ≫ replacementSquareOf f H b = pointLeg b ∧
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ replacementSquareOf f H b = edgeMap f ∧
      IsIso (HomotopyCategory.homMk (Edge.mk'
        (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫
          replacementSquareOf f H b)))) := by
  let p := arrowEndpoint D 1
  let e := edgeMap f
  let M := slicePullbackCorrespondence e
  let t := b ≫ eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
  let c := SSet.yonedaEquiv t
  let V := IntervalCorrespondence.intervalEdge c ≫ H.hom
  let w := V ≫ pullback.fst p e
  have hw : w ≫ p = e := by
    dsimp only [w]
    rw [Category.assoc, pullback.condition]
    exact (congrArg (· ≫ e) (H.edge_over c)).trans (Category.id_comp _)
  have hc : IsCartesianEdge p w :=
    (hC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) V).1 (hH c)
  have hcast (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p e =
        pullback.fst p (edgeEndpointPoint e i) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
      pullback.fst (pullback.snd p e) _ ≫ pullback.fst p e = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have ht : SSet.const c = t := by rw [← SSet.yonedaEquiv_symm_zero]; exact Equiv.symm_apply_apply _ _
  have hV₀ : stdSimplex.δ (1 : Fin 2) ≫ V = t ≫ F ≫ M.sourceInclusion := by
    dsimp only [V]
    rw [← Category.assoc, intervalEdge_first, Category.assoc, H.atSource, ht]
  have hV₁ : stdSimplex.δ (0 : Fin 2) ≫ V = t ≫ M.targetInclusion := by
    dsimp only [V]
    rw [← Category.assoc, intervalEdge_last, Category.assoc, H.atTarget, ht]
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ w = (b ≫ typedSlicePullback f F) ≫
      overcategoryToFixedTargetArrowFiber (pointClass x) ≫ pullback.fst p (pointClass x) := by
    dsimp only [w]
    rw [← Category.assoc, hV₀]
    change t ≫ (F ≫ overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ pullback.fst _ _) ≫
        pullback.fst p e = _
    simp only [Category.assoc]
    erw [hcast]
    have h :
        eqToHom (congrArg simplicialOvercategory (endpoint_zero f)) ≫
          overcategoryToFixedTargetArrowFiber (pointClass x) ≫ pullback.fst p (pointClass x) =
        overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 0) ≫
          pullback.fst p (edgeEndpointPoint e 0) := by
      rw [← Category.assoc, fixedTarget_cast (endpoint_zero f), Category.assoc,
        fixedTarget_fst_cast (endpoint_zero f)]
    simp only [typedSlicePullback, t, Category.assoc, h]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ w = b ≫
      overcategoryToFixedTargetArrowFiber (pointClass y) ≫ pullback.fst p (pointClass y) := by
    dsimp only [w]
    rw [← Category.assoc, hV₁]
    change t ≫ (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1) ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫ pullback.fst _ _) ≫
        pullback.fst p e = _
    simp only [Category.assoc]
    erw [hcast]
    dsimp only [t]
    rw [Category.assoc, ← Category.assoc (eqToHom _), fixedTarget_cast (endpoint_one f).symm,
      Category.assoc, fixedTarget_fst_cast (endpoint_one f).symm]
  let Q := uncurry w
  have hQ : replacementSquareOf f H b = Q := rfl
  rw [hQ]
  have face (i : Fin 2) : w ≫ arrowEndpoint D i =
      leftCylinderEndpoint i (Δ[1] : SSet.{u}) ≫ Q := by
    rw [← curry_uncurry w, curry_arrowEndpoint]
  have hor₀ : SSet.ι₀ ≫ Q =
      arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ w)) := by
    rw [arrowVertexEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rfl
  have hor₁ : SSet.ι₁ ≫ Q =
      arrowVertexEquiv D (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ w)) := by
    rw [arrowVertexEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rfl
  refine ⟨hor₀.trans ((congrArg (fun s ↦ arrowVertexEquiv D (SSet.yonedaEquiv s)) h₀).trans
    (fixedTargetArrow_point _)), hor₁.trans ((congrArg (fun s ↦ arrowVertexEquiv D
      (SSet.yonedaEquiv s)) h₁).trans (fixedTargetArrow_point b)), (face 1).symm.trans hw, ?_⟩
  let j := Edge.mk' (SSet.yonedaEquiv w)
  have hpj : (j.map p).edge = f.edge := by
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hw, Equiv.apply_symm_apply]
  have hjπ := isIso_homMk_of_edge_eq f (j.map p) hpj.symm hf
  let : InnerFibration p := hC.innerFibration
  have hj : IsIso (HomotopyCategory.homMk j) := by
    apply (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map p j).2
    refine ⟨?_, hjπ⟩
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
    exact (isPCartesianEdge_iff_shared p w).2 ((isCartesianEdge_iff_shared p w).1 hc)
  let p₀ := arrowEndpoint D 0
  have hj₀ : IsIso (HomotopyCategory.homMk (j.map p₀)) :=
    (mapHomotopyCategory p₀).map_isIso (HomotopyCategory.homMk j)
  apply isIso_homMk_of_edge_eq (j.map p₀) _ ?_ hj₀
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, face]

/-- The replacement square at a point can be taken to be the one read from
any Cartesian associated cylinder; in particular from the cylinder of the
Cartesian source record. -/
theorem exists_replacementSquare_atPoint_of_cylinder {D : SSet.{u}} [D.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint D 1))
    {x y : D _⦋0⦌} (f : Edge x y) (hf : IsIso (HomotopyCategory.homMk f))
    {F : simplicialOvercategory (edgeEndpointPoint (edgeMap f) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap f) 0)}
    (H : (slicePullbackCorrespondence (edgeMap f)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap f)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap f)).targetInclusion)
    (hH : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap f)).projection
      (IntervalCorrespondence.intervalEdge c ≫ H.hom))
    (a : (pointSlice D y) _⦋0⦌) :
    ∃ Q : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ D,
      Q = uncurry (pullbackCylinderComponent f F H a) ∧
      SSet.ι₀ ≫ Q = pointLeg (pointClass a ≫ typedSlicePullback f F) ∧
      SSet.ι₁ ≫ Q = pointLeg (pointClass a) ∧
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u}) ≫ Q = edgeMap f ∧
      IsIso (HomotopyCategory.homMk (Edge.mk'
        (SSet.yonedaEquiv (leftCylinderEndpoint 0 (Δ[1] : SSet.{u}) ≫ Q)))) :=
  ⟨replacementSquareOf f H (pointClass a), replacementSquareOf_pointClass f H a,
    replacementSquareOf_spec hC f hf H hH (pointClass a)⟩

end Replacement

section AmbientChart

open BifibrantSliceMappingComparison MonoidalClosed

set_option quotPrecheck false
set_option hygiene false

open BifibrantSliceNerve KanAmbientComparison KanSliceBaseChange SplitUniverseQuillen

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

set_option maxHeartbeats 1700000 in
/-- The simultaneous lower and sphere transport at the strict point, for a
given strict identity source point `s₀` at `a₀`. Every cylinder is retained:
the first-edge cylinders `U`, `W` of the original comparison, the last-vertex
cylinder `V` over `W`, and the lower and sphere cylinders `H`, `G` over `W`.
The lower and sphere coordinates of the transported point are the final ends
of `H` and `G`. -/
theorem CommonKanTriangle.exists_originalHemisphereFatTransport_retained
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    ∀ (s₀ : (Δ[0] : SSet.{u+1}) ⟶ fatHemisphereSource e₀ i) (a₀ : (boundarySlice e₀) _⦋0⦌),
      s₀ ≫ fatHemisphereSourceEvaluation e₀ i = pointClass a₀ ≫ fatBoundaryBaseMap e₀ →
      strictHemisphereLastPoint p q i CZ a₀ →
      ∃ (U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
        (V : fatJoin (Δ[0] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶
          pointSlice spaces.{u} z)
        (H : fatJoin (Δ[0] : SSet.{u+1}) (Lower.{u+1} i ⊗ (Δ[1] : SSet.{u+1})) ⊗ coherentIso.{u+1} ⟶
          pointSlice spaces.{u} z)
        (G : fatJoin (Δ[0] : SSet.{u+1}) (Sphere.{u+1} i) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
        (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i),
        (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{u+1}) ≫ U =
          (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ W ∧
        transportEnd _ coherentIso.x₀ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle e₀ a₀ ∧
        transportEnd _ coherentIso.x₁ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle e a ∧
        transportEnd _ coherentIso.x₀ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ nativeLastTriangle e₀ a₀ ∧
        transportEnd _ coherentIso.x₁ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ nativeLastTriangle e a ∧
        (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W ∧
        transportEnd _ coherentIso.x₀ ≫ V =
          (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
            (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val ∧
        transportEnd _ coherentIso.x₁ ≫ V =
          (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
            (pointClass a ≫ fatBoundaryBaseMap e)).val ∧
        transportEnd _ coherentIso.x₀ ≫ H =
          (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) _ (s₀ ≫ fatSourceLower e₀ i)).val ∧
        transportEnd _ coherentIso.x₀ ≫ G =
          (fatOvercategoryHomEquiv (SSet.const _ : Sphere.{u+1} i ⟶ _) _ (s₀ ≫ fatSourceSphere e₀ i)).val ∧
        (fatJoin.map (𝟙 _) (lowerLastEdge i) ▷ coherentIso.{u+1}) ≫ H = V ∧
        (fatJoin.map (𝟙 _) (lowerSphere i) ▷ coherentIso.{u+1}) ≫ G =
          (fatJoin.map (𝟙 _) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ H ∧
        (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ H = (snd (Lower i) _ ▷ coherentIso.{u+1}) ≫ W ∧
        (fatJoinInr _ (Sphere i) ▷ coherentIso.{u+1}) ≫ G =
          ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
            coherentIso.{u+1}) ≫ W ∧
        let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
        let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
        (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) _ lower).val =
          transportEnd _ coherentIso.x₁ ≫ H ∧
        (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Sphere i ⟶ _) _ sphere).val =
          transportEnd _ coherentIso.x₁ ≫ G ∧
        lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
          pointClass a ≫ fatBoundaryBaseMap e ∧
        (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
          lower ≫ fatCylinderRestrict e (equatorLower i) ∧
        (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
          sphere ≫ sphereUp (y := overcategoryVertex g) i := by
  dsimp only
  intro s₀ a₀ heval ha₀
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let p := modelMap R.p
  let q := modelMap R.q
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
  let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
  let e := triangleEdgeInSlice σ
  let a := strictChartVertex J' (strictHemisphereSource p q i)
  obtain ⟨U, W, hUW, hU₀, hU₁, hW₀, hW₁⟩ :=
    R.exists_originalHemisphereFirstEdgeCylinder σ i F hF J' hJ' a₀ ha₀
  obtain ⟨V, hL, hL₀, hL₁⟩ := exists_fatLastVertexTransport U W hUW
    (nativeLastTriangle e₀ a₀) (nativeLastTriangle e a) hU₀ hU₁ hW₀ hW₁
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀
  have h₁ := fatBoundaryBaseMap_identity_triangle e a
  have hV₀ : transportEnd _ coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val :=
    hL₀.trans (h₀.2.trans (by rw [heval]))
  have hV₁ : transportEnd _ coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
        (pointClass a ≫ fatBoundaryBaseMap e)).val :=
    hL₁.trans h₁.2
  obtain ⟨H, G, s, H₀, G₀, Hj, Gj, Hb, Gb, hrest⟩ :=
    exists_fatHemisphereTransport_atIdentity_retained e₀ e i s₀ a W
      (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hL hV₀ hV₁
  refine ⟨U, W, V, H, G, s, hUW, hU₀, hU₁, hW₀, hW₁, hL, hV₀, hV₁, H₀, ?_, Hj, Gj, Hb, Gb, ?_⟩
  · exact G₀
  · exact hrest

set_option maxHeartbeats 1700000 in
/-- The original statement of the simultaneous transport is a corollary of
the retained form, at the strict identity source point. -/
theorem CommonKanTriangle.exists_originalHemisphereFatTransport_of_retained
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource (modelMap R.p) (modelMap R.q) i)
    ∃ s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i,
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphere ≫ sphereUp (y := overcategoryVertex g) i := by
  dsimp only
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let p := modelMap R.p
  let q := modelMap R.q
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
  obtain ⟨_, s₀, a₀, _, heval, hprism⟩ := exists_strictHemisphereIdentityFatSource p q CZ i
  have ha₀ : strictHemisphereLastPoint p q i CZ a₀ := by
    unfold strictHemisphereLastPoint
    dsimp only
    rw [← heval]
    exact hprism
  obtain ⟨_, _, _, _, _, s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlower, hequator, hupper⟩ :=
    R.exists_originalHemisphereFatTransport_retained σ i F hF J' hJ' s₀ a₀ heval ha₀
  exact ⟨s, hlower, hequator, hupper⟩

end AmbientChart

end

end HigherToposTheory.RelativeHomotopyBoundary
