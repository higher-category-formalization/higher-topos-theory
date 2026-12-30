module

import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryConeCharts
import all HigherToposTheory.Chapter6.OriginalHemisphere.BoundarySphereUniverses
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex
import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderStrictSliceEdges
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter6.SimplicialSliceAdjoints
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.PointedYonedaTriangles
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import HigherToposTheory.Chapter4.FatOvercategory

/-!
# Enriched evaluation in the common charts

The universal family lives in the same lifted Kan-slice enrichment used by
the common triangle. Its vertex specializations are the strict evaluation
edges of that enrichment.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceNerve SimplicialSliceAdjoints

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "L" => SSet.uliftFunctor.{u+1,u}
local notation "vtx" => coherentNerveVertexEquiv

variable {X Y : SSet.{u}} (p : X ⟶ Y)

private abbrev cotensorBase (K : SSet.{u}) :=
  pullback.snd ((ihom K).map p) (constantFamily K Y) ≫ pointCotensorNatIso.hom.app Y

/-- The relative cotensor as an object of the common strict slice. -/
def strictCotensor [Fibration p] (K : SSet.{u}) : KanSlice Y := by
  let : Fibration ((ihom K).map p) := inferInstance
  let : Fibration (pullback.snd ((ihom K).map p) (constantFamily K Y)) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback _ _) (mem_fibrations _))
  exact ⟨Over.mk (cotensorBase p K), by change Fibration (cotensorBase p K); infer_instance⟩

private def fibrationObject [Fibration p] : KanSlice Y :=
  ⟨Over.mk p, ‹Fibration p›⟩

private def cotensorIdentity (K : SSet.{u}) :
    (Δ[0] : SSet.{u}) ⟶ sectionSpace (cotensorBase p K) (cotensorBase p K) :=
  (sectionSpaceHomEquiv _ _ _).symm ⟨fst _ _, rfl⟩

/-- The evaluation family is the transpose of the identity section under the
verified strict cotensor universal property. -/
def strictCotensorFamily [Fibration p] (K : SSet.{u}) :
    K ⟶ (strictCotensor p K ⟶[SSet.{u}] (fibrationObject p)) :=
  CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
    uncurry (cotensorIdentity p K ≫ (relativeCotensorSectionsIso p K (cotensorBase p K)).hom) ≫
      (sliceSimplicialSectionIso (Over.mk (cotensorBase p K)) (Over.mk p)).hom

set_option maxHeartbeats 1100000 in
/-- In product coordinates the family used for the coherent nerve is exactly
the counit obtained by uncurrying the strict pullback leg. -/
theorem strictCotensorFamily_product [Fibration p] (K : SSet.{u}) :
    (sliceSimplicialMappingHomEquiv (strictCotensor p K).val (fibrationObject p).val K
      (strictCotensorFamily p K)).left =
      (β_ (relativeCotensor p K) K).hom ≫
        uncurry (pullback.fst ((ihom K).map p) (constantFamily K Y)) := by
  let e := relativeCotensorSectionIso p K
  let b := cotensorBase p K
  let d := leftFibrationCotensorProjection p K
  let w := relativeCotensorSectionIso_projection p K
  let s := cotensorIdentity p K ≫ (sectionSpacePostcomposeIso e w b).hom
  have hs : (sectionSpaceHomEquiv d b Δ[0] s).val = fst _ _ ≫ e.hom := by
    change (sectionSpaceHomEquiv d b Δ[0]
      (cotensorIdentity p K ≫ sectionSpacePostcompose b d e.hom w b)).val = _
    rw [sectionSpaceHomEquiv_comp_postcompose]
    exact congrArg (fun f ↦ f.val ≫ e.hom)
      ((sectionSpaceHomEquiv b b Δ[0]).apply_symm_apply ⟨fst _ _, rfl⟩)
  let S := (sliceSimplicialSectionIso (strictCotensor p K).val (fibrationObject p).val)
  change (sectionSpaceHomEquiv p b K ((𝟙 K) ≫ (strictCotensorFamily p K) ≫ S.inv)).val = _
  rw [Category.id_comp]
  have h : strictCotensorFamily p K ≫ S.inv =
      CartesianMonoidalCategory.lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        uncurry (s ≫ (leftFibrationCotensorSectionsIso p b K).hom) := by
    change (_ ≫ uncurry (cotensorIdentity p K ≫ (relativeCotensorSectionsIso p K b).hom) ≫
      S.hom) ≫ S.inv = _
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  rw [h, leftFibrationCotensorSectionsIso_hom_familyAtPoint p b K s e.hom hs,
    relativeCotensorSectionIso_fst]

/-- Restricting the universal evaluation family in the shape is the same
as precomposing the universal family of the smaller cotensor by the
strict restriction map. -/
theorem strictCotensorFamily_restrict_product [Fibration p] {A K : SSet.{u}} (a : A ⟶ K) :
    (relativeCotensor p K ◁ a) ≫
        (sliceSimplicialMappingHomEquiv (strictCotensor p K).val (fibrationObject p).val K
          (strictCotensorFamily p K)).left =
      (relativeCotensorRestrict p a ▷ A) ≫
        (sliceSimplicialMappingHomEquiv (strictCotensor p A).val (fibrationObject p).val A
          (strictCotensorFamily p A)).left := by
  rw [strictCotensorFamily_product, strictCotensorFamily_product,
    BraidedCategory.braiding_naturality_right_assoc, ← uncurry_pre_app,
    BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
    relativeCotensorRestrict_fst]
  rfl

/-- The strict map at a point of the indexing shape is the literal
relative evaluation followed by removal of the point cotensor. -/
def strictCotensorEvaluation [Fibration p] {K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K) :
    (strictCotensor p K).val ⟶ (fibrationObject p).val :=
  Over.homMk (relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X) (by
    change (relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X) ≫ p = cotensorBase p K
    have hn : pointCotensorNatIso.hom.app X ≫ p =
        (ihom (Δ[0] : SSet.{u})).map p ≫ pointCotensorNatIso.hom.app Y :=
      (pointCotensorNatIso.hom.naturality p).symm
    rw [Category.assoc, hn]
    unfold cotensorBase relativeEvaluation pointEvaluation
    simp only [Category.assoc]
    rw [← (pre a).naturality_assoc, pullback.condition_assoc, ← Category.assoc (constantFamily K Y),
      constantFamily_pointEvaluation, Category.id_comp])

/-- Reading a vertex of the universal family gives exactly the strict
edge point for evaluation. -/
theorem strictCotensorFamily_point [Fibration p] {K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K) :
    SSet.yonedaEquiv (a ≫ strictCotensorFamily p K) =
      SSet.unitHomEquiv _ (strictOverPoint (strictCotensorEvaluation p a)) := by
  let A := (strictCotensor p K).val
  let B := (fibrationObject p).val
  apply Subtype.ext
  change (SSet.yonedaEquiv (a ≫ strictCotensorFamily p K)).val = _
  erw [← sliceSimplicialMappingHomEquiv_yoneda A B, Equiv.symm_apply_apply,
    sliceSimplicialMappingHomEquiv_comp_parameter]
  change (A.left ◁ a) ≫ (sliceSimplicialMappingHomEquiv A B K (strictCotensorFamily p K)).left =
    (SSet.unitHomEquiv _ (strictOverPoint (strictCotensorEvaluation p a))).val
  rw [strictCotensorFamily_product]
  simp only [strictOverPoint, Equiv.apply_symm_apply]
  change _ = fst A.left Δ[0] ≫ relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X
  change (relativeCotensor p K ◁ a) ≫ (β_ (relativeCotensor p K) K).hom ≫
      uncurry (pullback.fst ((ihom K).map p) (constantFamily K Y)) = _
  rw [BraidedCategory.braiding_naturality_right_assoc, ← uncurry_pre_app]
  let R := relativeCotensor p K
  let m := relativeEvaluation p a
  change (β_ R (Δ[0] : SSet.{u})).hom ≫ uncurry m =
    fst R Δ[0] ≫ m ≫ pointCotensorNatIso.hom.app X
  rw [pointCotensorNatIso_hom_app, uncurry_eq]
  let l : (ihom (Δ[0] : SSet.{u})).obj X ⟶
      (Δ[0] : SSet.{u}) ⊗ (ihom (Δ[0] : SSet.{u})).obj X := CartesianMonoidalCategory.lift
    (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom (Δ[0] : SSet.{u})).obj X))
  have h : (β_ R (Δ[0] : SSet.{u})).hom ≫ ((Δ[0] : SSet.{u}) ◁ m) =
      fst R Δ[0] ≫ m ≫ l := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        l, CartesianMonoidalCategory.lift_snd, Category.comp_id]
      rw [← Category.assoc, CartesianMonoidalCategory.braiding_hom_snd]
  rw [← Category.assoc, h]
  simp only [Category.assoc]
  rfl


/-- Evaluating the strict cotensor at the specified point yields the
fibrant domain over the source of the given fibration. -/
def strictEvaluatedCotensor [Fibration p] {K : SSet.{u}} (a : (Δ[0] : SSet.{u}) ⟶ K) :
    KanSlice X :=
  ⟨Over.mk (relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X), by
    let : Fibration (relativeEvaluation p a) := fibration_relativeEvaluation p a
    change Fibration (relativeEvaluation p a ≫ pointCotensorNatIso.hom.app X)
    infer_instance⟩

/-- The object over the target obtained by postcomposing the evaluated
cotensor is the strict cone apex in the target chart. -/
theorem strictEvaluatedCotensor_postcompose [Fibration p] {K : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ K) :
    (kanPostcompose p).obj (strictEvaluatedCotensor p a) = strictCotensor p K := by
  apply Subtype.ext
  rw [kanPostcompose_obj]
  change Over.mk ((strictCotensorEvaluation p a).left ≫ p) = Over.mk (cotensorBase p K)
  exact congrArg Over.mk (Over.w (strictCotensorEvaluation p a))

private abbrev liftSlice (Y : SSet.{u}) := lifted.{u,u+1} (KanSlice Y)

/-- The coherent cylinder in the supplied chart, with its parameter written in
the universe of the actual sphere cone. -/
def strictCotensorChartCylinder [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) : ((SSet.uliftFunctor.{u+1,u}).obj K) ⊗ Δ[1] ⟶ D :=
  (SSet.uliftFunctor.{u+1,u}.map (strictCotensorFamily p K) ▷ (Δ[1] : SSet.{u+1})) ≫
    coherentHomCylinder.{u+1} (C := liftSlice Y) (strictCotensor p K)
      (fibrationObject p) ≫ J

theorem strictCotensorChartCylinder_zero [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    SSet.ι₀ ≫ strictCotensorChartCylinder p K J =
      SSet.const (J.app _ ((vtx (liftSlice Y)).symm (strictCotensor p K))) := by
  have h := @coherentHomCylinder_zero (liftSlice Y) (strictCotensor p K) (fibrationObject p)
  rw [strictCotensorChartCylinder, SSet.ι₀_comp_assoc, ← Category.assoc (SSet.ι₀)]
  erw [h, SSet.const_comp]

theorem strictCotensorChartCylinder_one [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    SSet.ι₁ ≫ strictCotensorChartCylinder p K J =
      SSet.const (J.app _ ((vtx (liftSlice Y)).symm (fibrationObject p))) := by
  have h := @coherentHomCylinder_one (liftSlice Y) (strictCotensor p K) (fibrationObject p)
  rw [strictCotensorChartCylinder, SSet.ι₁_comp_assoc, ← Category.assoc (SSet.ι₁)]
  erw [h, SSet.const_comp]

/-- The strict evaluation family defines a fat cone in the very same
chart, with constant base diagram on the given fibration object. -/
def strictCotensorChartFatCone [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    fatJoin (Δ[0] : SSet.{u+1}) ((SSet.uliftFunctor.{u+1,u}).obj K) ⟶ D := by
  let T := (SSet.uliftFunctor.{u+1,u}).obj K
  let e := strictCotensorChartCylinder p K J
  refine fatJoin.desc
    (SSet.const (J.app _ ((vtx (liftSlice Y)).symm (strictCotensor p K))))
    ((snd (Δ[0] : SSet.{u+1}) T ▷ Δ[1]) ≫ e)
    (SSet.const (J.app _ ((vtx (liftSlice Y)).symm (fibrationObject p)))) ?_ ?_
  · rw [SSet.ι₀_comp_assoc, strictCotensorChartCylinder_zero, SSet.comp_const, SSet.comp_const]
  · rw [SSet.ι₁_comp_assoc, strictCotensorChartCylinder_one]

/-- Reading the fat cone on its cylinder gives the original chart family. -/
theorem strictCotensorChartFatCone_cylinder [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    fatJoinCylinder _ _ ≫ strictCotensorChartFatCone p K J =
      (snd (Δ[0] : SSet.{u+1}) (SSet.uliftFunctor.{u+1,u}.obj K) ▷ Δ[1]) ≫
        strictCotensorChartCylinder p K J :=
  fatJoin.cylinder_desc _ _ _ _ _

/-- The strict fat cone has the indicated constant diagram as its base. -/
theorem strictCotensorChartFatCone_base [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    fatJoinInr _ _ ≫ strictCotensorChartFatCone p K J =
      SSet.const (J.app _ ((vtx (liftSlice Y)).symm (fibrationObject p))) :=
  fatJoin.inr_desc _ _ _ _ _

/-- Its apex is the image of the strict apex under the supplied chart. -/
theorem strictCotensorChartFatCone_apex [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    fatJoinInl _ _ ≫ strictCotensorChartFatCone p K J =
      SSet.const (J.app _ ((vtx (liftSlice Y)).symm (strictCotensor p K))) :=
  fatJoin.inl_desc _ _ _ _ _

/-- The strict fat cone's point in the fat overcategory of its constant
diagram. Its finality is the extension of the enriched section universal
property to coherent cone families. -/
def strictCotensorChartFatConePoint [Fibration p] (K : SSet.{u}) {D : SSet.{u+1}}
    (J : nerve Y ⟶ D) :
    (fatOvercategory (SSet.const (J.app _ ((vtx (liftSlice Y)).symm (fibrationObject p))) :
      SSet.uliftFunctor.{u+1,u}.obj K ⟶ D)) _⦋0⦌ :=
  SSet.yonedaEquiv ((fatOvercategoryHomEquiv _ (Δ[0] : SSet.{u+1})).symm
    ⟨strictCotensorChartFatCone p K J, strictCotensorChartFatCone_base p K J⟩)

/-- Read a thin cone as a cylinder without changing its apex or its
diagram. The collapse is natural in the shape. -/
def actualConeCylinderCollapse (K : SSet.{u}) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ simplicialLeftCone K :=
  (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ▷ Δ[1]) ≫
    fatJoinCylinderComparison (Δ[0] : SSet.{u}) K

theorem actualConeCylinderCollapse_restrict {A K : SSet.{u}} (a : A ⟶ K) :
    (a ▷ (Δ[1] : SSet.{u})) ≫ actualConeCylinderCollapse K =
      actualConeCylinderCollapse A ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ a) := by
  let p (T : SSet.{u}) : T ⟶ (Δ[0] : SSet.{u}) ⊗ T :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from T) (𝟙 T)
  have h : a ≫ p K = p A ≫ (𝟙 (Δ[0] : SSet.{u}) ⊗ₘ a) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [p]
  change (a ▷ Δ[1]) ≫ (p K ▷ Δ[1]) ≫ _ = ((p A ▷ Δ[1]) ≫ _) ≫ _
  rw [← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, Category.assoc,
    fatJoinCylinderComparison_naturality]
  rfl

private abbrev cylinderAtPoint {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    (Δ[1] : SSet.{u}) ⟶ K ⊗ (Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ b) (𝟙 Δ[1])

private theorem cylinderAtPoint_precomp {A K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ A)
    (k : A ⟶ K) :
    cylinderAtPoint b ≫ (k ▷ (Δ[1] : SSet.{u})) = cylinderAtPoint (b ≫ k) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      cylinderAtPoint, CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      cylinderAtPoint, CartesianMonoidalCategory.lift_snd]

private theorem rightCylinder_at {D : SSet.{u}} {x y : D _⦋0⦌}
    (b : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x y) :
    cylinderAtPoint (𝟙 (Δ[0] : SSet.{u})) ≫
      cylinderFamilyPrism (b ≫ rightMappingSpaceCylinderInclusion x y) = edgeOfRightPoint b := by
  let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  have hC : cylinderToSuffixPointJoin.{u} 0 = fst (Δ[1] : SSet.{u}) Δ[0] ≫ j.inv := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact cylinderToSuffixPointJoin_zero_comp_std
  rw [cylinderFamilyPrism, rightMappingSpaceCylinderInclusion_computation, hC, edgeOfRightPoint]
  have h : cylinderAtPoint (𝟙 (Δ[0] : SSet.{u})) ≫ (β_ (Δ[0] : SSet.{u}) Δ[1]).hom ≫
      fst (Δ[1] : SSet.{u}) Δ[0] = 𝟙 _ := by
    rw [CartesianMonoidalCategory.braiding_hom_fst, cylinderAtPoint, CartesianMonoidalCategory.lift_snd]
  rw [← Category.assoc (cylinderAtPoint (𝟙 (Δ[0] : SSet.{u}))), ← Category.assoc,
    ← Category.assoc, Category.assoc (cylinderAtPoint (𝟙 (Δ[0] : SSet.{u}))), h, Category.id_comp]

/-- At the lifted parameter of a strict vertex the chart cylinder reads
back the very same strict edge, before passing to the homotopy category. -/
theorem strictCotensorChartCylinder_at [Fibration p] {K : SSet.{u}}
    (a : (Δ[0] : SSet.{u}) ⟶ K) {D : SSet.{u+1}} (J : nerve Y ⟶ D) :
    cylinderAtPoint ((uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ SSet.uliftFunctor.{u+1,u}.map a) ≫
      strictCotensorChartCylinder p K J =
    SSet.yonedaEquiv.symm ((strictSliceEdge (strictCotensorEvaluation p a)).map J).edge := by
  let C := liftSlice Y
  let A : C := strictCotensor p K
  let B : C := fibrationObject p
  let a' := (uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ SSet.uliftFunctor.{u+1,u}.map a
  let m := strictCotensorEvaluation p a
  let e := strictSliceNerveEdge m
  let v := strictOverPoint m
  let v' := liftPointEquiv.{u,u+1} _ v
  have ha : a ≫ strictCotensorFamily p K = BifibrantSliceNerve.pointUnitIso.hom ≫ v := by
    apply SSet.yonedaEquiv.injective
    rw [strictCotensorFamily_point, BifibrantSliceNerve.pointUnitIso_const, SSet.yonedaEquiv_const]
  have hLift : a' ≫ SSet.uliftFunctor.{u+1,u}.map (strictCotensorFamily p K) =
      BifibrantSliceNerve.pointUnitIso.hom ≫ v' := by
    change ((uliftStdIso.{u,u+1} ⦋0⦌).inv ≫ _) ≫ _ = _
    rw [Category.assoc]
    rw [← Functor.map_comp, ha, Functor.map_comp,
      show v' = _ from liftPointEquiv_apply _ _, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ SSet.uliftFunctor.{u+1,u}.map v)
    apply (cancel_mono (Functor.Monoidal.εIso (SSet.uliftFunctor.{u+1,u})).inv).1
    exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  have hv : a' ≫ SSet.uliftFunctor.{u+1,u}.map (strictCotensorFamily p K) =
      SSet.const (coherentNerveEdgeEquiv A B e) := by
    rw [hLift, BifibrantSliceNerve.pointUnitIso_const]
    exact congrArg SSet.const ((coherentNerveEdgeEquiv A B).apply_symm_apply _).symm
  change cylinderAtPoint a' ≫ _ = _
  rw [strictCotensorChartCylinder, ← Category.assoc, ← Category.assoc, cylinderAtPoint_precomp, hv,
    coherentHomCylinder]
  rw [show cylinderAtPoint (SSet.const (coherentNerveEdgeEquiv A B e)) =
      cylinderAtPoint (𝟙 (Δ[0] : SSet.{u+1})) ≫
        (SSet.const (coherentNerveEdgeEquiv A B e) ▷ (Δ[1] : SSet.{u+1})) by
      rw [cylinderAtPoint_precomp, Category.id_comp]]
  let t : (Δ[0] : SSet.{u+1}) ⟶ (A ⟶[SSet.{u+1}] B) :=
    SSet.const (coherentNerveEdgeEquiv A B e)
  let r := coherentHomToRightMapping A B
  let c := rightMappingSpaceCylinderInclusion ((vtx C).symm A) ((vtx C).symm B)
  change (cylinderAtPoint (𝟙 _) ≫ (t ▷ (Δ[1] : SSet.{u+1}))) ≫
    cylinderFamilyPrism (r ≫ c) ≫ J = _
  have h := cylinderFamilyPrism_precomp t (r ≫ c)
  have h' : cylinderAtPoint (𝟙 _) ≫ (t ▷ (Δ[1] : SSet.{u+1})) ≫
      cylinderFamilyPrism (r ≫ c) = e.val := by
    rw [← h, ← Category.assoc t, rightCylinder_at]
    exact canonicalRightEdge e
  have he : SSet.yonedaEquiv.symm ((strictSliceEdge m).map J).edge = e.val ≫ J := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, strictSliceEdge_edge, Equiv.symm_apply_apply]
  calc
    _ = (cylinderAtPoint (𝟙 _) ≫ (t ▷ (Δ[1] : SSet.{u+1})) ≫
        cylinderFamilyPrism (r ≫ c)) ≫ J := by simp only [Category.assoc]
    _ = _ := (congrArg (· ≫ J) h').trans he.symm

/-- Specialization of the cone cylinder at a chosen vertex is the
Book's actual evaluation leg, on the nose as a simplicial map. -/
theorem actualConeCylinderCollapse_at {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    cylinderAtPoint b ≫ actualConeCylinderCollapse K = limitEvaluationEdge b := by
  let I : SSet.{u} := Δ[1]
  let T : SSet.{u} := Δ[0]
  let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
  let w : I ⟶ T ⊗ I := cylinderAtPoint (𝟙 T)
  have hw : cylinderAtPoint b = w ≫ (b ▷ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, cylinderAtPoint,
        CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
      exact (CartesianMonoidalCategory.lift_snd _ _).symm
  have h₀ : w ≫ actualConeCylinderCollapse T = j.inv := by
    apply (cancel_mono j.hom).1
    have hproj := fatJoinCylinderComparison_comp_projection T T
    change fatJoinCylinderComparison T T ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from T ×ₘ stdSimplex.isTerminalObj₀.from T) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom = snd _ _ at hproj
    rw [show stdSimplex.isTerminalObj₀.from T = 𝟙 T from
      stdSimplex.isTerminalObj₀.hom_ext _ _, ← prod_id] at hproj
    have hmap : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (T, T)) =
        𝟙 (LeanFormalizations.Quasicategories.simplicialJoin T T) :=
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id (T, T)
    rw [hmap] at hproj
    erw [Category.id_comp] at hproj
    change (w ≫ (_ ≫ fatJoinCylinderComparison T T)) ≫ j.hom = _
    rw [Category.assoc, Category.assoc, show j.hom =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom from rfl, hproj]
    exact ((congrArg (w ≫ ·) (CartesianMonoidalCategory.whiskerRight_snd _ _)).trans
      (CartesianMonoidalCategory.lift_snd _ _)).trans j.inv_hom_id.symm
  rw [hw, Category.assoc, actualConeCylinderCollapse_restrict, ← Category.assoc, h₀]
  rfl

/-- Apply the collapse to the actual supplied sphere cone. -/
def suppliedSphereCylinder {C : SSet.{u}} {a : C _⦋0⦌} {i : ℕ}
    (τ : SphereTruncation a i) : Equator i ⊗ Δ[1] ⟶ C :=
  actualConeCylinderCollapse (Equator i) ≫ τ.cone

/-- The cylinder of the supplied cone carries exactly its last-vertex edge. -/
theorem suppliedSphereCylinder_lastVertex {C : SSet.{u}} {a : C _⦋0⦌} {i : ℕ}
    (τ : SphereTruncation a i) :
    cylinderAtPoint (SSet.const (boundaryLastVertex i)) ≫ suppliedSphereCylinder τ =
      SSet.yonedaEquiv.symm τ.evaluation.edge := by
  rw [suppliedSphereCylinder, ← Category.assoc, actualConeCylinderCollapse_at, τ.evaluation_eq]
  rfl

/-- Hemisphere restriction of the supplied cylinder is restriction of the
same join diagram. This holds before passage to homotopy classes. -/
theorem suppliedSphereCylinder_restrict {C : SSet.{u}} {a : C _⦋0⦌} {i : ℕ}
    (τ : SphereTruncation a i) {A : SSet.{u}} (k : A ⟶ Equator i) :
    (k ▷ (Δ[1] : SSet.{u})) ≫ suppliedSphereCylinder τ =
      actualConeCylinderCollapse A ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ τ.cone := by
  rw [suppliedSphereCylinder, ← Category.assoc, actualConeCylinderCollapse_restrict, Category.assoc]


/-- The cone cylinder commutes with transport along the same equivalence
of slices that carries the supplied truncation unit. -/
theorem suppliedSphereCylinder_mapEquivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {J : C ⟶ D} (hJ : categoricalEquivalences J)
    {a : C _⦋0⦌} {i : ℕ} (τ : SphereTruncation a i) :
    suppliedSphereCylinder (τ.mapEquivalence hJ) = suppliedSphereCylinder τ ≫ J := by
  exact (Category.assoc _ _ _).symm

attribute [local instance] quasicategory_simplicialOvercategory

/-- For the target cone of the supplied triangle, the cylinder read in
the source chart is obtained by the original iterated-slice projection. -/
theorem suppliedSphereCylinder_triangleTargetSphere {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) {i : ℕ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    suppliedSphereCylinder (triangleTargetSphere σ υ) =
      suppliedSphereCylinder υ ≫ sphereSliceProjection g := by
  exact (Category.assoc _ _ _).symm


/-- Following the last vertex through the universe comparison leaves the
actual supplied edge unchanged. -/
theorem suppliedSphereCylinder_liftedLastVertex {C : SSet.{u+1}} {a : C _⦋0⦌} {i : ℕ}
    (τ : SphereTruncation a i) :
    cylinderAtPoint ((uliftStdIso.{u,u+1} ⦋0⦌).inv ≫
      SSet.uliftFunctor.{u+1,u}.map (SSet.const (boundaryLastVertex i) :
        (Δ[0] : SSet.{u}) ⟶ Equator i)) ≫
      ((equatorUniverseIso i).hom ▷ (Δ[1] : SSet.{u+1})) ≫ suppliedSphereCylinder τ =
      SSet.yonedaEquiv.symm τ.evaluation.edge := by
  rw [← Category.assoc, cylinderAtPoint_precomp, Category.assoc, equatorUniverseIso_lastVertex,
    Iso.inv_hom_id_assoc, suppliedSphereCylinder_lastVertex]

end
end HigherToposTheory.RelativeHomotopyBoundary
