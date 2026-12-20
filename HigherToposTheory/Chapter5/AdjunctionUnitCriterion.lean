module

public import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# The mapping-space criterion for a unit transformation

HTT Proposition 5.2.2.8 compares the unit map with the composition
map of a coCartesian edge of the right correspondence.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
  (rightMappingSpaceMap rightMappingSpaceMap_comp rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem isIso_postcompose_iff_of_projected_triangle
    {A X C : SSet.{u}} [X.Quasicategory] [C.Quasicategory]
    (j : A ⟶ X) (m : X ⟶ C) (x y : A _⦋0⦌) (c : X _⦋0⦌)
    (e : Edge (j.app (op ⦋0⦌) y) c)
    (u : Edge ((j ≫ m).app (op ⦋0⦌) y) (m.app (op ⦋0⦌) c))
    (τ : Edge.CompStruct (Edge.id ((j ≫ m).app (op ⦋0⦌) y)) u (e.map m))
    (hj : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y)))
    (hm : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap m (j.app (op ⦋0⦌) x) c))) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose (j.app (op ⦋0⦌) x) e)) ↔
      IsIso (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (j ≫ m) x y ≫
          rightMappingSpacePostcompose ((j ≫ m).app (op ⦋0⦌) x) u)) := by
  let H := toKanHomotopyCategory.{u}
  let a := H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y)
  let b := H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap m (j.app (op ⦋0⦌) x) c)
  let e' := H.map (rightMappingSpacePostcompose (j.app (op ⦋0⦌) x) e)
  let u' := H.map (rightMappingSpacePostcompose ((j ≫ m).app (op ⦋0⦌) x) u)
  have hTri := rightMappingSpacePostcompose_comp_in_homotopyCategory
    ((j ≫ m).app (op ⦋0⦌) x) τ
  rw [rightMappingSpacePostcompose_id_in_homotopyCategory, Category.id_comp] at hTri
  have hNat := (rightMappingSpacePostcompose_naturality_in_homotopyCategory
    m (j.app (op ⦋0⦌) x) e).symm
  let v := H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap m
    (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y))
  have hTri' : H.map (rightMappingSpacePostcompose
      (m.app (op ⦋0⦌) (j.app (op ⦋0⦌) x)) (e.map m)) = u' := hTri.symm
  have hFactor : a ≫ v =
      H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (j ≫ m) x y) := by
    change H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y) ≫
      H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap m
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)) = _
    rw [← Functor.map_comp, ← rightMappingSpaceMap_comp]
  have eq : a ≫ e' ≫ b =
      H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (j ≫ m) x y) ≫ u' := by
    calc
      a ≫ e' ≫ b = a ≫ v ≫ H.map (rightMappingSpacePostcompose
          (m.app (op ⦋0⦌) (j.app (op ⦋0⦌) x)) (e.map m)) := congrArg (a ≫ ·) hNat
      _ = (a ≫ v) ≫ u' := by rw [hTri', Category.assoc]
      _ = _ := by rw [hFactor]
  rw [Functor.map_comp]
  change IsIso e' ↔ IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (j ≫ m) x y) ≫ u')
  rw [← eq, isIso_comp_left_iff, isIso_comp_right_iff]

open CartesianIntervalCorrespondence

private def cylinderHomotopy {C D K : SSet.{u}} {M : IntervalCorrespondence C D}
    {l r : K ⟶ M.total} (F : M.Cylinder l r) : SSet.Homotopy l r where
  h := F.hom
  h₀ := F.atSource
  h₁ := F.atTarget
  rel := ((Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _

private def cylinderComponent {C D K : SSet.{u}} {M : IntervalCorrespondence C D}
    {l r : K ⟶ M.total} (F : M.Cylinder l r) (x : K _⦋0⦌) :
    Edge (l.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) x) :=
  Edge.ofSimplicialObjectHomotopy (cylinderHomotopy F).toSimplicialObjectHomotopy x

private theorem cylinderComponent_yoneda {C D K : SSet.{u}} {M : IntervalCorrespondence C D}
    {l r : K ⟶ M.total} (F : M.Cylinder l r) (x : K _⦋0⦌) :
    SSet.yonedaEquiv.symm (cylinderComponent F x).edge = vertexEvaluation x F.hom :=
  simplicialHomotopy_component_yoneda (cylinderHomotopy F) x

private theorem sourceCoordinate_source_vertex {C D : SSet.{u}} (g : D ⟶ C) (x : C _⦋0⦌) :
    (sourceCoordinate g).app (op ⦋0⦌) ((correspondence g).sourceInclusion.app (op ⦋0⦌) x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (sourceInclusion_sourceCoordinate g) _) x

private theorem sourceCoordinate_target_vertex {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (sourceCoordinate g).app (op ⦋0⦌) ((correspondence g).targetInclusion.app (op ⦋0⦌) y) =
      g.app (op ⦋0⦌) y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (targetInclusion_sourceCoordinate g) _) y

private def projectedUnitComponent {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌) :
    let N := correspondence g
    let q := sourceCoordinate g
    Edge ((N.sourceInclusion ≫ q).app (op ⦋0⦌) x)
      ((f ≫ N.targetInclusion ≫ q).app (op ⦋0⦌) x) :=
  Edge.mk (η.component x).edge
    ((η.component x).src_eq.trans (sourceCoordinate_source_vertex g x).symm)
    ((η.component x).tgt_eq.trans (sourceCoordinate_target_vertex g (f.app (op ⦋0⦌) x)).symm)

private theorem yonedaEquiv_symm_id_edge {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  rw [Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

private def projectedUnitTriangle {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g)
    (F : (correspondence g).Cylinder (correspondence g).sourceInclusion
      (f ≫ (correspondence g).targetInclusion))
    (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ (correspondence g).total)
    (h₂ : C ◁ stdSimplex.δ (2 : Fin 3) ≫ T = η.h ≫ (correspondence g).sourceInclusion)
    (h₀ : C ◁ stdSimplex.δ (0 : Fin 3) ≫ T =
      f ▷ (Δ[1] : SSet.{u}) ≫ (associatedRightCylinder g).hom)
    (h₁ : C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom)
    (x : C _⦋0⦌) :
    Edge.CompStruct (projectedUnitComponent η x) (Edge.id _)
      ((cylinderComponent F x).map (sourceCoordinate g)) := by
  let q := sourceCoordinate g
  apply vertexEvaluation_compStruct x (T ≫ q)
  · change vertexEvaluation x (C ◁ stdSimplex.δ (2 : Fin 3) ≫ (T ≫ q)) =
      SSet.yonedaEquiv.symm (η.component x).edge
    rw [← Category.assoc, h₂, Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id]
    exact (η.component_yoneda x).symm
  · rw [← Category.assoc, h₀, Category.assoc, associatedRightCylinder_sourceCoordinate,
      vertexEvaluation_whiskerRight, vertexEvaluation_fst, yonedaEquiv_symm_id_edge]
    exact congrArg (SSet.const (X := Δ[1]))
      (sourceCoordinate_target_vertex g (f.app (op ⦋0⦌) x)).symm
  · rw [← Category.assoc, h₁, vertexEvaluation_postcomp, ← cylinderComponent_yoneda,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]

private theorem isIso_postcompose_comparison_congr
    {A C : SSet.{u}} [C.Quasicategory] {g g' : A ⟶ C} (hg : g = g')
    (x y : A _⦋0⦌) {z z' : C _⦋0⦌} (hz : z = z')
    {u : Edge (g.app (op ⦋0⦌) y) z} {u' : Edge (g'.app (op ⦋0⦌) y) z'}
    (hu : u.edge = u'.edge) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap g x y ≫
        rightMappingSpacePostcompose (g.app (op ⦋0⦌) x) u)) ↔
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap g' x y ≫
        rightMappingSpacePostcompose (g'.app (op ⦋0⦌) x) u')) := by
  subst g' z'
  have : u = u' := Edge.ext hu
  subst u'
  rfl

private theorem isIso_postcompose_op_cylinder_iff_isIso_unit
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g)
    (F : (correspondence g).Cylinder (correspondence g).sourceInclusion
      (f ≫ (correspondence g).targetInclusion))
    (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ (correspondence g).total)
    (h₂ : C ◁ stdSimplex.δ (2 : Fin 3) ≫ T = η.h ≫ (correspondence g).sourceInclusion)
    (h₀ : C ◁ stdSimplex.δ (0 : Fin 3) ≫ T =
      f ▷ (Δ[1] : SSet.{u}) ≫ (associatedRightCylinder g).hom)
    (h₁ : C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom)
    (x : C _⦋0⦌) (y : D _⦋0⦌)
    (hj : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map (correspondence g).targetInclusion) (opObjEquiv.symm y)
        (opObjEquiv.symm (f.app (op ⦋0⦌) x))))) :
    let N := correspondence g
    letI : InnerFibration N.projection := (isCartesianFibration_correspondence g).innerFibration
    letI : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
    letI : N.total.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) y)) (opEdge (cylinderComponent F x)))) ↔
      IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison x y)) := by
  dsimp only
  let N := correspondence g
  let : InnerFibration N.projection := (isCartesianFibration_correspondence g).innerFibration
  let : N.total.Quasicategory := quasicategory_of_innerFibration N.projection
  let : N.total.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let j := opFunctor.map N.targetInclusion
  let m := opFunctor.map (sourceCoordinate g)
  let y' : D.op _⦋0⦌ := opObjEquiv.symm y
  let fx : D.op _⦋0⦌ := opObjEquiv.symm (f.app (op ⦋0⦌) x)
  let c : N.total.op _⦋0⦌ := opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) x)
  let e : Edge (j.app (op ⦋0⦌) fx) c := opEdge (cylinderComponent F x)
  let u : Edge ((j ≫ m).app (op ⦋0⦌) fx) (m.app (op ⦋0⦌) c) := opEdge (projectedUnitComponent η x)
  have hOpMap : opEdge ((cylinderComponent F x).map (sourceCoordinate g)) = e.map m := by
    apply Edge.ext
    rfl
  have τ : Edge.CompStruct (Edge.id ((j ≫ m).app (op ⦋0⦌) fx)) u (e.map m) := by
    have hτ := opCompStruct (projectedUnitTriangle η F T h₂ h₀ h₁ x)
    rw [opEdge_id, hOpMap] at hτ
    exact hτ
  have hm : IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      m (j.app (op ⦋0⦌) y') c)) :=
    isIso_map_rightMappingSpaceMap_op_sourceCoordinate g x y
  have hCompose : j ≫ m = opFunctor.map g := by
    change opFunctor.map N.targetInclusion ≫ opFunctor.map (sourceCoordinate g) = _
    rw [← opFunctor.map_comp, targetInclusion_sourceCoordinate]
  have hEnd : m.app (op ⦋0⦌) c = opObjEquiv.symm x := by
    change (opFunctor.map (sourceCoordinate g)).app (op ⦋0⦌)
      (opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) x)) = _
    rw [opFunctor_map, Equiv.apply_symm_apply, sourceCoordinate_source_vertex]
  exact (isIso_postcompose_iff_of_projected_triangle j m y' fx c e u τ hj hm).trans
    (isIso_postcompose_comparison_congr hCompose y' fx hEnd (u := u) (u' := opEdge (η.component x)) rfl)

private theorem isIso_rightMappingSpaceMap_of_iso {A B : SSet.{u}}
    (f : A ⟶ B) [IsIso f] (x y : A _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
  open LeanFormalizations.Quasicategories in
  have h : IsPullback f f (𝟙 B) (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have pb := isPullback_rightMappingSpaceMap h x y
  have : IsIso (rightMappingSpaceMapTo (𝟙 B) (f.app _ x) (f.app _ y)
      (congrArg (fun k : A ⟶ B ↦ k.app (op ⦋0⦌) x) h.w.symm)
      (congrArg (fun k : A ⟶ B ↦ k.app (op ⦋0⦌) y) h.w.symm)) := by
    rw [rightMappingSpaceMapTo, rightMappingSpaceMap_id, Category.id_comp]
    infer_instance
  exact pb.isIso_fst_of_isIso

private theorem isIso_op_targetInclusion_mappingSpace {C D : SSet.{u}} (g : D ⟶ C)
    (y z : D.op _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (opFunctor.map (correspondence g).targetInclusion) y z) := by
  let p := (correspondence g).projection
  let j := opFunctor.map (correspondence g).targetInclusion
  let b : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let i := pullback.fst (oppositeIntervalProjection p) (SSet.const b : Δ[0] ⟶ Δ[1])
  let e := opFunctor.mapIso (targetFiberIso g) ≪≫ oppositeCorrespondenceFiberIso p 1
  have hj : j = e.hom ≫ i := by
    change opFunctor.map ((targetFiberIso g).hom ≫ pullback.fst _ _) =
      opFunctor.map (targetFiberIso g).hom ≫ (oppositeCorrespondenceFiberIso p 1).hom ≫ i
    rw [Functor.map_comp]
    congr 1
    exact (oppositeCorrespondenceFiberIso_hom_fst p 1).symm
  have := isIso_rightMappingSpaceMap_of_iso e.hom y z
  have hFiber (a : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (ha : a = stdSimplex.δ (1 : Fin 2))
      (v w : (pullback (oppositeIntervalProjection p) a) _⦋0⦌) :
      IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (pullback.fst (oppositeIntervalProjection p) a) v w) := by
    subst a
    let j := correspondenceSourceInclusion (oppositeIntervalProjection p)
    have := isIso_rightMappingSpaceMap_correspondenceSourceInclusion (oppositeIntervalProjection p) v w
    have h := rightMappingSpaceIso_naturality j v w
    change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap j v w)
    rw [← isIso_comp_left_iff (rightMappingSpaceIso v w).hom, ← h]
    infer_instance
  have := hFiber (SSet.const b) stdSimplex.δ_one_eq_const.symm
    (e.hom.app (op ⦋0⦌) y) (e.hom.app (op ⦋0⦌) z)
  change IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap j y z)
  rw [hj, rightMappingSpaceMap_comp]
  infer_instance

private theorem oppositeIntervalEdge_eq_opEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : Edge x y) : oppositeIntervalEdge e = opEdge e := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [yonedaEquiv_symm_oppositeIntervalEdge_edge, opEdge_edge]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫
    opFunctor.map (SSet.yonedaEquiv.symm e.edge)) = opObjEquiv.symm e.edge
  rw [LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]

/-- A unit triangle identifies the mapping-space criterion for its unit with
coCartesianity of the long cylinder's components. -/
theorem isUnit_iff_cylinderComponent_isCocartesian
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g)
    (F : (correspondence g).Cylinder (correspondence g).sourceInclusion
      (f ≫ (correspondence g).targetInclusion))
    (T : C ⊗ (Δ[2] : SSet.{u}) ⟶ (correspondence g).total)
    (h₂ : C ◁ stdSimplex.δ (2 : Fin 3) ≫ T = η.h ≫ (correspondence g).sourceInclusion)
    (h₀ : C ◁ stdSimplex.δ (0 : Fin 3) ≫ T =
      f ▷ (Δ[1] : SSet.{u}) ≫ (associatedRightCylinder g).hom)
    (h₁ : C ◁ stdSimplex.δ (1 : Fin 3) ≫ T = F.hom) :
    η.IsUnit ↔ ∀ x : C _⦋0⦌,
      IsCocartesianEdge (correspondence g).projection (IntervalCorrespondence.intervalEdge x ≫ F.hom) := by
  let N := correspondence g
  let p := N.projection
  let p' := oppositeIntervalProjection p
  let : InnerFibration p := (isCartesianFibration_correspondence g).innerFibration
  let : InnerFibration p' := inferInstanceAs (InnerFibration (oppositeIntervalProjection p))
  let : N.total.Quasicategory := quasicategory_of_innerFibration p
  let : N.total.op.Quasicategory := quasicategory_op
  have hvertex (y : D _⦋0⦌) :
      p'.app (op ⦋0⦌) (opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) y)) =
        stdSimplex.obj₀Equiv.symm 0 := by
    apply (oppositeIntervalProjection_vertex_eq_iff p _ 1).2
    change (pullback.fst p _ ≫ p).app (op ⦋0⦌) (N.target.app _ y) = _
    rw [pullback.condition, SSet.comp_const, SSet.const_app, SimplexCategory.const_eq_id, op_id]
    change ((Δ[1] : SSet.{u}).map (𝟙 (op ⦋0⦌))) _ = _
    simp
  have hcover (w : N.total.op _⦋0⦌) (hw : p'.app (op ⦋0⦌) w = stdSimplex.obj₀Equiv.symm 0) :
      ∃ y : D _⦋0⦌, opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) y) = w := by
    obtain ⟨v, hv⟩ := exists_correspondenceFiber_one_vertex_of_oppositeIntervalProjection_zero p hw
    refine ⟨(targetFiberIso g).inv.app _ v, ?_⟩
    change opObjEquiv.symm ((pullback.fst p _).app (op ⦋0⦌)
      (((targetFiberIso g).inv ≫ (targetFiberIso g).hom).app (op ⦋0⦌) v)) = w
    rw [Iso.inv_hom_id]
    exact hv
  have htest (x : C _⦋0⦌) (y : D _⦋0⦌) :
      IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
        (opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) y)) (opEdge (cylinderComponent F x)))) ↔
      IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison x y)) := by
    have := isIso_op_targetInclusion_mappingSpace g (opObjEquiv.symm y)
      (opObjEquiv.symm (f.app (op ⦋0⦌) x))
    exact isIso_postcompose_op_cylinder_iff_isIso_unit η F T h₂ h₀ h₁ x y
      (toKanHomotopyCategory.map_isIso _)
  have hcriterion (x : C _⦋0⦌) :
      IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ F.hom) ↔
        ∀ w : N.total.op _⦋0⦌, p'.app (op ⦋0⦌) w = stdSimplex.obj₀Equiv.symm 0 →
          IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose w (opEdge (cylinderComponent F x)))) := by
    have hc : SSet.yonedaEquiv.symm (cylinderComponent F x).edge =
        IntervalCorrespondence.intervalEdge x ≫ F.hom := cylinderComponent_yoneda F x
    have he : SSet.yonedaEquiv.symm (cylinderComponent F x).edge ≫ p = 𝟙 _ :=
      (congrArg (· ≫ p) hc).trans (F.edge_over x)
    rw [← hc, isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalEdge]
    have hcart := isPCartesianEdge_iff_isIso_rightMappingSpacePostcompose p'
      (oppositeIntervalEdge (cylinderComponent F x)) (oppositeIntervalEdge_over_forward p _ he)
    simpa only [oppositeIntervalEdge_eq_opEdge] using hcart
  constructor
  · intro h x
    apply (hcriterion x).2
    intro w hw
    obtain ⟨y, rfl⟩ := hcover w hw
    exact (htest x y).2 (h x y)
  · intro h x y
    exact (htest x y).1 ((hcriterion x).1 (h x) _ (hvertex y))

/-- HTT Proposition 5.2.2.8. The left functor is left adjoint to the specified
right functor exactly when there is a unit transformation whose actual
composition maps are isomorphisms in the Kan homotopy category. -/
theorem isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) (g : D ⟶ C) :
    IsQuasicategoryLeftAdjoint f g ↔ ∃ η : AdjunctionUnitTransformation f g, η.IsUnit := by
  constructor
  · intro h
    obtain ⟨F, hF, η, T, h₀, h₁, _, h₂⟩ := exists_adjunctionUnitTriangle h
    exact ⟨η, (isUnit_iff_cylinderComponent_isCocartesian η F T h₂.symm h₀ h₁).2 hF⟩
  · rintro ⟨η, hη⟩
    obtain ⟨F, T, h₀, h₁, _, h₂⟩ := exists_adjunctionCylinderTriangle_of_unitTransformation
      (correspondence g) (isCartesianFibration_correspondence g) f g η (associatedRightCylinder g)
    exact (isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence f g).2
      ⟨F, (isUnit_iff_cylinderComponent_isCocartesian η F T h₂ h₀ h₁).1 hη⟩

end

end HigherToposTheory
