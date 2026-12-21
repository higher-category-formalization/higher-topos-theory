module

public import HigherToposTheory.Chapter4.SmoothMaps
public import HigherToposTheory.Chapter4.GeometricUniverseLift
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
public import LeanFormalizations.Quasicategories.PointUndercategoryYoneda

/-!
# Restricting the double slice to the representable identity

The first comparison used in [HTT Lemma 5.1.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=343)
pulls the original overcategory back along the undercategory of the
representing vertex. Properness of a right fibration preserves the
left-anodyne inclusion of the identity in that undercategory.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Pulling a right fibration back to the undercategory of an original vertex
gives the same geometric type as its strict fibre at the identity. The
comparison is the map of the actual pullbacks. -/
theorem geometric_representableSlice_identity {T B : SSet.{u}} [B.Quasicategory]
    (p : T ⟶ B) (hp : rightFibrations p) (s : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences (((Over.pullback p).map
      (Over.homMk
        (SSet.const (pointUndercategoryIdentity s))
        (pointUndercategoryIdentity_comp_projection s) :
        Over.mk (SSet.const s : Δ[0] ⟶ B) ⟶
          Over.mk (joinExtensionsProjection (SSet.const s : Δ[0] ⟶ B)))).left) := by
  let f : Over.mk (SSet.const s : Δ[0] ⟶ B) ⟶
      Over.mk (joinExtensionsProjection (SSet.const s : Δ[0] ⟶ B)) :=
    Over.homMk (SSet.const (pointUndercategoryIdentity s))
      (pointUndercategoryIdentity_comp_projection s)
  have hi : leftAnodyneExtensions f.left :=
    (isInitial_pointUndercategoryIdentity s).leftAnodyneExtensions_point
  have hp' : IsRightFibration p := (isRightFibration_iff_rightFibrations p).2 hp
  have hProper := (isProper_iff_smoothMaps_op p).1 (isProper_of_isRightFibration hp')
  have h := (smoothMaps_op_iff_preserves_leftAnodyne p).1 hProper f hi
  exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ h)

private abbrev pointUnder {C : SSet.{u}} (a : C _⦋0⦌) : Over C :=
  Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ C))

private theorem leftFibrations_pointUnder {C : SSet.{u}} [C.Quasicategory] (a : C _⦋0⦌) :
    leftFibrations (pointUnder a).hom :=
  (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)

private def pointUnderComparison {C D : SSet.{u}} (q : C ⟶ D) (a : C _⦋0⦌) :
    pointUnder a ⟶ (Over.pullback q).obj (pointUnder (q.app (op ⦋0⦌) a)) := by
  let δ := simplicialUndercategoryChange
    (r := SSet.const (q.app (op ⦋0⦌) a)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
    (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp])
  exact Over.homMk (pullback.lift δ (pointUnder a).hom
    (simplicialUndercategoryChange_projection ..)) (pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem pointUnderComparison_vertexFiber {C D : SSet.{u}} (q : C ⟶ D)
    (a x : C _⦋0⦌) :
    ((Over.pullback (SSet.const x : Δ[0] ⟶ C)).map (pointUnderComparison q a)).left ≫
        ((pullbackLeftPullbackSndIso (pointUnder (q.app (op ⦋0⦌) a)).hom q (SSet.const x)) ≪≫
          eqToIso (congrArg (pullback (pointUnder (q.app (op ⦋0⦌) a)).hom ·)
            (SSet.const_comp x q))).hom =
      simplicialUndercategoryFiberChange
        (r := SSet.const (q.app (op ⦋0⦌) a)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
        (𝟙 _) q (by rw [Category.id_comp, SSet.const_comp]) (SSet.const x) (SSet.const_comp x q) := by
  let a' := q.app (op ⦋0⦌) a
  let π := (pointUnder a').hom
  let v : (Δ[0] : SSet.{u}) ⟶ C := SSet.const x
  let e := pullbackLeftPullbackSndIso π q v
  let c := eqToIso (congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ D ↦ pullback π t) (SSet.const_comp x q))
  have hc₁ : c.hom ≫ pullback.fst π (SSet.const (q.app (op ⦋0⦌) x)) =
      pullback.fst π (v ≫ q) := by
    change eqToHom (congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ D ↦ pullback π t)
      (SSet.const_comp x q)) ≫ _ = _
    exact pullback_fst_after_point_cast π (SSet.const_comp x q)
  have hc₂ : c.hom ≫ pullback.snd π (SSet.const (q.app (op ⦋0⦌) x)) =
      pullback.snd π (v ≫ q) := by
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change ((Over.pullback v).map (pointUnderComparison q a)).left ≫ (e ≪≫ c).hom = _
  apply pullback.hom_ext
  · rw [Iso.trans_hom, Category.assoc, Category.assoc, hc₁, pullbackLeftPullbackSndIso_hom_fst,
      ← Category.assoc]
    dsimp only [π, pointUnder, Over.mk_hom]
    rw [simplicialUndercategoryFiberChange_fst]
    let F := pointUnderComparison q a
    let δ := simplicialUndercategoryChange
      (r := SSet.const a') (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) (𝟙 _) q
      (by rw [Category.id_comp, SSet.const_comp])
    have hF : F.left ≫ pullback.fst π q = δ := pullback.lift_fst _ _ _
    have hG : ((Over.pullback v).map F).left ≫ pullback.fst (pullback.snd π q) v =
        pullback.fst (pointUnder a).hom v ≫ F.left := pullback.lift_fst _ _ _
    exact (congrArg (· ≫ pullback.fst π q) hG).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst (pointUnder a).hom v ≫ ·) hF))
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem geometric_pointUnderComparison_fiber {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (q : C ⟶ D) (a x : C _⦋0⦌)
    (h : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap q a x)) :
    simplicialGeometricWeakEquivalences
      (((Over.pullback (SSet.const x : Δ[0] ⟶ C)).map (pointUnderComparison q a)).left) := by
  let e := (pullbackLeftPullbackSndIso (pointUnder (q.app (op ⦋0⦌) a)).hom q
      (SSet.const x : Δ[0] ⟶ C)) ≪≫
    eqToIso (congrArg (pullback (pointUnder (q.app (op ⦋0⦌) a)).hom ·) (SSet.const_comp x q))
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso
    (((Over.pullback (SSet.const x : Δ[0] ⟶ C)).map (pointUnderComparison q a)).left) e.hom,
    pointUnderComparison_vertexFiber]
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  apply (simplicialUndercategoryPointFiberChange_hasSimplicialHomotopyInverse_iff_leftMappingSpace q a x).2
  rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
  apply (hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap q a x).2
  let f := LeanFormalizations.Quasicategories.rightMappingSpaceMap q a x
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a x).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
    (q.app (op ⦋0⦌) a) (q.app (op ⦋0⦌) x)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1
  have he : simplicialGeometricWeakEquivalences ((rightMappingSpaceIso a x).hom ≫ f) := by
    rw [← rightMappingSpaceIso_naturality q a x]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _ h (MorphismProperty.of_isIso _ _)
  rwa [simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso] at he

/-- In a family of diagrams, point undercategories compare by the actual
maps of right mapping spaces to the vertices of that family. -/
theorem pointUnderComparison_pullback_zigzag {B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (a : C _⦋0⦌) (b : B ⟶ C)
    (h : ∀ x : B _⦋0⦌, simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap q a (b.app (op ⦋0⦌) x))) :
    LeftFibrationCovariantZigzag
      ((Over.pullback b).obj (Over.mk (simplicialUndercategoryProjection (SSet.const a : Δ[0] ⟶ C))))
      ((Over.pullback (b ≫ q)).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) a) : Δ[0] ⟶ D)))) := by
  let P := pointUnder a
  let Q := pointUnder (q.app (op ⦋0⦌) a)
  let R := (Over.pullback q).obj Q
  let F := pointUnderComparison q a
  let L := Over.pullback b
  have hP : leftFibrations (L.obj P).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) (leftFibrations_pointUnder a)
  have hQ : leftFibrations (((Over.pullback (b ≫ q)).obj Q).hom) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (leftFibrations_pointUnder (q.app (op ⦋0⦌) a))
  have hR : leftFibrations (L.obj R).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (leftFibrations_pointUnder (q.app (op ⦋0⦌) a)))
  have hL : LeftFibrationCovariantZigzag (L.obj P) (L.obj R) := by
    refine LeftFibrationCovariantZigzag.of_vertexFibres (L.map F) hP hR fun v ↦ ?_
    let x := SSet.yonedaEquiv v
    have hv : v ≫ b = SSet.const (b.app (op ⦋0⦌) x) := by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hbasic := geometric_pointUnderComparison_fiber q a (b.app (op ⦋0⦌) x) (h x)
    have hsingle (w : (Δ[0] : SSet.{u}) ⟶ C)
        (hw : w = SSet.const (b.app (op ⦋0⦌) x)) :
        simplicialGeometricWeakEquivalences (((Over.pullback w).map F).left) := by
      subst w
      exact hbasic
    let e := pullbackLeftPullbackSndIso P.hom b v
    let d := pullbackLeftPullbackSndIso R.hom b v
    have hcomp : ((Over.pullback v).map (L.map F)).left ≫ d.hom =
        e.hom ≫ ((Over.pullback (v ≫ b)).map F).left :=
      baseChangeMap_comp_pullbackLeftPullbackSndIso F.w b v
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ d.hom).1
    rw [hcomp, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hsingle _ hv
  exact Relation.EqvGen.trans _ _ _ hL
    (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp b q).app Q).symm hQ)

end
end HigherToposTheory
end
