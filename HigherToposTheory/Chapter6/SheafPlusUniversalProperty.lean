module

public import HigherToposTheory.Chapter6.SheafPlusUnitRightKan
public import HigherToposTheory.Chapter6.SheafPlusCounitMate
public import HigherToposTheory.Chapter1.OppositeEdgeHomotopies

import all HigherToposTheory.Chapter6.SheafPlusUnit
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies

/-!
# The universal property of the covering-sieve plus unit

[HTT Lemma 6.2.2.14, printed pp. 581–582](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=599)
identifies precomposition by the plus unit with restriction into the sheaf's
pointwise right Kan extension, using the original adjunction mate.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u

namespace HigherToposTheory.CoveringSievePlus
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_rightMappingSpacePostcompose_of_isIso {X : SSet.{u}} [X.Quasicategory]
    (z : X _⦋0⦌) {a b : X _⦋0⦌} (e : Edge a b) (h : IsIso (HomotopyCategory.homMk e)) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z e)) := by
  obtain ⟨i, s, t⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 h
  refine ⟨⟨toKanHomotopyCategory.map (rightMappingSpacePostcompose z i), ?_, ?_⟩⟩
  · rw [rightMappingSpacePostcompose_comp_in_homotopyCategory z s,
      rightMappingSpacePostcompose_id_in_homotopyCategory]
  · rw [rightMappingSpacePostcompose_comp_in_homotopyCategory z t,
      rightMappingSpacePostcompose_id_in_homotopyCategory]

private theorem geometric_rightMappingSpaceMap_op_shared {X Y : SSet.{u+1}} [X.Quasicategory]
    [Y.Quasicategory] (S : X ⟶ Y) (x y : X.op _⦋0⦌)
    (hS : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap S (opObjEquiv y) (opObjEquiv x))) :
    simplicialGeometricWeakEquivalences (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (SSet.opFunctor.map S) x y) :=
  (geometric_iff_shared_rightMappingSpaceMap (SSet.opFunctor.map S) x y).1
    (rightMappingSpaceMap_op_geometric S x y hS)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_restrictedAdjunctionUnit {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit)
    (S : X ⟶ Y) (a : X _⦋0⦌) (b : Y _⦋0⦌)
    (hS : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (SSet.opFunctor.map S)
        (opObjEquiv.symm (R.app (op ⦋0⦌) b)) (opObjEquiv.symm a)))
    (hRS : R ≫ S = 𝟙 Y) :
    letI : Y.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      ((SSet.opFunctor.map S).app (op ⦋0⦌) (opObjEquiv.symm (R.app (op ⦋0⦌) b)))
      ((opEdge (η.component a)).map (SSet.opFunctor.map S)))) := by
  dsimp only
  let O := SSet.opFunctor
  let I := toKanHomotopyCategory.{u}
  let z : Y.op _⦋0⦌ := opObjEquiv.symm b
  let t : Y.op _⦋0⦌ := opObjEquiv.symm (L.app (op ⦋0⦌) a)
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let x : X.op _⦋0⦌ := opObjEquiv.symm (R.app (op ⦋0⦌) b)
  let y : X.op _⦋0⦌ := opObjEquiv.symm a
  let q := LeanFormalizations.Quasicategories.rightMappingSpaceMap (O.map S) x y
  let : IsIso (I.map q) := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map q).1 hS
  let : IsIso (I.map (η.mappingSpaceComparison a b)) := hη a b
  have hComp : O.map R ≫ O.map S = 𝟙 (Y.op) := by
    rw [← Functor.map_comp, hRS]
    exact O.map_id Y
  let hMap := LeanFormalizations.Quasicategories.rightMappingSpaceMap (O.map R ≫ O.map S) z t
  have hIso (k : Y.op ⟶ Y.op) (hk : k = 𝟙 _) :
      IsIso (I.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap k z t)) := by
    subst k
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_id, I.map_id]
    infer_instance
  let : IsIso (I.map hMap) := hIso _ hComp
  have he := unit_restriction_mate η S a b
  have hLeft : IsIso (I.map (η.mappingSpaceComparison a b) ≫ I.map q) := inferInstance
  let r := rightMappingSpacePostcompose
    ((O.map S).app (op ⦋0⦌) x) ((opEdge (η.component a)).map (O.map S))
  have hh : I.map (η.mappingSpaceComparison a b) ≫ I.map q = I.map hMap ≫ I.map r := he
  exact (isIso_comp_left_iff (I.map hMap) (I.map r)).1
    ((congrArg (fun f ↦ IsIso f) hh).mp hLeft)

set_option backward.isDefEq.respectTransparency false in
private def homotopyFunctionEdge {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g) := by
  refine Edge.mk (SSet.yonedaEquiv (curry H.h)) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv
      (functionSpaceVertexEquiv A B f)]
    apply congrArg SSet.yonedaEquiv
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex, whiskerLeft_source,
      Category.assoc, H.h₀]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Equiv.apply_symm_apply SSet.yonedaEquiv
      (functionSpaceVertexEquiv A B g)]
    apply congrArg SSet.yonedaEquiv
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_functionSpaceVertex, whiskerLeft_target,
      Category.assoc, H.h₁]

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyFunctionEdge_eval {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    ((homotopyFunctionEdge H).map (PointwiseIsomorphisms.evaluation A B x)).edge =
      (Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x).edge := by
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm ((evalAtVertex x B).app (op ⦋1⦌)
      (SSet.yonedaEquiv (curry H.h))) = _
  rw [← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry,
    simplicialHomotopy_component_yoneda]

private theorem homotopyFunctionEdge_eval_eq {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    ((homotopyFunctionEdge H).map (PointwiseIsomorphisms.evaluation A B x)).ofEq
      (eval_functionSpaceVertex f x) (eval_functionSpaceVertex g x) =
      Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x := by
  apply Edge.ext
  exact homotopyFunctionEdge_eval H x

private def evalFunctionEdge {A B : SSet.{u}} {f g : A ⟶ B} (x : A _⦋0⦌)
    (e : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g)) :
    Edge (f.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) x) :=
  (e.map (PointwiseIsomorphisms.evaluation A B x)).ofEq
    (eval_functionSpaceVertex f x) (eval_functionSpaceVertex g x)

private theorem evalFunctionEdge_homotopy {A B : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    evalFunctionEdge x (homotopyFunctionEdge H) =
      Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x :=
  homotopyFunctionEdge_eval_eq H x

private theorem evalFunctionEdge_isIso {A B : SSet.{u}} [B.Quasicategory] {f g : A ⟶ B}
    (x : A _⦋0⦌) (e : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g))
    (he : IsIso (HomotopyCategory.homMk e)) :
    IsIso (HomotopyCategory.homMk (evalFunctionEdge x e)) := by
  have h := (PointwiseIsomorphisms.isIso_homMk_iff e).1 he x
  let old := e.map (PointwiseIsomorphisms.evaluation A B x)
  have hAny {a b a' b' : B _⦋0⦌} (v : Edge a b) (r : a = a') (s : b = b')
      (hv : IsIso (HomotopyCategory.homMk v)) :
      IsIso (HomotopyCategory.homMk (v.ofEq r s)) := by
    subst a' b'
    exact hv
  exact hAny old _ _ h

private def evalFunctionEdge_compStruct {A B : SSet.{u}} {f g h : A ⟶ B}
    (x : A _⦋0⦌)
    {e₀₁ : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B g)}
    {e₁₂ : Edge (functionSpaceVertexEquiv A B g) (functionSpaceVertexEquiv A B h)}
    {e₀₂ : Edge (functionSpaceVertexEquiv A B f) (functionSpaceVertexEquiv A B h)}
    (τ : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    Edge.CompStruct (evalFunctionEdge x e₀₁) (evalFunctionEdge x e₁₂) (evalFunctionEdge x e₀₂) :=
  Edge.CompStruct.mk (τ.map (PointwiseIsomorphisms.evaluation A B x)).simplex
    (τ.map (PointwiseIsomorphisms.evaluation A B x)).d₂
    (τ.map (PointwiseIsomorphisms.evaluation A B x)).d₀
    (τ.map (PointwiseIsomorphisms.evaluation A B x)).d₁

set_option backward.isDefEq.respectTransparency false in
private theorem component_whiskeredUnit {A B C D : SSet.{u}} {L : B ⟶ C} {R : C ⟶ B}
    {f g : A ⟶ D} (a : A ⟶ B) (b : B ⟶ D) (η : AdjunctionUnitTransformation L R)
    (K : SSet.Homotopy f g) (hK : K.h = a ▷ Δ[1] ≫ η.h ≫ b) (x : A _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy K.toSimplicialObjectHomotopy x).edge =
      ((η.component (a.app (op ⦋0⦌) x)).map b).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
    η.component_yoneda, hK, ← Category.assoc, lift_whiskerRight, SSet.const_comp, Category.assoc]

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private def plusInput : presheaves C ⟶ presheaves (covInfinityCat J) :=
  sourceRestriction J ≫ projectionRightExtension J

private abbrev plusComparisonComponent (F : (presheaves C) _⦋0⦌) :=
  evalFunctionEdge F (homotopyFunctionEdge (maximalCoverToPlus J))

set_option backward.isDefEq.respectTransparency false in
private theorem maximalCoverToPlus_cylinder :
    (maximalCoverToPlus J).h = plusInput J ▷ Δ[1] ≫
      (forgetAdjunctionUnit J).val.h ≫ restrict (maximalCoverSection J) := rfl

private theorem plusComparisonComponent_edge (F : (presheaves C) _⦋0⦌) :
    (plusComparisonComponent J F).edge =
      (((forgetAdjunctionUnit J).val.component ((plusInput J).app (op ⦋0⦌) F)).map
        (restrict (maximalCoverSection J))).edge := by
  unfold plusComparisonComponent
  rw [evalFunctionEdge_homotopy]
  exact component_whiskeredUnit (plusInput J) (restrict (maximalCoverSection J))
    (forgetAdjunctionUnit J).val (maximalCoverToPlus J) (maximalCoverToPlus_cylinder J) F


private def plusComparisonFunctionEdge :
    Edge (functionSpaceVertexEquiv (presheaves C) (presheaves C) (maximalCoverPresheaf J))
      (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 _)) :=
  homotopyFunctionEdge (maximalCoverComparison J)

private theorem isIso_homMk_ofEq_iff {D : SSet.{u}} [D.Quasicategory]
    {a b a' b' : D _⦋0⦌} (f : Edge a b) (h₀ : a = a') (h₁ : b = b') :
    IsIso (HomotopyCategory.homMk (f.ofEq h₀ h₁)) ↔ IsIso (HomotopyCategory.homMk f) := by
  subst a' b'
  rfl

private theorem plusComparisonFunctionEdge_isIso
    (h : ∀ F : (presheaves C) _⦋0⦌, IsIso (HomotopyCategory.homMk
      (Edge.ofSimplicialObjectHomotopy (maximalCoverComparison J).toSimplicialObjectHomotopy F))) :
    IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J)) := by
  apply (PointwiseIsomorphisms.isIso_homMk_iff _).2
  intro F
  let e := (plusComparisonFunctionEdge J).map (PointwiseIsomorphisms.evaluation (presheaves C) (presheaves C) F)
  apply (isIso_homMk_ofEq_iff e (eval_functionSpaceVertex _ F) (eval_functionSpaceVertex _ F)).1
  have he := homotopyFunctionEdge_eval_eq (maximalCoverComparison J) F
  exact (congrArg (fun E ↦ IsIso (HomotopyCategory.homMk E)) he).mpr (h F)

private def plusCounitInverse (hπ : IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J))) :
    (plusComparisonFunctionEdge J).InvStruct :=
  Classical.choice ((isIso_homMk_iff_nonempty_invStruct _).1 hπ)

private def plusUnitEdge (hπ : IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J))) :
    Edge (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 _))
      (functionSpaceVertexEquiv (presheaves C) (presheaves C) (plus J)) :=
  (plusCounitInverse J hπ).inv.comp (homotopyFunctionEdge (maximalCoverToPlus J))

private def evaluatedPlusUnit (hπ : IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J)))
    (F : (presheaves C) _⦋0⦌) : Edge F ((plus J).app (op ⦋0⦌) F) :=
  evalFunctionEdge F (plusUnitEdge J hπ)

private theorem isIso_postcomp_ofEq {X : SSet.{u}} [X.Quasicategory] {x y z x' y' z' : X _⦋0⦌}
    (e : Edge y z) (hx : x = x') (hy : y = y') (hz : z = z')
    (h : IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e))) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x' (e.ofEq hy hz))) := by
  subst x' y' z'
  exact h

private theorem isIso_homMk_opEdge_of_isIso {X : SSet.{u}} [X.Quasicategory] [X.op.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) (h : IsIso (HomotopyCategory.homMk e)) :
    IsIso (HomotopyCategory.homMk (opEdge e)) := by
  obtain ⟨i⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 h
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨⟨opEdge i.inv, ?_, ?_⟩⟩
  · simpa only [opEdge_id] using opCompStruct i.invHomId
  · simpa only [opEdge_id] using opCompStruct i.homInvId

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_postcompose_restrictedUnitEdge {X Y : SSet.{u+1}} [X.Quasicategory]
    [Y.Quasicategory] {L : X ⟶ Y} {R : Y ⟶ X} (η : AdjunctionUnitTransformation L R)
    (hη : η.IsUnit) (S : X ⟶ Y) (a : X _⦋0⦌) (b : Y _⦋0⦌)
    (hRS : R ≫ S = 𝟙 Y)
    (hRestrict : simplicialGeometricWeakEquivalences
      (HigherToposTheory.rightMappingSpaceMap S a (R.app (op ⦋0⦌) b)))
    {x y : Y _⦋0⦌} (e : Edge x y)
    (hx : S.app (op ⦋0⦌) a = x) (hy : S.app (op ⦋0⦌) ((L ≫ R).app (op ⦋0⦌) a) = y)
    (he : ((η.component a).map S).edge = e.edge) :
    letI : Y.op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose (opObjEquiv.symm b) (opEdge e))) := by
  let : Y.op.Quasicategory := quasicategory_op
  let k := (η.component a).map S
  have hS := geometric_rightMappingSpaceMap_op_shared S
    (opObjEquiv.symm (R.app (op ⦋0⦌) b)) (opObjEquiv.symm a)
    (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hRestrict)
  have h₀ := isIso_restrictedAdjunctionUnit η hη S a b hS hRS
  have hb : ((SSet.opFunctor.map S).app (op ⦋0⦌) (opObjEquiv.symm (R.app (op ⦋0⦌) b))) =
      (opObjEquiv.symm b : Y.op _⦋0⦌) :=
    congrArg SSet.opObjEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app hRS (op ⦋0⦌)) b)
  have hk : (opEdge (η.component a)).map (SSet.opFunctor.map S) = opEdge k := rfl
  rw [hk] at h₀
  have h₁ := isIso_postcomp_ofEq (opEdge k) hb
    (congrArg SSet.opObjEquiv.symm hy) (congrArg SSet.opObjEquiv.symm hx) h₀
  have h₂ : (opEdge k).ofEq (congrArg SSet.opObjEquiv.symm hy)
      (congrArg SSet.opObjEquiv.symm hx) = opEdge e := by
    apply Edge.ext
    exact congrArg SSet.opObjEquiv.symm he
  rw [h₂] at h₁
  exact h₁

private theorem vertex_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = (f ≫ g).app (op ⦋0⦌) x := rfl

private theorem vertex_comp_eq {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (h : A ⟶ D)
    (e : f ≫ g = h) (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = h.app (op ⦋0⦌) x :=
  (vertex_comp f g x).trans (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x)

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_postcompose_op_maximalCoverToPlus (F G : (presheaves C) _⦋0⦌)
    (hRestrict : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (restrict (maximalCoverSection J)) ((plusInput J).app (op ⦋0⦌) F)
      ((forgetRestriction J).app (op ⦋0⦌) G))) :
    letI : (presheaves C).op.Quasicategory := quasicategory_op
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose
      (opObjEquiv.symm G) (opEdge (plusComparisonComponent J F)))) := by
  let L := forgetLeftExtension J
  let R := forgetRestriction J
  let S := restrict (maximalCoverSection J)
  let a := (plusInput J).app (op ⦋0⦌) F
  let η := forgetAdjunctionUnit J
  have hRS : R ≫ S = 𝟙 _ := forgetRestriction_maximalCoverSection J
  let A := plusInput J
  have hA : A ≫ (L ≫ R) ≫ S = plus J := by
    rw [Category.assoc, hRS, Category.comp_id]
    rfl
  have hB : A ≫ S = maximalCoverPresheaf J :=
    Category.assoc (sourceRestriction J) (projectionRightExtension J) S
  have hu := vertex_comp_eq A S (maximalCoverPresheaf J) hB F
  have hv := (vertex_comp (L ≫ R) S a).trans (vertex_comp_eq A ((L ≫ R) ≫ S) (plus J) hA F)
  exact isIso_postcompose_restrictedUnitEdge η.val η.property S a G hRS hRestrict
    (plusComparisonComponent J F) hu hv (plusComparisonComponent_edge J F).symm

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
private theorem geometric_precomposition_evaluatedPlusUnit
    (hπ : IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J))) (F G : (presheaves C) _⦋0⦌)
    (hRestrict : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (restrict (maximalCoverSection J)) ((plusInput J).app (op ⦋0⦌) F)
      ((forgetRestriction J).app (op ⦋0⦌) G))) :
    letI : (presheaves C).op.Quasicategory := quasicategory_op
    simplicialGeometricWeakEquivalences
      (rightMappingSpacePostcompose (opObjEquiv.symm G) (opEdge (evaluatedPlusUnit J hπ F))) := by
  dsimp only
  let P := presheaves C
  let : P.op.Quasicategory := quasicategory_op
  let z : P.op _⦋0⦌ := opObjEquiv.symm G
  let i := (plusCounitInverse J hπ).inv
  let e := homotopyFunctionEdge (maximalCoverToPlus J)
  have hi : IsIso (HomotopyCategory.homMk i) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨(plusCounitInverse J hπ).invStructInv⟩
  let := isIso_postcompose_op_maximalCoverToPlus J F G hRestrict
  let := isIso_rightMappingSpacePostcompose_of_isIso z _ (isIso_homMk_opEdge_of_isIso _
    (evalFunctionEdge_isIso F i hi))
  have τ := opCompStruct (evalFunctionEdge_compStruct F (Edge.compStruct i e))
  have hcomp := rightMappingSpacePostcompose_comp_in_homotopyCategory z τ
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  change IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose z (opEdge (evalFunctionEdge F (i.comp e)))))
  rw [← hcomp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem homotopy_equivalence_precomposition_evaluatedPlusUnit
    (hπ : IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J))) (F G : (presheaves C) _⦋0⦌)
    (hRestrict : simplicialGeometricWeakEquivalences (HigherToposTheory.rightMappingSpaceMap
      (restrict (maximalCoverSection J)) ((plusInput J).app (op ⦋0⦌) F)
      ((forgetRestriction J).app (op ⦋0⦌) G))) :
    letI : (presheaves C).op.Quasicategory := quasicategory_op
    HasSimplicialHomotopyInverse
      (rightMappingSpacePostcompose (opObjEquiv.symm G) (opEdge (evaluatedPlusUnit J hπ F))) := by
  dsimp only
  let P := presheaves C
  let : P.op.Quasicategory := quasicategory_op
  let z : P.op _⦋0⦌ := opObjEquiv.symm G
  let x : P.op _⦋0⦌ := opObjEquiv.symm ((plus J).app (op ⦋0⦌) F)
  let y : P.op _⦋0⦌ := opObjEquiv.symm F
  let k := rightMappingSpacePostcompose z (opEdge (evaluatedPlusUnit J hπ F))
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z x).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z x
  let : (LeanFormalizations.Quasicategories.rightMappingSpace z y).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex z y
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan k).1
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map k).1
    (geometric_precomposition_evaluatedPlusUnit J hπ F G hRestrict)

private theorem plusComparison_isIso :
    IsIso (HomotopyCategory.homMk (plusComparisonFunctionEdge J)) :=
  plusComparisonFunctionEdge_isIso J (maximalCoverComparison_isIso J)

/-- The coherent unit of the actual covering-sieve plus construction. It
composes the inverse of the restricted projection counit with the restricted
unit of the forgetful adjunction. -/
public def plusUnit :
    Edge (functionSpaceVertexEquiv (presheaves C) (presheaves C) (𝟙 _))
      (functionSpaceVertexEquiv (presheaves C) (presheaves C) (plus J)) :=
  plusUnitEdge J (plusComparison_isIso J)

/-- The unit at an original presheaf (F), with target its original (F^+). -/
public def plusUnitAt (F : (presheaves C) _⦋0⦌) :
    Edge F ((plus J).app (op ⦋0⦌) F) :=
  evalFunctionEdge F (plusUnit J)

/-- Sheaf locality tests the covering monomorphisms into representables in
the common-universe presheaf presentation. -/
public theorem isSheaf_iff_isLocal (G : (presheaves C) _⦋0⦌) :
    IsSheaf J G ↔ LocalEquivalences.IsLocal (CoveringMonomorphisms J) (ULift.up G) :=
  Iff.rfl

/-- HTT 6.2.2.14. Precomposing with the original plus unit from (F) to
(F^+) induces a homotopy equivalence on maps into a sheaf (G). We use
right mapping spaces of the opposite presheaf category to model precomposition. -/
public theorem plusUnit_precomposition_hasSimplicialHomotopyInverse
    (F G : (presheaves C) _⦋0⦌) (hG : IsSheaf J G) :
    letI : (presheaves C).op.Quasicategory := quasicategory_op
    HasSimplicialHomotopyInverse
      (rightMappingSpacePostcompose (opObjEquiv.symm G) (opEdge (plusUnitAt J F))) :=
  homotopy_equivalence_precomposition_evaluatedPlusUnit J (plusComparison_isIso J) F G
    (geometric_maximalCover_restriction_of_sheaf J ((plusInput J).app (op ⦋0⦌) F) G hG)

end
end HigherToposTheory.CoveringSievePlus
