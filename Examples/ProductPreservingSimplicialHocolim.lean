module

import HigherToposTheory.Chapter5.ProductPreservingSimplicialHocolim
import Mathlib.CategoryTheory.Limits.FintypeCat

/-! # Examples for HTT Proposition 5.5.9.14 and Lemma 5.5.9.15

A concrete, non-constant simplicial object `cosimplicialPoints` in `Diagram FiniteShape`
(where `FiniteShape = FintypeCat.Skeleton.{0}` is the skeleton of finite sets, a small
category with finite products):

- At simplicial degree `[n]` and finite set `S`, the value is the discrete simplicial set
  on `Fin (n + 1) → S` (representable by `mk (n + 1)`, hence strictly product-preserving).
- In degree `0` at `two`, there are `2` vertices; in degree `1` at `two`, there are `4`
  vertices, witnessing non-constancy of the simplicial diagram and non-degeneracy of its
  pointwise diagonal (which is the nerve of the indiscrete groupoid on `Fin 2`, with two
  distinct vertices joined by a non-degenerate `1`-simplex).
- We exercise **HTT Proposition 5.5.9.14** (`isIso_gamma`, `gamma_fac`,
  `augmentation_weakEquivalence_of_isCofibrant`, `isIso_gammaOf`) and **HTT Lemma 5.5.9.15**
  (`exists_evalLift_of_trivialKanFibration`, `colimitEvalLift_weakEquivalence`,
  `colimitEvalLift_comp_gammaOf`, `isIso_colimitEvalLift`, `evalHocolimComparison_comp_gamma`,
  `isIso_evalHocolimComparison`).
- As a negative control, we verify that `evalDiagram cosimplicialPoints two` is not
  levelwise isomorphic to `evalDiagram cosimplicialPoints one` (confirming that evaluation
  distinguishes objects of `FiniteShape`).
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.ProductPreservingDiagramModel
open HigherToposTheory.ProductPreservingSimplicialHocolim
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial

noncomputable section

private abbrev FiniteShape := FintypeCat.Skeleton.{0}
private abbrev one : FiniteShape := FintypeCat.Skeleton.mk 1
private abbrev two : FiniteShape := FintypeCat.Skeleton.mk 2

private local instance : HasFiniteLimits FiniteShape where
  out _J _ _ := Adjunction.hasLimitsOfShape_of_equivalence FintypeCat.Skeleton.incl

/-- The standard cosimplicial finite set `[n] ↦ Fin (n + 1)` in `FiniteShape`. -/
private def simplexFiniteSet : SimplexCategory ⥤ FiniteShape where
  obj n := FintypeCat.Skeleton.mk (n.len + 1)
  map f := fun i ↦ ⟨f.toOrderHom i.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simplicial diagram of representables `[n] ↦ Hom(Fin (n + 1), -)` viewed as discrete
simplicial sets. Every level is a representable composed with `SimplicialObject.const`, so it
strictly preserves finite products. -/
private def cosimplicialPoints : SimplicialDiagram FiniteShape where
  obj n :=
    ⟨coyoneda.obj (op (simplexFiniteSet.obj n.unop)) ⋙ SimplicialObject.const (Type 0),
      inferInstance⟩
  map {m n} a :=
    ObjectProperty.homMk
      (Functor.whiskerRight (coyoneda.map (simplexFiniteSet.map a.unop).op)
        (SimplicialObject.const (Type 0)))
  map_id n := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext S
    apply NatTrans.ext
    funext k
    rfl
  map_comp a b := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext S
    apply NatTrans.ext
    funext k
    rfl

/-! ### Non-degeneracy and non-constancy witnesses -/

/-- Two distinct `0`-simplices of `(diagonal.obj cosimplicialPoints).obj.obj two`: constant `0`
and constant `1`. -/
private def vertex (i : Fin 2) :
    ((diagonal.obj cosimplicialPoints).obj.obj two).obj (op ⦋0⦌) :=
  fun _ ↦ ⟨i⟩

private theorem vertex_zero_ne_vertex_one : vertex 0 ≠ vertex 1 := by
  intro h
  have := congrArg ULift.down (congrFun h ⟨(0 : Fin 1)⟩)
  exact (by decide : (0 : Fin 2) ≠ 1) this

/-- A non-degenerate `1`-simplex in `(diagonal.obj cosimplicialPoints).obj.obj two` connecting
`vertex 0` to `vertex 1` (sent by `d₁` to `vertex 0` and by `d₀` to `vertex 1`). -/
private def connectingEdge :
    ((diagonal.obj cosimplicialPoints).obj.obj two).obj (op ⦋1⦌) :=
  fun i ↦ ⟨i.down⟩

theorem connectingEdge_faces :
    ((diagonal.obj cosimplicialPoints).obj.obj two).map (SimplexCategory.δ (1 : Fin 2)).op
        connectingEdge = vertex 0 ∧
      ((diagonal.obj cosimplicialPoints).obj.obj two).map (SimplexCategory.δ (0 : Fin 2)).op
        connectingEdge = vertex 1 := by
  constructor <;> (funext i; fin_cases i; rfl)

/-- Non-constancy of `cosimplicialPoints`: at `two`, degree `1` has a pair `(0, 1)` not equal to
`(0, 0)` or `(1, 1)`, whereas degree `0` has only two vertices. -/
theorem cosimplicialPoints_nonconstant :
    ∃ x y z : ((cosimplicialPoints.obj (op ⦋1⦌)).obj.obj two).obj (op ⦋0⦌),
      x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨fun _ ↦ ⟨(0 : Fin 2)⟩, fun _ ↦ ⟨(1 : Fin 2)⟩, fun i ↦ ⟨i.down⟩, ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down (congrFun h ⟨(0 : Fin 2)⟩))
  · intro h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down (congrFun h ⟨(0 : Fin 2)⟩))
  · intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down (congrFun h ⟨(1 : Fin 2)⟩))

/-- Negative control: `evalDiagram cosimplicialPoints two` and `evalDiagram cosimplicialPoints one`
are not isomorphic in degree `0` (so evaluation distinguishes objects of `FiniteShape`). -/
theorem evalDiagram_two_not_iso_one :
    IsEmpty (((evalDiagram cosimplicialPoints two).obj (op ⦋0⦌)) ≅
      ((evalDiagram cosimplicialPoints one).obj (op ⦋0⦌))) := by
  refine ⟨fun e ↦ ?_⟩
  have h : (e.hom.app (op ⦋0⦌)) (vertex 0) = (e.hom.app (op ⦋0⦌)) (vertex 1) := by
    funext i
    exact ULift.ext ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
  have hv : vertex 0 = vertex 1 := by
    have h1 := congrArg (e.inv.app (op ⦋0⦌)) h
    change ((e.hom ≫ e.inv).app (op ⦋0⦌)) (vertex 0) =
      ((e.hom ≫ e.inv).app (op ⦋0⦌)) (vertex 1) at h1
    rw [e.hom_inv_id] at h1
    exact h1
  exact vertex_zero_ne_vertex_one hv

/-! ### Exercising HTT Proposition 5.5.9.14 -/

/-- **HTT Proposition 5.5.9.14** on `cosimplicialPoints`: `gamma` is an isomorphism in
`StrictHomotopyCategory FiniteShape` and factors through the diagonal augmentation. -/
theorem example_prop_5_5_9_14 :
    IsIso (gamma cosimplicialPoints) ∧
      (toStrictHomotopyCategory FiniteShape).map
        (augmentation (projectiveResolution cosimplicialPoints)) ≫ gamma cosimplicialPoints =
      (toStrictHomotopyCategory FiniteShape).map
        (diagonal.map (projectiveResolutionTo cosimplicialPoints)) :=
  ⟨isIso_gamma cosimplicialPoints, gamma_fac cosimplicialPoints⟩

/-- The diagonal augmentation on `projectiveResolution cosimplicialPoints` is a weak equivalence
in `Diagram FiniteShape`. -/
theorem example_augmentation_weak :
    letI := ProductPreservingDiagramModel.modelCategory (C := FiniteShape)
    weakEquivalences (Diagram FiniteShape)
      (augmentation (projectiveResolution cosimplicialPoints)) :=
  augmentation_weakEquivalence_of_isCofibrant
    (projectiveResolution cosimplicialPoints)
    (projectiveResolution_isCofibrant cosimplicialPoints)

/-- Resolution-independent Proposition 5.5.9.14 applied to `projectiveResolutionTo`. -/
theorem example_prop_5_5_9_14_of :
    IsIso (gammaOf (projectiveResolutionTo cosimplicialPoints)
      (projectiveResolution_isCofibrant cosimplicialPoints)) :=
  isIso_gammaOf (projectiveResolutionTo cosimplicialPoints)
    (projectiveResolution_isCofibrant cosimplicialPoints)
    (projectiveResolutionTo_weakEquivalence cosimplicialPoints)

/-! ### Exercising HTT Lemma 5.5.9.15 -/

/-- **HTT Lemma 5.5.9.15** (canonical comparison) on `cosimplicialPoints` evaluated at `two`:
`evalHocolimComparison` is an isomorphism in `KanHomotopyCategory` and makes the HTT p. 526
square commute. -/
theorem example_lemma_5_5_9_15_canonical :
    IsIso (evalHocolimComparison cosimplicialPoints two) ∧
      evalHocolimComparison cosimplicialPoints two ≫
        (derivedEval two).map (gamma cosimplicialPoints) =
      BisimplicialDiagonal.gamma (evalDiagram cosimplicialPoints two) ≫
        (derivedEvalIso two).hom.app (diagonal.obj cosimplicialPoints) :=
  ⟨isIso_evalHocolimComparison cosimplicialPoints two,
    evalHocolimComparison_comp_gamma cosimplicialPoints two⟩

/-- **HTT Lemma 5.5.9.15** (genuine lifted-colimit comparison) on `cosimplicialPoints` at `two`:
for a projectively cofibrant replacement `q : Q ⟶ evalDiagram cosimplicialPoints two`, there
exists a lift `l : Q ⟶ evalDiagram (projectiveResolution cosimplicialPoints) two`, and the
induced colimit-evaluation comparison `colimMap l ≫ colimitEvalComparison ... two` is a
geometric weak equivalence, transfers to an isomorphism in `KanHomotopyCategory`, and makes
the geometric comparison square commute. -/
theorem example_lemma_5_5_9_15_lifted :
    letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{0}
    let reindexB : BisimplicialDiagonal.Diagram.{0} ≌
        (BisimplicialDiagonal.SmallIndex.{0} ⥤ SSet.{0}) :=
      (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{0}).congrLeft
    let D := evalDiagram cosimplicialPoints two
    let Qsmall := CofibrantObject.HoCat.resolutionObj (reindexB.functor.obj D)
    let qsmall := CofibrantObject.HoCat.pResolutionObj (reindexB.functor.obj D)
    let Q : BisimplicialDiagonal.Diagram.{0} := reindexB.inverse.obj Qsmall
    let q : Q ⟶ D :=
      { app n := qsmall.app (AsSmall.up.obj n)
        naturality {n₁ n₂} a := qsmall.naturality (AsSmall.up.map a) }
    have hQ : IsCofibrant (reindexB.functor.obj Q) := by
      change IsCofibrant Qsmall
      infer_instance
    ∃ l : Q ⟶ evalDiagram (projectiveResolution cosimplicialPoints) two,
      l ≫ evalDiagramMap (projectiveResolutionTo cosimplicialPoints) two = q ∧
      simplicialGeometricWeakEquivalences
        (Limits.colimMap l ≫ colimitEvalComparison (projectiveResolution cosimplicialPoints) two) ∧
      IsIso (toKanHomotopyCategory.map
        (Limits.colimMap l ≫ colimitEvalComparison (projectiveResolution cosimplicialPoints) two) ≫
        (derivedEvalIso two).hom.app (strictColimit (projectiveResolution cosimplicialPoints))) ∧
      (toKanHomotopyCategory.map
        (Limits.colimMap l ≫ colimitEvalComparison (projectiveResolution cosimplicialPoints) two) ≫
        (derivedEvalIso two).hom.app (strictColimit (projectiveResolution cosimplicialPoints))) ≫
        (derivedEval two).map (gammaOf (projectiveResolutionTo cosimplicialPoints)
          (projectiveResolution_isCofibrant cosimplicialPoints)) =
        bisimplicialGammaOf q hQ ≫ (derivedEvalIso two).hom.app (diagonal.obj cosimplicialPoints) := by
  let modI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{0}
  let reindexB : BisimplicialDiagonal.Diagram.{0} ≌
      (BisimplicialDiagonal.SmallIndex.{0} ⥤ SSet.{0}) :=
    (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{0}).congrLeft
  let D := evalDiagram cosimplicialPoints two
  let Qsmall := @CofibrantObject.HoCat.resolutionObj _ _ modI (reindexB.functor.obj D)
  let qsmall := @CofibrantObject.HoCat.pResolutionObj _ _ modI (reindexB.functor.obj D)
  let Q : BisimplicialDiagonal.Diagram.{0} := reindexB.inverse.obj Qsmall
  let q : Q ⟶ D :=
    { app n := qsmall.app (AsSmall.up.obj n)
      naturality {n₁ n₂} a := qsmall.naturality (AsSmall.up.map a) }
  have hQ : letI := modI; IsCofibrant (reindexB.functor.obj Q) := by
    let := modI
    change IsCofibrant Qsmall
    infer_instance
  have hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n) := fun n ↦ by
    let := modI
    have hwe : weakEquivalences (BisimplicialDiagonal.SmallIndex.{0} ⥤ SSet.{0}) qsmall :=
      (weakEquivalence_iff _).1 inferInstance
    rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hwe
    exact hwe (AsSmall.up.obj n)
  obtain ⟨l, hl⟩ := exists_evalLift_of_trivialKanFibration two
    (projectiveResolutionTo cosimplicialPoints)
    (projectiveResolutionTo_trivialKanFibration cosimplicialPoints) q hQ
  refine ⟨l, hl, ?_, ?_, ?_⟩
  · exact colimitEvalLift_weakEquivalence two
      (projectiveResolutionTo cosimplicialPoints)
      (projectiveResolution_isCofibrant cosimplicialPoints)
      (projectiveResolutionTo_weakEquivalence cosimplicialPoints)
      q hQ hq l hl
  · exact isIso_colimitEvalLift two
      (projectiveResolutionTo cosimplicialPoints)
      (projectiveResolution_isCofibrant cosimplicialPoints)
      (projectiveResolutionTo_weakEquivalence cosimplicialPoints)
      q hQ hq l hl
  · exact colimitEvalLift_comp_gammaOf two
      (projectiveResolutionTo cosimplicialPoints)
      (projectiveResolution_isCofibrant cosimplicialPoints)
      q hQ l hl

end
