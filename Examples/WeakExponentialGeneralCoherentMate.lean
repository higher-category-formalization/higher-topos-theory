module

import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter4.WeakExponentialLimit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
import all Examples.WeakExponentialCoherentMate
import all HigherToposTheory.Chapter4.WeakExponentialLimit.CoherentMate
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

/-!
The two twisted parameter arrows run from 0 to 1 and from 1 to 2.
The evaluation at 2 is the identity of the actual product, and the
coherent mate has the exponential at 0 as its prescribed target.
The final example uses the entire moving evaluation on the four-element
chain and checks nonconstancy after transport and transposition.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private def point (i : Fin 4) : C _⦋0⦌ := nerveEquiv.symm (ULift.up i)

private def parameterEdge (i j : Fin 4) (h : i ≤ j) : C.Edge (point i) (point j) :=
  nerve.homEquiv.symm (homOfLE h)

private def upper : (Δ[0] : SSet.{2}) ⟶ T C :=
  SSet.yonedaEquiv.symm (opObjEquiv.symm (parameterEdge 1 2 (by decide)).edge)

private def lowerParameter : (Δ[0] : SSet.{2}) ⟶ twistedArrow C.op :=
  SSet.yonedaEquiv.symm (opEdge (parameterEdge 0 1 (by decide))).edge

private theorem upper_vertex :
    SSet.yonedaEquiv upper = opObjEquiv.symm (parameterEdge 1 2 (by decide)).edge :=
  Equiv.apply_symm_apply _ _

private theorem lower_vertex :
    SSet.yonedaEquiv lowerParameter = (opEdge (parameterEdge 0 1 (by decide))).edge :=
  Equiv.apply_symm_apply _ _

private theorem upper_tgt :
    (tgt C).app (op ⦋0⦌) (SSet.yonedaEquiv upper) = point 2 := by
  rw [upper_vertex]
  change opObjEquiv ((twistedArrowTarget C).app (op ⦋0⦌) (parameterEdge 1 2 (by decide)).edge) = _
  exact (twistedArrow_endpoints (parameterEdge 1 2 (by decide))).2

private theorem lower_tgt :
    opObjEquiv (opObjEquiv ((twistedArrowTarget C.op).app (op ⦋0⦌)
      (SSet.yonedaEquiv lowerParameter))) = point 0 := by
  rw [lower_vertex, (twistedArrow_endpoints (opEdge (parameterEdge 0 1 (by decide)))).2]
  exact Equiv.apply_symm_apply _ _

private def value : (Δ[0] : SSet.{2}) ⟶ twistedArrow C :=
  SSet.yonedaEquiv.symm (SSet.Edge.id (point 2)).edge

private theorem compatibility : lowerParameter ≫ twistedArrowSource C.op = upper ≫ src C := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, lower_vertex, upper_vertex,
    (twistedArrow_endpoints (opEdge (parameterEdge 0 1 (by decide)))).1]
  change opObjEquiv.symm (point 1) =
    opObjEquiv.symm ((twistedArrowSource C).app (op ⦋0⦌) (parameterEdge 1 2 (by decide)).edge)
  rw [(twistedArrow_endpoints (parameterEdge 1 2 (by decide))).1]

set_option backward.isDefEq.respectTransparency false in
private def chartPoint :
    Δ[0] ⟶ FixedTargetEvaluationChart mul (𝟙 C) (𝟙 C) (point 2) := by
  let k := fixedTargetEvaluationLabel mul (𝟙 C) (𝟙 C) (point 2)
  have hv : value ≫ twistedArrowProjection C = upper ≫ tgt C ≫ k := by
    apply Limits.prod.hom_ext
    · simp only [Category.assoc, twistedArrowProjection_fst, k, fixedTargetEvaluationLabel,
        Limits.prod.lift_fst]
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, value, Equiv.apply_symm_apply]
      rw [(twistedArrow_endpoints (SSet.Edge.id (point 2))).1]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, lift_app_value, NatTrans.id_app,
        ConcreteCategory.id_apply, upper_tgt]
      change point 2 = (nerveMap minimum).app _
        ((nerveProdComparison A A).app _ (point 2, point 2))
      simp only [nerveProdComparison_app]
      apply nerveEquiv.injective
      change _ = min ((point 2).obj 0) ((point 2).obj 0)
      rw [min_self]
      rfl
    · simp only [Category.assoc, twistedArrowProjection_snd, k, fixedTargetEvaluationLabel,
        Limits.prod.lift_snd]
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, value, upper, Equiv.apply_symm_apply]
      rfl
  let ev := pullback.lift value (upper ≫ tgt C) (by simpa only [Category.assoc] using hv)
  let d := pullback.lift ev upper (pullback.lift_snd _ _ _)
  refine pullback.lift lowerParameter d ?_
  unfold d
  rw [← Category.assoc, pullback.lift_snd]
  exact compatibility

private theorem chartPoint_secondParameter :
    chartPoint ≫ FixedTargetEvaluationChart.secondParameter mul (𝟙 C) (𝟙 C) (point 2) = lowerParameter := by
  unfold chartPoint
  apply pullback.lift_fst

/-- The transported arrow on the actual moving chart has the two required labels. -/
example :
    let m := chartPoint ≫ FixedTargetEvaluationChart.transported mul (𝟙 C) (𝟙 C) (point 2) chosen
    m ≫ twistedArrowSource C = SSet.yonedaEquiv.symm (point 2) ∧
      m ≫ twistedArrowTarget C =
        SSet.yonedaEquiv.symm (opObjEquiv.symm ((chosen.exponential (point 2)).app _
          (opObjEquiv.symm (point 0)))) := by
  dsimp only
  constructor
  · simp only [Category.assoc, FixedTargetEvaluationChart.transported_source, Category.comp_id]
    unfold chartPoint FixedTargetEvaluationChart.firstParameter
    simp only [Category.assoc, pullback.lift_snd_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    exact upper_tgt
  · simp only [Category.assoc, FixedTargetEvaluationChart.transported_target,
      reassoc_of% chartPoint_secondParameter]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, opFunctor_map,
      lower_tgt, NatTrans.id_app, ConcreteCategory.id_apply, Equiv.apply_symm_apply]

private abbrev r₂ : (Δ[0] : SSet.{2}) ⟶ C := SSet.const (point 2)

private def movingParameters : OrderedEvaluationParameters A :=
  ⟨(ULift.up 0, OrderDual.toDual (ULift.up 1), ULift.up 2), by decide, by decide⟩

private def orderedMovingPoint : (Δ[0] : SSet.{2}) ⟶ OrderedEvaluationChart r₂ :=
  pullback.lift (SSet.const (nerveVertex movingParameters)) (𝟙 _) (by
    rw [SSet.const_comp, Category.id_comp]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem actualEvaluationSource :
    value ≫ twistedArrowSource C = lift r₂ (r₂ ≫ 𝟙 C) ≫ mul := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, value, Equiv.apply_symm_apply, Category.comp_id,
    (twistedArrow_endpoints (SSet.Edge.id (point 2))).1]
  change point 2 = (nerveMap minimum).app _ ((nerveProdComparison A A).app _ (point 2, point 2))
  apply nerveEquiv.injective
  change (point 2).obj 0 =
    minimum.obj (((nerveProdComparison A A).app (op ⦋0⦌) (point 2, point 2)).obj 0)
  rw [nerveProdComparison_app]
  change (point 2).obj 0 = min ((point 2).obj 0) ((point 2).obj 0)
  rw [min_self]

private theorem actualEvaluationTarget :
    value ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (point 2)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, value, Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  exact (twistedArrow_endpoints (SSet.Edge.id (point 2))).2

/-- The descended arrow at the moving parameters 0, 1, and 2 uses
the original first factor and the exponential at the lower endpoint. -/
example : ∃ m : EvaluationArrowChart r₂ ⟶ twistedArrow C,
    (orderedMovingPoint ≫ OrderedEvaluationParameters.forgetMiddleOverUpper r₂ ≫ m) ≫
        twistedArrowSource C = r₂ ∧
    (orderedMovingPoint ≫ OrderedEvaluationParameters.forgetMiddleOverUpper r₂ ≫ m) ≫
        twistedArrowTarget C =
      SSet.const (point 0) ≫ oppositeExponential (chosen.exponential (point 2)) := by
  obtain ⟨m, _, hm, _, _, _⟩ := exists_evaluationArrowMate
    r₂ chosen r₂ (𝟙 C) (point 2) value actualEvaluationSource actualEvaluationTarget
  refine ⟨m, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← twistedArrowProjection_fst, reassoc_of% hm]
    simp only [evaluationArrowMateLabels,
      Limits.prod.lift_fst, OrderedEvaluationParameters.forgetMiddleOverUpper_snd_assoc,
      orderedMovingPoint, pullback.lift_snd_assoc, Category.id_comp]
  · simp only [Category.assoc]
    rw [← twistedArrowProjection_snd, reassoc_of% hm]
    simp only [evaluationArrowMateLabels,
      Limits.prod.lift_snd, OrderedEvaluationParameters.forgetMiddleOverUpper_fst_assoc,
      orderedMovingPoint, pullback.lift_fst_assoc, Category.id_comp]
    calc
      _ = (SSet.const (nerveVertex movingParameters) ≫
          (nerveMap OrderedEvaluationParameters.forgetMiddle ≫
            nerveMap OrderedEvaluationParameters.arrowLower)) ≫
          oppositeExponential (chosen.exponential (point 2)) := by
        simp only [Category.assoc]
      _ = _ := by rw [SSet.const_comp]; rfl

/-- The chosen evaluation at 2 is read from the end using the chosen
adjunction unit, including its composition triangle. -/
example :
    ∃ m : FixedTargetCoherentMate chosen (point 2) r₂ (r₂ ≫ 𝟙 C),
      let b := SSet.stdSimplex.obj₀Equiv.symm 0
      chosen.Transposes (point 2) ((r₂ ≫ 𝟙 C).app (op ⦋0⦌) b) (r₂.app (op ⦋0⦌) b)
        (value.app (op ⦋0⦌) b)
        (MappingEnd.edgeAt
          (mappingEndPoint value actualEvaluationSource actualEvaluationTarget ≫ m.mate.onEnds) b) := by
  obtain ⟨m⟩ := exists_generalFixedTargetCoherentMate chosen r₂ r₂ (𝟙 C) (point 2)
  exact ⟨m, m.onEnds_transposes value actualEvaluationSource actualEvaluationTarget _⟩

section RealizedEvaluation

open MonoidalClosed
open SSet.HomotopyCategory (homMk)

set_option backward.isDefEq.respectTransparency false

/-- Use the moving minimum product and its evaluation into 1 as the actual
ordinary input. Both projections vary along the intervals. -/
private def movingInput : ModelDiagram A A where
  X := evaluation.pt
  Y := 𝟭 A
  Z := reverseFunctor
  P := product
  fst := { app := fun _ ↦ homOfLE (min_le_left _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  snd := { app := fun _ ↦ homOfLE (min_le_right _ _)
           naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  eval := evaluation.ι

private abbrev I := Raised.{2,2} A
private abbrev J := nerve (Index I)
private abbrev r : ModelNerve.{2,2,2} A ⟶ C := nerveMap AsSmall.down

private theorem realizedProduct :
    ModelDiagram.realizedP.{2,2,2,2} movingInput r =
      ModelDiagram.productDiagram.{2,2,2,2} movingInput r mul := by
  apply hom_ext_thinNerve
  intro v
  apply nerveEquiv.injective
  simp only [ModelDiagram.productDiagram, mul, NatTrans.comp_app, ConcreteCategory.comp_apply,
    lift_app_value, nerveProdComparison_app]
  rfl

private theorem projectionEdge {F G : J ⟶ C} (H : J ⊗ Δ[1] ⟶ C)
    (h : SSet.ι₀ ≫ H = F ∧ SSet.ι₁ ≫ H = G) : ∃ e : DiagramEdge F G, diagramEdgeCylinder e = H := by
  refine ⟨⟨SSet.yonedaEquiv (curry H), ?_, ?_⟩, ?_⟩
  · exact (LeftExtension.curry_edge_face H 1).trans (congrArg diagramVertex h.1)
  · exact (LeftExtension.curry_edge_face H 0).trans (congrArg diagramVertex h.2)
  · change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H))) = H
    rw [Equiv.symm_apply_apply, uncurry_curry]

private theorem movingComparison : ∃ p : ProductComparison.{2,2,2,2} movingInput r mul,
    ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C a))) := by
  obtain ⟨f, hf⟩ := projectionEdge _ (ModelDiagram.realizedFst_endpoints.{2,2,2,2} movingInput r)
  obtain ⟨g, hg⟩ := projectionEdge _ (ModelDiagram.realizedSnd_endpoints.{2,2,2,2} movingInput r)
  let P := ModelDiagram.realizedP.{2,2,2,2} movingInput r
  let T := ModelDiagram.productDiagram.{2,2,2,2} movingInput r mul
  obtain ⟨c, hc, ht⟩ : ∃ c : DiagramEdge P T,
      (∀ a, IsIso (homMk (c.map (PointwiseIsomorphisms.evaluation J C a)))) ∧
      ∀ {F : J ⟶ C} (e : DiagramEdge P F),
        ∃ e' : DiagramEdge T F, Nonempty (c.CompStruct e' e) := by
    rw [show T = P from realizedProduct.symm]
    refine ⟨SSet.Edge.id _, ?_, fun e ↦ ⟨e, ⟨SSet.Edge.CompStruct.idComp e⟩⟩⟩
    intro a
    rw [SSet.Edge.map_id, SSet.HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨f', ⟨tf⟩⟩ := ht f
  obtain ⟨g', ⟨tg⟩⟩ := ht g
  exact ⟨⟨c, f', g', f, g, tf, tg, hf, hg⟩, hc⟩

/-- At 0 and 2 the transported evaluation has sources 0 and 1, whereas the
actual mate has sources 3 and 1. Neither family of edges is constant. -/
example : ∃ (p : ProductComparison.{2,2,2,2} movingInput r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C a)))),
    let x := ModelDiagram.realizedX.{2,2,2,2} movingInput r
    let ev := fun i : Fin 4 ↦
      ((p.transport hp).evaluation ≫ pointOvercategoryToTwistedArrow x).app (op ⦋0⦌)
        (nerveEquiv.symm (diagonal (ULift.up (ULift.up i) : I)))
    let m := fun i : Fin 4 ↦ MappingEnd.edgeAt
      (p.matePoint hp (chosen.exponential x) (chosen.realizedEndMate.{2,2,2,2} movingInput r))
      (SSet.Edge.id (X := nerve Iᵒᵖ) (nerveEquiv.symm (op (ULift.up (ULift.up i) : I)))).edge
    ev 0 ≠ ev 2 ∧ m 0 ≠ m 2 := by
  obtain ⟨p, hp⟩ := movingComparison
  refine ⟨p, hp, ?_⟩
  intro x ev m
  have sources (i : Fin 4) : C.δ 1 (ev i) = point (min i.rev i) ∧ C.δ 1 (m i) = point i.rev := by
    obtain ⟨_, _, _, e, f, he, hf, _⟩ := p.matePoint_transposes hp chosen (ULift.up i)
    change e.edge = ev i at he
    change f.edge = m i at hf
    rw [← he, ← hf]
    refine ⟨e.src_eq.trans ((fixedProduct_app_vertex _ _ _).trans ?_), f.src_eq⟩
    apply nerveEquiv.injective
    simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  constructor
  · intro h
    have eq := (sources 0).1.symm.trans ((congrArg (C.δ 1) h).trans (sources 2).1)
    exact (by decide : (0 : Fin 4) ≠ 1) (congrArg (fun v ↦ (nerveEquiv v).down) eq)
  · intro h
    have eq := (sources 0).2.symm.trans ((congrArg (C.δ 1) h).trans (sources 2).2)
    exact (by decide : (3 : Fin 4) ≠ 1) (congrArg (fun v ↦ (nerveEquiv v).down) eq)

private theorem chainHomExt {V W : C.HomotopyCategory} (f g : V ⟶ W) : f = g := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨e', rfl⟩ := exists_edge_of_homotopyCategory_hom g
  rw [show e = e' from nerve.homEquiv.injective (Subsingleton.elim _ _)]

/-- In the chain the test is bijective exactly when the implication into 1
is the prescribed reverse label, not merely when an evaluation exists. -/
private theorem movingTest (p : ProductComparison.{2,2,2,2} movingInput r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C a))))
    (i : Fin 4) (W : C.HomotopyCategory) :
    Function.Bijective (p.diagonalTest hp (ULift.up i) W) ↔
      (min (nerveEquiv (HomotopyCategory.objEquiv W)).down i ≤ 1 →
        (nerveEquiv (HomotopyCategory.objEquiv W)).down ≤ i.rev) := by
  let w := HomotopyCategory.objEquiv W
  let L := atPoint C (SSet.yonedaEquiv.symm (point i)) ≫ mul
  have h : (nerveEquiv (L.app (op ⦋0⦌) w)).down = min (nerveEquiv w).down i := by
    rw [show L.app (op ⦋0⦌) w = _ from fixedProduct_app_vertex mul (point i) w]
    simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
    rfl
  constructor
  · intro H hi
    rw [← show (nerveEquiv (L.app (op ⦋0⦌) w)).down = _ from h] at hi
    let g : C.Edge (L.app (op ⦋0⦌) w) (point 1) := nerve.homEquiv.symm (homOfLE hi)
    obtain ⟨f, _⟩ := H.2 (homMk g)
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
    have he := leOfHom (nerve.homEquiv e)
    exact he
  · intro H
    refine ⟨fun f g _ ↦ chainHomExt f g, ?_⟩
    intro g
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom g
    have hi := leOfHom (nerve.homEquiv e)
    change (nerveEquiv (L.app (op ⦋0⦌) w)).down ≤ 1 at hi
    rw [h] at hi
    let f : C.Edge w (point i.rev) := nerve.homEquiv.symm (homOfLE (H hi))
    exact ⟨homMk f, chainHomExt _ _⟩

/-- Both tests at 0 and 2 are bijective for every source, while at 1 the
source 3 detects failure. Thus the moving fixture does not spuriously
satisfy the global weak-exponential conclusion. -/
example : ∃ (p : ProductComparison.{2,2,2,2} movingInput r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation J C a)))),
    (∀ W, Function.Bijective (p.diagonalTest hp (ULift.up 0) W)) ∧
    (∀ W, Function.Bijective (p.diagonalTest hp (ULift.up 2) W)) ∧
    ¬ DiagonalEquivalences (p.matePoint hp (chosen.exponential x)
      (chosen.realizedEndMate.{2,2,2,2} movingInput r)) := by
  obtain ⟨p, hp⟩ := movingComparison
  refine ⟨p, hp, fun W ↦ (movingTest p hp 0 W).2 ?_, fun W ↦ (movingTest p hp 2 W).2 ?_, ?_⟩
  · exact (by decide : ∀ j : Fin 4, min j 0 ≤ 1 → j ≤ (0 : Fin 4).rev) _
  · exact (by decide : ∀ j : Fin 4, min j 2 ≤ 1 → j ≤ (2 : Fin 4).rev) _
  · intro H
    have h := (p.diagonalEquivalences_iff hp chosen).1 H (ULift.up 1) (HomotopyCategory.mk (point 3))
    exact (by decide : ¬ (min (3 : Fin 4) 1 ≤ 1 → 3 ≤ (1 : Fin 4).rev))
      ((movingTest p hp 1 _).1 h)

end RealizedEvaluation
