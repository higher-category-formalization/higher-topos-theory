module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonMap
public import LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonMap
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFibers
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.TwistedArrowHorn
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences

/-!
# The mapping-space end of the original diagrams

The comparison towards the end uses the right mapping space of the actual
functor quasicategory. Collapse the reversed block in its point overcategory
to the tip, pair with the actual twisted indexing simplex, and apply edgewise
subdivision to evaluation. This gives a direct comparison for the end in
[Gepner–Haugseng–Nikolaus, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K C : SSet.{u}} (Z E : K ⟶ C)

private def transformationArrows :
    RightTransformations Z E ⟶ twistedArrow ((ihom K).obj C) :=
  rightMappingSpaceToTwistedArrowFiber (diagramVertex Z) (diagramVertex E) ≫
    twistedArrowFiberInclusion (diagramVertex Z) (diagramVertex E)

private def rightTransformationEndFamily :
    twistedArrow K ⊗ RightTransformations Z E ⟶ twistedArrow C :=
  lift (fst _ _) (snd _ _ ≫ transformationArrows Z E) ≫
    twistedPair K _ ≫ twistedMap ((ihom.ev K).app C)

/-- The direct overcategory construction agrees on *every* parameter with
factorization through the twisted-arrow fiber. -/
private theorem rightTransformationEndFamily_of_test {T : SSet.{u}}
    (s : T ⟶ RightTransformations Z E) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ T
      (s ≫ rightTransformationsToEnd Z E)).val =
      (twistedArrow K ◁ s) ≫ rightTransformationEndFamily Z E :=
  overcategoryEndFamily_of_test Z E s (transformationArrows Z E)
    (rightMappingSpaceToTwistedArrowFiber_inclusion _ _)

/-- At an original identity arrow, the end comparison gives literally the
pointwise evaluation edge of the original natural transformation. -/
theorem rightTransformationsToEnd_atIdentity
    (s : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E) (a : K _⦋0⦌) :
    MappingEnd.edgeAt (s ≫ rightTransformationsToEnd Z E) (Edge.id a).edge =
      (((rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E))
        (SSet.yonedaEquiv s)).map (PointwiseIsomorphisms.evaluation K C a)).edge := by
  rw [rightTransformationsToEnd_edgeAt]
  let e := (rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E)) (SSet.yonedaEquiv s)
  change _ = (PointwiseIsomorphisms.evaluation K C a).app (op ⦋1⦌) e.edge
  change _ = ((ihom.ev K).app C).app (op ⦋1⦌)
    (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, e.edge)
  rw [← SimplexCategory.eq_const_to_zero (SimplexCategory.σ (0 : Fin 1))]
  rfl

private theorem cylinderFiber_edge_of_test {X : SSet.{u}} {x y : X _⦋0⦌}
    (s : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber x y) :
    ((cylinderMappingFiberVertexEquiv x y) (SSet.yonedaEquiv s)).edge =
      ((cylinderMappingFiberHomEquiv x y s).val).app (op ⦋1⦌)
        (ArrowHomotopyComparison.intervalEdge.edge, SSet.yonedaEquiv
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0])) := by
  let v := SSet.yonedaEquiv s
  let i := cylinderMappingFiberInclusion x y
  let e := (cylinderMappingFiberVertexEquiv x y) v
  have hi : arrowVertexOfEdge e = i.app (op ⦋0⦌) v := by
    change i.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv x y).symm e) = _
    rw [Equiv.symm_apply_apply]
  rw [← evaluatedEdge_arrowVertexOfEdge_edge e, hi, ArrowHomotopyComparison.evaluatedEdge_edge,
    cylinderMappingFiberHomEquiv_uncurry]
  change ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌)
    (ArrowHomotopyComparison.intervalEdge.edge,
      (Edge.id (i.app (op ⦋0⦌) v)).edge) =
    ((ihom.ev (Δ[1] : SSet.{u})).app X).app (op ⦋1⦌)
      (ArrowHomotopyComparison.intervalEdge.edge, (s ≫ i).app (op ⦋1⦌)
        (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
  congr 2
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) =
      stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, ← SSet.yonedaEquiv_comp]
  exact (SSet.yonedaEquiv_naturality (SimplexCategory.σ (0 : Fin 1)) (s ≫ i)).trans
    (SSet.yonedaEquiv_comp (stdSimplex.map (SimplexCategory.σ (0 : Fin 1))) (s ≫ i))

/-- The pinned cylinder and right mapping tests represent the same original
edge at each vertex. -/
theorem rightMappingSpaceToCylinderFiber_edge {X : SSet.{u}} {x y : X _⦋0⦌}
    (s : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) :
    ((cylinderMappingFiberVertexEquiv x y)
      (SSet.yonedaEquiv (s ≫ rightMappingSpaceToCylinderFiber x y))).edge =
      ((rightMappingSpaceVertexEquiv x y) (SSet.yonedaEquiv s)).edge := by
  let e := (rightMappingSpaceVertexEquiv x y) (SSet.yonedaEquiv s)
  rw [cylinderFiber_edge_of_test, rightMappingSpaceToCylinderFiber_computation]
  have h := rightMappingSpaceHomEquiv_vertex_val x y (SSet.yonedaEquiv s)
  rw [Equiv.symm_apply_apply] at h
  rw [h, ← Category.assoc, cylinderToSuffixPointJoin_zero_comp_std]
  change (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) = e.edge
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- The direct comparison also preserves each original identity trace when
read through the cylinder mapping test used by the Book. -/
theorem rightTransformationsToEnd_atIdentity_cylinder
    (s : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E) (a : K _⦋0⦌) :
    MappingEnd.edgeAt (s ≫ rightTransformationsToEnd Z E) (Edge.id a).edge =
      (((cylinderMappingFiberVertexEquiv (diagramVertex Z) (diagramVertex E))
        (SSet.yonedaEquiv (s ≫ rightMappingSpaceToCylinderFiber
          (diagramVertex Z) (diagramVertex E)))).map (PointwiseIsomorphisms.evaluation K C a)).edge := by
  rw [rightTransformationsToEnd_atIdentity]
  change (PointwiseIsomorphisms.evaluation K C a).app (op ⦋1⦌) _ =
    (PointwiseIsomorphisms.evaluation K C a).app (op ⦋1⦌) _
  exact congrArg ((PointwiseIsomorphisms.evaluation K C a).app (op ⦋1⦌))
    (rightMappingSpaceToCylinderFiber_edge s).symm

private def constantVertexMap {D : Type u} {X : SSet.{u}} (f : D → X _⦋0⦌) :
    (SimplicialObject.const (Type u)).obj D ⟶ X where
  app d := ↾fun x ↦ X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f x)
  naturality d e g := by
    apply ConcreteCategory.hom_ext
    intro x
    change X.map (SimplexCategory.const e.unop ⦋0⦌ 0).op (f x) =
      X.map g (X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f x))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

private theorem constantVertexMap_app_zero {D : Type u} {X : SSet.{u}}
    (f : D → X _⦋0⦌) (x : D) :
    (constantVertexMap f).app (op ⦋0⦌) x = f x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f x) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by decide, op_id, X.map_id]
  rfl

private theorem mono_constantVertexMap (X : SSet.{u}) :
    Mono (constantVertexMap (X := X) id) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro v w h
  change X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op v =
    X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op w at h
  have h' := congrArg (X.map (SimplexCategory.const ⦋0⦌ d.unop 0).op) h
  have hc : SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0 = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← X.map_comp,
    ← op_comp, hc, op_id, X.map_id] at h'
  exact h'

private theorem constantVertexMap_comp {D : Type u} {X Y : SSet.{u}}
    (f : D → X _⦋0⦌) (g : X ⟶ Y) :
    constantVertexMap f ≫ g = constantVertexMap (fun x ↦ g.app (op ⦋0⦌) (f x)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact g.naturality_apply (SimplexCategory.const d.unop ⦋0⦌ 0).op (f x)

open LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary in
private def originalFiberEdge {X : SSet.{u}} {x y : X _⦋0⦌}
    (v : (twistedArrowFiber x y) _⦋0⦌) : X.Edge x y := by
  let b := (twistedArrowFiberInclusion x y).app (op ⦋0⦌) v
  have h₀ := congrArg (fun f : twistedArrowFiber x y ⟶ X ↦ f.app (op ⦋0⦌) v)
    (endpoints x y).1
  have h₁ := congrArg (fun f : twistedArrowFiber x y ⟶ X.op ↦
    SSet.opObjEquiv (f.app (op ⦋0⦌) v)) (endpoints x y).2
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  refine Edge.mk b ?_ ?_
  · change X.map (SimplexCategory.δ 1).op b = x
    change X.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).op b =
      X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
      at h₀
    rw [show AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1 by decide,
      hid, op_id, X.map_id] at h₀
    exact h₀
  · change X.map (SimplexCategory.δ 0).op b = y
    change SSet.opObjEquiv (SSet.opObjEquiv.symm
      (X.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).op b)) =
      SSet.opObjEquiv (X.op.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (SSet.opObjEquiv.symm y)) at h₁
    rw [hid, op_id, X.op.map_id, Equiv.apply_symm_apply,
      show AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 by decide] at h₁
    exact h₁.trans (Equiv.apply_symm_apply _ _)

open LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary in
private theorem twistedArrowFiberInclusion_injective_zero {X : SSet.{u}} (x y : X _⦋0⦌) :
    Function.Injective ((twistedArrowFiberInclusion x y).app (op ⦋0⦌)) := by
  intro v w h
  apply SSet.yonedaEquiv.symm.injective
  apply fiber_ext
  apply SSet.yonedaEquiv.injective
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using h

open LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary in
/-- Reverse the fixed-endpoint twisted-arrow comparison without moving any
vertex's underlying edge. The section of the centered comparison is chosen
relative to the degenerate simplicial subset on all vertices. -/
theorem exists_twistedArrowFiberReadback {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    ∃ r : twistedArrowFiber x y ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y,
      HasSimplicialHomotopyInverse r ∧
      ∀ v : (twistedArrowFiber x y) _⦋0⦌,
        ((rightMappingSpaceVertexEquiv x y) (r.app (op ⦋0⦌) v)).edge =
          (twistedArrowFiberInclusion x y).app (op ⦋0⦌) v := by
  let vLift (v : (twistedArrowFiber x y) _⦋0⦌) :=
    (rightMappingSpaceVertexEquiv x y).symm (originalFiberEdge v)
  have hv (v : (twistedArrowFiber x y) _⦋0⦌) :
      (rightMappingSpaceToTwistedArrowFiber x y).app (op ⦋0⦌) (vLift v) = v := by
    apply twistedArrowFiberInclusion_injective_zero x y
    rw [rightMappingSpaceToTwistedArrowFiber_vertex]
    exact congrArg Edge.edge ((rightMappingSpaceVertexEquiv x y).apply_symm_apply _)
  have htip : sectionAt x y ≫ tipAt x y = rightMappingSpaceToTwistedArrowFiber x y := by
    apply fiber_ext
    erw [rightMappingSpaceToTwistedArrowFiber_inclusion, Category.assoc, tipAt_inclusion,
      ← Category.assoc, sectionAt_fst, Category.assoc, centeredSection_forgetTip]
  let j := constantVertexMap (X := twistedArrowFiber x y) id
  let m := constantVertexMap vLift ≫ sectionAt x y
  have square : CommSq m j (tipAt x y) (𝟙 (twistedArrowFiber x y)) := by
    constructor
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, htip, Category.comp_id, constantVertexMap_comp]
    congr 1
    exact funext hv
  have hj : Mono j := mono_constantVertexMap _
  have hl : HasLiftingProperty j (tipAt x y) := rlp_tipAt x y j hj
  let s := square.lift
  have hs : s ≫ tipAt x y = 𝟙 _ := square.fac_right
  refine ⟨s ≫ blockAt x y, inverse_of_span (rlp_tipAt x y) (rlp_blockAt x y) s hs, ?_⟩
  intro v
  have ha := congrArg (fun f ↦ f.app (op ⦋0⦌) v) square.fac_left
  change s.app (op ⦋0⦌) (j.app (op ⦋0⦌) v) =
    (sectionAt x y).app (op ⦋0⦌) ((constantVertexMap vLift).app (op ⦋0⦌) v) at ha
  change ((rightMappingSpaceVertexEquiv x y)
    ((blockAt x y).app (op ⦋0⦌) (s.app (op ⦋0⦌) v))).edge = _
  have hb := congrArg (fun f ↦ f.app (op ⦋0⦌) (vLift v)) (sectionAt_blockAt x y)
  change (blockAt x y).app (op ⦋0⦌) ((sectionAt x y).app (op ⦋0⦌) (vLift v)) = vLift v at hb
  change s.app (op ⦋0⦌) ((constantVertexMap (X := twistedArrowFiber x y) id).app (op ⦋0⦌) v) = _ at ha
  rw [constantVertexMap_app_zero, constantVertexMap_app_zero] at ha
  change s.app (op ⦋0⦌) v = _ at ha
  rw [ha, hb]
  exact congrArg Edge.edge ((rightMappingSpaceVertexEquiv x y).apply_symm_apply _)

private abbrev identityProbe (a : K _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ twistedArrow K :=
  SSet.const (Edge.id a).edge

private theorem identityProbe_label (a : K _⦋0⦌) :
    identityProbe a ≫ Limits.prod.lift (twistedArrowSource K ≫ Z)
      (twistedArrowTarget K ≫ opFunctor.map E) =
    Limits.prod.lift (SSet.const (Z.app (op ⦋0⦌) a))
      (SSet.const (SSet.opObjEquiv.symm (E.app (op ⦋0⦌) a))) := by
  have h := twistedArrow_endpoints (Edge.id a)
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Limits.prod.lift_fst, Limits.prod.lift_fst,
      ← Category.assoc, SSet.const_comp, h.1, SSet.const_comp]
  · rw [Category.assoc, Limits.prod.lift_snd, Limits.prod.lift_snd,
      ← Category.assoc, SSet.const_comp]
    have ht := h.2
    change SSet.opObjEquiv ((twistedArrowTarget K).app (op ⦋0⦌) (Edge.id a).edge) = a at ht
    have hs : (twistedArrowTarget K).app (op ⦋0⦌) (Edge.id a).edge = SSet.opObjEquiv.symm a :=
      (Equiv.symm_apply_apply _ _).symm.trans (congrArg SSet.opObjEquiv.symm ht)
    rw [hs, SSet.const_comp]
    rfl

/-- Restrict an end simplex to the actual strict twisted-arrow fiber over an
original identity arrow of the indexing simplicial set. -/
def comparisonEndIdentityFiber (a : K _⦋0⦌) :
    comparisonEnd Z E ⟶ twistedArrowFiber (Z.app (op ⦋0⦌) a) (E.app (op ⦋0⦌) a) :=
  pointSectionEvaluation (twistedArrowProjection C) _ (identityProbe a) ≫
    eqToHom (congrArg (fun i : (Δ[0] : SSet.{u}) ⟶ C ⨯ C.op ↦
      Limits.pullback (twistedArrowProjection C) i) (identityProbe_label Z E a))

/-- Restricting a point gives literally its original identity-arrow edge. -/
theorem comparisonEndIdentityFiber_edge (a : K _⦋0⦌)
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    (twistedArrowFiberInclusion (Z.app (op ⦋0⦌) a) (E.app (op ⦋0⦌) a)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (s ≫ comparisonEndIdentityFiber Z E a)) =
      MappingEnd.edgeAt s (Edge.id a).edge := by
  rw [← SSet.yonedaEquiv_comp, Category.assoc, comparisonEndIdentityFiber, Category.assoc]
  delta twistedArrowFiberInclusion
  rw [pullback_fst_after_point_cast (twistedArrowProjection C) (identityProbe_label Z E a),
    pointSectionEvaluation_fst_eq_family,
    SSet.yonedaEquiv_comp]
  change _ = ((sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] s).val).app
    (op ⦋0⦌) ((Edge.id a).edge, stdSimplex.obj₀Equiv.symm 0)
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  change ((sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] s).val).app
    (op ⦋0⦌) ((twistedArrow K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (Edge.id a).edge, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = _
  rw [h, op_id, (twistedArrow K).map_id]
  exact congrArg (fun v ↦ ((sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] s).val).app
    (op ⦋0⦌) ((Edge.id a).edge, v))
    (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.eq_zero _))

/-- Read the actual mapping-space test at any one identity arrow. This is a
simplicial map on the whole end and retains the literal edge of every point. -/
theorem exists_comparisonEndIdentityReadback [C.Quasicategory] (a : K _⦋0⦌) :
    ∃ r : comparisonEnd Z E ⟶ cylinderMappingFiber (Z.app (op ⦋0⦌) a) (E.app (op ⦋0⦌) a),
      ∀ s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E,
        ((cylinderMappingFiberVertexEquiv (Z.app (op ⦋0⦌) a) (E.app (op ⦋0⦌) a))
          (SSet.yonedaEquiv (s ≫ r))).edge = MappingEnd.edgeAt s (Edge.id a).edge := by
  let x := Z.app (op ⦋0⦌) a
  let y := E.app (op ⦋0⦌) a
  obtain ⟨r, _, hr⟩ := exists_twistedArrowFiberReadback x y
  refine ⟨comparisonEndIdentityFiber Z E a ≫ r ≫ rightMappingSpaceToCylinderFiber x y, ?_⟩
  intro s
  rw [← Category.assoc, ← Category.assoc, rightMappingSpaceToCylinderFiber_edge,
    SSet.yonedaEquiv_comp, hr]
  exact comparisonEndIdentityFiber_edge Z E a s

/-- Vary the source diagram in the two endpoint labels of the actual end,
keeping the supplied target diagram fixed. -/
def endDiagramLabel : (ihom K).obj C ⟶ (ihom (twistedArrow K)).obj (C ⨯ C.op) :=
  curry (Limits.prod.lift
    ((twistedArrowSource K ▷ (ihom K).obj C) ≫ (ihom.ev K).app C)
    (fst _ _ ≫ twistedArrowTarget K ≫ opFunctor.map E))

private theorem endDiagramLabel_at :
    functionSpaceDiagramPoint Z ≫ endDiagramLabel E =
      functionSpaceDiagramPoint
        (Limits.prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E)) := by
  have hi : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hz := uncurry_functionSpaceDiagramPoint Z (Δ[0] : SSet.{u})
  rw [hi, Category.id_comp] at hz
  have h := uncurry_functionSpaceDiagramPoint
    (Limits.prod.lift (twistedArrowSource K ≫ Z) (twistedArrowTarget K ≫ opFunctor.map E))
    (Δ[0] : SSet.{u})
  rw [hi, Category.id_comp] at h
  apply uncurry_injective
  rw [endDiagramLabel, uncurry_natural_left, uncurry_curry, h]
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, Limits.prod.lift_fst]
    have hh : (twistedArrow K ◁ functionSpaceDiagramPoint Z) ≫
        (twistedArrowSource K ▷ (ihom K).obj C) =
        (twistedArrowSource K ▷ Δ[0]) ≫ (K ◁ functionSpaceDiagramPoint Z) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    rw [← Category.assoc, hh, Category.assoc, ← uncurry_eq, hz, ← Category.assoc,
      whiskerRight_fst, Category.assoc]
  · simp only [Category.assoc, Limits.prod.lift_snd, whiskerLeft_fst_assoc]

/-- The right fibration whose fiber at the original source diagram is its
twisted-arrow mapping-space end into the fixed target. -/
def endOverDiagrams : SSet.{u} :=
  Limits.pullback ((ihom (twistedArrow K)).map (twistedArrowProjection C)) (endDiagramLabel E)

/-- The original source diagram is the base of the end fibration. -/
def endOverDiagramsProjection : endOverDiagrams E ⟶ (ihom K).obj C :=
  Limits.pullback.snd _ _

theorem rightFibrations_endOverDiagramsProjection [C.Quasicategory] :
    rightFibrations (endOverDiagramsProjection E) :=
  rightFibrations.pullback_snd _ _
    (rightFibrations_ihom_map _ (rightFibrations_twistedArrowProjection C))

/-- Base change along the original source vertex produces the literal
mapping-space end used by the comparison. -/
def endOverDiagramsFiberIso :
    Limits.pullback (endOverDiagramsProjection E) (functionSpaceDiagramPoint Z) ≅
      comparisonEnd Z E :=
  Limits.pullbackLeftPullbackSndIso _ _ _ ≪≫
    eqToIso (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ _ ↦
      Limits.pullback ((ihom (twistedArrow K)).map (twistedArrowProjection C)) g)
      (endDiagramLabel_at Z E))

/-- The identity transformation of the fixed target, viewed as a point
of the original end fibration over that target. -/
def endOverDiagramsIdentity : (Δ[0] : SSet.{u}) ⟶ endOverDiagrams E :=
  let e := Edge.id (diagramVertex E)
  SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv _ _).symm e) ≫
    rightTransformationsToEnd E E ≫ (endOverDiagramsFiberIso E E).inv ≫
    Limits.pullback.fst _ _

theorem endOverDiagramsIdentity_projection :
    endOverDiagramsIdentity E ≫ endOverDiagramsProjection E = functionSpaceDiagramPoint E := by
  simp only [endOverDiagramsIdentity, Category.assoc]
  rw [Limits.pullback.condition (f := endOverDiagramsProjection E)
    (g := functionSpaceDiagramPoint E)]
  simp only [← Category.assoc]
  calc
    _ = (𝟙 (Δ[0] : SSet.{u})) ≫ functionSpaceDiagramPoint E :=
      congrArg (· ≫ functionSpaceDiagramPoint E) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    _ = _ := Category.id_comp _

end

end HigherToposTheory.WeakExponentialLimit
