module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelRealization
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialFamily

/-!
# HTT Proposition A.3.6.15 with a coherent presentation

[HTT Proposition A.3.6.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=920),
printed pp. 902–903. The alternate proof from
[Hub #3407](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3407#issuecomment-7911820902)
uses the end over the opposite of the printed poset. It keeps the natural
transformations of the original model input and applies the final limit
criterion to its supplied cone.

The conditional inputs are the model-to-quasicategory transfer, the
coherent product and fixed-target exponential on that realization, the
mate between the actual mapping-space families, and the end readback of
GHN Proposition 5.1. The diagonal transfer must concern the mate of the
lifted original evaluation.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w b s

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}}

variable (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C)

set_option quotPrecheck false

set_option hygiene false in
local notation "I" => Raised.{u,max v w b} A
local notation "B" => nerve (Index I)
local notation "K" => nerve Iᵒᵖ
set_option hygiene false in
local notation "Z" => ModelDiagram.realizedZ.{u,v,w,b} d r
set_option hygiene false in
local notation "Y" => ModelDiagram.realizedY.{u,v,w,b} d r
set_option hygiene false in
local notation "P" => ModelDiagram.realizedP.{u,v,w,b} d r
set_option hygiene false in
local notation "X" => ModelDiagram.realizedX.{u,v,w,b} d r
set_option hygiene false in
local notation "σ" => ModelDiagram.realizedEvaluation.{u,v,w,b} d r
local notation "Z₁" => nerveMap (first (A := I)) ≫ Z
local notation "Y₂" => nerveMap (second (A := I)) ≫ Y

/-- An actual edge of a functor simplicial set with the specified diagrams as endpoints. -/
abbrev DiagramEdge {J D : SSet.{u}} (F G : J ⟶ D) :=
  ((ihom J).obj D).Edge (diagramVertex F) (diagramVertex G)

/-- Uncurry the edge of the diagram category to its natural-transformation cylinder. -/
def diagramEdgeCylinder {J D : SSet.{u}} {F G : J ⟶ D} (f : DiagramEdge F G) :
    J ⊗ Δ[1] ⟶ D :=
  MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f.edge)

/-- The product diagram is the actual composite on the two printed projections. -/
def ModelDiagram.productDiagram (mul : C ⊗ C ⟶ C) : B ⟶ C :=
  lift Z₁ Y₂ ≫ mul

/-- Comparison from the original `P` to the pointwise product. Its two
triangles identify the original projections as natural transformations. -/
structure ProductComparison (mul : C ⊗ C ⟶ C) where
  comparison : DiagramEdge P (ModelDiagram.productDiagram.{u,v,w,b} d r mul)
  firstProjection : DiagramEdge (ModelDiagram.productDiagram.{u,v,w,b} d r mul) Z₁
  secondProjection : DiagramEdge (ModelDiagram.productDiagram.{u,v,w,b} d r mul) Y₂
  originalFirst : DiagramEdge P Z₁
  originalSecond : DiagramEdge P Y₂
  firstTriangle : comparison.CompStruct firstProjection originalFirst
  secondTriangle : comparison.CompStruct secondProjection originalSecond
  firstLabel : diagramEdgeCylinder originalFirst = ModelDiagram.realizedFst.{u,v,w,b} d r
  secondLabel : diagramEdgeCylinder originalSecond = ModelDiagram.realizedSnd.{u,v,w,b} d r

variable {d r}

/-- The coherent evaluation of the genuine product, with values in the
original point slice. -/
def ProductComparison.transport [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a : B _⦋0⦌, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation B C a)))) :
    EvaluationTransport X p.comparison σ :=
  (exists_evaluationTransport X p.comparison σ
    (ModelDiagram.realizedEvaluation_source.{u,v,w,b} d r) hp).some

/-- The endpoint that is the mate of the original coherent evaluation. -/
def ProductComparison.matePoint [C.Quasicategory] {mul : C ⊗ C ⟶ C}
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a : B _⦋0⦌, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation B C a))))
    (R : C.op ⟶ C)
    (mate : EndMate
      ((twistedIndexIso I).hom ≫ ModelDiagram.productDiagram.{u,v,w,b} d r mul)
      (twistedArrowSource K ≫ Z) (SSet.const (opObjEquiv.symm X))
      (twistedArrowTarget K ≫ opFunctor.map (ModelDiagram.exponentialDiagram.{u,v,w,b} d r R))) :
    (Δ[0] : SSet.{max u v w b}) ⟶
      comparisonEnd Z (ModelDiagram.exponentialDiagram.{u,v,w,b} d r R) :=
  evaluationEnd X (p.transport hp).evaluation (p.transport hp).source ≫ mate.onEnds

/-- The mate at each original diagonal gives an equivalence. This is the
condition to be read from the diagonal mapping pullback of A.3.6.10. -/
abbrev DiagonalEquivalences {J D : SSet.{u}} {F G : J ⟶ D}
    (x : (Δ[0] : SSet.{u}) ⟶ comparisonEnd F G) :=
  ∀ (a : J _⦋0⦌) {s t : D _⦋0⦌} (f : D.Edge s t),
    f.edge = MappingEnd.edgeAt x (SSet.Edge.id a).edge → IsIso (homMk f)

variable (d r)
variable [ModelCategory M] [OrderTop A] [HasColimitsOfShape (BelowTop A) M]
  [HasLimitsOfShape (BelowTop A)ᵒᵖ M] [IsLocallyPresentable.{s} M]

/-- The colimit and limit transfer for the two original model cones. -/
structure ModelConeTransfer : Prop where
  preserves : ModelIsHomotopyColimit d.yCocone →
    IsColimitDiagram (topChart.{u,max v w b} ≫ Y)
  reflects : IsLimitDiagram (topChartOp.{u,max v w b} ≫ Z) →
    IsHomotopyLimit d.zCone

/-- **HTT Proposition A.3.6.15**, conditional on the stated coherent providers.
The conclusion concerns the literal original model cone of `Z`. -/
theorem isHomotopyLimit_of_coherentPresentation [C.Quasicategory]
    (H : ModelHypotheses.{u,v,w,s} d) (transfer : ModelConeTransfer.{u,v,w,b} d r)
    (mul : C ⊗ C ⟶ C) (p : ProductComparison.{u,v,w,b} d r mul)
    (pointwise : (∀ a, PresentsHomotopyProduct (d.fst.app a) (d.snd.app a)) →
      ∀ a : B _⦋0⦌, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation B C a))))
    (F : ProductAdjointFamily mul)
    (adj : (∀ y : M, IsFibrant y → MultiplicationPreservesHomotopyColimits.{s,w,v} y) →
      IsQuasicategoryLeftAdjoint (opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map (F.exponential X))
        (F.exponential X))
    (mate : EndMate
      ((twistedIndexIso I).hom ≫ ModelDiagram.productDiagram.{u,v,w,b} d r mul)
      (twistedArrowSource K ≫ Z) (SSet.const (opObjEquiv.symm X))
      (twistedArrowTarget K ≫
        opFunctor.map (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (F.exponential X))))
    (read : EndReadback Z (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (F.exponential X)))
    (diagonal : (∀ a : A, ModelWeakExponential
      (d.fst.app (diagonal a)) (d.snd.app (diagonal a)) (d.eval.app (diagonal a))) →
        DiagonalEquivalences (p.matePoint (pointwise H.product) (F.exponential X) mate)) :
    IsHomotopyLimit d.zCone := by
  apply transfer.reflects
  apply isLimitDiagram_of_endComparison topChartOp read (p.matePoint (pointwise H.product) (F.exponential X) mate)
    (diagonal H.weakExponential)
  exact ModelDiagram.exponentialDiagram_isLimit.{u,v,w,b} d r (F.exponential X) (adj H.multiplication)
    (transfer.preserves H.colimit)

end

end HigherToposTheory.WeakExponentialLimit
