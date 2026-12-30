module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.StationarySymmetricUnit
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ExponentialInterchange
public import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonInduction
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.GeneralCoherentMateAssembly
import all HigherToposTheory.Chapter4.WeakExponentialLimit.OneSkeletonUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.StationaryUnitReadback

/-!
# Realized original mate equivalence for HTT Proposition A.3.6.15

Stationary relative end readback along the vertex skeleton `(K.skeleton 1).ι`
lifts any point `u : Δ[0] ⟶ comparisonEnd Z E` (without requiring `EndReadback`
or `[K.Quasicategory]`) to an edge `e : DiagramEdge Z E` whose component at
every vertex `a : K _⦋0⦌` is literally `MappingEnd.edgeAt u (Edge.id a).edge`.
Consequently `DiagonalEquivalences u` makes `e` an equivalence in `Fun(K, C)`
(`IsIso (homMk e)`), identifies `functionSpaceIsoClass Z` with
`functionSpaceIsoClass E`, and transfers limit diagrams across any cone chart.

Applied to the realized original evaluation mate
`p.matePoint hp (P.exponential x) (P.realizedEndMate d r)` of a `ModelDiagram`
in HTT Proposition A.3.6.15 (printed pp. 902–903), this connects
`DiagonalEquivalences` (equivalently bijectivity of `p.diagonalTest hp a W` via
`ProductComparison.diagonalEquivalences_iff`) together with
`IsLimitDiagram (oppositeCoconeDiagram (topChart ≫ realizedY d r) ≫ P.exponential x)`
(supplied from `IsColimitDiagram (topChart ≫ realizedY d r)` by
`ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_interchange` /
`ProductAdjointFamily.symmetricAdjunction`) directly to
`IsLimitDiagram (topChartOp ≫ realizedZ d r)` and hence to `IsHomotopyLimit d.zCone`.
-/

public section

set_option autoImplicit false

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w b s

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

section EndEquivalence

variable {K J C : SSet.{u}} [C.Quasicategory] {Z E : K ⟶ C}

omit [C.Quasicategory] in
private theorem comparisonEndRestrict_edgeAt_skeleton
    (v : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) (a : K _⦋0⦌) :
    let i : (K.skeleton 1 : SSet.{u}) ⟶ K := (K.skeleton 1).ι
    let b : (K.skeleton 1 : SSet.{u}) _⦋0⦌ := ⟨a, K.mem_skeleton a⟩
    MappingEnd.edgeAt (v ≫ comparisonEndRestrict i Z E) (SSet.Edge.id b).edge =
      MappingEnd.edgeAt v (SSet.Edge.id a).edge := by
  intro i b
  unfold MappingEnd.edgeAt
  rw [comparisonEndRestrict_val]
  change _ = ((sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] v).val).app (op ⦋0⦌)
    ((SSet.Edge.id a).edge, stdSimplex.obj₀Equiv.symm 0)
  have hb : (twistedArrowMap i).app (op ⦋0⦌) (SSet.Edge.id b).edge = (SSet.Edge.id a).edge :=
    i.naturality_apply (SimplexCategory.σ (0 : Fin 1)).op b
  exact congrArg (fun k ↦ ((sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] v).val).app
    (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0)) hb

/-- Lift any point of the literal end to a diagram edge preserving every
identity-arrow component literally, without assuming `[K.Quasicategory]` or
a global `EndReadback` section. -/
theorem exists_stationary_diagramEdge
    (u : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : DiagramEdge Z E,
      (∀ a : K _⦋0⦌,
        (e.map (PointwiseIsomorphisms.evaluation K C a)).edge =
          MappingEnd.edgeAt u (SSet.Edge.id a).edge) ∧
      (∀ a : K _⦋0⦌,
        (DiagramEdge.component e a).edge =
          MappingEnd.edgeAt u (SSet.Edge.id a).edge) ∧
      Nonempty (SSet.Homotopy
        (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E) u) := by
  obtain ⟨s, hz, he, rfl⟩ := pointLift u
  let i : (K.skeleton 1 : SSet.{u}) ⟶ K := (K.skeleton 1).ι
  have hZ : (twistedArrowMap i ≫ s) ≫ twistedArrowSource C =
      twistedArrowSource _ ≫ i ≫ Z := by
    rw [Category.assoc, hz, ← Category.assoc, twistedArrowMap_source, Category.assoc]
  have hE : (twistedArrowMap i ≫ s) ≫ twistedArrowTarget C =
      twistedArrowTarget _ ≫ opFunctor.map (i ≫ E) := by
    rw [Category.assoc, he, ← Category.assoc, twistedArrowMap_target, Category.assoc,
      Functor.map_comp]
  obtain ⟨t, ht, _⟩ := (existsUnique_comparisonPreimage_iff_cutCompatible hZ hE).mpr
    (cutCompatible_iff_cutNormalized.mpr (normalizedVertices s))
  have h : mappingEndPoint s hz he ≫ comparisonEndRestrict i Z E =
      t ≫ rightTransformationsToEnd _ _ := by
    rw [ht]
    apply sectionSpace_hom_ext
    rw [comparisonEndRestrict_val, mappingEndPoint, mappingEndPoint,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, whiskerRight_fst_assoc]
  obtain ⟨p, q, hp, h₀, h₁, _⟩ := exists_relativeEndPath i t (mappingEndPoint s hz he) h
  let e : DiagramEdge Z E :=
    rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E) (SSet.yonedaEquiv p)
  have hep : diagramEdgeRightTransformation e = p := by
    unfold diagramEdgeRightTransformation
    simp only [e, Equiv.symm_apply_apply]
  have hres : (p ≫ rightTransformationsToEnd Z E) ≫ comparisonEndRestrict i Z E =
      mappingEndPoint s hz he ≫ comparisonEndRestrict i Z E := by
    rw [Category.assoc, ← rightTransformationsRestrict_comp_rightTransformationsToEnd,
      ← Category.assoc, hp, h]
  have hid (a : K _⦋0⦌) :
      (e.map (PointwiseIsomorphisms.evaluation K C a)).edge =
        MappingEnd.edgeAt (mappingEndPoint s hz he) (SSet.Edge.id a).edge := by
    rw [← rightTransformationsToEnd_atIdentity Z E p a,
      ← comparisonEndRestrict_edgeAt_skeleton (p ≫ rightTransformationsToEnd Z E) a,
      ← comparisonEndRestrict_edgeAt_skeleton (mappingEndPoint s hz he) a, hres]
  have hpi : pointInterval.{u} ≫ snd (Δ[0] : SSet.{u}) Δ[1] = 𝟙 Δ[1] := by
    unfold pointInterval
    exact lift_snd _ _
  have hH : SSet.Homotopy
      (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E)
      (mappingEndPoint s hz he) := by
    refine simplicialHomotopyOfCylinder (snd (Δ[0] : SSet.{u}) Δ[1] ≫ q) ?_ ?_
    · rw [← pointInterval_face₀, Category.assoc, ← Category.assoc pointInterval, hpi,
        Category.id_comp, h₀, hep]
    · rw [← pointInterval_face₁, Category.assoc, ← Category.assoc pointInterval, hpi,
        Category.id_comp, h₁]
  exact ⟨e, hid, hid, ⟨hH⟩⟩

/-- When the index `K` is also a quasicategory, the stationary diagram edge
classifies the given end section over the lifted product base while keeping
every identity-arrow component literally equal. -/
theorem exists_stationary_classifiedEndSectionMatchesEdge [K.Quasicategory]
    (u : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ e : DiagramEdge Z E,
      ClassifiedEndSectionMatchesEdge u e ∧
      ∀ a : K _⦋0⦌,
        (DiagramEdge.component e a).edge = MappingEnd.edgeAt u (SSet.Edge.id a).edge := by
  obtain ⟨e, _, hc, ⟨hH⟩⟩ := exists_stationary_diagramEdge u
  have he : rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E)
      (SSet.yonedaEquiv (diagramEdgeRightTransformation e)) = e := by
    unfold diagramEdgeRightTransformation
    simp only [Equiv.apply_symm_apply]
  refine ⟨e, ?_, hc⟩
  rw [← he]
  exact classifiedEndSectionMatchesEdge_of_homotopy u (diagramEdgeRightTransformation e) hH

/-- Diagonal equivalences on any point of `comparisonEnd Z E` lift to an actual
natural equivalence `e : DiagramEdge Z E` (`IsIso (homMk e)`) with the exact
prescribed diagonal components. -/
theorem exists_diagramEquivalence_of_diagonalEquivalences
    (u : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (hd : DiagonalEquivalences u) :
    ∃ e : DiagramEdge Z E,
      IsIso (homMk e) ∧
      (∀ a : K _⦋0⦌,
        (DiagramEdge.component e a).edge = MappingEnd.edgeAt u (SSet.Edge.id a).edge) ∧
      Nonempty (SSet.Homotopy
        (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd Z E) u) := by
  obtain ⟨e, he, hc, hh⟩ := exists_stationary_diagramEdge u
  have hiso : IsIso (homMk e) :=
    (PointwiseIsomorphisms.isIso_homMk_iff e).2 fun a ↦ hd a _ (he a)
  exact ⟨e, hiso, hc, hh⟩

/-- Diagonal equivalences on any point of `comparisonEnd Z E` identify the
isomorphism classes of `Z` and `E` in the function quasicategory. -/
theorem functionSpaceIsoClass_eq_of_diagonalEquivalences
    (u : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (hd : DiagonalEquivalences u) :
    functionSpaceIsoClass Z = functionSpaceIsoClass E := by
  obtain ⟨e, hiso, _⟩ := exists_diagramEquivalence_of_diagonalEquivalences u hd
  let := hiso
  exact Quotient.sound ⟨asIso (homMk e)⟩

/-- Diagonal equivalences on any point of `comparisonEnd Z E` make the limit
property invariant between `i ≫ Z` and `i ≫ E` for every cone chart `i`,
without requiring an `EndReadback` structure. -/
theorem isLimitDiagram_iff_of_diagonalEquivalences
    (i : simplicialJoin (Δ[0] : SSet.{u}) J ⟶ K)
    (u : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (hd : DiagonalEquivalences u) :
    IsLimitDiagram (i ≫ Z) ↔ IsLimitDiagram (i ≫ E) :=
  isLimitDiagram_iff_of_coneEquivalence (i ≫ Z) (i ≫ E)
    (functionSpaceIsoClass_comp_eq i (functionSpaceIsoClass_eq_of_diagonalEquivalences u hd))

/-- Unconditional upgrade of `isLimitDiagram_of_endComparison` removing the
`EndReadback` hypothesis. -/
theorem isLimitDiagram_of_diagonalEquivalences
    (i : simplicialJoin (Δ[0] : SSet.{u}) J ⟶ K)
    (u : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E)
    (hd : DiagonalEquivalences u)
    (hE : IsLimitDiagram (i ≫ E)) :
    IsLimitDiagram (i ≫ Z) :=
  (isLimitDiagram_iff_of_diagonalEquivalences i u hd).2 hE

end EndEquivalence

section RealizedMate

variable {A : Type u} [PartialOrder A] {M : Type v} [Category.{w} M]
  {C : SSet.{max u v w b}} [C.Quasicategory]
  {d : ModelDiagram A M} {r : ModelNerve.{v,w,max u b} M ⟶ C} {mul : C ⊗ C ⟶ C}

omit [C.Quasicategory] in
/-- Precomposing the realized exponential diagram with `topChartOp` is
literally the opposite cocone of `topChart ≫ realizedY d r` postcomposed with
the contravariant exponential functor `R`. -/
theorem ModelDiagram.topChartOp_comp_exponentialDiagram [OrderTop A]
    (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C) (R : C.op ⟶ C) :
    topChartOp.{u,max v w b} ≫ ModelDiagram.exponentialDiagram.{u,v,w,b} d r R =
      oppositeCoconeDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r) ≫ R := by
  simp only [topChartOp, ModelDiagram.exponentialDiagram, oppositeCoconeDiagram_postcomp,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The stationary symmetric adjunction `ProductAdjointFamily.symmetricAdjunction`
sends a realized colimit cocone `topChart ≫ realizedY d r` to a limit cone on
the realized exponential diagram. -/
theorem ModelDiagram.exponentialDiagram_isLimit_of_interchange [OrderTop A]
    (d : ModelDiagram A M) (r : ModelNerve.{v,w,max u b} M ⟶ C)
    (P : ProductAdjointFamily mul) (c : CartesianProductInterchange mul)
    (hy : IsColimitDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r)) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫
      ModelDiagram.exponentialDiagram.{u,v,w,b} d r
        (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))) :=
  ModelDiagram.exponentialDiagram_isLimit.{u,v,w,b} d r
    (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
    (P.symmetricAdjunction _ c) hy

/-- Realized original mate equivalence: `DiagonalEquivalences` on the mate of
the transported original evaluation produces an actual natural equivalence in
the diagram quasicategory from `realizedZ d r` to the realized exponential
diagram, retaining the exact diagonal mate edges at every poset element. -/
theorem ProductComparison.exists_realizedMateEquivalence
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hd : DiagonalEquivalences
      (p.matePoint hp (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
        (P.realizedEndMate.{u,v,w,b} d r))) :
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    let m := p.matePoint hp (P.exponential x) (P.realizedEndMate.{u,v,w,b} d r)
    ∃ e : DiagramEdge (ModelDiagram.realizedZ.{u,v,w,b} d r)
        (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (P.exponential x)),
      IsIso (homMk e) ∧
      (∀ k : (nerve (Raised.{u,max v w b} A)ᵒᵖ) _⦋0⦌,
        (DiagramEdge.component e k).edge = MappingEnd.edgeAt m (SSet.Edge.id k).edge) ∧
      Nonempty (SSet.Homotopy
        (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd _ _) m) :=
  exists_diagramEquivalence_of_diagonalEquivalences _ hd

/-- Realized original mate equivalence from bijectivity of the realized
diagonal evaluation tests `p.diagonalTest hp a W`. -/
theorem ProductComparison.exists_realizedMateEquivalence_of_diagonalTest
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hTest : ∀ (a : A) (W : C.HomotopyCategory), Function.Bijective (p.diagonalTest hp a W)) :
    let x := ModelDiagram.realizedX.{u,v,w,b} d r
    let m := p.matePoint hp (P.exponential x) (P.realizedEndMate.{u,v,w,b} d r)
    ∃ e : DiagramEdge (ModelDiagram.realizedZ.{u,v,w,b} d r)
        (ModelDiagram.exponentialDiagram.{u,v,w,b} d r (P.exponential x)),
      IsIso (homMk e) ∧
      (∀ k : (nerve (Raised.{u,max v w b} A)ᵒᵖ) _⦋0⦌,
        (DiagramEdge.component e k).edge = MappingEnd.edgeAt m (SSet.Edge.id k).edge) ∧
      Nonempty (SSet.Homotopy
        (diagramEdgeRightTransformation e ≫ rightTransformationsToEnd _ _) m) :=
  p.exists_realizedMateEquivalence hp P ((p.diagonalEquivalences_iff hp P).2 hTest)

/-- Function-space isomorphism class identification of `realizedZ d r` with
the realized exponential diagram under `DiagonalEquivalences`. -/
theorem ProductComparison.functionSpaceIsoClass_realizedZ_eq
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hd : DiagonalEquivalences
      (p.matePoint hp (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
        (P.realizedEndMate.{u,v,w,b} d r))) :
    functionSpaceIsoClass (ModelDiagram.realizedZ.{u,v,w,b} d r) =
      functionSpaceIsoClass (ModelDiagram.exponentialDiagram.{u,v,w,b} d r
        (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))) :=
  functionSpaceIsoClass_eq_of_diagonalEquivalences _ hd

/-- Under `DiagonalEquivalences` on the realized evaluation mate, the limit
property of `topChartOp ≫ realizedZ d r` is equivalent to the limit property
of `oppositeCoconeDiagram (topChart ≫ realizedY d r) ≫ P.exponential x`. -/
theorem ProductComparison.isLimitDiagram_realizedZ_iff_of_diagonalEquivalences [OrderTop A]
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hd : DiagonalEquivalences
      (p.matePoint hp (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
        (P.realizedEndMate.{u,v,w,b} d r))) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) ↔
      IsLimitDiagram
        (oppositeCoconeDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r) ≫
          P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r)) := by
  rw [← ModelDiagram.topChartOp_comp_exponentialDiagram.{u,v,w,b} d r]
  exact isLimitDiagram_iff_of_diagonalEquivalences topChartOp _ hd

/-- Connect `DiagonalEquivalences` on `p.matePoint hp (P.exponential x) (P.realizedEndMate d r)`
together with `IsLimitDiagram (oppositeCoconeDiagram (topChart ≫ realizedY d r) ≫ P.exponential x)`
directly to `IsLimitDiagram (topChartOp ≫ realizedZ d r)`. -/
theorem ProductComparison.isLimitDiagram_realizedZ_of_diagonalEquivalences [OrderTop A]
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hd : DiagonalEquivalences
      (p.matePoint hp (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
        (P.realizedEndMate.{u,v,w,b} d r)))
    (hlim : IsLimitDiagram
      (oppositeCoconeDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r) ≫
        P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) :=
  (p.isLimitDiagram_realizedZ_iff_of_diagonalEquivalences hp P hd).2 hlim

/-- Bijectivity of `p.diagonalTest hp a W` characterizes equivalence between
the realized `Z` cone limit and the opposite exponential cocone limit. -/
theorem ProductComparison.isLimitDiagram_realizedZ_iff_of_diagonalTest [OrderTop A]
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hTest : ∀ (a : A) (W : C.HomotopyCategory), Function.Bijective (p.diagonalTest hp a W)) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) ↔
      IsLimitDiagram
        (oppositeCoconeDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r) ≫
          P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r)) :=
  p.isLimitDiagram_realizedZ_iff_of_diagonalEquivalences hp P
    ((p.diagonalEquivalences_iff hp P).2 hTest)

/-- Deduce `IsLimitDiagram (topChartOp ≫ realizedZ d r)` directly from
bijectivity of the realized diagonal evaluation tests and the opposite
exponential cocone limit. -/
theorem ProductComparison.isLimitDiagram_realizedZ_of_diagonalTest [OrderTop A]
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul)
    (hTest : ∀ (a : A) (W : C.HomotopyCategory), Function.Bijective (p.diagonalTest hp a W))
    (hlim : IsLimitDiagram
      (oppositeCoconeDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r) ≫
        P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) :=
  (p.isLimitDiagram_realizedZ_iff_of_diagonalTest hp P hTest).2 hlim

/-- Combine `DiagonalEquivalences` on the realized evaluation mate with
`ProductAdjointFamily.isLimitDiagram_oppositeCocone_of_interchange` (or
equivalently `ProductAdjointFamily.symmetricAdjunction`) to deduce
`IsLimitDiagram (topChartOp ≫ realizedZ d r)` from
`IsColimitDiagram (topChart ≫ realizedY d r)`. -/
theorem ProductComparison.isLimitDiagram_realizedZ_of_interchange [OrderTop A]
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) (c : CartesianProductInterchange mul)
    (hd : DiagonalEquivalences
      (p.matePoint hp (P.exponential (ModelDiagram.realizedX.{u,v,w,b} d r))
        (P.realizedEndMate.{u,v,w,b} d r)))
    (hy : IsColimitDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r)) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) :=
  p.isLimitDiagram_realizedZ_of_diagonalEquivalences hp P hd
    (P.isLimitDiagram_oppositeCocone_of_interchange c
      (ModelDiagram.realizedX.{u,v,w,b} d r) _ hy)

/-- Combine bijectivity of `p.diagonalTest hp a W` (via `diagonalEquivalences_iff`)
with `isLimitDiagram_oppositeCocone_of_interchange` to deduce
`IsLimitDiagram (topChartOp ≫ realizedZ d r)` from
`IsColimitDiagram (topChart ≫ realizedY d r)`. -/
theorem ProductComparison.isLimitDiagram_realizedZ_of_diagonalTest_of_interchange [OrderTop A]
    (p : ProductComparison.{u,v,w,b} d r mul)
    (hp : ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) (c : CartesianProductInterchange mul)
    (hTest : ∀ (a : A) (W : C.HomotopyCategory), Function.Bijective (p.diagonalTest hp a W))
    (hy : IsColimitDiagram (topChart.{u,max v w b} ≫ ModelDiagram.realizedY.{u,v,w,b} d r)) :
    IsLimitDiagram (topChartOp.{u,max v w b} ≫ ModelDiagram.realizedZ.{u,v,w,b} d r) :=
  p.isLimitDiagram_realizedZ_of_interchange hp P c
    ((p.diagonalEquivalences_iff hp P).2 hTest) hy

/-- Reflect the realized mate equivalence and symmetric exponential limit back
to `IsHomotopyLimit d.zCone` for the original model cone `d.zCone`, without
assuming conditional `EndReadback`, `EndMate`, or `IsQuasicategoryLeftAdjoint`
providers. -/
theorem ProductComparison.isHomotopyLimit_zCone_of_transfer
    [ModelCategory M] [OrderTop A] [HasColimitsOfShape (BelowTop A) M]
    [HasLimitsOfShape (BelowTop A)ᵒᵖ M] [IsLocallyPresentable.{s} M]
    (H : ModelHypotheses.{u,v,w,s} d) (transfer : ModelConeTransfer.{u,v,w,b} d r)
    (p : ProductComparison.{u,v,w,b} d r mul)
    (pointwise : (∀ a, PresentsHomotopyProduct (d.fst.app a) (d.snd.app a)) →
      ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) (c : CartesianProductInterchange mul)
    (diagonal : (∀ a : A, ModelWeakExponential
      (d.fst.app (WeakExponentialLimit.diagonal a))
      (d.snd.app (WeakExponentialLimit.diagonal a))
      (d.eval.app (WeakExponentialLimit.diagonal a))) →
        ∀ (a : A) (W : C.HomotopyCategory),
          Function.Bijective (p.diagonalTest (pointwise H.product) a W)) :
    IsHomotopyLimit d.zCone :=
  transfer.reflects
    (p.isLimitDiagram_realizedZ_of_diagonalTest_of_interchange (pointwise H.product) P c
      (diagonal H.weakExponential) (transfer.preserves H.colimit))

/-- Diagram-independent `ModelPresentation` version of
`ProductComparison.isHomotopyLimit_zCone_of_transfer` for the original cone `d.zCone`. -/
theorem ProductComparison.isHomotopyLimit_zCone_of_modelPresentation
    [ModelCategory M] [OrderTop A] [HasColimitsOfShape (BelowTop A) M]
    [HasLimitsOfShape (BelowTop A)ᵒᵖ M] [IsLocallyPresentable.{s} M]
    (H : ModelHypotheses.{u,v,w,s} d) (pres : ModelPresentation.{u,v,w,b} r)
    (p : ProductComparison.{u,v,w,b} d r mul)
    (pointwise : (∀ a, PresentsHomotopyProduct (d.fst.app a) (d.snd.app a)) →
      ∀ a, IsIso (homMk (p.comparison.map (PointwiseIsomorphisms.evaluation _ C a))))
    (P : ProductAdjointFamily mul) (c : CartesianProductInterchange mul)
    (diagonal : (∀ a : A, ModelWeakExponential
      (d.fst.app (WeakExponentialLimit.diagonal a))
      (d.snd.app (WeakExponentialLimit.diagonal a))
      (d.eval.app (WeakExponentialLimit.diagonal a))) →
        ∀ (a : A) (W : C.HomotopyCategory),
          Function.Bijective (p.diagonalTest (pointwise H.product) a W)) :
    IsHomotopyLimit d.zCone :=
  p.isHomotopyLimit_zCone_of_transfer H (pres.transfer d) pointwise P c diagonal

end RealizedMate

end

end HigherToposTheory.WeakExponentialLimit
