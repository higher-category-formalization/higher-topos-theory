module

public import HigherToposTheory.Chapter6.OriginalHemisphere.NativeFatBoundaryFactorization
import all HigherToposTheory.Chapter6.OriginalHemisphere.NativeFatBoundaryFactorization
public import HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryStrictRepresented
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonBoundaryStrictRepresented
public import HigherToposTheory.Chapter5.CompactDiagramShapes
public import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
Put the strict comparison arrows in the original iterated slice using one
lift of the source chart.
-/

open CategoryTheory Limits MonoidalClosed HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen

attribute [local instance] quasicategory_simplicialOvercategory

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

/-- Lift one entire chart along the projection belonging to the literal
triangle. Consequently every arrow lifted with this chart has the same
projected endpoints and higher simplices. -/
theorem exists_triangleBoundaryStrictSliceChart
    {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h)
    {D : SSet.{u}} (J : D ⟶ pointSlice C x) (hJ : categoricalEquivalences J) :
    ∃ J' : D ⟶ boundarySlice (triangleEdgeInSlice σ),
      J' ≫ triangleBoundaryProjection σ = J ∧ categoricalEquivalences J' := by
  let Q := triangleBoundaryProjection σ
  have hQ := triangleBoundaryProjection_trivialKanFibrations σ
  obtain ⟨s, _, hs, _, _, _⟩ :=
    exists_coherentSection_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hQ)
  have hs' : categoricalEquivalences s :=
    categoricalEquivalences.of_postcomp _ _ (categorical_of_trivial hQ)
      (hs.symm ▸ categoricalEquivalences.id_mem _)
  refine ⟨J ≫ s, ?_, categoricalEquivalences.comp_mem _ _ hJ hs'⟩
  rw [Category.assoc, hs, Category.comp_id]

public abbrev sliceVertex {X : SSet.{u}} (A : KanSlice X) :=
  (coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice X))).symm A

/-- The image of the ordinary strict pullback product under the first
comparison. The base is the one used by the common source chart. -/
public abbrev strictSourceProduct {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration q]
    (i : ℕ) : KanSlice X :=
  (kanPullback p).obj (strictEvaluatedSphere q i)

public def strictSourceProductEdge {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Fibration p] [Fibration q] (i : ℕ) :=
  strictSliceEdge (A := strictHemisphereSource p q i) (B := strictSourceProduct p q i)
    (strictSourcePullbackComparison p q i)

public def strictTargetInclusionEdge {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Fibration p] [Fibration q] (i : ℕ) :=
  strictSliceEdge (A := strictEvaluatedEquator p i) (B := strictHemisphereTarget p q i)
    (strictTargetComparison p q i)

public def strictRestrictionEdge {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Fibration p] [Fibration q] (i : ℕ) :=
  strictSliceEdge (A := strictHemisphereSource p q i) (B := strictHemisphereTarget p q i)
    (strictBoundaryRestriction p q i)

private theorem chartEdge_projects {C D : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h)
    {J : D ⟶ pointSlice C x} {J' : D ⟶ boundarySlice (triangleEdgeInSlice σ)}
    (hJ' : J' ≫ triangleBoundaryProjection σ = J) {a b : D _⦋0⦌} (k : Edge a b) :
    ((k.map J').map (triangleBoundaryProjection σ)).edge = (k.map J).edge := by
  change (J' ≫ triangleBoundaryProjection σ).app _ k.edge = J.app _ k.edge
  rw [hJ']

/-- Lift the restriction, the strict pullback comparison, and the constant
upper comparison together. Reading back their represented edges in the
original slice gives the three literal strict maps in the fixed chart. -/
theorem exists_liftedStrictHemisphereDiagram
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    (J : nerve X ⟶ pointSlice spaces.{u} x) (hJ : categoricalEquivalences J) (i : ℕ) :
    ∃ (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
      (s : pointRepresentable (J'.app _ (sliceVertex (strictHemisphereSource p q i))) ⟶
        pointRepresentable (J'.app _ (sliceVertex (strictSourceProduct p q i))))
      (r : pointRepresentable (J'.app _ (sliceVertex (strictHemisphereSource p q i))) ⟶
        pointRepresentable (J'.app _ (sliceVertex (strictHemisphereTarget p q i))))
      (t : pointRepresentable (J'.app _ (sliceVertex (strictEvaluatedEquator p i))) ⟶
        pointRepresentable (J'.app _ (sliceVertex (strictHemisphereTarget p q i)))),
      J' ≫ triangleBoundaryProjection σ = J ∧ categoricalEquivalences J' ∧
      ((representedEdge s).map (triangleBoundaryProjection σ)).edge =
        ((strictSourceProductEdge p q i).map J).edge ∧
      ((representedEdge r).map (triangleBoundaryProjection σ)).edge =
        ((strictRestrictionEdge p q i).map J).edge ∧
      ((representedEdge t).map (triangleBoundaryProjection σ)).edge =
        ((strictTargetInclusionEdge p q i).map J).edge := by
  obtain ⟨J', hJ', hEq⟩ := exists_triangleBoundaryStrictSliceChart σ J hJ
  obtain ⟨s, hs⟩ := exists_representedEdge_eq ((strictSourceProductEdge p q i).map J')
  obtain ⟨r, hr⟩ := exists_representedEdge_eq ((strictRestrictionEdge p q i).map J')
  obtain ⟨t, ht⟩ := exists_representedEdge_eq ((strictTargetInclusionEdge p q i).map J')
  refine ⟨J', s, r, t, hJ', hEq, ?_, ?_, ?_⟩
  · rw [hs]
    exact chartEdge_projects σ hJ' _
  · rw [hr]
    exact chartEdge_projects σ hJ' _
  · rw [ht]
    exact chartEdge_projects σ hJ' _

set_option maxHeartbeats 800000 in
/-- Once a coherent comparison on a monomorphic diagram has been given,
adjust the whole chart to send that diagram to its specified representative.
The replacement is homotopic to the supplied chart. -/
theorem exists_chart_realizing_diagram {K A D : SSet.{u}} [A.Quasicategory] [D.Quasicategory]
    (k : K ⟶ A) [Mono k] (J : A ⟶ D) (hJ : categoricalEquivalences J)
    (v : K ⟶ D) (h : AreHomotopic (k ≫ J) v) :
    ∃ J' : A ⟶ D, k ≫ J' = v ∧ AreHomotopic J J' ∧ categoricalEquivalences J' := by
  let j := functionSpaceVertexEquiv A D J
  let W := (pre k).app D
  obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv K D (k ≫ J)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv K D v)) :=
    Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  obtain ⟨H, h₀, h₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  let sq : CommSq (SSet.const j) SSet.coherentIso.sourceInclusion.{u} W H := ⟨by
    apply SSet.yonedaEquiv.injective
    simp only [SSet.coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    change W.app _ j = H.app _ SSet.coherentIso.x₀
    exact (functionSpaceVertexEquiv_pre k J).trans h₀.symm⟩
  have hSource : categoricalAnodyneExtensions SSet.coherentIso.sourceInclusion.{u} :=
    ⟨SSet.stdSimplex.isTerminalObj₀.mono_from _, SSet.coherentIso.categoricalEquivalence_sourceInclusion⟩
  let : sq.HasLift := (categoricalFibrations_diagramRestriction (C := D) k _ hSource).sq_hasLift sq
  let G := sq.lift
  let J' := (functionSpaceVertexEquiv A D).symm (G.app _ SSet.coherentIso.x₁)
  have hRestrict : k ≫ J' = v := by
    apply (functionSpaceVertexEquiv K D).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply, ← h₁]
    change (G ≫ W).app _ SSet.coherentIso.x₁ = H.app _ SSet.coherentIso.x₁
    rw [show G ≫ W = H from sq.fac_right]
  have hj : G.app _ SSet.coherentIso.x₀ = j := by
    have hf := congrArg SSet.yonedaEquiv sq.fac_left
    simpa only [G, SSet.coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] using hf
  let : IsIso (HomotopyCategory.homMk SSet.coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom⟩
  have hJJ' : AreHomotopic J J' := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    apply Quotient.sound
    change Nonempty (HomotopyCategory.mk j ≅ HomotopyCategory.mk (functionSpaceVertexEquiv A D J'))
    rw [← hj, Equiv.apply_symm_apply]
    exact ⟨(mapHomotopyCategory G).mapIso (asIso (HomotopyCategory.homMk SSet.coherentIso.hom))⟩
  obtain ⟨I, hI, hI'⟩ := (categoricalEquivalences_iff_exists_inverse J).1 hJ
  refine ⟨J', hRestrict, hJJ', (categoricalEquivalences_iff_exists_inverse J').2 ⟨I, ?_, ?_⟩⟩
  · exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hJJ'.symm.comp_right I)).trans hI
  · exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hJJ'.symm.comp_left I)).trans hI'

end

end HigherToposTheory.RelativeHomotopyBoundary
