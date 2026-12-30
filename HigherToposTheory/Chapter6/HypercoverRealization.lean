module

public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.InfinityTopos
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Predecessor
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.RetainedDegree
import HigherToposTheory.Chapter6.RealizationConnectivityTopos
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter7.HypercompleteSheaves
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover

/-!
# Realizations of hypercoverings

The realization of a hypercovering in an ∞-topos is ∞-connective
(HTT Lemma 6.5.3.11).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift hom_ext)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w u v

namespace HigherToposTheory

open CoskeletalHypercoverEffectivity SimplicialCoskeleton SemiSimplexCoskeletal
open RealizationLocalization

noncomputable section

private theorem diagramVertex_eq_curry {J X : SSet.{w}} (F : J ⟶ X) :
    functionSpaceVertexEquiv J X F = SSet.yonedaEquiv (curry (fst J Δ[0] ≫ F)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Transpose a transformation of diagrams to a diagram of arrows. -/
private def transposeDiagramEdge {J X : SSet.{w}} {x y : ((ihom J).obj X) _⦋0⦌} (f : Edge x y) :
    J ⟶ (ihom (Δ[1] : SSet.{w})).obj X :=
  curry ((β_ (Δ[1] : SSet.{w}) J).hom ≫ uncurry (SSet.yonedaEquiv.symm f.edge))

set_option backward.isDefEq.respectTransparency false in
private theorem component_transposeDiagramEdge {J X : SSet.{w}} {x y : ((ihom J).obj X) _⦋0⦌}
    (f : Edge x y) (k : J _⦋0⦌) :
    component (transposeDiagramEdge f) (SSet.const k) =
      SSet.yonedaEquiv.symm (f.map (evalAtVertex k X)).edge := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  rw [component]
  apply (functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply, diagramVertex_eq_curry]
  refine congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ (ihom (Δ[1] : SSet.{w})).obj X ↦
    SSet.yonedaEquiv g) ?_
  apply uncurry_injective
  rw [uncurry_natural_left, transposeDiagramEdge, uncurry_curry, uncurry_curry,
    comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem transposeDiagramEdge_endpoint {J X : SSet.{w}}
    {x y : ((ihom J).obj X) _⦋0⦌} (f : Edge x y) (i : Fin 2) :
    transposeDiagramEdge f ≫ arrowEndpoint X i =
      (functionSpaceVertexEquiv J X).symm (edgeVertex (SSet.yonedaEquiv.symm f.edge) i) := by
  let j : (Δ[0] : SSet.{w}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let F := (functionSpaceVertexEquiv J X).symm (edgeVertex (SSet.yonedaEquiv.symm f.edge) i)
  have hj : j ≫ SSet.yonedaEquiv.symm f.edge = curry (fst J Δ[0] ≫ F) := by
    apply SSet.yonedaEquiv.injective
    rw [← diagramVertex_eq_curry, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const]
    exact (Equiv.apply_symm_apply _ _).symm
  have hfactor : leftCylinderEndpoint i J ≫ (β_ (Δ[1] : SSet.{w}) J).hom =
      lift (𝟙 J) (stdSimplex.isTerminalObj₀.from J) ≫ J ◁ j := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint, j, SSet.comp_const]
  rw [transposeDiagramEdge, curry_arrowEndpoint, ← Category.assoc, hfactor,
    Category.assoc, ← uncurry_natural_left, hj, uncurry_curry,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_realizedArrowDiagram {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X)
    (d : SimplicialObjectIn ((ihom (Δ[1] : SSet.{max (u + 1) v})).obj X)) :
    ∃ a, a.forget = d ∧ Realizes a := by
  let := hX.quasicategory
  let : FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op := by
    intro k
    let e := (nerveAsSmallIso.{0, 0, max (u + 1) v} SimplexCategory).app k
    exact small_of_injective (f := fun s ↦ (e.inv (opObjEquiv s)).down)
      (ULift.down_injective.comp (e.toEquiv.symm.injective.comp opObjEquiv.injective))
  have hex (i : (Δ[1] : SSet.{max (u + 1) v}) _⦋0⦌) :
      ∃ c, simplicialRightConeDiagram.app _ ≫ c = d ≫ evalAtVertex i X ∧
        IsColimitDiagram c := hX.admitsSmallColimits (d ≫ evalAtVertex i X)
  obtain ⟨c, hc, hcColim⟩ := exists_colimitDiagram_functorSimplicialSet d hex
  let e := augmentedSimplicialObjectConeEquiv ((ihom (Δ[1] : SSet.{max (u + 1) v})).obj X)
  let a := e.symm c
  have ha : e a = c := e.apply_symm_apply c
  refine ⟨a, ?_, fun i ↦ ⟨rfl, ?_⟩⟩
  · rw [← augmentedSimplicialObjectConeEquiv_inl, ha]
    exact hc
  · rw [augmentedSimplicialObjectConeEquiv_apply, ← Category.assoc]
    simp only [e, augmentedSimplicialObjectConeEquiv_apply] at ha
    rw [ha]
    exact (isColimitDiagram_functorSimplicialSet_iff c (by rw [hc]; exact hex)).1 hcColim
      (stdSimplex.obj₀Equiv.symm i)

private theorem vertex_component {J X : SSet.{w}} (d : J ⟶ (ihom (Δ[1] : SSet.{w})).obj X)
    (t : (Δ[0] : SSet.{w}) ⟶ J) (i : Fin 2) :
    edgeVertex (component d t) i = SSet.yonedaEquiv (t ≫ d ≫ arrowEndpoint X i) := by
  have h : t ≫ d = curry (fst (Δ[1] : SSet.{w}) Δ[0] ≫ component d t) := by
    apply SSet.yonedaEquiv.injective
    rw [← diagramVertex_eq_curry, component, Equiv.apply_symm_apply]
  rw [← Category.assoc, h, curry_arrowEndpoint, ← Category.assoc,
    leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const]

private theorem realizationApex {X : SSet.{w}} (W : AugmentedSimplicialObjectIn X) :
    colimitConeApex (augmentedSimplicialObjectConeEquiv X W) =
      W.app (op ⦋0⦌) augmentedEmptyVertex := by
  rw [colimitConeApex, augmentedSimplicialObjectConeEquiv_inr,
    AugmentedSimplicialObjectIn.augmentationVertex, SSet.yonedaEquiv_comp,
    simplicialObjectAugmentationPoint]
  rfl

private theorem augmentation_endpoint {X : SSet.{w}}
    (a : AugmentedSimplicialObjectIn ((ihom (Δ[1] : SSet.{w})).obj X)) (i : Fin 2) :
    edgeVertex (augmentation a) i = (a ≫ arrowEndpoint X i).app (op ⦋0⦌) augmentedEmptyVertex := by
  rw [augmentation, vertex_component, SSet.yonedaEquiv_comp, simplicialObjectAugmentationPoint]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_coskeletonUnit_at_degree {X : SSet.{w}} [X.Quasicategory]
    {n m : ℕ} (R : MatchingAdjunction (n : ℕ) X) (U : SimplicialObjectIn X) (hm : m ≤ n) :
    IsIso (HomotopyCategory.homMk ((R.unitAt U).map (evalAtDegree X m))) := by
  let j := inclusion (n : ℕ)
  let z := simplexVertex.{w} m
  have hz : diagramDegreeAtMost (n : ℕ) (HomotopyCategory.mk z) := by
    dsimp only [z]
    rw [diagramDegreeAtMost, simplexVertex, PointwiseKanExtension.oppositeObjectProperty_mk]
    exact WithBot.coe_le_coe.mpr hm
  let y : (truncatedIndex (n : ℕ)) _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero _ _).2 hz⟩
  have h := FiniteMatchingComparison.isIso_unitComponent_at_retainedDegree
    j R.right.restriction_eq R.unit R.isUnit (functionSpaceVertexEquiv _ X U) y
  exact isIso_homMk_of_edge_eq ((R.unit.component _).map
    (evalAtVertex (j.app (op ⦋0⦌) y) X)) _ rfl h

set_option backward.isDefEq.respectTransparency false in
private theorem isNConnectiveObject_realization_nat {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) {U : SimplicialObjectIn X} (hU : IsHypercovering U)
    {W : AugmentedSimplicialObjectIn X} (hW : IsGeometricRealization U W) (n : ℕ) :
    IsNConnectiveObject (↑(n : WithTop ℕ)) (W.app (op ⦋0⦌) augmentedEmptyVertex) := by
  let := hX.quasicategory
  let R := hX.matchingAdjunction
  let N := R (↑(n + 1 : ℕ))
  let V := N.cosk U
  let f := N.unitAt U
  have hCover := (isHypercover_iff_isHypercovering R U).2 hU
  have hV := predecessor_isHypercover hX.admitsCountableLimits R (n + 1) U hCover
  have hCosk := (isCoskeletal_iff_pointwiseRightKan (n + 1) V).2
    (N.right.pointwise (functionSpaceVertexEquiv _ X (inclusion _ ≫ U)))
  have hEff := hX.isEffectiveHypercovering_of_isCoskeletal (n + 1) V hCosk
    ((isHypercover_iff_isHypercovering R V).1 hV)
  obtain ⟨a, ha, hReal⟩ := exists_realizedArrowDiagram hX (transposeDiagramEdge f)
  have hLeft : IsGeometricRealization U (a ≫ arrowEndpoint X 0) := by
    refine ⟨?_, (hReal 0).2⟩
    change a.forget ≫ arrowEndpoint X 0 = U
    rw [ha, transposeDiagramEdge_endpoint, ← edge_δ_one, Equiv.apply_symm_apply,
      f.src_eq, Equiv.symm_apply_apply]
  have hRight : IsGeometricRealization V (a ≫ arrowEndpoint X 1) := by
    refine ⟨?_, (hReal 1).2⟩
    change a.forget ≫ arrowEndpoint X 1 = V
    rw [ha, transposeDiagramEdge_endpoint, ← edge_δ_zero, Equiv.apply_symm_apply,
      f.tgt_eq, Equiv.symm_apply_apply]
  have hTerm (m : ℕ) (hm : m ≤ n) : IsEquivalenceEdge (term a m) := by
    have ht : term a m = component a.forget (SSet.const (simplexVertex m)) := by
      simp only [term, component, SimplicialObjectIn.yonedaEquiv_degree, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const, simplexVertex]
    rw [ht, ha, component_transposeDiagramEdge]
    refine isIso_homMk_of_edge_eq ((f.map (evalAtDegree X m))) _ ?_
      (isIso_coskeletonUnit_at_degree N U (Nat.le_trans hm (Nat.le_succ n)))
    exact (Equiv.apply_symm_apply _ _).symm
  let g := edgeOfMap (augmentation a)
  have hg : IsNConnective (↑(n : WithTop ℕ)) g :=
    RealizationLocalization.isNConnective_augmentation hX n a hReal hTerm
  have ht : IsFinal X (edgeVertex (augmentation a) 1) := by
    rw [augmentation_endpoint]
    exact hEff.isFinal_of_isGeometricRealization hRight
  obtain ⟨i⟩ := nonempty_iso_colimitConeApex
    (I := (simplexCategoryNerve.{max (u + 1) v}).op) hLeft.2 hW.2 (by
    change simplicialJoinInl _ Δ[0] ≫ augmentedSimplicialObjectConeEquiv X (a ≫ arrowEndpoint X 0) =
      simplicialJoinInl _ Δ[0] ≫ augmentedSimplicialObjectConeEquiv X W
    rw [augmentedSimplicialObjectConeEquiv_inl, augmentedSimplicialObjectConeEquiv_inl,
      hLeft.1, hW.1])
  rw [realizationApex, realizationApex, ← augmentation_endpoint] at i
  obtain ⟨e, he₀, he₁⟩ := ht.exists_hom (W.app (op ⦋0⦌) augmentedEmptyVertex)
  let e' := Edge.mk e he₀ he₁
  exact isNConnectiveObject_iff_exists.2
    ⟨_, e', ht, (isNConnective_iff_of_isFinal ht ht i g e' _).1 hg⟩

/-- **HTT Lemma 6.5.3.11.** The colimit of a hypercovering in an ∞-topos is ∞-connective.
The vertex is the augmentation of the specified geometric realization, and the ambient
universe is independent of the site universe. -/
theorem IsInfinityTopos.isNConnectiveObject_of_isHypercovering {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) {U : SimplicialObjectIn X} (hU : IsHypercovering U)
    {W : AugmentedSimplicialObjectIn X} (hW : IsGeometricRealization U W) :
    IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) := by
  let := hX.quasicategory
  obtain ⟨t, e, ht, _⟩ := isNConnectiveObject_iff_exists.1
    (isNConnectiveObject_realization_nat hX hU hW 0)
  exact isNConnectiveObject_iff_exists.2 ⟨t, e, ht,
    isNConnective_top_iff.2 fun n ↦ (isNConnectiveObject_iff ht e).1
      (isNConnectiveObject_realization_nat hX hU hW n)⟩

end

end HigherToposTheory
