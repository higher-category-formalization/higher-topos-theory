module

public import Examples.SpacesSliceSphereBridge
public import HigherToposTheory.Chapter6.RealizationConnectivitySpaces
import HigherToposTheory.Chapter1.RealizedOpenCells

/-!
# Moving weighted realization arrows in spaces

The transposition moves every vertex of the actual coend and its image
under the realization–singular unit. The second map
includes the vertices into the walking isomorphism: even after applying the
realization–singular functor it is not a weak equivalence.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open HigherToposTheory.BisimplicialDiagonal HigherToposTheory.RealizationConnectivity
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping.VertexExample

attribute [local instance] kanQuillenModelCategory coherentIso_kanComplex verticesKan
  kanReplacementFunctor_kanComplex

local instance realizationRowsKan (X : SSet.{u}) [X.KanComplex] :
    (realization (rows X)).KanComplex := by
  let e := realizationIso (rows X)
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he (inferInstanceAs X.KanComplex)

theorem realization_swap_moves (v : (realization (rows coherentIso.{u})) _⦋0⦌) :
    (realizationMap swapRows).app _ v ≠ v := by
  intro h
  let i := (realizationIso (rows coherentIso.{u})).hom
  apply swap_moves (i.app _ v)
  change (i ≫ diagonal.map swapRows).app _ v = _
  rw [show i ≫ diagonal.map swapRows = realizationMap swapRows ≫ i from
    (realizationIso_natural swapRows).symm, NatTrans.comp_app, ConcreteCategory.comp_apply, h]

/-- Distinct vertices give distinct open zero-cells. Weak equivalence alone
would not suffice: the two vertices here are in the same component. -/
private theorem unit_injective_vertices (X : SSet.{u}) :
    Function.Injective ((cgGeometricRealizationAdjunction.unit.app X).app (op ⦋0⦌)) := by
  intro v w h
  have he : (sSetTopAdj.unit.app X).app _ v = (sSetTopAdj.unit.app X).app _ w := by
    rw [← cgGeometricRealization_unit_toSSet]
    exact congrArg ((cgSingularIso.hom.app (cgGeometricRealization.obj X)).app (op ⦋0⦌)) h
  let b : PositiveBarycentric 0 := ⟨.single 0, by
    intro j
    rw [show j = 0 by omega, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same]
    exact zero_lt_one⟩
  let cell (x : X _⦋0⦌) : Σ s : X.N, PositiveBarycentric s.dim :=
    ⟨SSet.N.mk x (by rw [SSet.nonDegenerate_zero]; trivial), b⟩
  have hc : cell v = cell w := by
    apply (bijective_positive_realizationPoint X).injective
    change (𝟙 (toTop.obj X)) (realizationPoint v b.val) =
      (𝟙 (toTop.obj X)) (realizationPoint w b.val)
    rw [realizationPoint_homEquiv_apply, realizationPoint_homEquiv_apply,
      Adjunction.homEquiv_id, he]
  exact (SSet.S.ext_iff v w).1 ((SSet.N.ext_iff (cell v).1 (cell w).1).1 (congrArg Sigma.fst hc))

/-- The actual unit square at every vertex. The bottom horizontal arrow
still moves the image of each vertex of the top row. -/
theorem realization_swap_unit_moves (v : (realization (rows coherentIso.{u})) _⦋0⦌) :
    let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
    let i := η.app (realization (rows coherentIso.{u}))
    let f := realizationMap swapRows.{u}
    (kanReplacementFunctor.map f).app _ (i.app _ v) = i.app _ (f.app _ v) ∧
      (kanReplacementFunctor.map f).app _ (i.app _ v) ≠ i.app _ v := by
  intro η i f
  have h : (kanReplacementFunctor.map f).app _ (i.app _ v) = i.app _ (f.app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality f).symm _) v
  refine ⟨h, ?_⟩
  rw [h]
  exact fun e ↦ realization_swap_moves v (unit_injective_vertices _ e)

/-- The unit square compares the two transpositions as arrows in spaces. -/
theorem swap_unit_comparison :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge (realizationMap swapRows.{u})).edge)
      (SSet.yonedaEquiv.symm (realizationEdge swapRows.{u}).edge) :=
  areHomotopic_realizationMap_realizationEdge swapRows

/-- The comparison of connectivity tests needs no limit hypothesis. -/
theorem swap_unit_transport (n : WithBot (WithTop ℕ)) :
    IsNConnective n (spacesEdge (realizationMap swapRows.{u})) ↔
      IsNConnective n (realizationEdge swapRows.{u}) :=
  isNConnective_realizationMap_iff_realizationEdge swapRows n

/-- The transposition is connective in every finite degree on the literal coend. -/
theorem realization_swap_connective (n : ℕ) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ)))
      (spacesEdge (realizationMap swapRows.{u})) :=
  isNConnective_realizationMap swapRows n (fun d _ ↦ swapRows_weak d)

/-- The canonical representative is connective in every finite degree and
moves the image of the first vertex of the walking isomorphism. -/
theorem realization_swap_edge_connective (n : ℕ) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (realizationEdge swapRows.{u}) ∧
      ∃ v : (kanReplacementFunctor.obj (realization (rows coherentIso.{u}))) _⦋0⦌,
        (kanReplacementFunctor.map (realizationMap swapRows)).app _ v ≠ v := by
  let x := (realizationIso (rows coherentIso.{u})).inv.app _ coherentIso.x₀
  exact ⟨isNConnective_realizationEdge swapRows n (fun d _ ↦ swapRows_weak d),
    _, (realization_swap_unit_moves x).2⟩

/-- Use the actual moving arrow in `Fun(Δ¹, spaces)` to test transport
across an equivalence to the degenerate edge at its source. -/
theorem swap_arrow_transport (n : WithBot (WithTop ℕ)) :
    IsNConnective n (spacesEdge swap.{u}) ↔
      IsNConnective n (Edge.id (spaces.ofKan (KanCat.of coherentIso.{u}))) := by
  let : IsIso swap.{u} := ⟨swap, swap_involutive, swap_involutive⟩
  have hi := isIso_homMk_spacesEdge swap.{u} (simplicialGeometricWeakEquivalences.of_isIso _)
  apply isNConnective_iff_of_areHomotopic
  have he := (areHomotopic_const_of_isIso _ hi).symm
  convert he using 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The original inclusion is connective in degree zero by its zeroth row. -/
theorem realization_inclusion_connective :
    IsNConnective 0 (realizationEdge (diagramMap coherentIso.{u})) := by
  apply isNConnective_zero_realizationEdge
  rw [diagramMap_zero]
  exact simplicialGeometricWeakEquivalences.id_mem _

/-- Transport back along the unit square even when the horizontal arrows
are not equivalences. This uses neither a sphere limit nor a row above zero. -/
theorem realization_inclusion_coend_connective :
    IsNConnective 0 (spacesEdge (realizationMap (diagramMap coherentIso.{u}))) :=
  (isNConnective_realizationMap_iff_realizationEdge (diagramMap coherentIso.{u}) 0).2
    realization_inclusion_connective

theorem realization_inclusion_not_weak :
    ¬ simplicialGeometricWeakEquivalences
      (kanReplacementFunctor.map (realizationMap (diagramMap coherentIso.{u}))) := by
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  intro h
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  apply not_weak_realizationMap.{u}
  apply simplicialGeometricWeakEquivalences.of_postcomp _
    (η.app (realization (rows coherentIso))) (cgGeometricRealization_unit_weakEquivalence _)
  rw [← Functor.id_map (realizationMap _), η.naturality]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (cgGeometricRealization_unit_weakEquivalence _) h

end HigherToposTheory.SpacesSliceMapping.VertexExample
