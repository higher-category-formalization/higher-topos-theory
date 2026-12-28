module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Connected covering families in the actual étale site

Every étale object admits a cover by connected étale objects exactly when their
underlying spaces are all locally connected. This concerns the existence of
the degree-zero covers needed for a connected-chart refinement argument.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped Topology

namespace HigherToposTheory.EtaleSchemeComponents

universe u

/-- The actual étale object has a same-universe covering family with connected sources. -/
def HasConnectedCover {X : Scheme.{u}} (Y : X.Etale) : Prop :=
  ∃ (I : Type u) (U : I → X.Etale) (f : ∀ i, U i ⟶ Y),
    (∀ i, ConnectedSpace (U i).left) ∧ Sieve.ofArrows U f ∈ X.smallEtaleTopology Y

set_option backward.isDefEq.respectTransparency false in
/-- A locally connected étale object is covered by its open connected components. -/
theorem hasConnectedCover_of_locallyConnected {X : Scheme.{u}} (Y : X.Etale)
    [LocallyConnectedSpace Y.left] : HasConnectedCover Y := by
  let O (y : Y.left) : Y.left.Opens := ⟨connectedComponent y, isOpen_connectedComponent⟩
  let U (y : Y.left) : X.Etale := Scheme.Etale.mk ((O y).ι ≫ Y.hom)
  let f (y : Y.left) : U y ⟶ Y := MorphismProperty.Over.homMk (O y).ι rfl
  refine ⟨Y.left, U, f, fun y ↦ ?_, ?_⟩
  · change ConnectedSpace ↥(connectedComponent y)
    exact isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).2
    refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ⟨y, ?_⟩
    exact ⟨⟨y, mem_connectedComponent⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Connected covers for all actual étale objects force local connectedness, by applying
such a cover to each open subscheme of the object. Étale maps are open. -/
theorem locallyConnected_of_connectedCovers (X : Scheme.{u})
    (h : ∀ Y : X.Etale, HasConnectedCover Y) (Y : X.Etale) : LocallyConnectedSpace Y.left := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.2
  intro y V hV
  obtain ⟨W, hWV, hW, hy⟩ := mem_nhds_iff.1 hV
  let O : Y.left.Opens := ⟨W, hW⟩
  let Z : X.Etale := Scheme.Etale.mk (O.ι ≫ Y.hom)
  obtain ⟨I, U, f, hconn, hcov⟩ := h Z
  let y' : Z.left := ⟨y, hy⟩
  have hy' : y' ∈ ⋃ i, Set.range (f i).left := by
    rw [(Scheme.ofArrows_mem_smallEtaleTopology_iff f).1 hcov]
    exact mem_univ _
  obtain ⟨i, x, hx⟩ := mem_iUnion.1 hy'
  let g : (U i).left ⟶ Y.left := (f i).left ≫ O.ι
  have hR : Set.range g ⊆ V := by
    rintro _ ⟨p, rfl⟩
    apply hWV
    exact ((f i).left p).2
  have hconn' : ConnectedSpace (U i).left := hconn i
  exact ⟨Set.range g, hR, g.isOpenMap.isOpen_range,
    ⟨x, congrArg O.ι hx⟩, isConnected_range g.continuous⟩

/-- Exact degree-zero criterion for connected covers throughout the actual étale site. -/
theorem connectedCovers_iff (X : Scheme.{u}) :
    (∀ Y : X.Etale, HasConnectedCover Y) ↔ ∀ Y : X.Etale, LocallyConnectedSpace Y.left := by
  refine ⟨locallyConnected_of_connectedCovers X, fun h Y ↦ ?_⟩
  have := h Y
  exact hasConnectedCover_of_locallyConnected Y

end HigherToposTheory.EtaleSchemeComponents
