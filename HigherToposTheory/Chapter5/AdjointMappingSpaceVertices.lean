module

public import HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.CylinderMappingFiber

/-!
# The mapping space equivalence of an adjunction on points

Let `f ⊣ g` be an adjunction of ∞-categories with unit `η`. The spaces `Map(f(x), y)` and
`Map(x, g(y))` are equivalent. This module proves that the equivalence can be chosen such that it
sends an arrow `a : f(x) ⟶ y` to `g(a) ∘ η(x)` in the homotopy category
(`AdjunctionUnitTransformation.exists_mappingSpace_equivalence_homMk`).
The equivalence represents the map given by `g` and the composition with the unit in the homotopy
category of spaces (`IsAdjunctionComparison`), so it is determined up to homotopy.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

variable {X : SSet.{u}}

/-- Points of a simplicial set with the same class in the homotopy category of spaces lie in the
same path component. -/
private theorem component_eq_of_localizedVertex_eq {a b : X _⦋0⦌}
    (h : localizedVertex a = localizedVertex b) : π₀.mk a = π₀.mk b := by
  apply (localizedSimplexEquiv Q ⦋0⦌ X).injective
  rw [localizedSimplexEquiv_mk, localizedSimplexEquiv_mk]
  unfold localizedVertex at h
  have h' := (cancel_epi _).1 h
  rw [← SSet.comp_const (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})) a,
    ← SSet.comp_const (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})) b, Functor.map_comp,
    Functor.map_comp, h']

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the right mapping space with the enriched homotopy category sends the point of
an edge to the image of the edge. -/
private theorem localizedVertex_rightMappingSpaceHomotopyIso [X.Quasicategory] {x y : X _⦋0⦌}
    (e : Edge x y) :
    localizedVertex ((rightMappingSpaceVertexEquiv x y).symm e) ≫
      (rightMappingSpaceHomotopyIso x y).hom = homotopyEnrichmentEdge e := by
  let f := SSet.yonedaEquiv.symm e.edge
  let hx := representedEdge_zero e
  let hy := representedEdge_one e
  let w := rightMappingSpaceEdgePoint (𝟙 (Δ[1] : SSet.{u})) (x := iVertex 0) (y := iVertex 1)
    rfl rfl
  have hvw : (rightMappingSpaceMapTo f (iVertex 0) (iVertex 1) hx hy).app (op ⦋0⦌) w =
      (rightMappingSpaceVertexEquiv x y).symm e := by
    rw [rightMappingSpaceEdgePoint_naturality]
    apply (rightMappingSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply Edge.ext
    exact (rightMappingSpaceEdgePoint_edge f hx hy).trans (SSet.yonedaEquiv.apply_symm_apply e.edge)
  have hm := mappingClassComparison_naturalityTo f (iVertex 0) (iVertex 1) hx hy
  have ht : localizedVertex w ≫ mappingClassComparison _ _ = hIntervalPoint :=
    (isTerminalLocalizedObj Q simplicialGeometricWeakEquivalences
      (isTerminal_coherentIntervalHom (0 : Fin 2) 1 (by decide))).hom_ext _ _
  change localizedVertex _ ≫ mappingClassComparison x y = hIntervalPoint ≫ (Q).map _
  rw [← hvw, localizedVertex_naturality, Category.assoc, hm, ← Category.assoc, ht]

private theorem cylinderVertexEquiv_edge (x y : X _⦋0⦌)
    (f : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv f)).edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const
        (stdSimplex.obj₀Equiv.symm 0)) ≫ (cylinderMappingFiberHomEquiv x y f).val) := by
  rw [cylinderMappingFiberHomEquiv_uncurry, MonoidalClosed.uncurry_eq]
  change ((ihom.ev (Δ[1] : SSet.{u})).app X).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), _) =
    ((ihom.ev (Δ[1] : SSet.{u})).app X).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), _)
  congr 2
  let g := f ≫ cylinderMappingFiberInclusion x y
  change ((ihom (Δ[1] : SSet.{u})).obj X).map (SimplexCategory.σ (0 : Fin 1)).op
    (g.app _ (stdSimplex.objEquiv.symm (𝟙 _))) = g.app _ _
  rw [← NatTrans.naturality_apply]
  congr 1
  exact stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The comparison of the right mapping space with the fibre of the arrow space sends the point of
an edge to the point of the same edge. -/
theorem rightMappingSpaceToCylinderFiber_vertexEquiv_symm {x y : X _⦋0⦌} (e : Edge x y) :
    (rightMappingSpaceToCylinderFiber x y).app (op ⦋0⦌)
        ((rightMappingSpaceVertexEquiv x y).symm e) =
      (cylinderMappingFiberVertexEquiv x y).symm e := by
  apply (cylinderMappingFiberVertexEquiv x y).injective
  rw [Equiv.apply_symm_apply]
  apply Edge.ext
  let v : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y :=
    SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv x y).symm e)
  have hv : (rightMappingSpaceToCylinderFiber x y).app (op ⦋0⦌)
      ((rightMappingSpaceVertexEquiv x y).symm e) =
        SSet.yonedaEquiv (v ≫ rightMappingSpaceToCylinderFiber x y) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [hv, cylinderVertexEquiv_edge, rightMappingSpaceToCylinderFiber_computation,
    rightMappingSpaceHomEquiv_vertex_val, Equiv.apply_symm_apply,
    ← Category.assoc (cylinderToSuffixPointJoin 0), cylinderToSuffixPointJoin_zero_comp_std,
    ← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp, Equiv.apply_symm_apply]

private theorem exists_equivalence_of_iso {K L : SSet.{u}} [K.KanComplex] [L.KanComplex]
    (i : (Q).obj K ≅ (Q).obj L) : ∃ d : K ⟶ L, categoricalEquivalences d ∧ (Q).map d = i.hom := by
  obtain ⟨d, hd⟩ := surjective_map_into_kan_of_geometric_localization Q i.hom
  obtain ⟨d', hd'⟩ := surjective_map_into_kan_of_geometric_localization Q i.inv
  refine ⟨d, (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan d).2 ⟨d', ?_, ?_⟩, hd⟩
  · refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 ?_
    rw [Functor.map_comp, hd, hd', Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  · refine (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 ?_
    rw [Functor.map_comp, hd, hd', Iso.inv_hom_id, CategoryTheory.Functor.map_id]

private theorem isIso_rightMappingSpaceToCylinderFiber [X.Quasicategory] (x y : X _⦋0⦌) :
    IsIso ((Q).map (rightMappingSpaceToCylinderFiber x y)) := by
  have := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have := cylinderMappingFiber_kanComplex x y
  obtain ⟨k, h₁, h₂⟩ := hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y
  refine ⟨(Q).map k, ?_, ?_⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h₁
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 h₂

/-- The canonical isomorphism of the fibre of the arrow space with the mapping object of the
enriched homotopy category. -/
def cylinderMappingFiberHomotopyIso [X.Quasicategory] (x y : X _⦋0⦌) :
    (Q).obj (cylinderMappingFiber x y) ≅ (vtx X x ⟶[H] vtx X y) :=
  letI := isIso_rightMappingSpaceToCylinderFiber x y
  (asIso ((Q).map (rightMappingSpaceToCylinderFiber x y))).symm ≪≫ rightMappingSpaceHomotopyIso x y

/-- The canonical isomorphism sends the point of an edge to the class of the edge. -/
private theorem localizedVertex_cylinderMappingFiberHomotopyIso [X.Quasicategory] {x y : X _⦋0⦌}
    (e : Edge x y) : localizedVertex ((cylinderMappingFiberVertexEquiv x y).symm e) ≫
      (cylinderMappingFiberHomotopyIso x y).hom = homotopyEnrichmentEdge e := by
  have := isIso_rightMappingSpaceToCylinderFiber x y
  unfold cylinderMappingFiberHomotopyIso
  rw [← rightMappingSpaceToCylinderFiber_vertexEquiv_symm, localizedVertex_naturality,
    ← localizedVertex_rightMappingSpaceHomotopyIso e]
  simp

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

/-- *The adjunction map of mapping spaces.* In the homotopy category of spaces the map `d` is the
map `Map(f(x), y) ⟶ Map(g(f(x)), g(y))` given by `g`, followed by the composition with the unit
`x ⟶ g(f(x))`. -/
@[expose] def IsAdjunctionComparison (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌)
    (y : D _⦋0⦌) (d : cylinderMappingFiber (f.app (op ⦋0⦌) x) y ⟶
      cylinderMappingFiber x (g.app (op ⦋0⦌) y)) : Prop :=
  (Q).map d = (cylinderMappingFiberHomotopyIso _ _).hom ≫ η.geometricHomMap x y ≫
    (cylinderMappingFiberHomotopyIso _ _).inv

theorem IsAdjunctionComparison.homotopy {η : AdjunctionUnitTransformation f g} {x : C _⦋0⦌}
    {y : D _⦋0⦌} {d d' : cylinderMappingFiber (f.app (op ⦋0⦌) x) y ⟶
      cylinderMappingFiber x (g.app (op ⦋0⦌) y)}
    (h : IsAdjunctionComparison η x y d) (h' : IsAdjunctionComparison η x y d') :
    Nonempty (SSet.Homotopy d d') := by
  have := cylinderMappingFiber_kanComplex x (g.app (op ⦋0⦌) y)
  exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 (h.trans h'.symm)

/-- **The mapping space equivalence of an adjunction on points.** Let `η` be the unit of an
adjunction `f ⊣ g`. There is an equivalence `Map(f(x), y) ≃ Map(x, g(y))` which sends an arrow
`a : f(x) ⟶ y` to the composite of `η(x) : x ⟶ g(f(x))` and `g(a)`, up to homotopy. -/
theorem AdjunctionUnitTransformation.exists_mappingSpace_equivalence_homMk
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    ∃ d : cylinderMappingFiber (f.app (op ⦋0⦌) x) y ⟶ cylinderMappingFiber x (g.app (op ⦋0⦌) y),
      categoricalEquivalences d ∧ (∀ a : Edge (f.app (op ⦋0⦌) x) y,
        homMk (cylinderMappingFiberVertexEquiv _ _
          (d.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm a))) =
            homMk (η.component x) ≫ homMk (a.map g)) ∧ IsAdjunctionComparison η x y d := by
  have := cylinderMappingFiber_kanComplex (f.app (op ⦋0⦌) x) y
  have := cylinderMappingFiber_kanComplex x (g.app (op ⦋0⦌) y)
  have := η.isIso_geometricHomMap hη x y
  let i := cylinderMappingFiberHomotopyIso (f.app (op ⦋0⦌) x) y
  let j := cylinderMappingFiberHomotopyIso x (g.app (op ⦋0⦌) y)
  have hi (e) : _ ≫ i.hom = _ := localizedVertex_cylinderMappingFiberHomotopyIso e
  have hj (e) : _ ≫ j.hom = _ := localizedVertex_cylinderMappingFiberHomotopyIso e
  obtain ⟨d, hd, hdi⟩ := exists_equivalence_of_iso (i ≪≫ asIso (η.geometricHomMap x y) ≪≫ j.symm)
  refine ⟨d, hd, fun a ↦ ?_, hdi⟩
  obtain ⟨b, hb⟩ := exists_edge_of_homotopyCategory_hom (homMk (η.component x) ≫ homMk (a.map g))
  let b : Edge x (g.app (op ⦋0⦌) y) := b
  have hb : homMk b = homMk (η.component x) ≫ homMk (a.map g) := hb
  rw [← hb]
  obtain ⟨c, hc⟩ := (cylinderMappingFiberVertexEquiv x (g.app (op ⦋0⦌) y)).symm.surjective
    (d.app (op ⦋0⦌) ((cylinderMappingFiberVertexEquiv _ _).symm a))
  rw [← hc, Equiv.apply_symm_apply]
  refine (homMk_eq_iff_cylinderMappingFiber_component_eq c b).2
    (component_eq_of_localizedVertex_eq ((cancel_mono j.hom).1 ?_))
  rw [hc, localizedVertex_naturality, hdi, hj]
  simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [← Category.assoc, hi]
  have h := homTo_comp_geometricHomMap η x y (homMk a)
  rw [mapHomotopyCategory_map_homMk, ← hb, homEnrichedEquiv_homMk, homEnrichedEquiv_homMk] at h
  exact h

end

end HigherToposTheory
