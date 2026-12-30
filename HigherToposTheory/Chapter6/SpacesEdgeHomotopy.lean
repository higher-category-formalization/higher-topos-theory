module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.TruncatedMorphisms

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.SpacesEdgeTransport

/-!
# Homotopic edges of spaces induce the same map on components

Every edge of the ∞-category `spaces` between Kan complexes `X` and `Y` is `spacesEdge f` for a
unique map `f : X ⟶ Y` (`spacesEdge_bijective`). This file shows that the class of
`spacesEdge f` in the homotopy category of `spaces` determines the map `f` induces on path
components (`mapπ₀_eq_of_homMk_spacesEdge_eq`), via `Chapter1/SpacesComponents`
(`mapπ₀_spacesHom_eq_of_homMk_eq`) and `Chapter5/SpacesEdgeTransport`
(`spacesEdge_eq_spacesEdgeOfHom`).

The module also records that an edge of `spaces` is an equivalence exactly when its map is a
simplicial homotopy equivalence (`isEquivalenceEdge_spacesEdge_iff`), the case `k = -2` of
Remark 5.5.6.9.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **Homotopic edges of spaces induce the same map on components.** If two maps of Kan
complexes give the same morphism of the homotopy category of `spaces`, they induce the same map
on path components. -/
theorem mapπ₀_eq_of_homMk_spacesEdge_eq {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f f' : X ⟶ Y}
    (h : HomotopyCategory.homMk (spacesEdge f) = HomotopyCategory.homMk (spacesEdge f')) :
    mapπ₀ f = mapπ₀ f' := by
  have hπ := mapπ₀_spacesHom_eq_of_homMk_eq h
  have hhom (k : X ⟶ Y) : (spacesHom (spacesEdge k)).hom = k :=
    congrArg (fun φ : KanCat.of X ⟶ KanCat.of Y ↦ φ.hom)
      ((congrArg spacesHom (spacesEdge_eq_spacesEdgeOfHom k)).trans (spacesHom_spacesEdgeOfHom _))
  rwa [hhom f, hhom f'] at hπ

/-- `IsIso` of the class of an edge depends only on its underlying simplex. -/
private theorem isIso_homMk_mk'_iff {C : SSet.{u}} {a b : C _⦋0⦌} (e : SSet.Edge a b) :
    IsIso (HomotopyCategory.homMk (Edge.mk' e.edge)) ↔ IsIso (HomotopyCategory.homMk e) := by
  obtain ⟨edge, rfl, rfl⟩ := e
  rfl

/-- **Equivalences of spaces are homotopy equivalences.** The edge of `spaces` given by a map of
Kan complexes is an equivalence exactly when the map is a simplicial homotopy equivalence. This
is the case `k = -2` of Remark 5.5.6.9 (`isTruncatedMorphism_spacesEdge_iff`), with
Example 5.5.6.13 (`isTruncatedMorphism_neg_two_iff_isIso`). -/
theorem isEquivalenceEdge_spacesEdge_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (g : X ⟶ Y) :
    IsEquivalenceEdge (yonedaEquiv.symm (spacesEdge g).edge) ↔
      HasSimplicialHomotopyInverse g := by
  rw [IsEquivalenceEdge, Equiv.apply_symm_apply, isIso_homMk_mk'_iff,
    ← isTruncatedMorphism_neg_two_iff_isIso, isTruncatedMorphism_spacesEdge_iff,
    isTruncatedKanMap_neg_two_iff]

end

end HigherToposTheory
