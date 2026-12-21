module

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter6.SpacesSubobjectClassifier

/-!
# Examples for monomorphisms of spaces

The characterization of monomorphisms of `spaces` by unions of path components
(`isMonomorphism_spacesEdge_iff_exists_discreteFiber`) is used in both directions.

* The identity of any Kan complex is a monomorphism: label every simplex `true`, so that the
  union of components is everything.
* The map from the two-point discrete space to the point is not a monomorphism. A union of
  components of the point has at most one vertex, while a simplicial homotopy equivalence
  induces a bijection on path components and the two-point space has two of them.

Another example computes a union of components cut out by a label that is not the identity:
on the discrete space on `Fin 3`, the label "is zero" cuts out exactly the vertex `0`.

Finally, the size hypothesis of `exists_isInfinityLimit_spaces` holds for a finite shape in
`SSet.{u + 1}`: every diagram on `Δ[1]` in `spaces.{u}` has a limit.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SpacesSubobjectClassifier

/-- The identity of a Kan complex is a monomorphism of `spaces`: it is the inclusion of the
union of all components. -/
example {Y : SSet.{u}} [Y.KanComplex] : IsMonomorphism (spacesEdge (𝟙 Y)) := by
  rw [isMonomorphism_spacesEdge_iff_exists_discreteFiber]
  let χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).from Y ≫ discreteKanPoint ⟨true⟩
  let g : Y ⟶ discreteFiber χ ⟨true⟩ := Subcomplex.lift (𝟙 Y) (by rintro d _ ⟨σ, rfl⟩; rfl)
  have hg : g ≫ (discreteFiber χ ⟨true⟩).ι = 𝟙 Y := Subcomplex.lift_ι _ _
  have : IsIso g := ⟨(discreteFiber χ ⟨true⟩).ι, hg,
    (cancel_mono (discreteFiber χ ⟨true⟩).ι).1 (by rw [Category.assoc, hg]; rfl)⟩
  exact ⟨χ, g, hg, hasSimplicialHomotopyInverse_of_isIso g⟩

/-- The map from the two-point discrete space to the point. -/
abbrev foldMap : (discreteKan (ULift.{u} Bool)).obj ⟶ onePointSpace.{u}.obj :=
  (Functor.isTerminalConst _ Types.isTerminalPUnit).from _

/-- The map from the two-point discrete space to the point is not a monomorphism of `spaces`. -/
example : ¬ IsMonomorphism (spacesEdge foldMap.{u}) := by
  rw [isMonomorphism_spacesEdge_iff_exists_discreteFiber]
  rintro ⟨χ, g, -, hg⟩
  have hw : simplicialGeometricWeakEquivalences g :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg)
  have hinj : Function.Injective (mapπ₀ g) :=
    ((isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components g hw)).1
  have h : π₀.mk (X := (discreteKan (ULift.{u} Bool)).obj) (⟨true⟩ : ULift.{u} Bool) =
      π₀.mk (⟨false⟩ : ULift.{u} Bool) := by
    apply hinj
    rw [mapπ₀_mk, mapπ₀_mk]
    congr 1
    exact Subtype.ext rfl
  have h' := congrArg (π₀.lift (X := (discreteKan (ULift.{u} Bool)).obj) (fun b ↦ b)
    (fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq)) h
  simp at h'

/-- The label "is zero" on the discrete space on `Fin 3`. -/
abbrev isZeroLabel : (discreteKan (ULift.{u} (Fin 3))).obj ⟶ (discreteKan (ULift.{u} Bool)).obj :=
  (SimplicialObject.const (Type u)).map (↾fun j : ULift.{u} (Fin 3) ↦ ⟨decide (j.down = 0)⟩)

/-- On the discrete space on `Fin 3`, the label "is zero" cuts out exactly the vertex `0`. -/
example (i : ULift.{u} (Fin 3)) :
    (i : (discreteKan (ULift.{u} (Fin 3))).obj _⦋0⦌) ∈
      (discreteFiber isZeroLabel.{u} ⟨true⟩).obj (Opposite.op ⦋0⦌) ↔ i.down = 0 := by
  rw [mem_discreteFiber_iff]
  change (⟨decide (i.down = 0)⟩ : ULift.{u} Bool) = ⟨true⟩ ↔ _
  simp

/-- Every diagram on `Δ[1]` in `spaces` has a limit: the simplices of `Δ[1]` form finite, hence
`u`-small, types. -/
example (p : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) : ∃ c, IsInfinityLimit p c :=
  haveI : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := fun _ ↦ inferInstance
  exists_isInfinityLimit_spaces p

end HigherToposTheory.Examples.SpacesSubobjectClassifier
