module

public import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.FilteredColimitKanReplacement
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Filtered colimits of geometric weak equivalences

An ordinary filtered colimit preserves pointwise geometric weak equivalences
of simplicial sets. The filtered-colimit-preserving Kan replacement compares
the actual colimit map with one between filtered colimits of Kan complexes.
No compatible homotopy inverses are chosen at the stages.

This supplies a strict diagram input to the filtered colimit argument of
[HTT Proposition 5.3.3.3(1), printed pp. 394–395](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
-/

public section

open CategoryTheory Limits LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

variable {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]

local notation "R" => filteredColimitKanReplacement
local notation "η" => filteredColimitKanReplacementUnit
local notation "L" => toKanHomotopyCategory

private theorem isIso_localized_replacementUnit (X : SSet.{u}) : IsIso ((L).map ((η).app X)) :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_filteredColimitKanReplacementUnit X))

private def replacementUnitOn (D : J ⥤ SSet.{u}) : D ⟶ D ⋙ R where
  app j := (η).app (D.obj j)
  naturality _ _ f := (η).naturality (D.map f)

private theorem isIso_localized_colimMap_replacementUnit (D : J ⥤ SSet.{u}) :
    IsIso ((L).map (colimMap (replacementUnitOn D))) := by
  let := preservesColimitsOfShape_filteredColimitKanReplacement (J := J)
  have h : colimMap (replacementUnitOn D) =
      (η).app (colimit D) ≫ (preservesColimitIso R D).hom := by
    apply colimit.hom_ext
    intro j
    rw [ι_colimMap]
    change (η).app (D.obj j) ≫ colimit.ι (D ⋙ R) j =
      colimit.ι D j ≫ (η).app (colimit D) ≫ (preservesColimitIso R D).hom
    have hn : colimit.ι D j ≫ (η).app (colimit D) =
        (η).app (D.obj j) ≫ (R).map (colimit.ι D j) := (η).naturality _
    rw [← Category.assoc, hn, Category.assoc, ι_preservesColimitIso_hom]
  rw [h, Functor.map_comp]
  let := isIso_localized_replacementUnit (colimit D)
  infer_instance

/-- The actual colimit map of a pointwise geometric weak equivalence of ordinary
filtered diagrams is a geometric weak equivalence. The stages can be arbitrary
simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_colimMap_of_isFiltered
    {D E : J ⥤ SSet.{u}} (p : D ⟶ E)
    (hp : ∀ j, simplicialGeometricWeakEquivalences (p.app j)) :
    simplicialGeometricWeakEquivalences (colimMap p) := by
  let pR := Functor.whiskerRight p R
  have hstage (j : J) : HasSimplicialHomotopyInverse (pR.app j) := by
    change HasSimplicialHomotopyInverse ((R).map (p.app j))
    let := kanComplex_filteredColimitKanReplacement (D.obj j)
    let := kanComplex_filteredColimitKanReplacement (E.obj j)
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan ((R).map (p.app j))).1
    let := isIso_localized_replacementUnit (D.obj j)
    let := isIso_localized_replacementUnit (E.obj j)
    let : IsIso ((L).map (p.app j)) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences (p.app j) (hp j)
    have hn : p.app j ≫ (η).app (E.obj j) =
        (η).app (D.obj j) ≫ (R).map (p.app j) := (η).naturality _
    have hh : IsIso ((L).map ((η).app (D.obj j)) ≫ (L).map ((R).map (p.app j))) := by
      rw [← Functor.map_comp, ← hn, Functor.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left ((L).map ((η).app (D.obj j))) ((L).map ((R).map (p.app j)))
  have hR : IsIso ((L).map (colimMap pR)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_colimMap_of_filtered pR
          (fun j ↦ kanComplex_filteredColimitKanReplacement (D.obj j))
          (fun j ↦ kanComplex_filteredColimitKanReplacement (E.obj j)) hstage))
  have hs : p ≫ replacementUnitOn E = replacementUnitOn D ≫ pR := by
    apply NatTrans.ext
    funext j
    exact (η).naturality (p.app j)
  have hSquare : colimMap p ≫ colimMap (replacementUnitOn E) =
      colimMap (replacementUnitOn D) ≫ colimMap pR := by
    change colim.map p ≫ colim.map _ = colim.map _ ≫ colim.map _
    rw [← Functor.map_comp, ← Functor.map_comp, hs]
  have hD := isIso_localized_colimMap_replacementUnit D
  have hE := isIso_localized_colimMap_replacementUnit E
  have hcomp : IsIso ((L).map (colimMap p) ≫ (L).map (colimMap (replacementUnitOn E))) := by
    rw [← Functor.map_comp, hSquare, Functor.map_comp]
    infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (IsIso.of_isIso_comp_right _ ((L).map (colimMap (replacementUnitOn E))))

end

end HigherToposTheory
