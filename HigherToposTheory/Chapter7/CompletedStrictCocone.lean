module

public import HigherToposTheory.Chapter4.StrictKanColimitRecognition
public import HigherToposTheory.Chapter4.StrictKanHomotopyColimits
public import LeanFormalizations.Quasicategories.ExInfinityFibrant
public import LeanFormalizations.Quasicategories.ExInfinity
import LeanFormalizations.Quasicategories.KanQuillenCriterion

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.HoyoisTestSpaceNaturality

noncomputable section

universe u

variable {I : Type u} [SmallCategory I]

/-- The strict colimit cocone after applying Ex∞ to its values, apex and legs. -/
@[expose] def completedStrictCocone (U : I ⥤ SSet.{u}) : Cocone (U ⋙ exInfinity) :=
  exInfinity.mapCocone (colimit.cocone U)

/-- The original cocone legs commute with Ex∞ of the strict colimit map of any refinement. -/
@[reassoc]
theorem completedStrictCocone_naturality {U V : I ⥤ SSet.{u}} (r : U ⟶ V) (j : I) :
    (completedStrictCocone U).ι.app j ≫ exInfinity.map (colimMap r) =
      exInfinity.map (r.app j) ≫ (completedStrictCocone V).ι.app j := by
  change exInfinity.map (colimit.ι U j) ≫ exInfinity.map (colimMap r) =
    exInfinity.map (r.app j) ≫ exInfinity.map (colimit.ι V j)
  rw [← Functor.map_comp, ← Functor.map_comp, ι_colimMap]

attribute [local instance] kanQuillenModelCategory

/-- For a projectively cofibrant strict diagram, the completed original cocone
is a colimit in spaces. The diagram before completion is the projectively
cofibrant model used to test its own completed cocone. -/
theorem isColimitDiagram_completedStrictCocone (U : I ⥤ SSet.{u})
    (hU : IsProjectivelyCofibrant U) :
    IsColimitDiagram (strictKanCoconeNerve (completedStrictCocone U)
      (fun j ↦ kanComplex_exInfinity (U.obj j)) (kanComplex_exInfinity (colimit U))) := by
  let R : ProjectiveCofibrantReplacement (U ⋙ exInfinity) :=
    { diagram := U
      hom := Functor.whiskerLeft U exInfinityUnit
      cofibrant := hU
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun j ↦
        (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_of_anodyneExtensions
          (anodyneExtensions_exInfinityUnit (U.obj j))) }
  apply (isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition _ _ _).2
  apply (isHomotopyColimit_kanQuillen_iff _ R (colimit.isColimit U)).2
  have h :
      (colimit.isColimit U).desc ((Cocone.precompose R.hom).obj (completedStrictCocone U)) =
        exInfinityUnit.app (colimit U) := by
    apply colimit.hom_ext
    intro j
    exact ((colimit.isColimit U).fac ((Cocone.precompose R.hom).obj
      (completedStrictCocone U)) j).trans (exInfinityUnit.naturality (colimit.ι U j)).symm
  rw [h]
  exact simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (anodyneExtensions_exInfinityUnit (colimit U))

end

end HigherToposTheory.HoyoisTestSpaceNaturality
