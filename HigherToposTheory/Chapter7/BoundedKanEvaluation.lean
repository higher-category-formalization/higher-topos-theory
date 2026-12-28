module

public import HigherToposTheory.Chapter7.BoundedMappingRectification
public import HigherToposTheory.Chapter5.FilteredProbeHomotopyColimit

/-!
# Finite probes in the strict model of bounded hypercover evaluation

The cofinal poset is independent of the Kan coefficient. At each coefficient,
the projectively bifibrant diagram computes the evaluated mapping colimit.
Within this diagram the finite restriction fibers use literal postcomposition
with the strict transition maps and with the ordinary colimit legs.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality

open FilteredRelativeProbes

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
variable {P : Type u} [PartialOrder P]

/-- A strict Kan model for the actual bounded hypercover mapping cone at a coefficient. -/
structure BoundedKanEvaluation (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op) (Y : KanCat.{u}) where
  diagram : P ⥤ SSet.{u}
  projectivelyCofibrant : letI := projectiveKanQuillenModelCategory P; IsCofibrant diagram
  projectivelyFibrant : letI := projectiveKanQuillenModelCategory P; IsFibrant diagram
  kanStage : ∀ j, (diagram.obj j).KanComplex
  kanColimit : (colimit diagram).KanComplex
  isColimit : IsColimitDiagram (strictKanCoconeNerve (colimit.cocone diagram) kanStage kanColimit)
  coneComparison : AreHomotopic (strictKanCoconeNerve (colimit.cocone diagram) kanStage kanColimit)
    (boundedOrdinaryMappingCone i (spaces.ofKan Y))

/-- One ordinary cofinal map works for all actual Kan coefficients. -/
theorem exists_boundedKanEvaluation (J : GrothendieckTopology C) (X : C) :
    ∃ (P : Type u) (_ : PartialOrder P) (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op),
      CategoryTheory.IsFiltered P ∧ IsCofinal i ∧ ∀ Y : KanCat.{u}, Nonempty (BoundedKanEvaluation i Y) := by
  obtain ⟨P, hP, i, hFilt, hi⟩ := exists_boundedOrdinaryCofinal J X
  let := hFilt
  refine ⟨P, hP, i, hFilt, hi, fun Y ↦ ?_⟩
  obtain ⟨G, hC, hF, hG, hCol, hCone, hComparison⟩ :=
    exists_boundedMappingRectification hi (spaces.ofKan Y)
  exact ⟨⟨G, hC, hF, hG, hCol, hCone, hComparison⟩⟩

namespace BoundedKanEvaluation

variable {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} {Y : KanCat.{u}}
  (R : BoundedKanEvaluation i Y)

/-- Evaluation of the mapping functor is represented by the Kan ordinary colimit. -/
theorem evaluationIso :
    Nonempty (HomotopyCategory.mk (spaces.ofKan (⟨colimit R.diagram, R.kanColimit⟩ : KanCat.{u})) ≅
      HomotopyCategory.mk ((boundedMappingFunctor J X).app (op ⦋0⦌) (spaces.ofKan Y))) :=
  boundedMappingRectification_apex_iso _ R.kanStage R.kanColimit R.coneComparison

variable [CategoryTheory.IsFiltered P] {K L : SSet.{u}} [K.Finite] [L.Finite]
  (f : K ⟶ L) {j : P} (b : K ⟶ R.diagram.obj j)

/-- The actual finite restriction fibers in the strict model compute their
projective homotopy colimit with the boundary induced by the ordinary colimit leg. -/
theorem fixedProbeHomotopyColimit :
    IsProjectiveKanHomotopyColimit
      (coneExtension (cocone f b (colimit.cocone R.diagram))) :=
  isProjectiveKanHomotopyColimit_restrictionFiber (colimit.isColimit R.diagram) f b

/-- The classes of extensions of a fixed finite boundary are computed by the
ordinary filtered colimit of the stage classes. -/
noncomputable def fixedProbeClassesIso :
    colimit (classDiagram f b) ≅ Classes f (b ≫ colimit.ι R.diagram j) :=
  classesColimitIso f b (colimit.isColimit R.diagram)

/-- Readback of a class using the literal map from its stage to the Kan colimit. -/
theorem fixedProbeClassesIso_stage (k : Under j)
    (a : {a : L ⟶ R.diagram.obj k.right // f ≫ a = b ≫ R.diagram.map k.hom}) :
    (R.fixedProbeClassesIso f b).hom (colimit.ι (classDiagram f b) k (stageClass f b k a)) =
      classOf f (b ≫ colimit.ι R.diagram j) ⟨a.val ≫ colimit.ι R.diagram k.right, by
        rw [← Category.assoc, a.property, Category.assoc, colimit.w]⟩ := by
  have h := ConcreteCategory.congr_hom
    (classesColimitIso_leg f b (colimit.isColimit R.diagram) k) (stageClass f b k a)
  exact h.trans (classCocone_stageClass f b k a)

end BoundedKanEvaluation

end HigherToposTheory.HypercoverInitiality
