module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointGlue
import all HigherToposTheory.Chapter6.OriginalHemisphereFatDescent

/-!
# Descent for the transported hemisphere cone

HTT Remark 6.5.1.5, p. 660. The actual transported pair gives a
trivial Kan fibration on restricting double cones to the joint diagram.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory
open BifibrantSliceMappingComparison BifibrantSliceNerve KanSliceBaseChange SplitUniverseQuillen

variable {Z : SSet.{u}} (i : ℕ) {D : SSet.{u+1}} [D.Quasicategory] (J : nerve Z ⟶ D)

/-- Remove the fiber identification and descend along the original chart. -/
theorem jointRestriction_trivial (hJ : categoricalEquivalences J)
    {x y : D _⦋0⦌} (e : Edge x y) (v : (Δ[0] : SSet.{u+1}) ⟶ fatEvaluatedSource e i)
    (h : ∀ A : KanSlice Z, IsIso (toKanHomotopyCategory.map
      (jointExtensionMap e i v (chartVertex J A)))) :
    trivialKanFibrations (fatOvercategoryChange (r := jointDiagram e i)
      (jointGlue e i v) (fatJoinInr _ _) (𝟙 D) (by rw [Category.comp_id, jointGlue_base])) := by
  refine fatRestriction_descent J hJ _ _ _ (jointGlue_base e i v) fun a => ?_
  obtain ⟨A, rfl⟩ := (coherentNerveVertexEquiv (C Z)).symm.surjective a
  have ha := h A
  rw [jointExtensionMap, Functor.map_comp, isIso_comp_right_iff] at ha
  exact ha

variable {X Y : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]

include p q in
/-- All extensions, with no chart condition on the varying apex. The cone
is glued from the transported sphere and the whole last-vertex triangle. -/
theorem jointRestriction_trivial_of_retained (hJ : categoricalEquivalences J)
    {x y : D _⦋0⦌} (e : Edge x y)
    (a₀ : (boundarySlice (jointChartEdge p q J)) _⦋0⦌)
    (ha₀ : strictHemisphereLastPoint p q i J a₀)
    (a : (boundarySlice e) _⦋0⦌)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (G : fatJoin (Δ[0] : SSet.{u+1}) (Sphere i) ⊗ coherentIso ⟶ D)
    (T : (Δ[2] : SSet.{u+1}) ⊗ coherentIso ⟶ D)
    (hg : (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u+1}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u+1}) ≫
          (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T)
    (hG : transportEnd _ coherentIso.x₀ ≫ G =
      coherentFamilyCone (A := universalSource p q i) (C := midBoundaryObj q) J
        ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i+1))
          (strictSphereEnriched p q (universalSource p q i) i (fst _ (Δ[0] : SSet.{u})) rfl)))
    (hT : transportEnd _ coherentIso.x₀ ≫ T = nativeLastTriangle (jointChartEdge p q J) a₀)
    (hG' : transportEnd _ coherentIso.x₁ ≫ G =
      (fatOvercategoryHomEquiv _ _ (sphereCoordinate e i a s)).val)
    (hT' : transportEnd _ coherentIso.x₁ ≫ T = nativeLastTriangle e a)
    : trivialKanFibrations (fatOvercategoryChange (r := jointDiagram e i)
      (jointGlue e i (jointEnd e i a s)) (fatJoinInr _ _) (𝟙 D)
        (by rw [Category.comp_id, jointGlue_base])) :=
  jointRestriction_trivial i J hJ e _ fun A =>
    jointExtensionMap_isIso_of_retained p q A i J hJ e a₀ ha₀ a s G T hg hG hT hG' hT'

end

end HigherToposTheory.RelativeHomotopyBoundary
