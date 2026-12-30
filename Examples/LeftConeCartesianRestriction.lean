module

import HigherToposTheory.Chapter3.LeftConeCartesianRestriction
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter3.RelativeNerveStraighteningEquivalence
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-! HTT Proposition 3.3.4.2, (2) ⇔ (3), decided on a moving Cartesian fibration, and the
final-fiber base change of marked anodyne maps on a generator whose initial
vertex lies over `0`.

The moving family is the inclusion of the cone point into `(Δ⁰)◁ ≅ Δ¹`. It is a right
fibration, hence a Cartesian fibration. Its fiber over the cone point is a point and its
fiber over the base vertex is empty, so the classified diagram is not constant. Condition
(3) fails, because the empty simplicial set is not weakly equivalent to a point, and the
theorem then decides that condition (2) fails as well. -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace LeftConeCartesianRestrictionExamples

noncomputable section

/-- The unique map to the point. -/
abbrev toPt (L : SSet.{0}) : L ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

/-- The comparison `(Δ⁰)◁ ≅ Δ¹`. -/
abbrev coneIso : simplicialLeftCone (Δ[0] : SSet.{0}) ≅ Δ[1] := prefixPointJoinStdIso 0

/-- The inclusion of the cone point into `(Δ⁰)◁`. -/
abbrev conePt : (Δ[0] : SSet.{0}) ⟶ simplicialLeftCone Δ[0] := simplicialLeftConePoint.app Δ[0]

theorem conePt_comp_coneIso : conePt ≫ coneIso.hom = stdSimplex.δ (1 : Fin 2) := by
  refine (prefixPointJoinStdIso_point 0).trans (congrArg stdSimplex.map ?_)
  apply SimplexCategory.Hom.ext_zero_left
  rfl

theorem conePt_ne_base : conePt ≠ simplicialLeftConeDiagram.app (Δ[0] : SSet.{0}) := by
  intro h
  have h1 : simplicialLeftConeDiagram.app (Δ[0] : SSet.{0}) ≫ coneIso.hom =
      stdSimplex.δ (1 : Fin 2) := h ▸ conePt_comp_coneIso
  have h2 : simplicialLeftConeDiagram.app (Δ[0] : SSet.{0}) ≫ coneIso.hom =
      stdSimplex.δ (0 : Fin 2) := prefixPointJoinStdIso_base 0
  rw [h2] at h1
  have h3 := congrArg (fun f ↦ (SimplexCategory.Hom.toOrderHom f) 0)
    (stdSimplex.{0}.map_injective h1)
  simp [SimplexCategory.δ] at h3

/-- The cone point inclusion is a Cartesian fibration: it is the base change of the
right fibration `{0} ⊆ Δ¹` along `(Δ⁰)◁ ≅ Δ¹`. -/
theorem isCartesianFibration_conePt : IsCartesianFibration conePt :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, conePt_comp_coneIso]⟩ :
      IsPullback (𝟙 _) conePt (stdSimplex.δ (1 : Fin 2)) coneIso.hom)
    ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
      ((isRightFibration_iff_rightFibrations _).2 rightFibrations_initialEndpoint)).1

/-- If every simplex of `Y` lies over the cone point after collapsing `L` to a point,
then the part of `Y` over `L ⊆ L◁` has no vertices. -/
theorem isEmpty_pullback_base {L Y : SSet.{0}} (r : Y ⟶ simplicialLeftCone L)
    (hr : r ≫ simplicialLeftConeFunctor.map (toPt L) = toPt Y ≫ conePt) :
    IsEmpty ((pullback r (simplicialLeftConeDiagram.app L)) _⦋0⦌) := by
  refine ⟨fun z ↦ conePt_ne_base ?_⟩
  let z' := SSet.yonedaEquiv.symm z
  have hn := simplicialLeftConeDiagram.naturality (toPt L)
  simp only [Functor.id_map] at hn
  have key : (z' ≫ pullback.fst r _ ≫ toPt Y) ≫ conePt =
      (z' ≫ pullback.snd r _ ≫ toPt L) ≫ simplicialLeftConeDiagram.app (Δ[0] : SSet.{0}) := by
    simp only [Category.assoc, ← hr, pullback.condition_assoc, ← hn]
  rwa [stdSimplex.isTerminalObj₀.hom_ext (z' ≫ _ ≫ toPt Y) (𝟙 _),
    stdSimplex.isTerminalObj₀.hom_ext (z' ≫ _ ≫ toPt L) (𝟙 _), Category.id_comp,
    Category.id_comp] at key

/-- A marked map from a simplicial set without vertices to one with a vertex is not a
Cartesian equivalence over the point: it is not even a weak homotopy equivalence. -/
theorem not_absoluteCartesianEquivalences_of_isEmpty {X Y : MarkedSSet.{0}} (f : X ⟶ Y)
    (hX : IsEmpty (X.obj _⦋0⦌)) (y : Y.obj _⦋0⦌) : ¬ absoluteCartesianEquivalences f := by
  intro hf
  have : IsIso (π₀Functor.map f.hom) := simplicialGeometricWeakEquivalences_invertedBy_components _
    (RelativeNerve.simplicialGeometricWeakEquivalences_of_absoluteCartesianEquivalences f hf)
  obtain ⟨x, -⟩ := π₀.mk_surjective ((inv (π₀Functor.map f.hom)) (π₀.mk y))
  exact hX.false x

/-- Condition (3) of HTT Proposition 3.3.4.2 fails for the cone point inclusion. -/
theorem not_absoluteCartesianEquivalences_conePt :
    ¬ absoluteCartesianEquivalences
        (naturalBaseChangeMap (IsPullback.of_hasPullback conePt (simplicialLeftConeDiagram.app _))
          isCartesianFibration_conePt) :=
  not_absoluteCartesianEquivalences_of_isEmpty _
    (isEmpty_pullback_base conePt (by
      rw [stdSimplex.isTerminalObj₀.hom_ext (toPt Δ[0]) (𝟙 _), CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp]))
    (SSet.yonedaEquiv (𝟙 _))

/-- **HTT Proposition 3.3.4.2, (2) ⇔ (3), decided.** For the cone point inclusion
`Δ⁰ ⟶ (Δ⁰)◁`, whose fibers are a point over the cone point and empty over the base, the
inclusion `X♮ ⊆ X̄♮` is not a Cartesian equivalence over `(Δ⁰)◁`. -/
theorem not_isCartesianEquivalence_leftConeRestrictionInclusion_conePt :
    ¬ IsCartesianEquivalence (leftConeRestrictionInclusion conePt isCartesianFibration_conePt) :=
  fun h ↦ not_absoluteCartesianEquivalences_conePt
    ((isCartesianEquivalence_leftConeRestrictionInclusion_iff _ _).1 h)

private theorem finalVertexSquare :
    IsPullback (stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}))
      (𝟙 (Δ[1] : SSet.{0})) (stdSimplex.δ (0 : Fin 2)) := by
  have : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) := by rw [this]; infer_instance
  exact IsPullback.of_vert_isIso ⟨by
    rw [Category.comp_id, show stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]⟩

/-- The final-edge horn generator over `Δ²`, mapped to `Δ¹` by the degeneracy
sending `0, 1 ↦ 0` and `2 ↦ 1`. Only its last vertex lies over `1`. -/
private abbrev b : stdSimplexFinalEdgeMarked.{0} 1 ⟶ sharp.obj Δ[1] :=
  (sharpHomEquiv _ _).symm (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

example : markedAnodyne ((baseChangeTotal (sharp.map (stdSimplex.δ (0 : Fin 2)))).map
    (Over.homMk (lastHornInclusion 1) : Over.mk (lastHornInclusion 1 ≫ b) ⟶ Over.mk b)) :=
  overTest_markedAnodyne_of_isPullback_final finalVertexSquare (markedAnodyne_lastHornInclusion 1) b

end

end LeftConeCartesianRestrictionExamples
