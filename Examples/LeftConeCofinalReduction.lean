module

import HigherToposTheory.Chapter4.LeftConeCofinalReduction
import all Examples.LeftConeCartesianRestriction

/-! The nerve reduction in the proof of HTT Proposition 3.3.4.2, (1) ⇔ (2),
along the non-invertible left cofinal inclusion `{0} ⊆ Δ¹` of the initial
vertex, decided on a moving family over the left cone `(Δ¹)◁`.

The family is the part of `(Δ¹)◁` lying over the cone point of `(Δ⁰)◁`, that is, the base
change of the cone point inclusion `Δ⁰ ⟶ (Δ⁰)◁` along the collapse `(Δ¹)◁ ⟶ (Δ⁰)◁`. Its
fiber over the cone point is a point and its fibers over `Δ¹` are empty. Condition (3)
fails after base change to `(Δ⁰)◁`, and the reduction theorem then decides that it fails
over `(Δ¹)◁` as well. -/

open CategoryTheory Limits SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories
open LeftConeCartesianRestrictionExamples
open scoped Simplicial

namespace LeftConeCofinalReductionExamples

noncomputable section

/-- The collapse `(Δ¹)◁ ⟶ (Δ⁰)◁`. -/
private abbrev collapse : simplicialLeftCone (Δ[1] : SSet.{0}) ⟶ simplicialLeftCone Δ[0] :=
  simplicialLeftConeFunctor.map (toPt Δ[1])

/-- The base change of the cone point inclusion along the collapse. -/
private abbrev p : pullback conePt collapse ⟶ simplicialLeftCone (Δ[1] : SSet.{0}) :=
  pullback.snd conePt collapse

private theorem hp : IsCartesianFibration p :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) isCartesianFibration_conePt

private abbrev g : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ (1 : Fin 2)

/-- The base change of `p` along `g◁ : (Δ⁰)◁ ⟶ (Δ¹)◁`. -/
private abbrev p' : pullback p (simplicialLeftConeFunctor.map g) ⟶ simplicialLeftCone Δ[0] :=
  pullback.snd p (simplicialLeftConeFunctor.map g)

private theorem conePt_naturality {L L' : SSet.{0}} (f : L ⟶ L') :
    simplicialLeftConePoint.app L ≫ simplicialLeftConeFunctor.map f =
      simplicialLeftConePoint.app L' := by
  simpa using (simplicialLeftConePoint.naturality f).symm

/-- A vertex of the base-changed family over the cone point. -/
private abbrev vertex : (Δ[0] : SSet.{0}) ⟶ pullback p (simplicialLeftConeFunctor.map g) :=
  pullback.lift (pullback.lift (𝟙 _) (simplicialLeftConePoint.app _)
      (by rw [Category.id_comp, conePt_naturality]))
    (simplicialLeftConePoint.app _) (by rw [pullback.lift_snd, conePt_naturality])

private theorem p'_collapse : p' ≫ simplicialLeftConeFunctor.map (toPt Δ[0]) =
    toPt _ ≫ conePt := by
  have hg : toPt (Δ[0] : SSet.{0}) = g ≫ toPt Δ[1] := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hg, Functor.map_comp, ← Category.assoc, ← pullback.condition, Category.assoc,
    ← pullback.condition, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ pullback.fst conePt collapse) (toPt _)]

/-- Condition (3) of HTT Proposition 3.3.4.2 fails for the base change `p'` to `(Δ⁰)◁`. -/
private theorem not_three_p' :
    ¬ absoluteCartesianEquivalences
        (naturalBaseChangeMap (IsPullback.of_hasPullback p' (simplicialLeftConeDiagram.app _))
          (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hp)) :=
  not_absoluteCartesianEquivalences_of_isEmpty _ (isEmpty_pullback_base p' p'_collapse)
    (SSet.yonedaEquiv vertex)

-- By the reduction along the left cofinal inclusion `{0} ⊆ Δ¹`, condition (3) also fails
-- for `p` over `(Δ¹)◁`.
example :
    ¬ absoluteCartesianEquivalences
        (naturalBaseChangeMap (IsPullback.of_hasPullback p (simplicialLeftConeDiagram.app _)) hp) :=
  fun h ↦ not_three_p' ((absoluteCartesianEquivalences_leftConeBase_iff_of_isLeftCofinal g
    isLeftCofinal_initialEndpoint p hp (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)).1 h)

-- Every map of left cones is left cofinal.
example : IsLeftCofinal (simplicialLeftConeFunctor.map g) :=
  isLeftCofinal_simplicialLeftConeFunctor_map g

end

end LeftConeCofinalReductionExamples
