module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Colimits of spaces and native left fibrations

In [HTT §1.2.15–16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=68),
the category of spaces is the nerve of the Kan complexes in the chosen
working universe. In [Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237)
that universe contains the indexing simplicial set, as also used in the
proof's reduction to a small cofinal ordinary category.

For `K` and `E` in `SSet.{u}`, the Kan complexes may be taken in
`SSet.{max u v}` for any `v`. In particular, `v = u` gives the
working universe of `K` and `E`. The nerve `spaces.{max u v}` lives
one universe higher. In that presentation the cone is the right cone on
the degreewise lift of `K`, canonically isomorphic to the lift of the
original right cone. The lifted projection uses this isomorphism.

The classification hypothesis compares that projection to the pullback of
the pointed-spaces projection along the given cone, as in HTT 3.3.2.7–8.
The comparison from the lifted fibration to the classifier is a Book
`LeftFibrationCovariantZigzag`. Each arrow is tested on the relative
left-cone pushout of Definition 2.1.4.5, or equivalently on the actual
vertex pullback maps by `covariantHEquivalences_iff_geometric_vertexFibres`.
The zigzag permits arrows in either direction.

In this representation, `isColimitDiagram_iff_isHInitial` identifies
the Book colimit judgment with the printed one. The covariant counit has
underlying map the original first pullback projection, giving the two
inclusion tests of the printed proposition in the universe of `K` and `E`.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- Lift the given projection and identify its base with the right cone
on the lifted indexing simplicial set. -/
@[expose] noncomputable def uliftRightConeProjection {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) :
    (SSet.uliftFunctor.{v, u}).obj E ⟶
      simplicialRightCone ((SSet.uliftFunctor.{v, u}).obj K) :=
  (SSet.uliftFunctor.{v, u}).map p ≫ (uliftJoinStdIso.{u, v} K ⦋0⦌).hom

set_option backward.isDefEq.respectTransparency false in
/-- The universe lift of a left fibration over a right cone is a left
fibration over the right cone on the lifted shape. -/
theorem leftFibrations_uliftRightConeProjection {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p) :
    leftFibrations (uliftRightConeProjection.{u, v} p) := by
  change leftFibrations ((SSet.uliftFunctor.{v, u}).map p ≫ (uliftJoinStdIso.{u, v} K ⦋0⦌).hom)
  refine leftFibrations.comp_mem _ _ ?_ (leftFibrations.of_isIso _)
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations ((SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map p))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_uliftRightConeBaseInclusion_iff {K E : SSet.{u}}
    (p : E ⟶ simplicialRightCone K) :
    simplicialGeometricWeakEquivalences
      (pullback.fst (uliftRightConeProjection.{u, v} p)
        (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K))) ↔
    simplicialGeometricWeakEquivalences (pullback.fst p (simplicialRightConeDiagram.app K)) := by
  let L := SSet.uliftFunctor.{v, u}
  let i := simplicialRightConeDiagram.app K
  let e := uliftJoinStdIso.{u, v} K ⦋0⦌
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor
    infer_instance
  have square : IsPullback (L.map (pullback.fst p i)) (L.map (pullback.snd p i))
      (uliftRightConeProjection.{u, v} p) (simplicialRightConeDiagram.app (L.obj K)) := by
    apply ((IsPullback.of_hasPullback p i).map L).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) e
    · simp
    · simp
    · simp only [Iso.refl_hom, Category.id_comp]
      rfl
    · simp only [Iso.refl_hom, Category.id_comp]
      exact uliftJoinStdIso_inl.{u, v} K ⦋0⦌
  rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso square.isoPullback.hom,
    square.isoPullback_hom_fst]
  exact simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

/-- HTT Proposition 3.3.4.5 in a working universe containing the shape and
total space. The diagram is a cone in `spaces.{max u v}` on the lifted
shape. The given projection is classified there by the zigzag to the
canonical pointed-spaces pullback. Both inclusion tests use the original
projection and the original right cone. -/
theorem classifiedLeftFibrationColimitConditions_native_tfae {K E : SSet.{u}}
    (q : simplicialRightCone ((SSet.uliftFunctor.{max u v + 1, u}).obj K) ⟶ spaces.{max u v})
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag
      (Over.mk (uliftRightConeProjection.{u, max u v + 1} p))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    List.TFAE [
      IsColimitDiagram q,
      covariantHEquivalences (simplicialRightCone K)
        ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app (Over.mk p)),
      simplicialGeometricWeakEquivalences
        (pullback.fst p (simplicialRightConeDiagram.app K))] := by
  let : FunctorToTypes.Small.{max u v} ((SSet.uliftFunctor.{max u v + 1, u}).obj K) :=
    fun d ↦ small_of_injective (ULift.down_injective : Function.Injective
      (ULift.down : ULift.{max u v + 1} (K.obj d) → K.obj d))
  have lifted := classifiedLeftFibrationColimitConditions_tfae
    q _ (leftFibrations_uliftRightConeProjection p hp) classified
  tfae_have 1 ↔ 3 := (lifted.out 1 3).trans (geometric_uliftRightConeBaseInclusion_iff p)
  tfae_have 2 ↔ 3 := covariantHEquivalences_rightConeBaseInclusion_iff_geometric p hp
  tfae_finish

end HigherToposTheory
