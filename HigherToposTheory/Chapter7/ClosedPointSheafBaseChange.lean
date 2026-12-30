module

public import HigherToposTheory.Chapter7.PointFiberSheafCounit
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms

import all HigherToposTheory.Chapter7.PointFiberSheafCounit

import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import all HigherToposTheory.Chapter7.CellLikePullback.RTopSquareCriterion
import all HigherToposTheory.Chapter7.ProperBaseChangeGeneral

/-!
# Proper base change at closed points of non-Hausdorff spaces

A pullback along a closed subspace is the corresponding pullback of closed
subtopoi. Thus geometric properness gives the Beck–Chevalley isomorphism for
the literal point-fiber square even when the space upstairs is non-Hausdorff.
This is the closed-point step of the proof of
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=803).
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet TopologicalSpace Topology
open HigherToposTheory.CellLikePullback
open HigherToposTheory.ClosedComplementSubtopos
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.ClosedSubtoposLocalization
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ProperBaseChangeGeneral
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The actual sheaf square for a pullback along a closed subspace is left adjointable
when the original geometric morphism is proper. The source of the original map
need not be Hausdorff. -/
theorem isLeftAdjointableSquare_sheafDirectImage_of_closedEmbedding
    {X X' Y Y' : Type (u + 1)}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    [Small.{u} X] [Small.{u} X'] [Small.{u} Y] [Small.{u} Y']
    {p : C(X, Y)} {i : C(X', X)} {j : C(Y', Y)} {r : C(X', Y')}
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p))
    (hj : IsClosedEmbedding j) (hi : IsInducing i) (hRange : Set.range i = p ⁻¹' Set.range j)
    (hComm : ∀ x, p (i x) = j (r x)) :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square spaces.{u} hComm)) := by
  let P := sheafGeometricMorphism.{u} p
  let I := sheafGeometricMorphism.{u} i
  let J := sheafGeometricMorphism.{u} j
  let R := sheafGeometricMorphism.{u} r
  let U : Opens Y := ⟨(Set.range j)ᶜ, hj.isClosed_range.isOpen_compl⟩
  let v := openSubterminal.{u} U
  let w := P.inverseImage.app (op ⦋0⦌) v
  have hEq : closedSubtopos _ w = closedSubtopos _ (openSubterminal (U.comap p)) :=
    closedSubtopos_sheafPullback_openSubterminal p U
  obtain ⟨eY, heY, heYcomp⟩ :=
    exists_closedSubtopos_equiv_of_isInducing j U hj.isInducing (compl_compl _).symm
  obtain ⟨eX, heX, heXcomp⟩ :=
    exists_closedSubtopos_equiv_of_eq I.sourceTopos P.sourceTopos hEq
      (exists_closedSubtopos_equiv_of_isInducing i (U.comap p) hi (by
        change Set.range i = (p ⁻¹' (Set.range j)ᶜ)ᶜ
        rw [Set.preimage_compl, compl_compl, hRange]))
  obtain ⟨iL, hiL, hiLex⟩ := isGeometricMorphism_closedSubtopos_ι P.sourceTopos w
  obtain ⟨jL, hjL, hjLex⟩ := isGeometricMorphism_closedSubtopos_ι P.targetTopos v
  obtain ⟨rL, hrL, hrLex⟩ := isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos P.targetTopos) P.adjunction P.leftExact v
  let I' : GeometricMorphism.{u, u + 1} (closedSubtopos _ w : SSet.{u + 1}) _ :=
    ⟨eX.targetTopos, P.sourceTopos, _, iL, hiL, hiLex⟩
  let J' : GeometricMorphism.{u, u + 1} (closedSubtopos _ v : SSet.{u + 1}) _ :=
    ⟨eY.targetTopos, P.targetTopos, _, jL, hjL, hjLex⟩
  let R' : GeometricMorphism.{u, u + 1} (closedSubtopos _ w : SSet.{u + 1})
      (closedSubtopos _ v : SSet.{u + 1}) :=
    ⟨I'.sourceTopos, J'.sourceTopos, _, rL, hrL, hrLex⟩
  have hClosed : R'.pushforward ≫ J'.pushforward = I'.pushforward ≫ P.pushforward :=
    closedSubtoposDirectImage_ι P.adjunction v
  have hEquiv : R.pushforward ≫ eY.pushforward = eX.pushforward ≫ R'.pushforward := by
    apply (cancel_mono J'.pushforward).1
    rw [Category.assoc, Category.assoc, hClosed, ← Category.assoc eX.pushforward]
    change sheafDirectImage r spaces.{u} ≫ (eY.pushforward ≫ _) =
      (eX.pushforward ≫ _) ≫ sheafDirectImage p spaces.{u}
    rw [heYcomp, heXcomp]
    exact (sheafDirectImage_square spaces.{u} hComm).symm
  have hEquivPB :=
    isPullbackSquare_rTopSquare_of_isEquivalence_vertical R eX eY R' hEquiv heX heY
  have hClosedPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of R'.sourceTopos) (B := RTopStrict.of R'.targetTopos)
      (C := RTopStrict.of P.sourceTopos) (D := RTopStrict.of P.targetTopos)
      (isGeometricMorphism_of_geometricMorphism R') (isGeometricMorphism_of_geometricMorphism I')
      (isGeometricMorphism_of_geometricMorphism J') (isGeometricMorphism_of_geometricMorphism P)
      hClosed) := by
    obtain ⟨hTop, hBot, hLeft, hRight⟩ := rTopSquare_edges R' I' J' P hClosed
    exact isPullbackSquare_of_closedSubtopos_sides P v rfl rfl hTop hBot hLeft hRight
  let wComm : I.pushforward ≫ P.pushforward = R.pushforward ≫ J.pushforward :=
    sheafDirectImage_square spaces.{u} hComm
  have hPasted := isPullbackSquare_rTopSquare_of_vert_paste
    (isGeometricMorphism_of_geometricMorphism R)
    (isGeometricMorphism_of_geometricMorphism R')
    (isGeometricMorphism_of_geometricMorphism P)
    (isGeometricMorphism_of_geometricMorphism eX)
    (isGeometricMorphism_of_geometricMorphism I')
    (isGeometricMorphism_of_geometricMorphism eY)
    (isGeometricMorphism_of_geometricMorphism J') hEquiv hClosed hEquivPB hClosedPB
  have hPB : IsPullbackSquare (rTopSquare
      (A := RTopStrict.of I.sourceTopos) (B := RTopStrict.of I.targetTopos)
      (C := RTopStrict.of R.targetTopos) (D := RTopStrict.of P.targetTopos)
      (isGeometricMorphism_of_geometricMorphism I) (isGeometricMorphism_of_geometricMorphism R)
      (isGeometricMorphism_of_geometricMorphism P) (isGeometricMorphism_of_geometricMorphism J)
      wComm) := by
    rw [← isPullbackSquare_swap, rTopSquare_swap]
    rwa [rTopSquare_congr _ _ _ _
      (isGeometricMorphism_of_geometricMorphism R)
      (isGeometricMorphism_of_geometricMorphism I)
      (isGeometricMorphism_of_geometricMorphism J)
      (isGeometricMorphism_of_geometricMorphism P) _ wComm.symm rfl heXcomp heYcomp rfl] at hPasted
  exact isLeftAdjointableSquare_of_isLeftAdjointableToposSquare_rTopSquare I R P J wComm
    (isLeftAdjointableToposSquare_rTopSquare_of_isProper I R P J wComm hPB hp)

open ClassicalProperBaseChangeBridge (pointInclusion fiberInclusion fiberToPoint isClosedEmbedding_pointInclusion)

/-- Geometric properness implies invertibility of the mate for the exact point-fiber square
used by `pointFiber_counit`. -/
theorem isLeftAdjointable_pointFiberDirectImageIso
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : C(X, Y)) (y : Y)
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p))) :
    IsLeftAdjointableSquare (pointFiberDirectImageIso p y) := by
  unfold pointFiberDirectImageIso
  apply isLeftAdjointableSquare_sheafDirectImage_of_closedEmbedding hp
  · exact (Homeomorph.ulift.symm.isClosedEmbedding.comp (isClosedEmbedding_pointInclusion y)).comp
      Homeomorph.ulift.isClosedEmbedding
  · exact ((Homeomorph.ulift.symm.isInducing).comp IsInducing.subtypeVal).comp
      Homeomorph.ulift.isInducing
  · ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨ULift.up PUnit.unit, (congrArg ULift.up a.down.property).symm⟩
    · rintro ⟨_, h⟩
      exact ⟨ULift.up ⟨x.down, congrArg ULift.down h.symm⟩, rfl⟩
  · exact fun x ↦ congrArg ULift.up (Set.mem_singleton_iff.1 x.down.property)

end
end HigherToposTheory
