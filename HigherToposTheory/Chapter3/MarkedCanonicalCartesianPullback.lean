module

public import HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
public import HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
import all HigherToposTheory.Chapter3.MarkedFibrantLocalizedMap
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

section

open CategoryTheory Limits HomotopicalAlgebra SSet

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {T S : SSet.{u}} (g : T ⟶ S)

private def markedCanonicalPullbackIso (X : MarkedSSetOver S) :
    sharpMappingPullback X g ≅ (markedCartesianBasePull g).obj X :=
  slicePullbackIso (sharpMappingPullback_isPullback X g)

private theorem markedCanonicalPullbackIso_natural {X Y : MarkedSSetOver S} (f : X ⟶ Y) :
    sharpPullbackMap f g ≫ (markedCanonicalPullbackIso g Y).hom =
      (markedCanonicalPullbackIso g X).hom ≫ (markedCartesianBasePull g).map f := by
  let R := markedCartesianBasePull g
  let a := markedCanonicalPullbackIso g X
  let b := markedCanonicalPullbackIso g Y
  let p := sharpMappingPullbackToOriginal X g
  let q := sharpMappingPullbackToOriginal Y g
  let c := (sharpPullbackMap f g).left
  let d := (R.map f).left
  let hX := sharpMappingPullback_isPullback X g
  let hY := sharpMappingPullback_isPullback Y g
  have ha : a.hom.left ≫ pullback.fst X.hom (sharp.map g) = p := hX.isoPullback_hom_fst
  have hb : b.hom.left ≫ pullback.fst Y.hom (sharp.map g) = q := hY.isoPullback_hom_fst
  have hd : d ≫ pullback.fst Y.hom (sharp.map g) = pullback.fst X.hom (sharp.map g) ≫ f.left :=
    pullback.lift_fst _ _ _
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (c ≫ b.hom.left) ≫ pullback.fst Y.hom (sharp.map g) =
      (a.hom.left ≫ d) ≫ pullback.fst Y.hom (sharp.map g)
    rw [Category.assoc c, hb, sharpPullbackMap_fst, Category.assoc a.hom.left, hd, ← Category.assoc, ha]
  · exact (Over.w (sharpPullbackMap f g ≫ b.hom)).trans (Over.w (a.hom ≫ R.map f)).symm

variable [ModelCategory (MarkedSSetOver S)] [ModelCategory (MarkedSSetOver T)]
  (hQ : IsQuillenAdjunction (Over.mapPullbackAdj (sharp.map g)))

include hQ in
private theorem isFibrant_markedCanonicalPullback (X : MarkedSSetOver S) [IsFibrant X] :
    IsFibrant (sharpMappingPullback X g) := by
  let R := markedCartesianBasePull g
  let i := markedCanonicalPullbackIso g X
  let : IsFibrant (R.obj X) := hQ.isFibrant_rightObj X
  let : Fibration i.hom := inferInstance
  exact isFibrant_of_fibration i.hom

include hQ in
private theorem weakEquivalence_sharpPullbackMap {X Y : MarkedSSetOver S}
    [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y) [WeakEquivalence f] :
    WeakEquivalence (sharpPullbackMap f g) := by
  let R := markedCartesianBasePull g
  let a := markedCanonicalPullbackIso g X
  let b := markedCanonicalPullbackIso g Y
  let : WeakEquivalence (R.map f) := hQ.map_fibrant_weakEquivalence f
  have h : WeakEquivalence (sharpPullbackMap f g ≫ b.hom) :=
    (markedCanonicalPullbackIso_natural g f).symm ▸ inferInstanceAs (WeakEquivalence (a.hom ≫ R.map f))
  exact (weakEquivalence_postcomp_iff _ b.hom).1 h

end
end HigherToposTheory.MarkedSSet
