module

import all HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter5.YonedaValueUniverse
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse


open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev U := SSet.uliftFunctor.{u+2,u+1}

private def enlargedCone {K : SSet.{u+1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) :
    simplicialLeftCone (U.obj K) ⟶ spaces.{u+1} :=
  (uliftStdJoinIso.{u+1,u+2} ⦋0⦌ K).inv ≫ U.map q ≫ spacesValueUniverseLift

set_option backward.isDefEq.respectTransparency false in
theorem isLimitDiagram_enlargedCone_iff {K : SSet.{u+1}}
    (q : simplicialLeftCone K ⟶ spaces.{u}) :
    IsLimitDiagram (enlargedCone q) ↔ IsLimitDiagram q := by
  let D := simplicialLeftCone K
  let e := uliftStdJoinIso.{u+1,u+2} ⦋0⦌ K
  let p := pullback.snd pointedSpacesProjection q
  let b := U.map q ≫ spacesValueUniverseLift.{u}
  let b' := enlargedCone q
  have he : e.hom ≫ b' = b := by
    change e.hom ≫ e.inv ≫ b = b
    rw [Iso.hom_inv_id_assoc]
  let c := pullback.snd pointedSpacesProjection b
  let hsq := IsPullback.of_hasPullback pointedSpacesProjection.{u+1} b
  have hsq' : IsPullback (pullback.fst pointedSpacesProjection b)
      (c ≫ e.hom) pointedSpacesProjection b' := by
    refine hsq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp [c]
    · simp
    · simp [he]
  let i : Over.mk (uliftLeftConeProjection.{u+1,u+2} p) ≅ Over.mk (c ≫ e.hom) := by
    change (Over.map e.hom).obj (Over.mk (U.map p)) ≅ (Over.map e.hom).obj (Over.mk c)
    exact (Over.map e.hom).mapIso (pointedSpacesValueUniverseLiftPullbackIso q)
  let j : Over.mk (uliftLeftConeProjection.{u+1,u+2} p) ≅
      Over.mk (pullback.snd pointedSpacesProjection b') :=
    i ≪≫ Over.isoMk hsq'.isoPullback hsq'.isoPullback_hom_snd
  have hp : leftFibrations p := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hp' : leftFibrations (pullback.snd pointedSpacesProjection b') :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  exact (isLimitDiagram_iff_classifiedSectionRestriction_native.{u+1,0} b' p hp
    (LeftFibrationCovariantZigzag.of_iso j hp')).trans
    (isLimitDiagram_iff_classifiedSectionRestriction q p (Relation.EqvGen.refl _)).symm

end

end HigherToposTheory.PresentableRepresentability
