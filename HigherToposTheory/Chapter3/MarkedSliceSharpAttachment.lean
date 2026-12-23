module

public import HigherToposTheory.Chapter3.MarkedSliceMappingGluing
public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {S T : SSet.{u}} (X Y : MarkedSSetOver S)

/-- The original restriction on sharp mapping spaces is Kan fibrational
for arbitrary marked pullbacks along a monomorphism. -/
theorem fibration_sharpMapOverRestriction_of_markedPullback
    {g : T ⟶ S} [Mono g] (hY : markedAnodyne.rlp Y.hom)
    {A B : MarkedSSetOver T} {a : A.left ⟶ X.left} {b : B.left ⟶ Y.left}
    (ha : IsPullback a A.hom X.hom (sharp.map g)) (hb : IsPullback b B.hom Y.hom (sharp.map g)) :
    Fibration (sharpMapOverRestriction ha hb) := by
  let m := sharp.map g
  let : Mono m := (forget.mono_map_iff_mono _).1 (inferInstanceAs (Mono g))
  have h : Mono a := ha.mono_fst_of_mono
  let f : (Over.map (sharp.map g)).obj A ⟶ X := Over.homMk a ha.w
  have hf : cofibrations f.left := (cofibrations_iff _).2 ((forget.mono_map_iff_mono _).2 h)
  rw [sharpMapOverRestriction_eq]
  exact (fibration_iff _).2 ((fibrations SSet.{u}).comp_mem _ _
    (fibration_sharpMapOverPrecomp f hf hY).mem ((fibrations SSet.{u}).of_isIso _))

/-- The original slice sharp mapping square of a simplicial attachment
is homotopy Cartesian on the actual marked restriction maps. -/
theorem isHomotopyCartesian_sharpMapOverBaseRestriction (hY : markedAnodyne.rlp Y.hom)
    {A B T : SSet.{u}} {i : A ⟶ T} [Mono i] {k : A ⟶ B} {j : T ⟶ S} {b : B ⟶ S}
    (h : IsPushout i k j b) :
    IsHomotopyCartesian (sharpMapOverBaseRestriction X Y j) (sharpMapOverBaseRestriction X Y b)
      (sharpMapOverBaseRestrictionTo X Y j i rfl)
      (sharpMapOverBaseRestrictionTo X Y b k h.w.symm) := by
  let U := sharpMappingPullback X j
  let V := sharpMappingPullback Y j
  have hV : markedAnodyne.rlp V.hom := markedAnodyne.rlp.of_isPullback (sharpMappingPullback_isPullback Y j) hY
  let : Fibration (sharpMapOverBaseRestrictionTo X Y j i rfl) :=
    fibration_sharpMapOverRestriction_of_markedPullback U V hV
      (sharpMappingPullbackTo_isPullback X j i rfl) (sharpMappingPullbackTo_isPullback Y j i rfl)
  exact isHomotopyCartesian_of_isPullback (isPullback_sharpMapOverBaseRestriction X Y h)

end
end HigherToposTheory.MarkedSSet
