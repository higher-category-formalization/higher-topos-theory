module

import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap

/-! Invertibility of the whole completed Hom comparison at the original constant tests. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification CartesianMonoidalCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private theorem liftMappingHomotopy_isIso {T : SSet.{u + 1}} {p q : T ⟶ spaces.{u}}
    (H : SSet.Homotopy p q) [IsIso (natTransHom H)] :
    IsIso (natTransHom (liftMappingHomotopy H)) := by
  let F := homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u}) ⋙
    mapHomotopyCategory (liftedFunctorMap T)
  have h : IsIso (F.map (natTransHom H)) := inferInstance
  change IsIso ((mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans H)) at h
  rw [map_liftedNatTrans] at h
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 h)

private theorem fixedCompletedComparison_isIso {P : Cᵒᵖ ⥤ SSet.{u}}
    [IsIso (natTransHom (fixedCompletedHomMap C J X P))] :
    IsIso (natTransHom (fixedCompletedPresheafHomComparison C J X P)) := by
  have h := liftMappingHomotopy_isIso (fixedCompletedHomMap C J X P)
  rw [fixedCompletedHomMap_class] at h
  unfold fixedCompletedHomLiftedClass at h
  exact (isIso_comp_right_iff _ _).1 ((isIso_comp_left_iff _ _).1 h)

end

end HigherToposTheory.HoyoisTestSpaceNaturality
