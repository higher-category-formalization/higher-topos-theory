module

public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
public import HigherToposTheory.Chapter2.JoyalBergnerComparison

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

local notation "C" => MarkedSimplicialPresheafDiagram B
local notation "E" => MarkedSimplicialPresheafDiagram D

/-- Across a Bergner weak equivalence, every original marked diagram
has a fibrant lift up to isomorphism in the projective localization. -/
theorem exists_fibrantLift_of_bergnerWeakEquivalence
    [IsLocallyPresentable.{u} MarkedSSet.{u}]
    [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hCB : HomotopicalAlgebra.cofibrations C = projectiveCofibrations B)
    (hCD : HomotopicalAlgebra.cofibrations E = projectiveCofibrations D)
    (hFB : fibrations C = projectiveFibrations B)
    (hFD : fibrations E = projectiveFibrations D)
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I]
    (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    (hi : bergnerWeakEquivalences i) (F : C) :
    ∃ (G : E), IsFibrant G ∧ Nonempty
      ((weakEquivalences C).Q.obj ((restrict i).obj G) ≅ (weakEquivalences C).Q.obj F) := by
  let A := markedExtension_isQuillenAdjunction i hCB hCD hFB hFD
  let R := A.rightDerived
  let QC := (weakEquivalences C).Q
  let QE := (weakEquivalences E).Q
  have hiR : R.IsEquivalence := A.left_isEquivalence_iff_right.1
    (markedExtension_leftDerived_isEquivalence i hCB hCD hFB hFD hWB hWD I hI hi.1 hi.2)
  let X := R.objPreimage (QC.obj F)
  let Y := QE.objPreimage X
  let G := FibrantObject.HoCat.resolutionObj Y
  let f := FibrantObject.HoCat.iResolutionObj Y
  have hG : IsFibrant G := inferInstanceAs (IsFibrant (FibrantObject.HoCat.resolutionObj Y))
  let : IsIso (QE.map f) := (weakEquivalence_iff_localization_isIso f).1
    (inferInstanceAs (WeakEquivalence (FibrantObject.HoCat.iResolutionObj Y)))
  let e : QE.obj G ≅ X := (asIso (QE.map f)).symm ≪≫ QE.objObjPreimageIso X
  refine ⟨G, hG, ⟨?_⟩⟩
  exact asIso (A.rightComparison.app G) ≪≫ R.mapIso e ≪≫ R.objObjPreimageIso (QC.obj F)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
