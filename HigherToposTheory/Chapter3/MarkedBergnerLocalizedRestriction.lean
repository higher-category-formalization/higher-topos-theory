module

public import HigherToposTheory.Chapter3.MarkedBergnerFibrantLift
public import HigherToposTheory.Chapter3.MarkedDiagramLocalizedRestrictionBasic
import all HigherToposTheory.Chapter3.MarkedDiagramLocalizedRestrictionBasic
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)

local notation "C" => MarkedSimplicialPresheafDiagram B
local notation "E" => MarkedSimplicialPresheafDiagram D
local notation "QC" => (MorphismProperty.Q (weakEquivalences C))
local notation "QE" => (MorphismProperty.Q (weakEquivalences E))

variable [ModelCategory (MarkedSimplicialPresheafDiagram B)]
  [ModelCategory (MarkedSimplicialPresheafDiagram D)]

theorem markedModelRestriction_inverts
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D) : (weakEquivalences E).IsInvertedBy (restrict i ⋙ QC) := by
  intro X Y f hf
  exact Localization.inverts QC (weakEquivalences C) ((restrict i).map f)
    (hWB.symm ▸ (markedRestrictionLocalizerMorphism i).map f (hWD ▸ hf))

/-- The localization of the exact restriction functor for actual
projective model structures. -/
def markedModelRestriction
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D) :
    (weakEquivalences E).Localization ⥤ (weakEquivalences C).Localization :=
  Localization.lift (restrict i ⋙ QC) (markedModelRestriction_inverts i hWB hWD) QE

/-- Localizing the actual marked restriction commutes with its original
object and morphism formulas. -/
def markedModelRestriction_fac
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D) :
    QE ⋙ markedModelRestriction i hWB hWD ≅ restrict i ⋙ QC :=
  Localization.fac (restrict i ⋙ QC) (markedModelRestriction_inverts i hWB hWD) QE

/-- Applying original restriction to a localized isomorphism. -/
def markedLocalizedRestrictIso
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D) {F G : E} (e : (QE).obj F ≅ (QE).obj G) :
    (QC).obj ((restrict i).obj F) ≅ (QC).obj ((restrict i).obj G) :=
  ((markedModelRestriction_fac i hWB hWD).app F).symm ≪≫
    (markedModelRestriction i hWB hWD).mapIso e ≪≫ (markedModelRestriction_fac i hWB hWD).app G

/-- The exact marked restriction of a Bergner weak equivalence induces
an equivalence of the original projective localizations. -/
theorem markedModelRestriction_isEquivalence_of_bergnerWeakEquivalence
    (hWB : weakEquivalences C = projectiveWeakEquivalences B)
    (hWD : weakEquivalences E = projectiveWeakEquivalences D)
    [IsLocallyPresentable.{u} MarkedSSet.{u}]
    [absoluteCartesianEquivalences.{u}.IsStableUnderRetracts]
    (hCB : HomotopicalAlgebra.cofibrations C = projectiveCofibrations B)
    (hCD : HomotopicalAlgebra.cofibrations E = projectiveCofibrations D)
    (hFB : fibrations C = projectiveFibrations B)
    (hFD : fibrations E = projectiveFibrations D)
    (I : MorphismProperty MarkedSSet.{u}) [IsSmall.{u} I]
    (hI : I.rlp = MarkedSSet.cofibrations.rlp)
    (hi : bergnerWeakEquivalences i) : (markedModelRestriction i hWB hWD).IsEquivalence := by
  let A := markedExtension_isQuillenAdjunction i hCB hCD hFB hFD
  let R := markedModelRestriction i hWB hWD
  let e := markedModelRestriction_fac i hWB hWD
  let : R.IsRightDerivedFunctor e.inv (weakEquivalences E) :=
    Functor.isRightDerivedFunctor_of_inverts (weakEquivalences E) R e
  let : A.rightDerived.IsEquivalence := A.left_isEquivalence_iff_right.1
    (markedExtension_leftDerived_isEquivalence i hCB hCD hFB hFD hWB hWD I hI hi.1 hi.2)
  exact Functor.isEquivalence_of_iso
    (Functor.rightDerivedUnique A.rightDerived R A.rightComparison (weakEquivalences E) (α'₂ := e.inv))

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
