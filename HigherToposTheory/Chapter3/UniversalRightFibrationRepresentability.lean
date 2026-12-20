module

public import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import HigherToposTheory.Chapter2.StrongFinality

/-!
# Representability of the universal right fibration

[HTT Corollary 3.3.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=231)
(April 9, 2017, printed p. 213, PDF p. 231).
The one-point Kan complex is final in the actual quasicategory of spaces.
The strict ambient restriction is its representable right fibration over
the opposite of spaces, with the detected vertex corresponding to the
identity in the point slice.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal rightMappingSingular rightMappingAdjunction)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The vertex of the one-point Kan complex is final in the quasicategory of spaces. -/
theorem isFinal_onePointSpace : IsFinal spaces.{u} (spaces.ofKan onePointSpace.{u}) := by
  rw [isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection,
    trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace]
  intro x
  rw [← spaces.ofKan_vertexEquiv x]
  let X := spaces.vertexEquiv x
  let K := onePointSpace.{u}.obj
  let L := SSet.uliftFunctor.{u + 1, u}
  let sing := rightMappingSingular.{u + 1} coherentRealizationObjectsIso
  let hK : IsTerminal K := Functor.isTerminalConst _
    ((Types.isTerminalEquivUnique PUnit.{u + 1}).symm inferInstance)
  let hHom := hK.isTerminalObj (ihom X.obj)
  let hLift : IsTerminal (L.obj K) := Functor.isTerminalConst _
    ((Types.isTerminalEquivUnique (ULift.{u + 1} PUnit.{u + 1})).symm inferInstance)
  let e := spacesRightMappingIso X onePointSpace ≪≫
    sing.mapIso (L.mapIso (hHom.uniqueUpToIso hK))
  let := (rightMappingAdjunction coherentRealizationObjectsIso).isRightAdjoint
  let h := (hLift.isTerminalObj sing).ofIso e.symm
  have := isIso_of_isTerminal h terminalIsTerminal (terminal.from _)
  exact trivialKanFibrations.of_isIso _

/-- The original ambient right fibration is the point slice over `spaces.op`.
The forward and inverse maps are morphisms in that same slice category. -/
def ambientUniversalRestrictionSliceIso :
    ambientUniversalRestriction.{u} ≅ Over.mk universalRightFibrationSliceProjection.{u} :=
  ambientUniversalRestrictionIso ≪≫ universalRightFibrationSliceIso

/-- The comparison sends the detected point to the literal identity of the one-point space. -/
theorem ambientUniversalRestrictionSliceIso_point :
    ambientUniversalRestrictionSliceIso.{u}.hom.left.app (op ⦋0⦌)
        ambientUniversalRestrictionPoint.{u} = universalRightFibrationSliceIdentity.{u} := by
  let e := (Over.forget _).mapIso ambientUniversalRestrictionIso.{u}
  change universalRightFibrationSliceIso.{u}.hom.left.app (op ⦋0⦌)
    ((e.app (op ⦋0⦌)).toEquiv ((e.app (op ⦋0⦌)).toEquiv.symm universalRightFibrationPoint.{u})) = _
  rw [Equiv.apply_symm_apply, universalRightFibrationSliceIso_point]

/-- HTT Corollary 3.3.2.7. The universal right fibration is represented by
the final object of spaces detected by its designated vertex. -/
theorem ambientUniversalRestriction_representedByFinalSpace :
    IsFinal spaces.{u} (SSet.opObjEquiv (ambientUniversalRestriction.{u}.hom.app (op ⦋0⦌)
      ambientUniversalRestrictionPoint.{u})) ∧
    ∃ e : ambientUniversalRestriction.{u} ≅ Over.mk universalRightFibrationSliceProjection.{u},
      e.hom.left.app (op ⦋0⦌) ambientUniversalRestrictionPoint.{u} =
        universalRightFibrationSliceIdentity.{u} := by
  refine ⟨?_, ambientUniversalRestrictionSliceIso, ambientUniversalRestrictionSliceIso_point⟩
  rw [ambientUniversalRestrictionPoint_projection, universalRightFibrationBasePoint_unop]
  exact isFinal_onePointSpace

end

end HigherToposTheory
