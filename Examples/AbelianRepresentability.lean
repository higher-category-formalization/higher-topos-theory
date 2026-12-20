module

import HigherToposTheory.Chapter5.AbelianRepresentability
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! Integer-valued characters on a coproduct split into characters on its two summands.
Pairs of integer-valued characters also form a representable presheaf. -/

open CategoryTheory CategoryTheory.Limits Opposite

namespace HigherToposTheory.Examples

private abbrev integers : AddCommGrpCat := AddCommGrpCat.of ℤ

private abbrev integerCharacters : AddCommGrpCatᵒᵖ ⥤ Type :=
  yoneda.obj integers

example : IsIso (prodComparison integerCharacters (op integers) (op integers)) := by
  let : PreservesLimitsOfSize.{0, 0} integerCharacters :=
    (abelianContravariant_isRepresentable_iff_preservesLimits integerCharacters).mp inferInstance
  infer_instance

private abbrev pairedIntegerCharacters : AddCommGrpCatᵒᵖ ⥤ Type :=
  integerCharacters ⋙ coyoneda.obj (op (Fin 2))

example : ∃ A : AddCommGrpCat, Nonempty (yoneda.obj A ≅ pairedIntegerCharacters) := by
  let : pairedIntegerCharacters.IsRepresentable :=
    (abelianContravariant_isRepresentable_iff_preservesLimits pairedIntegerCharacters).mpr
      inferInstance
  let representation := pairedIntegerCharacters.representableBy
  exact ⟨_, ⟨representation.toIso⟩⟩

end HigherToposTheory.Examples
