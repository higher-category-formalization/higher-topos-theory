module

import HigherToposTheory.Chapter6.OrdinaryToposClassifier

/-!
Import regression test for `HigherToposTheory.Chapter6.OrdinaryToposClassifier` (HTT Remark
6.4.1.8, last sentence). This single import suffices to speak of sheaves on a site and to find
their subobject classifier.
-/

open CategoryTheory HigherToposTheory

universe w

example (C₀ : Type w) [SmallCategory C₀] (J : GrothendieckTopology C₀) :
    HasSubobjectClassifier (Sheaf J (Type w)) :=
  IsOrdinaryTopos.hasSubobjectClassifier.{w}
    (isOrdinaryTopos_iff_isEquivSheafCategory.2 ⟨C₀, inferInstance, J, ⟨.refl⟩⟩)

example : List Lean.Name :=
  [``isOrdinaryTopos_iff_hasSubobjectClassifier,
    ``hasDisjointBinaryCoproducts_of_hasSubobjectClassifier,
    ``hasEffectiveEquivalenceRelations_of_hasSubobjectClassifier]
