module

public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.SplitHypercoverProjectiveCofibrancy

/-!
# Projective cofibrancy of decoded bounded hypercovers

Each decoded representative retains its strict presheaf and augmentation over
the original representable. Its splitting gives the projective cofibrancy
needed for the strict colimit computation in the hypercover comparison.
-/

public section

open CategoryTheory
open HigherToposTheory.HypercoverFiniteRefinement

namespace HigherToposTheory.HypercoverIndex

universe u

attribute [local instance] kanQuillenModelCategory

/-- The original decoded bounded representative is projectively cofibrant
in simplicial presheaves with the pointwise Kan–Quillen weak equivalences. -/
theorem isProjectivelyCofibrant_decode {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X : C} (i : BoundedSplitHypercover.Index J X) :
    IsProjectivelyCofibrant (decode (ObjectClass.split J X) i).obj.left :=
  i.property.isProjectivelyCofibrant

end HigherToposTheory.HypercoverIndex
