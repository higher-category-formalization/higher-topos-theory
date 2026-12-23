module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Limits.Over

section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (S : SSet.{u})

/-- The original relative skeletal inclusions, considered as a diagram
over the fixed simplicial base. -/
private abbrev markedStraighteningSkeletalBases :=
  Over.lift (SSet.relativeCellComplex S).F (SSet.relativeCellComplex S).incl

private def markedStraighteningSkeletalLegs :
    markedStraighteningSkeletalBases S ⟶ (Functor.const ℕ).obj (Over.mk (𝟙 S)) where
  app n := Over.homMk ((SSet.relativeCellComplex S).incl.app n) (Category.comp_id _)
  naturality _ _ f := Over.OverMorphism.ext
    (((SSet.relativeCellComplex S).incl.naturality f).trans (Category.comp_id _).symm)

/-- The identity over the original base is the colimit of its actual
skeletal attachment sequence in the simplicial slice. -/
private def isColimit_markedStraighteningSkeletalBases :
    IsColimit (Cocone.mk (Over.mk (𝟙 S)) (markedStraighteningSkeletalLegs S)) := by
  apply isColimitOfReflects (Over.forget S)
  exact (SSet.relativeCellComplex S).isColimit

private theorem mono_markedStraighteningSkeletalSuccessor (n : ℕ) :
    Mono (((markedStraighteningSkeletalBases S).map (homOfLE (Nat.le_succ n))).left) :=
  inferInstanceAs (Mono (SSet.relativeCellComplexOfMono.r (Subcomplex.ι (⊥ : S.Subcomplex)) n))

open SSet.relativeCellComplexOfMono in
private theorem isPushout_markedStraighteningSkeletalSuccessor (n : ℕ) :
    let i := Subcomplex.ι (⊥ : S.Subcomplex)
    IsPushout (l i n) (t i n) (b i n) (r i n) :=
  (SSet.relativeCellComplexOfMono.isPushout (Subcomplex.ι (⊥ : S.Subcomplex)) n).flip

end
end HigherToposTheory
