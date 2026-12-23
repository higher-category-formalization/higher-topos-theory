module

public import HigherToposTheory.Chapter3.MarkedPresheafChangeOfLabelQuillen
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarRestriction
import Mathlib.AlgebraicTopology.ModelCategory.Instances

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

/-- A compatible extension of the specified latching map and
augmentation through a fibrant-cofibrant refinement. -/
structure RelativeFibrantRefinement {C : Type*} [Category C] [ModelCategory C]
    {K K' P Y : C} (c : K ⟶ K') (b : K ⟶ P) (e : P ⟶ Y) (r : K' ⟶ Y) where
  obj : C
  fromProbe : P ⟶ obj
  fromLatching : K' ⟶ obj
  projection : obj ⟶ Y
  latchingSquare : b ≫ fromProbe = c ≫ fromLatching
  probeTriangle : fromProbe ≫ projection = e
  latchingTriangle : fromLatching ≫ projection = r
  probeTrivialCofibration : trivialCofibrations C fromProbe
  relativeTrivialCofibration : trivialCofibrations C (pushout.desc fromLatching fromProbe latchingSquare.symm)
  projectionTrivialFibration : trivialFibrations C projection
  isCofibrant : IsCofibrant obj
  isFibrant : IsFibrant obj

/-- Refine the indicated object relative to a compatible latching
refinement. The two sides of the actual pushout are retained. -/
def refineRelative {C : Type*} [Category C] [ModelCategory C]
    {K K' P Y : C} (c : K ⟶ K') (b : K ⟶ P) (e : P ⟶ Y) (r : K' ⟶ Y)
    (h : c ≫ r = b ≫ e) (hc : trivialCofibrations C c) (he : weakEquivalences C e)
    [IsCofibrant P] [IsFibrant Y] :
    RelativeFibrantRefinement c b e r := by
  let P' := pushout c b
  let q : P' ⟶ Y := pushout.desc r e h
  let d := factorizationData (cofibrations C) (trivialFibrations C) q
  let s := pushout.inl c b ≫ d.i
  let t := pushout.inr c b ≫ d.i
  have hp : trivialCofibrations C (pushout.inr c b) :=
    (trivialCofibrations C).of_isPushout (IsPushout.of_hasPushout c b).flip hc
  have hs : s ≫ d.p = r := (Category.assoc _ _ _).trans
    ((congrArg (pushout.inl c b ≫ ·) d.fac).trans (pushout.inl_desc _ _ _))
  have ht : t ≫ d.p = e := (Category.assoc _ _ _).trans
    ((congrArg (pushout.inr c b ≫ ·) d.fac).trans (pushout.inr_desc _ _ _))
  have hw : b ≫ t = c ≫ s :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ d.i) (pushout.condition (f := c) (g := b)).symm).trans (Category.assoc _ _ _))
  have hi : pushout.desc s t hw.symm = d.i := by
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact pushout.inr_desc _ _ _
  have htC : cofibrations C t := (cofibrations C).comp_mem _ _ hp.1 d.hi
  have htW : weakEquivalences C t := (weakEquivalences C).of_postcomp _ _ d.hp.2 (ht.symm ▸ he)
  have hiW : weakEquivalences C d.i := (weakEquivalences C).of_precomp _ _ hp.2 htW
  let : Cofibration t := (cofibration_iff _).2 htC
  let : Fibration d.p := (fibration_iff _).2 d.hp.1
  exact ⟨d.Z, t, s, d.p, hw, ht, hs, ⟨htC, htW⟩, hi.symm ▸ ⟨d.hi, hiW⟩, d.hp,
    isCofibrant_of_cofibration t, isFibrant_of_fibration d.p⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
