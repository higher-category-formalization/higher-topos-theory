module

public import HigherToposTheory.Chapter6.ToposFibrationClassification
public import HigherToposTheory.Chapter3.CatInfinityColimitTotalSpace
public import HigherToposTheory.Chapter3.BicartesianDualClassification

/-!
# Topos fibrations classified by diagrams of ∞-topoi

The printed proof of [HTT Theorem 6.3.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=627)
(April 9, 2017, printed p. 609) starts from a diagram `q : N(A)ᵒᵖ → RTop` and lets `p` be "the
topos fibration classified by `q` (Proposition 6.3.1.7)". As in HTT Proposition 6.3.1.7(1),
`p` is a Cartesian fibration over `N(A)`; the printed `p : X → N(A)ᵒᵖ` has the wrong variance.

This file constructs that fibration in the universe of the base: for every simplicial set
`S : SSet.{u + 1}` and every map `χ : Sᵒᵖ → RTop.{u}` (on the universe lift of `S`), there is a
topos fibration `p : X → S` with `X : SSet.{u + 1}` which is classified by `χ`
(`exists_toposFibration_cartesianClassifiedBy_rTop`). The classified Cartesian fibration exists
in the universe of `S` because the classifier pullback is degreewise small
(`exists_small_classifiesCartesianFibration`); it is a topos fibration by HTT Proposition
6.3.1.7(1) (`isToposFibration_iff_cartesianClassifier_factorsThrough_rTop`).
-/

public section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory

noncomputable section

/-- **The topos fibration classified by a diagram of ∞-topoi.** For every simplicial set
`S : SSet.{u + 1}` and every map `f : Sᵒᵖ ⟶ RTop.{u}` there is a Cartesian fibration
`p : X ⟶ S` in the same universe, classified by `f` followed by the inclusion `RTop ⊆ Ĉat∞`,
and every such `p` is a topos fibration (HTT Proposition 6.3.1.7(1)). -/
theorem exists_toposFibration_cartesianClassifiedBy_rTop {S : SSet.{u + 1}}
    (f : (largeClassifierBase S).op ⟶ (ProperGeometricMorphisms.rTop.{u} : SSet.{u + 2})) :
    ∃ (X : SSet.{u + 1}) (p : X ⟶ S) (hp : IsCartesianFibration p),
      IsCartesianClassifiedByCatInfinity hp (f ≫ ProperGeometricMorphisms.rTop.{u}.ι) ∧
        IsToposFibration.{u, u + 1} p := by
  obtain ⟨X, p, hcl⟩ := exists_small_classifiesCartesianFibration.{u + 1}
    (ambientLabelOfCartesianClassifier (f ≫ ProperGeometricMorphisms.rTop.{u}.ι))
  obtain ⟨hp, hcl'⟩ :=
    BicartesianDualClassification.classifiesCartesianFibration_iff_isCartesianClassifiedBy.1 hcl
  exact ⟨X, p, hp, hcl', (isToposFibration_iff_cartesianClassifier_factorsThrough_rTop hp _ hcl').2
    ⟨f, rfl⟩⟩

end

end HigherToposTheory
