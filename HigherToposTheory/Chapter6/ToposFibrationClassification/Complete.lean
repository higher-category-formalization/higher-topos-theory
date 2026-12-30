module

public import HigherToposTheory.Chapter6.ToposFibrationClassification
import all HigherToposTheory.Chapter6.ToposFibrationClassification
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.RightAdjoint

/-!
# Classification of coCartesian topos fibrations

The reverse implication of HTT Proposition 6.3.1.7(2) applies the presentable
adjoint functor theorem with the same smallness bound as the original fibres.
-/

public section

open CategoryTheory SSet

universe u w

namespace HigherToposTheory

/-- HTT Proposition 6.3.1.7(2) for the actual coCartesian classifier, with
smallness `u` fixed independently of the ambient universe. Classification is meant in the
corrected form of HTT Definition 3.3.2.2 (source erratum, Hub #3655; see
`IsCocartesianClassifiedByCatInfinity`). -/
theorem isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{max u w})
    (hχ : IsCocartesianClassifiedByCatInfinity hp χ) :
    IsToposFibrationInAmbient.{u,w+1} p ↔
      ∃ f : largeClassifierBase S ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ LTopInAmbient.{u,w}.ι = χ := by
  apply cocartesianClassifier_factorsThrough_LTop_withAdjointExistence hp χ hχ
  intro C D _ _ f hC hD hf
  exact PresentableAdjointFunctor.exists_rightAdjoint_of_preservesSmallColimits_inAmbient.{u,w+1}
    f hC.isPresentable hD.isPresentable hf

/-- **HTT Proposition 6.3.1.7(2)** with the small diagram universe `u` fixed independently of the
ambient universe of the projection: `IsToposFibration.{u,w+1} p` iff the coCartesian classifier
factors through the ambient subcomplex `LTopInAmbient.{u,w}` (equal to `LTop.{u}` when `w = u`,
`LTopInAmbient_eq_LTop`). Classification is meant in the corrected form of HTT Definition 3.3.2.2
(source erratum, Hub #3655; see `IsCocartesianClassifiedByCatInfinity`). -/
theorem isToposFibration_iff_cocartesianClassifier_factorsThrough_LTopInAmbient
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{max u w})
    (hχ : IsCocartesianClassifiedByCatInfinity hp χ) :
    IsToposFibration.{u,w+1} p ↔
      ∃ f : largeClassifierBase S ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ LTopInAmbient.{u,w}.ι = χ := by
  rw [← isToposFibrationInAmbient_iff_isToposFibration]
  exact isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop hp χ hχ

/-- **HTT Proposition 6.3.1.7(2)**, adjacent universe. A coCartesian fibration `p : X ⟶ S` in
`SSet.{u+1}` classified by `χ : S ⟶ Cat∞` is a topos fibration (HTT Definition 6.3.1.6,
`IsToposFibration`) exactly when `χ` factors through `LTop.{u} ⊆ Cat∞`.

"Classified" is meant in the corrected form of HTT Definition 3.3.2.2, not the printed one (source
erratum, Hub #3655; see `IsCocartesianClassifiedByCatInfinity`). -/
theorem isToposFibration_iff_cocartesianClassifier_factorsThrough_LTop
    {X S : SSet.{u+1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{u})
    (hχ : IsCocartesianClassifiedByCatInfinity hp χ) :
    IsToposFibration.{u,u+1} p ↔
      ∃ f : largeClassifierBase S ⟶ (LTop.{u} : SSet.{u+2}), f ≫ LTop.{u}.ι = χ := by
  rw [← isToposFibrationInAmbient_iff_isToposFibration, factorsThrough_LTop_iff_factorsThrough_LTopInAmbient]
  exact isToposFibrationInAmbient_iff_cocartesianClassifier_factorsThrough_LTop.{u,u} hp χ hχ

end HigherToposTheory
