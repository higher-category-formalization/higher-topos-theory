module

import HigherToposTheory

open HigherToposTheory

-- InfinityToposGiraudAxioms (HTT 5.5.2.4 pullbacks, 6.1.3.9 (1) ⇔ (4) for presentable
-- quasicategories, presentability of ∞-topoi, 6.1.3.9 (4) and 6.1.0.6 (1) ⇒ (3) for ∞-topoi)
example : List Lean.Name :=
  [``presentableHasPullbacks,
    ``IsPresentableQuasicategory.universal_and_cartesianArrowPushouts_iff_hasColimitDescent,
    ``IsInfinityTopos.isPresentableQuasicategory_anyUniverse, ``IsInfinityTopos.hasColimitDescent,
    ``IsInfinityTopos.isCartesianFibration_arrowTarget, ``IsInfinityTopos.hasDisjointCoproducts,
    ``IsInfinityTopos.isEffectiveGroupoid]
