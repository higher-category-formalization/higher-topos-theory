module

public import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Base
public import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Theorem
public import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Consequences

/-!
# Full faithfulness of `etaleSliceFunctor` and HTT Remark 6.3.5.10

This umbrella module re-exports the complete unconditional formalization of
[HTT Remark 6.3.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=637)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 619, PDF p. 637) on top of the coherent
étale slice functor `EtaleSliceFunctor.etaleSliceFunctor` (Hub `#4794`, Book `#2460`), the
mounted `LTop^ét ≃ (RTop^ét)ᵒᵖ` duality (`LTopEtaleDuality`), the mapping-space comparison of
HTT Remark 6.3.5.7 (`LTopUndercategoryMappingSpaces`, Book `#1866`), and the Cartesian classifier
coefficient comparison (`CartesianClassifierCoefficientComparison`, HTT Proposition 3.3.3.1):

- `HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Base`: mounted subcomplex identification
  `EtaleSliceFunctor.lTopEt = HigherToposTheory.lTopEt` (`etaleSliceFunctor_lTopEt_eq`,
  `etaleUndercategoryIsoMounted`, `mountedEtaleSliceFunctor`, `etaleSliceLTopEmbedding`) and the
  general left-fibration initial-object Yoneda criterion for full faithfulness
  (`isFullyFaithful_of_isInitial_undercategoryPullback`).
- `HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Theorem`: unconditional full faithfulness
  `isFullyFaithful_etaleSliceFunctor : SimplicialMap.IsFullyFaithful (etaleSliceFunctor hX)` for
  every ∞-topos `X` in `SSet.{u + 1}`.
- `HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Consequences`: the resulting categorical
  equivalences `(sliceBase X)ᵒᵖ ≃ (lTopEt)_{X/}`, `(sliceBase X)ᵒᵖ ≃ (HigherToposTheory.lTopEt)_{X/}`,
  and `sliceBase X ≃ (rTopEt)_{/X}`, the fully faithful embeddings into `LTop_{X/}`,
  `(LTopᵒᵖ)_{/X}`, and `RTop_{/X}` with essential image the étale ∞-topoi over `X`, and universal
  transfer (`isFullyFaithful_of_sliceLift`, `categoricalEquivalences_of_sliceLift`) to arbitrary
  competing slice lifts.

## Attribution

- The coherent all-parameter transport / evaluation strategy and base-twist invariance follow the
  blueprint posted by **Yonoha** on Hub `#3891`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8026229724.
- The canonical undercategory mapping-space comparison for HTT Remark 6.3.5.7 is imported from
  `LTopUndercategoryMappingSpaces` authored by **windshower** (Book `#1866`, Hub `#4047`), building
  on the problem decomposition noted in
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3891#issuecomment-8018432010.
- The `EtaleSliceFunctor.lTopEt = HigherToposTheory.lTopEt` subcomplex identification and mounted
  `RTop` transport requirement follow the coordination note by **ochachacha** on Hub `#4794`:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4794#issuecomment-8126204088.
-/
