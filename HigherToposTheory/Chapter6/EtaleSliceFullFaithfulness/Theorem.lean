module

public import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Base

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3k
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep4g

/-!
# Unconditional full faithfulness of `etaleSliceFunctor`

This module combines the unconditional coefficient-point edge-transport theorem
(`PartBStep3k.coefficientPointEval_edge_eq_twoSimplex_unconditional`) with the Step 3d / final
initiality assembly (`PartBStep4g.isFullyFaithful_etaleSliceFunctor_of_twoSimplex`) to establish
full faithfulness of `EtaleSliceFunctor.etaleSliceFunctor hX : (sliceBase X)ᵒᵖ ⟶ (lTopEt)_{X/}`
for every ∞-topos `X` in `SSet.{u + 1}`.

See `HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Consequences` for the resulting
categorical equivalences `(sliceBase X)ᵒᵖ ≃ (LTop^ét)_{X/}` and `sliceBase X ≃ (RTop^ét)_{/X}`,
the fully faithful embeddings into `LTop_{X/}`, `(LTopᵒᵖ)_{/X}`, and `RTop_{/X}` with their
essential images, and the universal transfer to arbitrary slice lifts.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.EtaleSliceFunctor
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- **HTT Remark 6.3.5.10.** For every ∞-topos `X` in `SSet.{u + 1}`, the coherent étale slice
functor `etaleSliceFunctor hX : (sliceBase X)ᵒᵖ ⟶ (lTopEt)_{X/}` is fully faithful on whole
mapping spaces. -/
theorem isFullyFaithful_etaleSliceFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (etaleSliceFunctor hX) := by
  refine isFullyFaithful_etaleSliceFunctor_of_twoSimplex ?_ hX
  intro S p Z hZ hp e g_Z J_Z hJ_Z γ hγ
  exact coefficientPointEval_edge_eq_twoSimplex_unconditional p Z hZ hp e J_Z hJ_Z γ hγ

end

end HigherToposTheory.EtaleSliceFullFaithfulness
