module

import HigherToposTheory

-- Public API checks for `HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness`
-- (HTT Remark 6.3.5.10).
example : List Lean.Name := [
  -- Section 1: Mounted `lTopEt` identification & undercategory transport
  ``HigherToposTheory.EtaleSliceFullFaithfulness.etaleSliceFunctor_lTopEt_eq,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.etaleSliceFunctor_lTopEt_iso,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.etaleSliceFunctor_lTopEt_iso_hom_comp_ι,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.mountedEtaleVertex,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.mountedEtaleVertex_val,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.etaleUndercategoryIsoMounted,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.mountedEtaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.etaleSliceLTopEmbedding,
  -- Section 2: General left-fibration Yoneda criterion for full faithfulness
  ``HigherToposTheory.EtaleSliceFullFaithfulness.undercategoryIdVertex,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.simplicialUndercategoryProjection_undercategoryIdVertex,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isInitial_undercategoryIdVertex,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.exists_simplicialHomotopyOver_of_isInitial,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.hasSimplicialHomotopyInverse_fiber_of_isInitial_leftFibration,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_of_isInitial_undercategoryPullback,
  -- Main HTT Remark 6.3.5.10 theorems (full faithfulness, equivalence, embeddings, transfer)
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.categoricalEquivalences_etaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.categoricalEquivalences_mountedEtaleSliceFunctor,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceLTopEmbedding,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.categoricalEquivalences_etaleSliceRTopFunctor,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceLTopOpEmbedding,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceRTopEmbedding,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_of_sliceLift,
  ``HigherToposTheory.EtaleSliceFullFaithfulness.categoricalEquivalences_of_sliceLift]

-- Downstream `module` usability checks at symbolic universe `{u}` without `import all`.
universe u

noncomputable example {X : SSet.{u + 1}} (hX : HigherToposTheory.IsInfinityTopos.{u, u + 1} X) :=
  HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor hX

noncomputable example {X : SSet.{u + 1}} (hX : HigherToposTheory.IsInfinityTopos.{u, u + 1} X) :=
  HigherToposTheory.EtaleSliceFullFaithfulness.categoricalEquivalences_etaleSliceFunctor hX

noncomputable example {X : SSet.{u + 1}} (hX : HigherToposTheory.IsInfinityTopos.{u, u + 1} X) :=
  HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceLTopEmbedding hX

noncomputable example {X : SSet.{u + 1}} (hX : HigherToposTheory.IsInfinityTopos.{u, u + 1} X) :=
  HigherToposTheory.EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceRTopEmbedding hX
