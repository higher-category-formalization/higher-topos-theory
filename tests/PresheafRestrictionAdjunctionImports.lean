module

import HigherToposTheory

example : List Lean.Name := [
  ``HigherToposTheory.presheaves.restrict,
  ``HigherToposTheory.presheaves.restrict_uncurry,
  ``HigherToposTheory.presheaves.pushforward,
  ``HigherToposTheory.presheaves.pushforward_isLeftAdjoint,
  ``HigherToposTheory.presheaves.pushforward_preservesColimit,
  ``HigherToposTheory.presheaves.pushforwardUnit_isUnit,
  ``HigherToposTheory.presheaves.pushforwardOppositeUnit_isUnit,
  ``HigherToposTheory.presheaves.pushforwardCounit,
  ``HigherToposTheory.presheaves.pushforwardCounit_h,
  ``HigherToposTheory.presheaves.PointwiseFamily.prismTransition_uncurry,
  ``HigherToposTheory.presheaves.representablePostcomp_simplex,
  ``HigherToposTheory.presheaves.representablePostcomp_identity,
  ``HigherToposTheory.presheaves.geometricWeakEquivalence_representablePresentationComma,
  ``HigherToposTheory.presheaves.representableCommaIdentityInclusion_fst,
  ``HigherToposTheory.presheaves.representableCommaIdentityInclusion_snd,
  ``HigherToposTheory.presheaves.leftAnodyne_representableCommaIdentityInclusion,
  ``HigherToposTheory.presheaves.isColimitDiagram_of_representableCommaComparison]
