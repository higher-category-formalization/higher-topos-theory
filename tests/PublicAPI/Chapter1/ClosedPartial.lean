module

import HigherToposTheory

open HigherToposTheory

-- Closed-partial-map classifier
example : List Lean.Name := [
  ``ClosedPartial.PartialClassifier,
  ``ClosedPartial.isClosed_iff,
  ``ClosedPartial.isClosedEmbedding_incl,
  ``ClosedPartial.extension,
  ``ClosedPartial.restriction,
  ``ClosedPartial.domain_extension,
  ``ClosedPartial.extension_restriction,
  ``ClosedPartial.restriction_extension_apply,
  ``ClosedPartial.mapPart,
  ``ClosedPartial.domain_postcomp,
  ``ClosedPartial.domain_precomp,
  ``ClosedPartial.outside_notClosed]

-- For nonempty `W`, the adjoined point of the classifier is not closed.
example : ¬ IsClosed ({ClosedPartial.outside} : Set (ClosedPartial.PartialClassifier Bool)) :=
  ClosedPartial.outside_notClosed
