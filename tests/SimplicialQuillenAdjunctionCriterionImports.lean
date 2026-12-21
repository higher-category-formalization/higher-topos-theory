module

import HigherToposTheory

/-! The criterion and its actual enriched comparisons are available at the Book root. -/

open HigherToposTheory

example : List Lean.Name := [
  ``enrichedAdjunctionHom_precomp,
  ``SimplicialTensorCotensor.precomp_rlp_monomorphisms_of_trivialCofibration,
  ``SimplicialTensorCotensor.weakEquivalence_of_precomp_rlp_monomorphisms,
  ``isQuillenAdjunction_iff_map_cofibrations_and_fibrant,
  ``isQuillenAdjunction_iff_map_cofibrations_and_fibrant_of_isLeftProper]
