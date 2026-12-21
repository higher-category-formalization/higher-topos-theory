module

public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredRestriction
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# κ-cofinal maps of filtered ∞-categories are cofinal

[HTT Lemma 5.4.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=459)
(April 2017, printed p. 441). Apply corrected Lemma 5.4.5.11(1) at `τ = ℵ₀`:
the point has finitely many nondegenerate simplices, and ordinary filteredness
of each point undercategory pullback suffices for weak contractibility.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- HTT Lemma 5.4.5.12. A κ-cofinal map of filtered ∞-categories is cofinal. -/
theorem IsKappaCofinal.isCofinal {I J : SSet.{u}} {κ : Cardinal.{v}} {f : I ⟶ J}
    (hf : IsKappaCofinal f κ) (hκ : κ.IsRegular)
    (hI : IsFiltered I) (hJ : IsFiltered J) : IsCofinal f := by
  let : J.Quasicategory := hJ.1
  apply (isCofinal_iff_isWeaklyContractible_pullback f).2
  have hpoint : HasCardinalLT (Δ[0] : SSet.{u}).N Cardinal.aleph0.{u} :=
    hasCardinalLT_of_finite _ _ le_rfl
  intro j
  exact IsFiltered.isWeaklyContractible
    (isKappaFiltered_filteredRestriction hκ hI hJ hf (SSet.const j) hpoint)

end HigherToposTheory
