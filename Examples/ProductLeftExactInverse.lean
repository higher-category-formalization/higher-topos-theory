module

import HigherToposTheory.Chapter7.ProductLeftExactInverse
import all Examples.ProductFiniteLimits

/-!
Moving instances of the binary-product inverse in the proof of **HTT Lemma 7.3.3.5**, with
`C = D = X = Δ[1]` (final object `1`).

* `deltaOneProducts`: a family of binary product cones in `Δ[1]`, chosen from finite limits
  (`exists_binaryProduct_of_admitsFiniteColimits_op`).
* `areHomotopic_deltaOneProducts_final`: `x × 1 ≃ x` naturally in `x`
  (`areHomotopic_productApex_lift_final_right`).
* `isLeftExact_deltaOneProducts`: the chosen product functor `Δ[1] × Δ[1] ⟶ Δ[1]` is left
  exact (`isLeftExact_productApex`).
* `productLeftExactRestriction_deltaOne`: the comparison functor
  `[Δ[1] × Δ[1], Δ[1]] → [Δ[1], Δ[1]] × [Δ[1], Δ[1]]` is a categorical equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.ProductLeftExactInverse

open HigherToposTheory.Examples.ProductFiniteLimits

noncomputable section

/-- A chosen family of binary products in `Δ[1]`. -/
abbrev deltaOneProducts :
    (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ (ihom (simplicialLeftCone binaryProductShape)).obj Δ[1] :=
  binaryProductFamily (exists_binaryProduct_of_admitsFiniteColimits_op
    admitsFiniteColimits_op_deltaOne)

theorem isBinaryProductFamily_deltaOneProducts : IsBinaryProductFamily deltaOneProducts :=
  isBinaryProductFamily_binaryProductFamily _

/-- In `Δ[1]`, the product with the final object `1` is equivalent to the identity. -/
theorem areHomotopic_deltaOneProducts_final :
    AreHomotopic (lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const v1) ≫ productApex deltaOneProducts)
      (𝟙 _) :=
  areHomotopic_productApex_lift_final_right isBinaryProductFamily_deltaOneProducts _ _
    fun v ↦ by rw [const_app_zero_vertex]; exact isFinal_v1

/-- The chosen product functor of `Δ[1]` is left exact. -/
theorem isLeftExact_deltaOneProducts : IsLeftExact (productApex deltaOneProducts) :=
  isLeftExact_productApex admitsFiniteColimits_op_deltaOne isBinaryProductFamily_deltaOneProducts

/-- For `C = D = X = Δ[1]`, the comparison functor is a categorical equivalence. -/
theorem productLeftExactRestriction_deltaOne :
    categoricalEquivalences (productLeftExactRestriction admitsFiniteColimits_op_deltaOne
      admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 (Δ[1] : SSet.{0})) :=
  categoricalEquivalences_productLeftExactRestriction
    admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1
    admitsFiniteColimits_op_deltaOne

end

end HigherToposTheory.Examples.ProductLeftExactInverse
