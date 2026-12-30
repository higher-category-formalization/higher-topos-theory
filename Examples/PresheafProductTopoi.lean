module

import HigherToposTheory.Chapter7.PresheafProductTopoi
import all Examples.ProductFiniteLimits

/-!
Moving instance of **HTT Lemma 7.3.3.5** (`HigherToposTheory.Chapter7.PresheafProductTopoi`)
with `C = D = Δ[1]` (final object `1`), so that `P(C × D)` is presheaves on the square
`Δ[1] × Δ[1]`.

* `isGeometricPushforward_deltaOne_left`: restriction `P(Δ[1] × Δ[1]) ⟶ P(Δ[1])` along the
  slice `Δ[1] × {1}` is a geometric morphism.
* `presheafProductPostcomposition_deltaOne_id`: the comparison functor sends the identity
  geometric morphism of `P(Δ[1] × Δ[1])` to the two projections `(p_*, q_*)`.
* `categoricalEquivalences_presheafProductPostcomposition_deltaOne`: for the ∞-topos
  `Y = P(Δ[1] × Δ[1])`, `Fun_*(Y, P(Δ[1] × Δ[1])) ⟶ Fun_*(Y, P(Δ[1])) × Fun_*(Y, P(Δ[1]))` is a
  categorical equivalence.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PresheafProductTopoi
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafProductTopoi

open HigherToposTheory.Examples.ProductFiniteLimits

noncomputable section

local instance : ((Δ[1] : SSet.{0}) ⊗ Δ[1]).Quasicategory :=
  SSet.quasicategory_of_innerFibration (snd _ _)

/-- The square `Δ[1] × Δ[1]`, whose presheaf ∞-topos is the source of the comparison. -/
abbrev square : SSet.{0} := (Δ[1] : SSet.{0}) ⊗ Δ[1]

/-- `P(Δ[1] × Δ[1])` is an ∞-topos. -/
theorem isInfinityTopos_presheaves_square :
    IsInfinityTopos.{0, 1} (PresheafAmbient.presheaves.{0, 1} square) :=
  InfinityToposIsSemitopos.isInfinityTopos_presheaves.{0, 1} square

/-- Restriction along `Δ[1] × {1}` is a geometric morphism `P(Δ[1] × Δ[1]) ⟶ P(Δ[1])`. -/
theorem isGeometricPushforward_deltaOne_left :
    IsGeometricPushforward
      (presheafRestriction.{0, 1} (productSliceLeft (Δ[1] : SSet.{0}) v1)) :=
  isGeometricPushforward_presheafRestriction_productSliceLeft admitsFiniteColimits_op_deltaOne
    admitsFiniteColimits_op_deltaOne isFinal_v1

/-- The identity geometric morphism of `P(Δ[1] × Δ[1])`. -/
def idVertex :
    (geometricMorphisms (PresheafAmbient.presheaves.{0, 1} square)
      (PresheafAmbient.presheaves.{0, 1} square) : SSet.{1}) _⦋0⦌ :=
  let := quasicategory_presheaves.{0, 1} square
  geometricPushforwardVertex (𝟙 _) ⟨𝟙 _,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Category.comp_id]; exact AreHomotopic.refl _)
      (by rw [Category.comp_id]; exact AreHomotopic.refl _),
    isLeftExact_of_isIso (𝟙 _)⟩

/-- The comparison functor sends the identity of `P(Δ[1] × Δ[1])` to `(p_*, q_*)`. -/
theorem presheafProductPostcomposition_deltaOne_id :
    geometricVertexFunctor ((presheafProductPostcomposition.{0, 1}
        admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1
        (PresheafAmbient.presheaves.{0, 1} square)).app (op ⦋0⦌) idVertex).1 =
      presheafRestriction.{0, 1} (productSliceLeft (Δ[1] : SSet.{0}) v1) ∧
    geometricVertexFunctor ((presheafProductPostcomposition.{0, 1}
        admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1
        (PresheafAmbient.presheaves.{0, 1} square)).app (op ⦋0⦌) idVertex).2 =
      presheafRestriction.{0, 1} (productSliceRight v1 (Δ[1] : SSet.{0})) := by
  have hid : geometricVertexFunctor idVertex = 𝟙 _ :=
    (functorSimplicialSetVertexEquiv _ _).apply_symm_apply _
  obtain ⟨h₁, h₂⟩ := presheafProductPostcomposition_vertex.{0, 1}
    admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1
    idVertex
  rw [hid, Category.id_comp] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- HTT Lemma 7.3.3.5 for `C = D = Δ[1]` and the ∞-topos `Y = P(Δ[1] × Δ[1])`. -/
theorem categoricalEquivalences_presheafProductPostcomposition_deltaOne :
    categoricalEquivalences (presheafProductPostcomposition.{0, 1}
      admitsFiniteColimits_op_deltaOne admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1
      (PresheafAmbient.presheaves.{0, 1} square)) :=
  categoricalEquivalences_presheafProductPostcomposition admitsFiniteColimits_op_deltaOne
    admitsFiniteColimits_op_deltaOne isFinal_v1 isFinal_v1 isInfinityTopos_presheaves_square

end

end HigherToposTheory.Examples.PresheafProductTopoi
