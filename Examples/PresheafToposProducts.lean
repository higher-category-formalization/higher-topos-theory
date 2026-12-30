module

import HigherToposTheory.Chapter7.PresheafToposProducts
import all Examples.ProductFiniteLimits

/-!
Moving instance of **HTT Lemma 7.3.3.8** (`HigherToposTheory.Chapter7.PresheafToposProducts`)
with `C = Δ[1]` (final object `1`), non-trivial target ∞-topos `X = P(Δ[1])` equipped with the
evaluation geometric morphism `p_* = e_1 : P(Δ[1]) ⟶ S`, and `Y = P(Δ[1]; P(Δ[1]))`.

* `isGeometricPushforward_arrowEval`: evaluation at the final object `1 ∈ Δ[1]` is a geometric
  morphism `P(Δ[1]) ⟶ S`.
* `presheafToposProductComparison_deltaOne_id`: the comparison functor sends the identity
  geometric morphism of `P(Δ[1]; P(Δ[1]))` to `(e_1, P_*)`.
* `categoricalEquivalences_presheafToposProductComparison_deltaOne`:
  `Fun_*(Y, P(Δ[1]; P(Δ[1]))) ⟶ Fun_*(Y, P(Δ[1])) × Fun_*(Y, P(Δ[1]))` is a categorical
  equivalence.
* `hasSimplicialHomotopyInverse_presheafToposProductComparison_deltaOne`: the induced map on
  largest Kan complexes (`RTop` mapping spaces) is a simplicial homotopy equivalence.
* `categoricalEquivalences_funGeometricMorphismsProductComparison_deltaOne`: the same equivalence
  directly on `funGeometricMorphisms`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.PresheafProductTopoi
open HigherToposTheory.PresheafToposProducts
open HigherToposTheory.Examples.ProductFiniteLimits
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafToposProducts

noncomputable section

/-- The non-trivial ∞-topos `X = P(Δ[1])` of presheaves of spaces on the 1-simplex. -/
abbrev arrowPresheaves : SSet.{1} := presheaves (Δ[1] : SSet.{0})

/-- The ∞-topos `P(Δ[1]; P(Δ[1]))` of `P(Δ[1])`-valued presheaves on `Δ[1]`. -/
abbrev nestedArrowPresheaves : SSet.{1} := presheavesWith.{1, 0} arrowPresheaves (Δ[1] : SSet.{0})

/-- `P(Δ[1])` is an ∞-topos. -/
theorem isInfinityTopos_arrowPresheaves : IsInfinityTopos.{0, 1} arrowPresheaves :=
  isInfinityTopos_presheavesWith isInfinityTopos_spaces.{0} (Δ[1] : SSet.{0})

/-- `P(Δ[1]; P(Δ[1]))` is an ∞-topos. -/
theorem isInfinityTopos_nestedArrowPresheaves : IsInfinityTopos.{0, 1} nestedArrowPresheaves :=
  isInfinityTopos_presheavesWith isInfinityTopos_arrowPresheaves (Δ[1] : SSet.{0})

/-- Evaluation at the final vertex `1 ∈ Δ[1]` is a geometric morphism `P(Δ[1]) ⟶ S`. -/
theorem isGeometricPushforward_arrowEval :
    IsGeometricPushforward (evalAtFinal (Δ[1] : SSet.{0}) v1 spaces.{0} :
      arrowPresheaves ⟶ spaces.{0}) :=
  isGeometricPushforward_evalAtFinal (Δ[1] : SSet.{0}) isFinal_v1
    isInfinityTopos_spaces.{0}.admitsFiniteColimits_op

/-- The identity geometric morphism of `P(Δ[1]; P(Δ[1]))`. -/
def idVertex :
    (geometricMorphisms nestedArrowPresheaves nestedArrowPresheaves : SSet.{1}) _⦋0⦌ :=
  have := isInfinityTopos_nestedArrowPresheaves.quasicategory_ambient
  geometricPushforwardVertex (𝟙 _) ⟨𝟙 _,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Category.comp_id]; exact AreHomotopic.refl _)
      (by rw [Category.comp_id]; exact AreHomotopic.refl _),
    isLeftExact_of_isIso (𝟙 _)⟩

/-- The comparison functor sends the identity of `P(Δ[1]; P(Δ[1]))` to `(e_1, P_*)`. -/
theorem presheafToposProductComparison_deltaOne_id :
    geometricVertexFunctor ((presheafToposProductComparison (Δ[1] : SSet.{0}) isFinal_v1
        isInfinityTopos_arrowPresheaves isGeometricPushforward_arrowEval
        nestedArrowPresheaves).app (op ⦋0⦌) idVertex).1 =
      evalAtFinal (Δ[1] : SSet.{0}) v1 arrowPresheaves ∧
    geometricVertexFunctor ((presheafToposProductComparison (Δ[1] : SSet.{0}) isFinal_v1
        isInfinityTopos_arrowPresheaves isGeometricPushforward_arrowEval
        nestedArrowPresheaves).app (op ⦋0⦌) idVertex).2 =
      presheavesPostcomp (Δ[1] : SSet.{0})
        (evalAtFinal (Δ[1] : SSet.{0}) v1 spaces.{0} : arrowPresheaves ⟶ spaces.{0}) := by
  have hid : geometricVertexFunctor idVertex = 𝟙 _ :=
    (functorSimplicialSetVertexEquiv _ _).apply_symm_apply _
  obtain ⟨h₁, h₂⟩ := presheafToposProductComparison_vertex (Δ[1] : SSet.{0}) isFinal_v1
    isInfinityTopos_arrowPresheaves isGeometricPushforward_arrowEval idVertex
  rw [hid, Category.id_comp] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- HTT Lemma 7.3.3.8 for `C = Δ[1]`, `X = P(Δ[1])`, and `Y = P(Δ[1]; P(Δ[1]))`. -/
theorem categoricalEquivalences_presheafToposProductComparison_deltaOne :
    SSet.categoricalEquivalences (presheafToposProductComparison (Δ[1] : SSet.{0}) isFinal_v1
      isInfinityTopos_arrowPresheaves isGeometricPushforward_arrowEval
      nestedArrowPresheaves) :=
  categoricalEquivalences_presheafToposProductComparison admitsFiniteColimits_op_deltaOne
    isFinal_v1 isInfinityTopos_arrowPresheaves isInfinityTopos_nestedArrowPresheaves
    isGeometricPushforward_arrowEval

/-- Mapping-space (`RTop` product) consequence for `C = Δ[1]`, `X = P(Δ[1])`, and
`Y = P(Δ[1]; P(Δ[1]))`. -/
theorem hasSimplicialHomotopyInverse_presheafToposProductComparison_deltaOne :
    HasSimplicialHomotopyInverse (equivalenceCoreMap
      (presheafToposProductComparison (Δ[1] : SSet.{0}) isFinal_v1
        isInfinityTopos_arrowPresheaves isGeometricPushforward_arrowEval
        nestedArrowPresheaves)) :=
  hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafToposProductComparison
    admitsFiniteColimits_op_deltaOne isFinal_v1 isInfinityTopos_arrowPresheaves
    isInfinityTopos_nestedArrowPresheaves isGeometricPushforward_arrowEval

/-- The `funGeometricMorphisms` comparison for `C = Δ[1]`, `X = P(Δ[1])`, and
`Y = P(Δ[1]; P(Δ[1]))`. -/
theorem categoricalEquivalences_funGeometricMorphismsProductComparison_deltaOne :
    SSet.categoricalEquivalences (funGeometricMorphismsProductComparison (Δ[1] : SSet.{0})
      isFinal_v1 isInfinityTopos_arrowPresheaves isInfinityTopos_nestedArrowPresheaves
      isGeometricPushforward_arrowEval) :=
  categoricalEquivalences_funGeometricMorphismsProductComparison admitsFiniteColimits_op_deltaOne
    isFinal_v1 isInfinityTopos_arrowPresheaves isInfinityTopos_nestedArrowPresheaves
    isGeometricPushforward_arrowEval

end

end HigherToposTheory.Examples.PresheafToposProducts
