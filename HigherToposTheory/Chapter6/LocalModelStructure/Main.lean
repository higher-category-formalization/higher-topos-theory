module

public import HigherToposTheory.Chapter6.LocalModelStructure.PushoutStability

/-!
# The local model structure on simplicial presheaves

[HTT Proposition 6.5.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683) (Jardine;
April 9, 2017, printed pp. 665–666). For a small category `C` with a Grothendieck topology `J`,
the category `Cᵒᵖ ⥤ SSet.{u}` of simplicial presheaves carries a left proper, combinatorial,
simplicial model structure whose

* `(C)` cofibrations are the injective cofibrations: `F(c) ⟶ G(c)` is a cofibration (a
  monomorphism) of simplicial sets for every object `c`;
* `(W)` weak equivalences are the local equivalences `IsLocalEquivalence J`: every square from
  `∂𝔻 n ↪ 𝔻 n` into `|F(c)| ⟶ |G(c)|` admits, over a family generating a covering sieve of `c`,
  a lift making the upper triangle commute and the lower triangle commute up to a homotopy fixed
  on `∂𝔻 n`.

The proof follows the parenthetical route of the source, through HTT Proposition A.2.6.15
(`exists_localModelStructure_of_pushoutStable`): the class `(W)` is perfect, and its cobase
change along monomorphisms (`localEquivalencesPushoutStable`) is established by Boolean
localization.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.LocalModelStructure

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- **HTT Proposition 6.5.2.1 (Jardine).** For a small site `(C, J)`, the category of simplicial
presheaves `Cᵒᵖ ⥤ SSet.{u}` carries a model structure whose cofibrations are the injective
cofibrations (objectwise cofibrations of simplicial sets) and whose weak equivalences are the local
equivalences of clause `(W)`. It is left proper, combinatorial, and simplicial for the standard
enrichment `Map(F, G)_n = Hom(F ⊗ Δ[n], G)`. -/
theorem exists_localModelStructure :
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    letI := diagramSimplicialEnrichment Cᵒᵖ
    ∃ M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}), letI := M
      cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u} ∧
      weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J ∧
      IsLeftProper (Cᵒᵖ ⥤ SSet.{u}) ∧
      IsCombinatorialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}) ∧
      IsSimplicialModelCategory.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
  exists_localModelStructure_of_pushoutStable J (localEquivalencesPushoutStable J)

end HigherToposTheory.LocalModelStructure
