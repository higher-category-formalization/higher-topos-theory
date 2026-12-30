module

import HigherToposTheory.Chapter6.HypercoveringHypercompletion

/-!
Narrow-import test for `HigherToposTheory.Chapter6.HypercoveringHypercompletion` (HTT Lemma
6.5.3.4). Verifies that importing only `HigherToposTheory.Chapter6.HypercoveringHypercompletion`
suffices to elaborate the full signatures of HTT Lemma 6.5.3.4 and its companion declarations.
-/

open CategoryTheory MonoidalClosed SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HypercoveringHypercompletionImportTests

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : IsLeftExact F) {k : WithBot ℕ} {V : SimplicialObjectIn X}
    (hV : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) V) :
    IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) (V ≫ F) :=
  hV.postcomp_diagramDegreeAtMost_of_isLeftExact hF

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {F : X ⟶ Y} (hF : IsLeftExact F) {k : WithBot ℕ}
    {u₀ v₀ : (simplicialObjectCategory X) _⦋0⦌} {α : Edge u₀ v₀}
    (hα : IsCoskeletonUnit k α) :
    IsCoskeletonUnit k (α.map ((ihom (simplexCategoryNerve.{u}).op).map F)) :=
  hα.postcomp_of_isLeftExact hF

example {X Y : SSet.{u}} [X.Quasicategory] (hC : ConnectivityAmbient X)
    (hCount : SimplicialCoskeleton.AdmitsCountableLimits X)
    (hD : ∀ p : (simplexCategoryNerve.{u}).op ⟶ Y, ∃ c, IsInfinityColimit p c)
    (hV : ∀ {x y : X _⦋0⦌} (s : Edge x y), ∃ V : AugmentedSimplicialObjectIn X, IsCechNerveOf V s)
    {F : X ⟶ Y} (hF : IsLeftExact F)
    (hF' : ∀ q : simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⟶ X,
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    (h : ReflectsIsoOnMonomorphisms F) (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ F) ↔ IsHypercovering U :=
  h.isHypercovering_postcomp_iff hC hCount hD hV hF hF' U

example {X Y : SSet.{u + 1}} [X.Quasicategory] (f : GeometricMorphism.{u, u + 1} Y X)
    (h : ReflectsIsoOnMonomorphisms f.inverseImage) (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ f.inverseImage) ↔ IsHypercovering U :=
  f.isHypercovering_inverseImage_iff h U

example {X : SSet.{u + 1}} [X.Quasicategory] {P : ObjectProperty X.HomotopyCategory}
    {L : X ⟶ (fullSubcategory X P : SSet.{u + 1})}
    (h : IsCotopologicalLocalization P) (hL : IsAccessibleLeftExactLocalization P L)
    (U : SimplicialObjectIn X) :
    IsHypercovering (U ≫ L) ↔ IsHypercovering U :=
  h.isHypercovering_map_iff hL U

example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι)
    (U : SimplicialObjectIn X) :
    IsHypercovering U ↔ IsHypercovering (U ≫ L) :=
  hX.isHypercovering_hypercompletion_iff hL U

end HypercoveringHypercompletionImportTests

example : List Lean.Name := [
  ``HigherToposTheory.IsPointwiseRightKan.postcomp_diagramDegreeAtMost_of_isLeftExact,
  ``HigherToposTheory.IsCoskeletonUnit.postcomp_of_isLeftExact,
  ``HigherToposTheory.IsHypercovering.postcomp,
  ``HigherToposTheory.isHypercovering_postcomp_iff_of_isEffectiveEpimorphism_map_iff,
  ``HigherToposTheory.ReflectsIsoOnMonomorphisms.isHypercovering_postcomp_iff,
  ``HigherToposTheory.GeometricMorphism.isHypercovering_inverseImage_iff,
  ``HigherToposTheory.IsCotopologicalLocalization.isHypercovering_map_iff,
  ``HigherToposTheory.IsInfinityTopos.isHypercovering_hypercompletion_iff]
