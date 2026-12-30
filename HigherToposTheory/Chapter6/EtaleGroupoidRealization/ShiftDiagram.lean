module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VerticalSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.LTopRTopDuality

/-!
# The equivalence of shifted diagrams in HTT 6.3.5.13 (b″), p. 625

For the shift see Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

set_option backward.isDefEq.respectTransparency false

/-- For the very section produced by the shift, the classifier of its relative
slice gives an equivalence between its restrictions at zero and one. -/
private theorem shiftedDiagram
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {E : SSet.{u + 2}} (p : E ⟶ Base) (hp : IsBicartesianFibration p)
    (one : {s : (cartesianSections p : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections p : SSet.{u + 2}) s})
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange p e)
    (hclass : IsCartesianClassifiedBy p (label X)) :
    ∃ (b : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ E) (hb : b ≫ p = β₀)
      (U : (cartesianSections p : SSet.{u + 2}) _⦋0⦌),
      Vertical p b ∧
      SSet.ι₁ ≫ (lifted p b hb).left ≫ pullback.fst p baseCylinder = sectionMap p U ∧
      ∀ χ : Base.{u + 2} ⊗ Δ[1] ⟶ catInfinity.{u + 1},
        ClassifiesLargeCocartesianFibration (sliceMap p b hb) χ →
        (functionSpaceVertexEquiv _ _).symm (edgeSource (curry χ)) = SSet.ι₀ ≫ χ ∧
        (functionSpaceVertexEquiv _ _).symm (edgeTarget (curry χ)) = SSet.ι₁ ≫ χ ∧
        IsEquivalenceEdge (curry χ) := by
  obtain ⟨b, hb, U, hv, hU, ht⟩ := shiftedVertical X hX p hp one hBC hclass
  refine ⟨b, hb, U, hv, hU, fun χ hχ ↦ ⟨curry_vertex χ _, curry_vertex χ _, ?_⟩⟩
  rw [isEquivalenceEdge_iff_pointwise, uncurry_curry]
  intro j
  obtain ⟨_, _, ⟨_, L, _, _, _, hL, _⟩, hAll⟩ := ht j
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      verticalEdge j ≫ χ = catInfinityEdgeOf F :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  obtain ⟨a, d, ha, hd, hw⟩ := hχ.areEquivalentFunctors_edge (verticalEdge j) hL hF
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 D.2
  change IsEquivalenceEdge (verticalEdge j ≫ χ)
  rw [hF]
  apply (isIso_homMk_catInfinity_iff_categoricalEquivalences F).2
  apply (categoricalEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} F).1
  exact categoricalEquivalences.of_precomp a _ ha
    ((categoricalEquivalences_iff_of_areHomotopic hw).1
      (categoricalEquivalences.comp_mem L d (hAll L hL) hd))

end HigherToposTheory.ShiftSection
