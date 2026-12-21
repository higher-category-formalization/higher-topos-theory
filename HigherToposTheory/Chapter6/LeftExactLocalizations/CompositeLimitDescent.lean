module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.UnitComparisonDescent
public import HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion
public import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
public import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits

set_option backward.isDefEq.respectTransparency false in
/-- Once the actual apex comparison is inverted, an equivalence cylinder for
the counit identifies the image of the supplied cone with a limiting cone. -/
theorem isLimitDiagram_image_of_inverted_unitComparison_by_reflection {K X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G)
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit) (hG : SimplicialMap.IsFullyFaithful G)
    (c : sJoin (Δ[0] : SSet.{u}) K ⟶ X) (d : sJoin (Δ[0] : SSet.{u}) K ⟶ Y)
    (hd : IsLimitDiagram d)
    (q : sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hBase : sJoinInr (Δ[0] : SSet.{u}) K ≫ q =
      unitArrowDiagram η (sJoinInr (Δ[0] : SSet.{u}) K ≫ c))
    (hSource : q ≫ arrowEndpoint X 0 = c)
    (hTarget : q ≫ arrowEndpoint X 1 = d ≫ G)
    (hApex : comparisonArrowAt q ((sJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) ∈ invertedArrows L) :
    IsLimitDiagram (c ≫ L) := by
  have hLocal := unitComparison_inverted_at_vertices η hη hG _ q hBase hApex
  have hR : ∀ x, comparisonArrowAt q x ∈ invertedArrows (L ≫ G) := by
    intro x
    obtain ⟨h⟩ := hLocal x
    change Nonempty (Edge.mk' (SSet.yonedaEquiv (comparisonArrowAt q x ≫ L ≫ G))).InvStruct
    exact ⟨(h.map G).ofEq (by
      rw [Edge.mk'_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc])⟩
  have hh := isLimitDiagram_image_iff_of_inverted_comparison (L ≫ G) q hR
  simp only [← Category.assoc q, hSource, hTarget] at hh
  have hDG : IsLimitDiagram (d ≫ G) := hAdj.isLimitDiagram_comp d hd
  let D := unitArrowDiagram η (d ≫ G)
  have hD : ∀ x, comparisonArrowAt D x ∈ invertedArrows (𝟙 X) := by
    intro x
    change comparisonArrowAt (unitArrowDiagram η (d ≫ G)) x ∈ invertedArrows (𝟙 X)
    rw [comparisonArrowAt_unit]
    change Nonempty (Edge.mk' (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (η.component (G.app (op ⦋0⦌) (d.app (op ⦋0⦌) x))).edge ≫ 𝟙 X))).InvStruct
    obtain ⟨h⟩ := η.component_invStruct_at_right_image hη hG (d.app (op ⦋0⦌) x)
    exact ⟨h.ofEq (by rw [Edge.mk'_edge, Category.comp_id, Equiv.apply_symm_apply])⟩
  have hD' := isLimitDiagram_image_iff_of_inverted_comparison (𝟙 X) D hD
  change IsLimitDiagram (unitArrowDiagram η (d ≫ G) ≫ arrowEndpoint X 0 ≫ 𝟙 X) ↔
    IsLimitDiagram (unitArrowDiagram η (d ≫ G) ≫ arrowEndpoint X 1 ≫ 𝟙 X) at hD'
  simp only [unitArrowDiagram_zero,
    unitArrowDiagram_one, Category.comp_id] at hD'
  have hImage := hh.2 (hD'.1 hDG)
  exact isLimitDiagram_of_fullyFaithful hG (c ≫ L) (by
    simpa only [Category.assoc] using hImage)

/-- Assembly of the reverse implication from cospan limits in the target
and inversion of the actual apex comparisons. -/
theorem isLeftExact_of_inverted_cospan_comparisons_by_reflection {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {G : Y ⟶ X}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hG : SimplicialMap.IsFullyFaithful G)
    (η : AdjunctionUnitTransformation L G) (hη : η.IsUnit)
    (hX : AdmitsFiniteColimits X.op)
    (hY : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ Y,
      ∃ d : sJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ Y,
        sJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ d = p ∧ IsLimitDiagram d)
    (hComparison : ∀ (c : sJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ X)
      (d : sJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ Y),
      IsLimitDiagram c → IsLimitDiagram d →
      sJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ d =
        (sJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ c) ≫ L →
      ∃ q : sJoin (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
        sJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ q =
          unitArrowDiagram η (sJoinInr (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ c) ∧
        q ≫ arrowEndpoint X 0 = c ∧ q ≫ arrowEndpoint X 1 = d ≫ G ∧
        comparisonArrowAt q ((sJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) ∈ invertedArrows L) :
    IsLeftExact L := by
  have hLoc : IsLocalizationFunctor L := ⟨G, hAdj, hG⟩
  apply isLeftExact_of_preservesFinalObjects_and_pullbackSquares hX hLoc.isFinal_image
  intro σ hσ
  let c := horn22LeftConeIsoSquare.hom ≫ σ
  have hc : IsLimitDiagram c := hσ
  obtain ⟨d, hd_base, hd⟩ := hY ((sJoinInr _ _ ≫ c) ≫ L)
  obtain ⟨q, hBase, hSource, hTarget, hApex⟩ := hComparison c d hc hd hd_base
  have h := isLimitDiagram_image_of_inverted_unitComparison_by_reflection hAdj η hη hG c d hd q
    hBase hSource hTarget hApex
  change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ σ ≫ L)
  exact (Category.assoc horn22LeftConeIsoSquare.hom σ L) ▸ h

end HigherToposTheory
