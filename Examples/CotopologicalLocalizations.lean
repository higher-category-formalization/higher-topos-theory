module

import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FilteredContractible
import all Examples.GeometricMorphismHomotopyDimension
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.PointedZeroObject

/-!
# Examples for HTT Proposition 6.5.2.16 and Definition 6.5.2.17

Both examples are accessible left exact localizations of the ∞-topos `spaces`.

1. The localization with all objects is cotopological.
2. The localization on the final objects is not cotopological. Its left adjoint inverts the
   monomorphism from the empty space to the point, which is not an equivalence. By HTT Proposition
   6.5.2.16 the left adjoint inverts a morphism which is not `∞`-connective.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension
open scoped Simplicial

namespace HigherToposTheoryExamples.CotopologicalLocalizations

noncomputable section

/-! ### All objects -/

private def all : ObjectProperty spaces.{0}.HomotopyCategory := ⊤

private theorem range_le_all :
    Subcomplex.range (𝟙 spaces.{0}) ≤ fullSubcategory spaces.{0} all := fun _ _ _ _ ↦ trivial

private def allIso : spaces.{0} ≅ (fullSubcategory spaces.{0} all : SSet.{1}) where
  hom := Subcomplex.lift (𝟙 _) range_le_all
  inv := (fullSubcategory spaces.{0} all).ι
  hom_inv_id := Subcomplex.lift_ι _ range_le_all
  inv_hom_id := (cancel_mono (fullSubcategory spaces.{0} all).ι).1
    ((congrArg ((fullSubcategory spaces.{0} all).ι ≫ ·) (Subcomplex.lift_ι _ range_le_all)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))

private theorem all_localization : IsAccessibleLeftExactLocalization all allIso.hom := by
  let : (fullSubcategory spaces.{0} all : SSet.{1}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨isQuasicategoryLeftAdjoint_of_iso allIso, isLeftExact_of_isIso _, Cardinal.aleph0, ?_⟩
  change IsKappaContinuousOfSize (allIso.hom ≫ allIso.inv) _
  rw [allIso.hom_inv_id]
  refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0,
    fun _ d ↦ exists_colimitDiagram_spaces d, fun _ c hc ↦ ?_⟩
  exact (congrArg IsColimitDiagram (Category.comp_id c)).mpr hc

-- The localization with all objects is cotopological.
example : IsCotopologicalLocalization all := by
  refine (all_localization.isCotopologicalLocalization_iff spacesTopos).2 fun s _ hs ↦ ?_
  exact isIso_homMk_of_edge_eq ((s.map allIso.hom).map allIso.inv) s rfl
    ((mapHomotopyCategory allIso.inv).map_isIso (homMk (s.map allIso.hom)))

/-! ### Final objects -/

private abbrev finals : ObjectProperty spaces.{0}.HomotopyCategory := stronglyFinal spaces.{0}

private abbrev Finals : SSet.{1} := fullSubcategory spaces.{0} finals

private local instance : Finals.Quasicategory := fullSubcategory_quasicategory _

private abbrev pt : Finals _⦋0⦌ := finalVertex isFinal_onePointSpace

private abbrev toPt : Finals ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private theorem toPt_equivalence : categoricalEquivalences toPt :=
  categoricalEquivalences.of_precomp (SSet.const pt) toPt
    (pointEquivalence isFinal_onePointSpace) (by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const pt ≫ toPt) (𝟙 _)]
    exact categoricalEquivalences.id_mem _)

private theorem isLimitDiagram_finals {K : SSet.{1}}
    (q : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ Finals) : IsLimitDiagram q := by
  have := quasicategory_stdSimplex.{1} 0
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences toPt_equivalence q).1
    (isLimitDiagram_point _)

/-- The left adjoint of the inclusion of the final objects: the constant functor. -/
private abbrev collapse : spaces.{0} ⟶ Finals := SSet.const pt

private theorem finals_localization : IsAccessibleLeftExactLocalization finals collapse := by
  have := quasicategory_stdSimplex.{1} 0
  have hι : AreHomotopic (fullSubcategory spaces.{0} finals).ι (toPt ≫ finalSpace) := by
    obtain ⟨s, hs, -⟩ := exists_homotopyInverse toPt_equivalence
    have hpt : (SSet.const pt : (Δ[0] : SSet.{1}) ⟶ Finals) ≫ toPt = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have h₁ := hs.comp_left (SSet.const pt : (Δ[0] : SSet.{1}) ⟶ Finals)
    rw [← Category.assoc, hpt, Category.id_comp, Category.comp_id] at h₁
    exact ((h₁.comp_left toPt).symm.trans hs).symm.comp_right (fullSubcategory spaces.{0} finals).ι
  refine ⟨toPoint_leftAdjoint.of_categoricalEquivalences (a := 𝟙 _)
    (categoricalEquivalences.id_mem _) toPt_equivalence ?_ ?_, ?_, Cardinal.aleph0, ?_⟩
  · rw [stdSimplex.isTerminalObj₀.hom_ext (collapse ≫ toPt) (𝟙 _ ≫ toPoint)]
    exact AreHomotopic.refl _
  · rwa [Category.comp_id]
  · exact isLeftExact_of_preservesFinalObjects_and_pullbackSquares
      (fun K hK p ↦ presheaves.finiteColimits_opSpaces.exists_colimitDiagram
        ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK) p)
      (fun _ _ ↦ (isFinal_iff_constCone _).2 (isLimitDiagram_finals _))
      (fun _ _ ↦ isLimitDiagram_finals _)
  · refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0,
      fun _ d ↦ exists_colimitDiagram_spaces d, fun hK c _ ↦ ?_⟩
    change IsColimitDiagram (SSet.const (spaces.ofKan onePointSpace.{0}))
    exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible
      hK.isWeaklyContractible (SSet.const _) (isIso_homMk_const_edge _) _ (SSet.comp_const _ _)).2
        (isIso_homMk_const_edge _)

/-- The inclusion of the empty space into the point is a monomorphism but no equivalence. -/
private theorem exists_emptyEdge :
    ∃ s : Edge (spaces.ofKan presheaves.emptySpace.{0}) (spaces.ofKan onePointSpace.{0}),
      IsMonomorphism s ∧ ¬ IsIso (homMk s) := by
  obtain ⟨s, h₁, h₀⟩ := isFinal_onePointSpace.exists_hom (spaces.ofKan presheaves.emptySpace.{0})
  refine ⟨Edge.mk s h₁ h₀,
    (isTruncatedObject_source_iff_isTruncatedMorphism presheaves.onePoint_truncated _).1
      presheaves.empty_truncated,
    fun h ↦ ?_⟩
  obtain ⟨t, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (inv (homMk (Edge.mk s h₁ h₀)))
  obtain ⟨p⟩ := (nonempty_edge_onePointSpace_iff _).1 ⟨t⟩
  change (spaces.vertexEquiv (spaces.ofKan presheaves.emptySpace.{0})).obj _⦋0⦌ at p
  rw [spaces.vertexEquiv_ofKan] at p
  exact PEmpty.elim p

private theorem isIso_finals {x y : Finals _⦋0⦌} (s : Edge x y) : IsIso (homMk s) := by
  have h (x : Finals _⦋0⦌) : Nonempty (IsTerminal (HomotopyCategory.mk x)) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1 ((isTruncatedObject_neg_two_iff_isFinal x).2
      ((isFinal_iff_constCone x).2 (isLimitDiagram_finals _)))).isTerminal_homotopyCategory
  exact isIso_of_isTerminal (h x).some (h y).some _

private theorem not_cotopological : ¬ IsCotopologicalLocalization finals := fun h ↦ by
  obtain ⟨s, hs, hs'⟩ := exists_emptyEdge
  exact hs' ((finals_localization.isCotopologicalLocalization_iff spacesTopos).1 h s hs
    (isIso_finals _))

-- The localization on the final objects is not cotopological, although it is accessible and left
-- exact. Its left adjoint inverts a morphism which is not `∞`-connective.
example : IsAccessibleLeftExactLocalization finals collapse ∧ ¬ IsCotopologicalLocalization finals ∧
    ∃ (x y : spaces.{0} _⦋0⦌) (s : Edge x y),
      IsIso (homMk (s.map collapse)) ∧ ¬ IsNConnective ⊤ s := by
  refine ⟨finals_localization, not_cotopological, ?_⟩
  have h := not_cotopological
  rw [finals_localization.isCotopologicalLocalization_iff_isNConnective spacesTopos] at h
  push Not at h
  exact h

end

end HigherToposTheoryExamples.CotopologicalLocalizations
