module

import HigherToposTheory.Chapter7.CompactCommaDiagonalLocalizedColimit
import HigherToposTheory.Chapter7.CompactCommaSiteColimitApex
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import all Examples.CompactArrowPointComma

/-! The selected actual compact-comma colimit for the moving empty-to-point
site parameter supplies the localized adjunction from a diagonal realization.
For the identity localization, the pointwise image condition is automatic. -/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.LeftExactInfinityCategories (isLeftExact_id)
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open scoped Simplicial

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let P := functorSimplicialSet S spaces.{0}
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      ∀ (I : ((ihom (simplexCategoryNerve.{1}).op).obj P) _⦋0⦌),
        let B := (InternalLeftFibration.overSimplicialObject
          (InternalLeftFibration.imageDiagram (𝟙 P) I) : SSet.{1})
        let E := (InternalLeftFibration.overSimplicialObject I : SSet.{1})
        let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq.1)
        let r := relativeDiagramCoreDiagonalPresheafRestriction hq.1
        ∀ (realize : B ⟶ functorSimplicialSet D.op spaces.{0}) (d : P ⟶ B),
          SimplicialMap.IsFullyFaithful realize → IsLeftExact realize →
          AreHomotopic (d ≫ realize) ((pre q).app spaces.{0} ≫ r) →
          ∃ (δ : P ⟶ E) (g : E ⟶ P), IsQuasicategoryLeftAdjoint g δ ∧ IsLeftExact g := by
  intro S P
  let : P.Quasicategory := functorSimplicialSet_quasicategory S spaces.{0}
  obtain ⟨χ, J, q, -, hq, hApex⟩ :=
    exists_leftExact_relativeColimit_compactArrowPointComma isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro I B E D r realize d hFF hLex hd
  obtain ⟨c, hF, -⟩ := hApex
  have hP : AdmitsFiniteColimits P.op :=
    FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom S spaces.{0}
      isInfinityTopos_spaces.admitsFiniteColimits_op
  have hId : IsQuasicategoryLeftAdjoint (𝟙 P) (𝟙 P) :=
    isQuasicategoryLeftAdjoint_of_iso (Iso.refl P)
  have hIdFF : SimplicialMap.IsFullyFaithful (𝟙 P) :=
    categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso _)
  have hImage (y : P.HomotopyCategory) : (mapHomotopyCategory (𝟙 P)).essImage y := by
    refine ⟨y, ⟨eqToIso ?_⟩⟩
    cases y using HomotopyCategory.rec
    rfl
  have h := exists_leftExact_localizedRelativeColimitApex_of_diagonalRealization hq
    hP hId (isLeftExact_id P) hIdFF I realize hFF hLex d
    (by simpa only [Category.id_comp] using hd)
    (fun _ _ ↦ hImage _) c hF
  obtain ⟨_j, -, -, -, δ, -, hAdj, hExact⟩ := h
  exact ⟨δ, _, hAdj, hExact⟩
