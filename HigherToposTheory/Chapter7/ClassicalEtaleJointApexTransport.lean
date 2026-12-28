module

import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone
import all HigherToposTheory.Chapter7.HypercoverColimitApex
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization

/-! Apex and leg readback for restriction of the original coefficient class. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open SliceClassification HypercoverInitiality HypercoverDisplayedColimit
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison (coneApex_restrict)

universe v

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev coneApexRestrictionIso {A T : SSet.{v + 1}} (i : A ⟶ T)
    (q : simplicialRightCone T ⟶ spaces.{v}) :
    HomotopyCategory.mk (colimitConeApex (simplicialRightConeFunctor.map i ≫ q)) ≅
      HomotopyCategory.mk (colimitConeApex q) :=
  eqToIso (congrArg HomotopyCategory.mk (coneApex_restrict i q))

private abbrev coneCoefficientAtApex {T : SSet.{v + 1}}
    {q r : simplicialRightCone T ⟶ spaces.{v}} (H : SSet.Homotopy q r) :=
  apexCast q ≫ homMk (homEdge H (simplicialRightConeVertex T)) ≫ inv (apexCast r)

private theorem coneCoefficientAtApex_restrict {A T : SSet.{v + 1}} (i : A ⟶ T)
    {q r : simplicialRightCone T ⟶ spaces.{v}} (H : SSet.Homotopy q r) :
    coneCoefficientAtApex (homotopyPrecomp (simplicialRightConeFunctor.map i) H) ≫
        (coneApexRestrictionIso i r).hom =
      (coneApexRestrictionIso i q).hom ≫ coneCoefficientAtApex H := by
  let l := simplicialRightConeFunctor.map i
  let a := simplicialRightConeVertex A
  let t := simplicialRightConeVertex T
  let H' := homotopyPrecomp l H
  have hj : l.app (op ⦋0⦌) a = t := simplicialRightConeVertex_map i
  have hv (g : simplicialRightCone T ⟶ spaces.{v}) :
      (l ≫ g).app (op ⦋0⦌) a = g.app (op ⦋0⦌) t :=
    congrArg (fun x ↦ g.app (op ⦋0⦌) x) hj
  have he : (homEdge H' a).edge = (homEdge H t).edge := by
    rw [homEdge_homotopyPrecomp]
    exact congrArg (fun j ↦ (homEdge H j).edge) hj
  have hc := eqToHom_homMk_eqToHom (homEdge H t) (homEdge H' a) he.symm
    (congrArg HomotopyCategory.mk (hv q)) (congrArg HomotopyCategory.mk (hv r).symm)
  change (apexCast (l ≫ q) ≫ homMk (homEdge H' a) ≫ inv (apexCast (l ≫ r))) ≫
      (coneApexRestrictionIso i r).hom =
      (coneApexRestrictionIso i q).hom ≫ (apexCast q ≫ homMk (homEdge H t) ≫ inv (apexCast r))
  rw [← hc]
  simp only [coneApexRestrictionIso, eqToIso.hom, apexCast, inv_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans]

private theorem coneLeg_restrict_class {A T : SSet.{v + 1}} (i : A ⟶ T)
    (q : simplicialRightCone T ⟶ spaces.{v}) (a : A _⦋0⦌) :
    homMk (colimitConeLeg (simplicialRightConeFunctor.map i ≫ q) a) ≫
        (coneApexRestrictionIso i q).hom =
      eqToHom (congrArg (fun d : A ⟶ spaces.{v} ↦ HomotopyCategory.mk (d.app (op ⦋0⦌) a))
        (colimitConeDiagram_restrict i q rfl)) ≫
        homMk (colimitConeLeg q (i.app (op ⦋0⦌) a)) := by
  let l := simplicialRightConeFunctor.map i
  let j := i.app (op ⦋0⦌) a
  have he : (colimitConeLeg (l ≫ q) a).edge = (colimitConeLeg q j).edge :=
    congrArg (fun x ↦ q.app (op ⦋1⦌) x) (rightConeEdge_reindex i a)
  have h := eqToHom_homMk_eqToHom (colimitConeLeg q j) (colimitConeLeg (l ≫ q) a) he.symm
    (congrArg (fun d : A ⟶ spaces.{v} ↦ HomotopyCategory.mk (d.app (op ⦋0⦌) a))
      (colimitConeDiagram_restrict i q rfl)) (congrArg HomotopyCategory.mk (coneApex_restrict i q).symm)
  simpa only [coneApexRestrictionIso, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id] using (congrArg (· ≫ (coneApexRestrictionIso i q).hom) h).symm

end

end HigherToposTheory.HoyoisTestSpaceNaturality
