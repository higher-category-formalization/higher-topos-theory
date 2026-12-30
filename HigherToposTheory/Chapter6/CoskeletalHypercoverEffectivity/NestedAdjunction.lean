module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Induction
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NerveIndex
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Units of nested truncations

For cutoffs `n ≤ m`, the unit of the `m`-truncation adjunction is an equivalence on an
`n`-coskeleton. Hence the matching maps of `cosk_n U` above degree `n` are effective
epimorphisms (HTT 6.5.3.9).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.SimplicialCoskeleton
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem bound_mono {n m : WithBot ℕ} (h : n ≤ m) :
    diagramDegreeAtMost.{u} n ≤ diagramDegreeAtMost m := by
  intro x hx
  exact hx.trans h

/-- The unit of a larger truncation is an equivalence when evaluated on a
coskeleton for a smaller truncation. -/
theorem isIso_unitAt_cosk_of_le {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) {n m : WithBot ℕ} (hnm : n ≤ m)
    (N : MatchingAdjunction n X) (M : MatchingAdjunction m X) (U : SimplicialObjectIn X) :
    IsIso (HomotopyCategory.homMk (M.unitAt (N.cosk U))) := by
  let B := (simplexCategoryNerve.{u}).op
  let A := truncatedIndex.{u} n
  let C := truncatedIndex.{u} m
  let P := diagramDegreeAtMost.{u} n
  let Q := diagramDegreeAtMost.{u} m
  let i := inclusion m
  let j := inclusion n
  let P' := P.inverseImage (mapHomotopyCategory i)
  let A' := (fullSubcategory C P' : SSet.{u})
  let k := (fullSubcategory C P').ι
  let E := nestedSubcategoryIso (bound_mono hnm)
  let : (simplexCategoryNerve.{u}).Quasicategory := inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : B.Quasicategory := quasicategory_op
  let : C.Quasicategory := fullSubcategory_quasicategory Q
  let : A'.Quasicategory := fullSubcategory_quasicategory P'
  let : ((ihom B).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom C).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A').obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hC : IsKappaSmall C (Cardinal.aleph.{u} 1) :=
    IsKappaSmall.of_mono (f := i) countablySmall_simplexCategoryNerve_op
  obtain ⟨R', hR', _, _⟩ := exists_rightSection P' hC hX
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hR'
  let Lm := mapHomotopyCategory (restriction m X)
  let Rm := mapHomotopyCategory M.right.extension
  let Ln := mapHomotopyCategory (restriction n X)
  let Rn := mapHomotopyCategory N.right.extension
  let L' := mapHomotopyCategory ((pre k).app X)
  let R'' := mapHomotopyCategory R'
  let F := mapHomotopyCategory ((pre E.inv).app X)
  let G := mapHomotopyCategory ((pre E.hom).app X)
  let EF : ((ihom A').obj X).HomotopyCategory ≌ ((ihom A).obj X).HomotopyCategory := {
    functor := F
    inverse := G
    unitIso := (eqToIso (by
      change mapHomotopyCategory ((pre E.inv).app X) ⋙ mapHomotopyCategory ((pre E.hom).app X) =
        𝟭 ((ihom A').obj X).HomotopyCategory
      rw [← mapHo_comp, ← NatTrans.comp_app, ← pre_map, E.hom_inv_id, pre_id]
      exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))).symm
    counitIso := eqToIso (by
      change mapHomotopyCategory ((pre E.hom).app X) ⋙ mapHomotopyCategory ((pre E.inv).app X) =
        𝟭 ((ihom A).obj X).HomotopyCategory
      rw [← mapHo_comp, ← NatTrans.comp_app, ← pre_map, E.inv_hom_id, pre_id]
      exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))
    functor_unitIso_comp x := by simp [eqToHom_map] }
  let am : Lm ⊣ Rm := ordinaryAdjunction M.unit M.isUnit
  let an : Ln ⊣ Rn := ordinaryAdjunction N.unit N.isUnit
  let aq : L' ⊣ R'' := ordinaryAdjunction η' hη'
  have hE : E.inv ≫ k ≫ i = j := by
    have h : E.hom ≫ j = k ≫ i := pullPropertyMap_ι i P
    rw [← h, Iso.inv_hom_id_assoc]
  have hL : (Lm ⋙ L') ⋙ F = Ln := by
    change (mapHomotopyCategory ((pre i).app X) ⋙ mapHomotopyCategory ((pre k).app X)) ⋙
      mapHomotopyCategory ((pre E.inv).app X) = mapHomotopyCategory ((pre j).app X)
    rw [← mapHo_comp, ← mapHo_comp, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← pre_map, ← pre_map]
    exact congrArg (fun t : A ⟶ B ↦ mapHomotopyCategory ((pre t).app X)) hE
  let a : Ln ⊣ G ⋙ R'' ⋙ Rm := (am.comp (aq.comp EF.toAdjunction)).ofNatIsoLeft
    ((CategoryTheory.Functor.associator Lm L' F).symm ≪≫ eqToIso hL)
  let e := an.rightAdjointUniq a
  have hm : Rm ⋙ Lm = 𝟭 ((ihom C).obj X).HomotopyCategory := by
    change mapHomotopyCategory M.right.extension ⋙ mapHomotopyCategory (restriction m X) = _
    rw [← mapHo_comp, M.right.restriction_eq]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  let : IsIso am.counit := am.isIso_counit_of_iso (eqToIso hm)
  let ff := am.fullyFaithfulROfIsIsoCounit
  let : Rm.Full := ff.full
  let : Rm.Faithful := ff.faithful
  let u := HomotopyCategory.mk (functionSpaceVertexEquiv B X U)
  have hIso := am.isIso_unit_app_of_iso (e.app (Ln.obj u))
  have hu : Rn.obj (Ln.obj u) = HomotopyCategory.mk (functionSpaceVertexEquiv B X (N.cosk U)) := by
    change (mapHomotopyCategory N.right.extension).obj
      ((mapHomotopyCategory (restriction n X)).obj (HomotopyCategory.mk (functionSpaceVertexEquiv B X U))) = _
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, functionSpaceVertexEquiv_pre]
    congr 1
    exact (Equiv.apply_symm_apply _ _).symm
  rw [hu] at hIso
  change IsIso ((ordinaryAdjunction M.unit M.isUnit).unit.app
    (HomotopyCategory.mk (functionSpaceVertexEquiv B X (N.cosk U)))) at hIso
  rw [ordinaryAdjunction_unit_app] at hIso
  exact isIso_homMk_of_edge_eq (M.unit.component _) (M.unitAt (N.cosk U)) rfl hIso


/-- All matching maps above the degree of a coskeleton are effective
epimorphisms because their actual units are equivalences. -/
theorem isEffectiveEpimorphism_matchingMap_cosk_high {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) (R : ∀ k, MatchingAdjunction k X)
    (U : SimplicialObjectIn X) {n k : ℕ} (h : n ≤ k) :
    IsEffectiveEpimorphism (matchingMap R ((R (n : ℕ)).cosk U) (k + 1)) := by
  let V := (R (n : ℕ)).cosk U
  let η := (R (k : ℕ)).unitAt V
  let E := diagramEvaluation (SSet.const (simplexDegreeVertex.{u} (k + 1))) X
  let : IsIso (HomotopyCategory.homMk η) := isIso_unitAt_cosk_of_le hX
    (WithBot.coe_le_coe.mpr h) _ _ U
  have hIso : IsIso (HomotopyCategory.homMk (η.map E)) := by
    change IsIso ((mapHomotopyCategory E).map (HomotopyCategory.homMk η))
    infer_instance
  exact isEffectiveEpimorphism_of_isIso _
    (isIso_homMk_of_edge_eq (η.map E) (matchingMap R V (k + 1)) rfl hIso)

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
