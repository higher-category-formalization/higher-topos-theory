module

public import HigherToposTheory.Chapter2.FinalVertexSubcategory
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison

import HigherToposTheory.Chapter2.ArrowBifibrations
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks

/-!
# Pointed objects

[HTT Lemma 7.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743).
For any chosen final vertex, its ordinary undercategory includes into the
full subcategory of pointed arrows by a categorical equivalence.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The arrows with final source, as a subcomplex of the original arrow simplicial set. -/
def pointedObjects (C : SSet.{u}) : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  (fullSubcategory C (stronglyFinal C)).preimage (arrowEndpoint C 0)

/-- The pointed arrows form the full subcategory selected by their source. -/
theorem pointedObjects_eq_fullSubcategory (C : SSet.{u}) :
    pointedObjects C = fullSubcategory _ (fun x ↦
      stronglyFinal C ((mapHomotopyCategory (arrowEndpoint C 0)).obj x)) := by
  ext d x
  change (∀ v : ⦋0⦌ ⟶ d.unop,
      stronglyFinal C (HomotopyCategory.mk (C.map v.op ((arrowEndpoint C 0).app d x)))) ↔ _
  rw [mem_fullSubcategory_obj]
  exact forall_congr' (fun v ↦ by
    change stronglyFinal C (HomotopyCategory.mk (C.map v.op ((arrowEndpoint C 0).app d x))) ↔
      stronglyFinal C (HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌)
        (((ihom (Δ[1] : SSet.{u})).obj C).map v.op x)))
    rw [← NatTrans.naturality_apply])

/-- Source evaluation with codomain the subcategory of final vertices. -/
def pointedObjectsSource (C : SSet.{u}) :
    (pointedObjects C : SSet.{u}) ⟶ (fullSubcategory C (stronglyFinal C) : SSet.{u}) :=
  (fullSubcategory C (stronglyFinal C)).fromPreimage (arrowEndpoint C 0)

/-- The forgetful map from pointed objects evaluates the underlying arrow at its target. -/
@[expose] def pointedObjectsTarget (C : SSet.{u}) : (pointedObjects C : SSet.{u}) ⟶ C :=
  (pointedObjects C).ι ≫ arrowEndpoint C 1

/-- The pointed arrow subcategory is cut out by the actual source evaluation. -/
theorem isPullback_pointedObjects (C : SSet.{u}) :
    IsPullback (pointedObjects C).ι (pointedObjectsSource C) (arrowEndpoint C 0)
      (fullSubcategory C (stronglyFinal C)).ι :=
  (SSet.Subcomplex.isPullback_fromPreimage _ _).flip

/-- The chosen final vertex as a map into the full subcategory of final vertices. -/
def finalVertexPoint {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C (stronglyFinal C) : SSet.{u}) :=
  SSet.const ⟨t, (mem_fullSubcategory_obj_zero _ _).2 ((stronglyFinal_iff_isFinal _).2 ht)⟩

@[reassoc (attr := simp)]
theorem finalVertexPoint_ι {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    finalVertexPoint ht ≫ (fullSubcategory C (stronglyFinal C)).ι = SSet.const t := by
  unfold finalVertexPoint
  rw [SSet.const_comp]
  rfl

private theorem categoricalEquivalences_finalVertexPoint {C : SSet.{u}} {t : C _⦋0⦌}
    (ht : IsFinal C t) : categoricalEquivalences (finalVertexPoint ht) := by
  let F : SSet.{u} := fullSubcategory C (stronglyFinal C)
  have h := (fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩).2
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have hF : categoricalEquivalences (terminal.from F) := categoricalEquivalence_of_rlp_monomorphisms h
  apply categoricalEquivalences.of_postcomp (finalVertexPoint ht) (terminal.from F) hF
  rw [show finalVertexPoint ht ≫ terminal.from F = terminal.from Δ[0] from terminal.hom_ext _ _]
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  rw [show terminal.from (Δ[0] : SSet.{u}) = e.hom from terminal.hom_ext _ _]
  exact categoricalEquivalences.of_isIso e.hom

/-- Include the actual strict source fiber by keeping its underlying arrows. -/
def fixedSourceArrowsToPointed {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedSourceArrows t ⟶ (pointedObjects C : SSet.{u}) :=
  (isPullback_pointedObjects C).lift (fixedSourceArrowsInclusion t)
    (pullback.snd (arrowEndpoint C 0) (SSet.const t) ≫ finalVertexPoint ht) (by
      change pullback.fst (arrowEndpoint C 0) (SSet.const t) ≫ arrowEndpoint C 0 =
        (pullback.snd (arrowEndpoint C 0) (SSet.const t) ≫ finalVertexPoint ht) ≫ _
      rw [Category.assoc, finalVertexPoint_ι]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem fixedSourceArrowsToPointed_ι {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedSourceArrowsToPointed ht ≫ (pointedObjects C).ι = fixedSourceArrowsInclusion t :=
  (isPullback_pointedObjects C).lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fixedSourceArrowsToPointed_source {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    fixedSourceArrowsToPointed ht ≫ pointedObjectsSource C =
      pullback.snd (arrowEndpoint C 0) (SSet.const t) ≫ finalVertexPoint ht :=
  (isPullback_pointedObjects C).lift_snd _ _ _

private theorem isPullback_fixedSourceArrowsToPointed {C : SSet.{u}} {t : C _⦋0⦌}
    (ht : IsFinal C t) : IsPullback (fixedSourceArrowsToPointed ht)
      (pullback.snd (arrowEndpoint C 0) (SSet.const t)) (pointedObjectsSource C)
      (finalVertexPoint ht) := by
  apply IsPullback.flip
  refine IsPullback.of_bot ?_ (fixedSourceArrowsToPointed_source ht).symm
    (isPullback_pointedObjects C).flip
  rw [fixedSourceArrowsToPointed_ι, finalVertexPoint_ι]
  exact (IsPullback.of_hasPullback (arrowEndpoint C 0) (SSet.const t)).flip

private theorem categoricalEquivalences_fixedSourceArrowsToPointed {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) : categoricalEquivalences (fixedSourceArrowsToPointed ht) := by
  have hsrc : IsCartesianFibration (arrowEndpoint C 0) := by
    have h := (isBifibration_arrowEndpoint C).isCartesianFibration_snd
    rwa [lift_snd] at h
  have hpointed := isCartesianFibration_of_isPullback (isPullback_pointedObjects C) hsrc
  have hpb := hpointed.isCategoricalEquivalence_pullback_fst
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_finalVertexPoint ht))
  let e := (isPullback_fixedSourceArrowsToPointed ht).isoPullback
  rw [← (isPullback_fixedSourceArrowsToPointed ht).isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom)
    hpb.categoricalEquivalences

/-- The inclusion of the original join-model undercategory of a chosen final vertex. -/
def finalUndercategoryToPointed {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      (pointedObjects C : SSet.{u}) :=
  undercategoryToFixedSource rfl ≫ fixedSourceArrowsToPointed ht

/-- The inclusion carries the original undercategory arrow into the original arrow simplicial set. -/
@[reassoc (attr := simp)]
theorem finalUndercategoryToPointed_ι {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    finalUndercategoryToPointed ht ≫ (pointedObjects C).ι =
      undercategoryToFixedSource rfl ≫ fixedSourceArrowsInclusion t := by
  rw [finalUndercategoryToPointed, Category.assoc, fixedSourceArrowsToPointed_ι]

/-- The underlying arrow has the chosen final vertex as source in every degree. -/
@[reassoc (attr := simp)]
theorem finalUndercategoryToPointed_source {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    finalUndercategoryToPointed ht ≫ (pointedObjects C).ι ≫ arrowEndpoint C 0 = SSet.const t := by
  have hs : fixedSourceArrowsInclusion t ≫ arrowEndpoint C 0 = SSet.const t := by
    change pullback.fst (arrowEndpoint C 0) (SSet.const t) ≫ arrowEndpoint C 0 = _
    exact pullback.condition.trans (SSet.comp_const _ _)
  calc
    _ = undercategoryToFixedSource rfl ≫
        (fixedSourceArrowsInclusion t ≫ arrowEndpoint C 0) := by
      simp only [finalUndercategoryToPointed_ι_assoc]
    _ = _ := by rw [hs, SSet.comp_const]

/-- Target evaluation on the inclusion is the original undercategory projection. -/
@[reassoc (attr := simp)]
theorem finalUndercategoryToPointed_target {C : SSet.{u}} {t : C _⦋0⦌} (ht : IsFinal C t) :
    finalUndercategoryToPointed ht ≫ pointedObjectsTarget C =
      simplicialUndercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C) := by
  rw [pointedObjectsTarget, finalUndercategoryToPointed_ι_assoc]
  exact undercategoryToFixedSource_projection rfl

/-- HTT Lemma 7.2.2.8. The inclusion from the undercategory of any chosen final
vertex into the full subcategory of pointed arrows is a categorical equivalence. -/
theorem isCategoricalEquivalence_finalUndercategoryToPointed {C : SSet.{u}} [C.Quasicategory]
    {t : C _⦋0⦌} (ht : IsFinal C t) :
    SimplicialMap.IsCategoricalEquivalence (finalUndercategoryToPointed ht) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  refine categoricalEquivalences.comp_mem _ _ ?_ (categoricalEquivalences_fixedSourceArrowsToPointed ht)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows t)

end

end HigherToposTheory
