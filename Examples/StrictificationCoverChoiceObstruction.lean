module

import HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter4.StrictificationThinGroupoids
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Pointwise choices of covers and ordinary isomorphisms

Even over a pointwise fibrant simplicial diagram, independently chosen
pointwise trivial fibrations can fail the naturality equation at an
isomorphism. The identity cover at its source has singleton vertex fibers.
The cover at its target is the product projection with a contractible
codiscrete label nerve, which has two vertices in each fiber.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open HigherToposTheory.WalkingArrowProduct
open scoped Simplicial

namespace HigherToposTheory.Examples.StrictificationCoverChoiceObstruction

noncomputable section

attribute [local instance] kanQuillenModelCategory

private abbrev Labels := labelNerve Bool

private theorem labelsToTerminal_trivial : trivialFibrations SSet.{0} (terminal.from Labels) := by
  let q : Labels ⟶ labelNerve PUnit := labelMap (fun _ ↦ PUnit.unit)
  have hq : trivialFibrations SSet.{0} q := by
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq]
    exact labelMap_rlp_monomorphisms (fun y ↦ ⟨false, Subsingleton.elim _ y⟩)
  let t : IsTerminal (labelNerve PUnit) :=
    IsTerminal.ofUniqueHom (fun _ ↦ labelLift (fun _ ↦ PUnit.unit))
      (fun _ _ ↦ label_eq_on_vertices (fun _ ↦ Subsingleton.elim _ _))
  let e := t.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from Labels = q ≫ e.hom from terminalIsTerminal.hom_ext _ _]
  exact (trivialFibrations SSet.{0}).comp_mem _ _ hq ((trivialFibrations SSet.{0}).of_isIso _)

private theorem projection_trivial (Y : SSet.{0}) :
    trivialFibrations SSet.{0} (prod.fst : Y ⨯ Labels ⟶ Y) :=
  (trivialFibrations SSet.{0}).of_isPullback
    (IsPullback.of_hasBinaryProduct' Y Labels).flip labelsToTerminal_trivial

private theorem projection_not_mono {Y : SSet.{0}} (v : Δ[0] ⟶ Y) :
    ¬ Mono (prod.fst : Y ⨯ Labels ⟶ Y) := by
  intro h
  let l (b : Bool) : Δ[0] ⟶ Labels := labelLift (fun _ ↦ b)
  have hp : prod.lift v (l false) ≫ prod.fst = prod.lift v (l true) ≫ prod.fst := by simp
  have he := congrArg (fun f : Δ[0] ⟶ Y ⨯ Labels ↦ f ≫ prod.snd)
    ((cancel_mono (prod.fst : Y ⨯ Labels ⟶ Y)).1 hp)
  simp only [prod.lift_snd] at he
  let id₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))
  exact Bool.false_ne_true (congrArg (fun f : Δ[0] ⟶ Labels ↦ f.app _ id₀ 0) he)

/-- Both chosen covers have bifibrant domains over fibrant values. The
forward arrow has a lift, and naturality at the inverse forces the reverse
lift to be the projection followed by the inverse. Their reverse-then-forward
composite cannot be the identity. -/
theorem chosenCovers_inverse_equation_fails {I : Type} [SmallCategory I] (Y : I ⥤ SSet.{0})
    {j k : I} (e : j ≅ k) (v : Δ[0] ⟶ Y.obj k)
    (hj : IsFibrant (Y.obj j)) (hk : IsFibrant (Y.obj k)) :
    trivialFibrations SSet.{0} (𝟙 (Y.obj j)) ∧
      trivialFibrations SSet.{0} (prod.fst : Y.obj k ⨯ Labels ⟶ Y.obj k) ∧
      (IsCofibrant (Y.obj j) ∧ IsFibrant (Y.obj j)) ∧
      (IsCofibrant (Y.obj k ⨯ Labels) ∧ IsFibrant (Y.obj k ⨯ Labels)) ∧
      (∃ g : Y.obj j ⟶ Y.obj k ⨯ Labels, g ≫ prod.fst = Y.map e.hom) ∧
      ∀ g : Y.obj j ⟶ Y.obj k ⨯ Labels, prod.fst ≫ Y.map e.inv ≫ g ≠ 𝟙 _ := by
  have hp := projection_trivial (Y.obj k)
  let := hk
  let := ((mem_trivialFibrations_iff _).1 hp).1
  refine ⟨(trivialFibrations SSet.{0}).of_isIso _, hp,
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, hj⟩,
    ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance, isFibrant_of_fibration prod.fst⟩,
    ⟨prod.lift (Y.map e.hom) (labelLift (fun _ ↦ false)), prod.lift_fst _ _⟩, ?_⟩
  intro g hg
  let : IsSplitMono (prod.fst : Y.obj k ⨯ Labels ⟶ Y.obj k) := ⟨⟨⟨Y.map e.inv ≫ g, hg⟩⟩⟩
  exact projection_not_mono v inferInstance

private inductive IndiscretePair where
  | left | right

private instance : SmallGroupoid IndiscretePair where
  inv _ := PUnit.unit
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private def pairIso : IndiscretePair.left ≅ IndiscretePair.right where
  hom := PUnit.unit
  inv := PUnit.unit

private def flipLabels : Labels ≅ Labels where
  hom := labelMap Bool.not
  inv := labelMap Bool.not
  hom_inv_id := label_eq_on_vertices (fun _ ↦ Bool.not_not _)
  inv_hom_id := label_eq_on_vertices (fun _ ↦ Bool.not_not _)

private def coordinates (j : IndiscretePair) : Labels ≅ Labels :=
  match j with
  | IndiscretePair.left => Iso.refl _
  | IndiscretePair.right => flipLabels

private abbrev moving : IndiscretePair ⥤ SSet.{0} :=
  { obj := fun _ ↦ Labels
    map := fun {i j} _ ↦ (coordinates i).inv ≫ (coordinates j).hom
    map_id := fun i ↦ (coordinates i).inv_hom_id
    map_comp := by intros; simp [Category.assoc] }

/-- The chosen covers over a diagram with a moving arrow admit a forward
lift. The equation for composing the inverse arrow with the forward arrow
still fails for every choice of that lift. -/
theorem movingIso_has_incompatibleCovers :
    (moving.map pairIso.hom).app (Opposite.op ⦋0⦌) (fun _ ↦ false) 0 = true ∧
    (∃ g : Labels ⟶ Labels ⨯ Labels, g ≫ prod.fst = moving.map pairIso.hom) ∧
    ∀ g : Labels ⟶ Labels ⨯ Labels, prod.fst ≫ moving.map pairIso.inv ≫ g ≠ 𝟙 _ := by
  have hL : IsFibrant Labels := ((mem_trivialFibrations_iff _).1 labelsToTerminal_trivial).1
  refine ⟨?_, (chosenCovers_inverse_equation_fails moving pairIso
    (SSet.yonedaEquiv.symm (fun _ ↦ false)) hL hL).2.2.2.2⟩
  change ((𝟙 Labels ≫ flipLabels.hom).app _ (fun _ ↦ false)) 0 = true
  rw [Category.id_comp]
  rfl

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.OrdinaryCofibrantStrictification

private abbrev augmentation := coherentRealizationOrdinaryAugmentation IndiscretePair
private abbrev coherent :=
  (restriction SSet.{0} augmentation).obj (EnrichedFunctorCategory.of (DiscreteIndex.enrich moving))
private theorem coherentCofibrant (x : coherentRealization.obj (nerve IndiscretePair)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
private def weighted : Result coherent :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherent coherentCofibrant
private def chosen := weakFibrantDiagramReplacement isSimplicialModelCategory_kanQuillen weighted.strict
private abbrev sourceIndex := IndiscretePair.left
private abbrev targetIndex := IndiscretePair.right
private def falsePoint : (Δ[0] : SSet.{0}) ⟶ Labels := labelLift (fun _ ↦ false)
private def truePoint : (Δ[0] : SSet.{0}) ⟶ Labels := labelLift (fun _ ↦ true)

/-- The weighted comparison for the same moving isomorphism admits a joint
factorization. Both inverse equations hold, and the arrow sends a vertex
lying above the false label to one lying above the true label. -/
theorem movingIso_has_weightedBifibrantFactorization :
    ∃ (Q : IndiscretePair ⥤ SSet.{0}) (i : weighted.strict ⟶ Q) (p : Q ⟶ chosen.target)
      (s : Q ⟶ moving),
      i ≫ p = chosen.η ∧
      (∀ j, IsCofibrant (Q.obj j) ∧ IsFibrant (Q.obj j) ∧
        trivialCofibrations SSet.{0} (i.app j) ∧ Fibration (p.app j)) ∧
      Q.map pairIso.hom ≫ Q.map pairIso.inv = 𝟙 (Q.obj sourceIndex) ∧
      Q.map pairIso.inv ≫ Q.map pairIso.hom = 𝟙 (Q.obj targetIndex) ∧
      ∃ v : (Δ[0] : SSet.{0}) ⟶ Q.obj sourceIndex,
        v ≫ s.app sourceIndex = falsePoint ∧
        v ≫ Q.map pairIso.hom ≫ s.app targetIndex = truePoint := by
  obtain ⟨q, hq⟩ := OrdinaryWeightedCofibrantCover.strictification_exists_weakCover moving
    (𝟙 coherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  change weighted.strict ⟶ moving at q
  let L := ConnectedComponents.functorToDiscrete (ConnectedComponents IndiscretePair) id
  let e := thinGroupoidComponentsFullyFaithful IndiscretePair (fun _ _ ↦ (inferInstance : Subsingleton PUnit))
  let : L.Full := e.full
  let : L.Faithful := e.faithful
  obtain ⟨Q, i, t, fac, h⟩ := ReedyCategory.exists_pointwiseFactorization_of_fully_faithful L
    (ReedyCategory.ofIsDiscrete_hasTrivialEndomorphisms _) (prod.lift chosen.η q)
  let p := t ≫ prod.fst
  let s := t ≫ prod.snd
  have hp : i ≫ p = chosen.η := by
    change i ≫ t ≫ prod.fst = chosen.η
    rw [← Category.assoc, fac, prod.lift_fst]
  have hs : i ≫ s = q := by
    change i ≫ t ≫ prod.snd = q
    rw [← Category.assoc, fac, prod.lift_snd]
  have hFib (j : IndiscretePair) : Fibration (p.app j) ∧ Fibration (s.app j) := by
    let ev := (evaluation IndiscretePair SSet.{0}).obj j
    have ht := terminalIsTerminal.isTerminalObj ev _
    have hy := (isFibrant_iff_of_isTerminal ((terminal.from chosen.target).app j) ht).1 (chosen.fibrant j)
    have hl : IsFibrant (moving.obj j) := ((mem_trivialFibrations_iff _).1 labelsToTerminal_trivial).1
    have hm := (isFibrant_iff_of_isTerminal ((terminal.from moving).app j) ht).1 hl
    have hpb := (IsPullback.of_hasBinaryProduct' chosen.target moving).map ev
    let : Fibration ((prod.fst : chosen.target ⨯ moving ⟶ chosen.target).app j) :=
      (fibration_iff _).2 ((fibrations SSet.{0}).of_isPullback hpb.flip ((fibration_iff _).1 hm))
    let : Fibration ((prod.snd : chosen.target ⨯ moving ⟶ moving).app j) :=
      (fibration_iff _).2 ((fibrations SSet.{0}).of_isPullback hpb ((fibration_iff _).1 hy))
    let := (h j).2
    exact ⟨inferInstanceAs (Fibration (t.app j ≫ _)), inferInstanceAs (Fibration (t.app j ≫ _))⟩
  have hS : trivialFibrations SSet.{0} (s.app sourceIndex) := by
    have hcomp : weakEquivalences SSet.{0} (i.app sourceIndex ≫ s.app sourceIndex) := by
      rw [← NatTrans.comp_app, hs]
      exact (weakEquivalence_iff _).1 (hq sourceIndex)
    exact ⟨(fibration_iff _).1 (hFib sourceIndex).2,
      (weakEquivalences SSet.{0}).of_precomp _ _ (h sourceIndex).1.2 hcomp⟩
  let a := initial.to (Δ[0] : SSet.{0})
  let := hasLiftingProperty_of_wfs a (s.app sourceIndex)
    ((cofibration_iff _).1 (SSet.modelCategoryQuillen.cofibration_iff _ |>.2 inferInstance)) hS
  let sq : CommSq (initial.to (Q.obj sourceIndex)) a (s.app sourceIndex) falsePoint :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have hflip : falsePoint ≫ moving.map pairIso.hom = truePoint := by
    change falsePoint ≫ (𝟙 Labels ≫ labelMap Bool.not) = truePoint
    rw [Category.id_comp]
    rfl
  refine ⟨Q, i, p, s, hp, fun j ↦ ?_, ?_, ?_, ⟨sq.lift, sq.fac_right, ?_⟩⟩
  · let := chosen.fibrant j
    let := (hFib j).1
    exact ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance,
      isFibrant_of_fibration (p.app j), (h j).1, (hFib j).1⟩
  · rw [← Q.map_comp, pairIso.hom_inv_id, Q.map_id]
  · rw [← Q.map_comp, pairIso.inv_hom_id, Q.map_id]
  · rw [s.naturality, ← Category.assoc, sq.fac_right, hflip]

end

end HigherToposTheory.Examples.StrictificationCoverChoiceObstruction
