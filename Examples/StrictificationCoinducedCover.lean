module

import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import HigherToposTheory.Chapter4.OrdinaryWeightedCofibrantCover
import HigherToposTheory.Chapter4.OrdinaryWeakFibrantReplacement
import HigherToposTheory.Chapter4.StrictificationCoinducedCompression
import HigherToposTheory.Chapter4.StrictificationFreeCellAttachment
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.ZMod.Basic

/-!
# Relative coinduction on the actual weighted two-element action

The regular action is pulled back along the ordinary augmentation. Relative
coinduction factors the resulting weighted comparison to its chosen strict
fibrant replacement using just the factor of the comparison at one object.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryCofibrantStrictification
open HigherToposTheory.OrdinaryWeightedCofibrantCover
open HigherToposTheory.StrictificationCoinducedCover

namespace HigherToposTheory.Examples.StrictificationCoinducedCover

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} := enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev I := SingleObj (Multiplicative (ZMod 2))
private abbrev j : I := SingleObj.star _
private abbrev flip : j ⟶ j := Multiplicative.ofAdd 1

private theorem flip_sq : flip ≫ flip = 𝟙 j := by
  change (1 : ZMod 2) + 1 = 0
  decide

private abbrev seed : I ⥤ SSet.{0} :=
  coyoneda.obj (Opposite.op j) ⋙ SimplicialObject.const (Type 0)

private theorem flip_moves : π₀Functor.map (seed.map flip) ≠ 𝟙 _ := by
  intro h
  have hv := ConcreteCategory.congr_hom h (π₀.mk (X := seed.obj j) (𝟙 j))
  change π₀.mk (X := (discreteKan (j ⟶ j)).obj) (𝟙 j ≫ flip) = π₀.mk (𝟙 j) at hv
  have he := congrArg (π₀DiscreteKanEquiv (j ⟶ j)) hv
  simp only [Category.id_comp] at he
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) he

private abbrev coherent := (restriction SSet.{0} (coherentRealizationOrdinaryAugmentation I)).obj
  (EnrichedFunctorCategory.of (DiscreteIndex.enrich seed))

private theorem coherentCofibrant (x : coherentRealization.obj (nerve I)) :
    IsCofibrant (coherent.toEnrichedFunctor.obj x) :=
  (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private def weighted : Result coherent :=
  strictification kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherent coherentCofibrant

private def chosen := weakFibrantDiagramReplacement isSimplicialModelCategory_kanQuillen weighted.strict

private theorem transfer_nontrivial {F G : I ⥤ SSet.{0}} (a : F ⟶ G)
    (ha : WeakEquivalence (a.app j)) :
    π₀Functor.map (F.map flip) = 𝟙 _ ↔ π₀Functor.map (G.map flip) = 𝟙 _ := by
  let := simplicialGeometricWeakEquivalences_invertedBy_components (a.app j)
    ((weakEquivalence_iff _).1 ha)
  have h : π₀Functor.map (F.map flip) ≫ π₀Functor.map (a.app j) =
      π₀Functor.map (a.app j) ≫ π₀Functor.map (G.map flip) := by
    rw [← π₀Functor.map_comp, ← π₀Functor.map_comp, a.naturality]
  constructor
  · intro e
    apply (cancel_epi (π₀Functor.map (a.app j))).1
    rw [← h, e, Category.id_comp, Category.comp_id]
  · intro e
    apply (cancel_mono (π₀Functor.map (a.app j))).1
    rw [h, e, Category.id_comp, Category.comp_id]

private theorem weighted_flip_moves : π₀Functor.map (weighted.strict.map flip) ≠ 𝟙 _ := by
  obtain ⟨q, hq⟩ := strictification_exists_weakCover seed
    (𝟙 coherent) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    coherentCofibrant (fun x ↦ by rw [component_id]; infer_instance)
  change weighted.strict ⟶ seed at q
  exact fun h ↦ flip_moves ((transfer_nontrivial q (hq j)).1 h)

/-- Relative coinduction of one ambient factor of the actual comparison gives a
strict bifibrant factorization. The nonidentity element squares literally to
the identity and acts nontrivially on components of the intermediate value.
The identity-coordinate section extends the original comparison component. -/
theorem weightedInvolution_has_coinducedBifibrantFactorization :
    ∃ (B : SSet.{0}) (a : weighted.strict.obj j ⟶ B) (b : B ⟶ chosen.target.obj j)
      (fac : a ≫ b = chosen.η.app j),
      let Q := relative chosen.target j b
      let i := lift chosen.η j a fac
      let p := toTarget chosen.target j b
      i ≫ p = chosen.η ∧
      (∀ k, IsCofibrant (Q.obj k) ∧ IsFibrant (Q.obj k) ∧
        trivialCofibrations SSet.{0} (i.app k) ∧ trivialFibrations SSet.{0} (p.app k)) ∧
      Q.map flip ≫ Q.map flip = 𝟙 _ ∧ π₀Functor.map (Q.map flip) ≠ 𝟙 _ ∧
      ∃ s : B ⟶ Q.obj j, a ≫ s = i.app j ∧
        s ≫ coordinate chosen.target j b (𝟙 j) = 𝟙 B ∧ s ≫ p.app j = b := by
  let d := factorizationData (trivialCofibrations SSet.{0}) (fibrations SSet.{0}) (chosen.η.app j)
  let Q := relative chosen.target j d.p
  let i := lift chosen.η j d.i d.fac
  let p := toTarget chosen.target j d.p
  have hcomp : weakEquivalences SSet.{0} (d.i ≫ d.p) := by
    rw [d.fac]
    exact (weakEquivalence_iff _).1 (chosen.weakEquivalence j)
  have hb : trivialFibrations SSet.{0} d.p :=
    ⟨d.hp, (weakEquivalences SSet.{0}).of_precomp _ _ d.hi.2 hcomp⟩
  have hp (k : I) : trivialFibrations SSet.{0} (p.app k) :=
    toTarget_trivialFibration chosen.target j d.p hb k
  have hfac : i ≫ p = chosen.η := lift_toTarget chosen.η j d.i d.fac
  have hi (k : I) : trivialCofibrations SSet.{0} (i.app k) := by
    have hk : k = j := Subsingleton.elim _ _
    subst k
    have hcoord : i.app j ≫ coordinate chosen.target j d.p (𝟙 j) = d.i := by
      rw [lift_coordinate, weighted.strict.map_id, Category.id_comp]
    have hm : Mono d.i := (SSet.modelCategoryQuillen.cofibration_iff _).1
      ((cofibration_iff _).2 d.hi.1)
    let hmono : Mono (i.app j ≫ coordinate chosen.target j d.p (𝟙 j)) := hcoord ▸ hm
    have hcomp : weakEquivalences SSet.{0} (i.app j ≫ p.app j) := by
      rw [← NatTrans.comp_app, hfac]
      exact (weakEquivalence_iff _).1 (chosen.weakEquivalence j)
    exact ⟨(cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2
      (mono_of_mono (i.app j) (coordinate chosen.target j d.p (𝟙 j)))),
      (weakEquivalences SSet.{0}).of_postcomp _ _ (hp j).2 hcomp⟩
  refine ⟨d.Z, d.i, d.p, d.fac, hfac, fun k ↦ ?_, ?_, ?_, ?_⟩
  · let := chosen.fibrant k
    let := ((mem_trivialFibrations_iff _).1 (hp k)).1
    exact ⟨(SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance,
      isFibrant_of_fibration (p.app k), hi k, hp k⟩
  · change Q.map flip ≫ Q.map flip = 𝟙 _
    rw [← Q.map_comp, flip_sq, Q.map_id]
  · exact fun h ↦ weighted_flip_moves
      ((transfer_nontrivial i ((mem_trivialCofibrations_iff _).1 (hi j)).2).2 h)
  · exact exists_factorSection chosen.η j d.fac d.hi.1 hb

/-- Factoring the actual weighted comparison in the strict projective
diagram model supplies compatible compression. The compressed diagram is
bifibrant over the chosen target, with the same strict moving involution. -/
theorem weightedInvolution_has_projectivelyCompressedCover :
    ∃ (Q : I ⥤ SSet.{0}) (i : weighted.strict ⟶ Q) (p : Q ⟶ chosen.target),
      i ≫ p = chosen.η ∧
      (∀ k, (IsCofibrant (Q.obj k) ∧ IsFibrant (Q.obj k)) ∧
        trivialCofibrations SSet.{0} (i.app k) ∧ trivialFibrations SSet.{0} (p.app k)) ∧
      Q.map flip ≫ Q.map flip = 𝟙 _ ∧ π₀Functor.map (Q.map flip) ≠ 𝟙 _ ∧
      ∃ S : Compression (i ≫ p) (a := i.app j) (b := p.app j) rfl,
        ∀ g : j ⟶ j, compressedMap S.sectionMap g = Q.map g := by
  let _ : ModelCategory (I ⥤ SSet.{0}) := projectiveKanQuillenModelCategory I
  let d := factorizationData (trivialCofibrations (I ⥤ SSet.{0}))
    (fibrations (I ⥤ SSet.{0})) chosen.η
  have hi : (projectiveFibrations I SSet.{0}).llp d.i := by
    intro _ _ p hp
    have hp' : fibrations (I ⥤ SSet.{0}) p := by
      rwa [projectiveKanQuillenModelCategory_fibrations]
    exact hasLiftingProperty_of_wfs d.i p d.hi hp'
  have hpF : projectiveFibrations I SSet.{0} d.p := by
    rw [← projectiveKanQuillenModelCategory_fibrations]
    exact d.hp
  have ha := trivialCofibrations_app_of_projectiveFibrations_llp hi j
  have hb : trivialFibrations SSet.{0} (d.p.app j) := by
    refine ⟨hpF j, (weakEquivalences SSet.{0}).of_precomp _ _ ha.2 ?_⟩
    rw [← NatTrans.comp_app, d.fac]
    exact (weakEquivalence_iff _).1 (chosen.weakEquivalence j)
  let S := compressionOfFactorization d.i d.p
  have hS := S.bifibrantCover (weighted.cofibrant j) (chosen.fibrant j) ha hb
  refine ⟨d.Z, d.i, d.p, d.fac, ?_, ?_, ?_, ⟨S, compressionOfFactorization_map d.i d.p⟩⟩
  · intro k
    have hk : k = j := Subsingleton.elim _ _
    subst k
    exact hS j
  · rw [← d.Z.map_comp, flip_sq, d.Z.map_id]
  · exact fun h ↦ weighted_flip_moves
      ((transfer_nontrivial d.i ((mem_trivialCofibrations_iff _).1 ha).2).2 h)

end

end HigherToposTheory.Examples.StrictificationCoinducedCover
