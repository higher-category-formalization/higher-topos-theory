module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.DegreeZero

import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Hypercover
import all HigherToposTheory.Chapter6.GroupoidObjects

/-!
# Pointwise Kan comparison for a final augmentation

With the variance reversed, the augmentation vertex has an initial value.
Transitivity compares Kan extension from degree zero with extension from
the two vertices of the augmented zero truncation.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev LeftKan {B D : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :=
  ∀ x : B _⦋0⦌, IsColimitDiagram (inducedCommaCone P F x)

private theorem leftKan_iff_relative {B D : SSet.{u}} [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :
    LeftKan P F ↔ IsPointwiseRelativeLeftKanExtension P ((fullSubcategory _ P).ι ≫ F)
      (terminal.from D) (terminal.from B) F := by
  have h (x : B _⦋0⦌) : PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from D) (inducedCommaCone P F x) ↔
      IsColimitDiagram (inducedCommaCone P F x) := by
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
  exact ⟨fun H ↦ ⟨rfl, terminal.hom_ext _ _, fun x ↦ (h x).2 (H x)⟩,
    fun H x ↦ (h x).1 (H.pointwise x)⟩

private theorem leftKan_precomp_iso_iff {B A D : SSet.{u}} [D.Quasicategory]
    (e : A ≅ B) (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :
    LeftKan (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) ↔ LeftKan P F := by
  have he : IsRightFibration e.hom :=
    (isRightFibration_iff_rightFibrations _).2 (MorphismProperty.of_isIso _ _)
  have h (x : A _⦋0⦌) :
      IsColimitDiagram (inducedCommaCone P F (e.hom.app (op ⦋0⦌) x)) ↔
      IsColimitDiagram (inducedCommaCone (P.inverseImage (mapHomotopyCategory e.hom)) (e.hom ≫ F) x) := by
    have hk := trivialKanFibrations_commaProjection e.hom he P x
    have hCof := isCofinal_of_trivialKanFibrations hk
    rw [← commaProjection_inducedCone e.hom P F x]
    exact isColimitDiagram_restrict_iff hCof _
  refine ⟨fun H y ↦ ?_, fun H x ↦ (h x).1 (H _)⟩
  have hy : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y := Iso.inv_hom_id_app_apply _ _ _
  rw [← hy]
  exact (h _).2 (H _)

private theorem leftKan_trans_iff {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    {P Q : ObjectProperty B.HomotopyCategory} (h : P ≤ Q) (F : B ⟶ D)
    (hQ : LeftKan (P.inverseImage (mapHomotopyCategory (fullSubcategory B Q).ι))
      ((fullSubcategory B Q).ι ≫ F)) :
    LeftKan Q F ↔ LeftKan P F := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  have hQ' := (leftKan_iff_relative _ _).1 hQ
  rw [← show (fullSubcategory B Q).ι ≫ terminal.from B = terminal.from _ from
    terminal.hom_ext _ _] at hQ'
  exact (leftKan_iff_relative _ _).trans
    ((isPointwiseRelativeLeftKanExtension_iff_of_middleExtension h F
      (terminal.from D) (terminal.from B) hQ').trans (leftKan_iff_relative _ _).symm)

private theorem leftKan_of_initial_outside {B D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D)
    (hClosed : ∀ e : (Δ[1] : SSet.{u}) ⟶ B,
      P (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) →
      P (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))))
    (hInitial : ∀ x : B _⦋0⦌, ¬ P (HomotopyCategory.mk x) →
      IsInitial D (F.app (op ⦋0⦌) x)) : LeftKan P F := by
  -- The empty-comma argument is also used in PrintedOppositeYonedaRestriction.
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
  apply (leftKan_iff_relative _ _).2
  refine ⟨rfl, terminal.hom_ext _ _, fun x ↦ ?_⟩
  by_cases hx : P (HomotopyCategory.mk x)
  · apply isRelativeColimitDiagram_inducedCommaCone_of_included
    change P (HomotopyCategory.mk (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x))
    rwa [SimplexCategory.const_eq_id, op_id, B.map_id]
  · let q := SSet.yonedaEquiv.symm x
    have hEmpty : IsEmpty ((overcategoryFullSubcategory P q : SSet.{u}) _⦋0⦌) := by
      refine ⟨fun a ↦ hx ?_⟩
      have ha := hClosed (overcategoryPointEdge x a.val)
        ((mem_overcategoryFullSubcategory_obj_zero_iff_source P x a.val).1 a.property)
      rwa [overcategoryPointEdge_target, Equiv.apply_symm_apply] at ha
    obtain ⟨hK⟩ := nonempty_isInitial_iff_isEmpty.2 hEmpty
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff]
    apply (isColimitDiagram_iff_isInitial_of_isInitial (hK.ofIso (overcategoryFullSubcategoryIso P q)) _).2
    rw [inducedCommaCone, ← Category.assoc, linkEvaluation_inr, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact hInitial x hx

private theorem rightKan_iff_leftKan_op {B D : SSet.{u}} [D.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ D) :
    IsPointwiseRightKan P F ↔ LeftKan (oppositeObjectProperty P) (SSet.opFunctor.map F) := by
  rw [isPointwiseRightKan_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.opObjEquiv.symm.surjective y
    exact (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P F x).1 (h x)
  · exact (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P F x).2 (h _)


private abbrev Aug := augmentedSimplicialObjectIndex.{u}
private abbrev Ord := (simplexCategoryNerve.{u}).op
private abbrev augObject (x : Aug.{u} _⦋0⦌) : AugmentedSimplexCategory :=
  (AsSmall.down.obj (x.obj 0).unop)

private abbrev ordinaryProperty : ObjectProperty Aug.{u}.HomotopyCategory :=
  fun x ↦ 0 ≤ augmentedSimplexDegree (augObject (HomotopyCategory.objEquiv x))

private abbrev nonemptyProperty := oppositeObjectProperty (ordinaryProperty.{u})
private abbrev cechProperty := oppositeObjectProperty (truncatedAugmentedSimplexProperty.{u} 0)
private abbrev zeroProperty : ObjectProperty Aug.{u}.op.HomotopyCategory :=
  fun x ↦ nonemptyProperty x ∧ cechProperty x

private abbrev ordinaryInclusionFunctor :=
  (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up :
    AsSmall.{u} SimplexCategory ⥤ AsSmall.{u} AugmentedSimplexCategory).op

private instance : ordinaryInclusionFunctor.{u}.Full := by
  let : (AsSmall.down : AsSmall.{u} SimplexCategory ⥤ SimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory)).isEquivalence_inverse
  let : (AsSmall.up : AugmentedSimplexCategory ⥤ AsSmall.{u} AugmentedSimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := AugmentedSimplexCategory)).isEquivalence_functor
  let : AugmentedSimplexCategory.inclusion.Full := inferInstanceAs (WithInitial.incl).Full
  dsimp only [ordinaryInclusionFunctor]
  infer_instance

private instance : ordinaryInclusionFunctor.{u}.Faithful := by
  let : (AsSmall.down : AsSmall.{u} SimplexCategory ⥤ SimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := SimplexCategory)).isEquivalence_inverse
  let : (AsSmall.up : AugmentedSimplexCategory ⥤ AsSmall.{u} AugmentedSimplexCategory).IsEquivalence :=
    (AsSmall.equiv (C := AugmentedSimplexCategory)).isEquivalence_functor
  let : AugmentedSimplexCategory.inclusion.Faithful := inferInstanceAs (WithInitial.incl).Faithful
  dsimp only [ordinaryInclusionFunctor]
  infer_instance

private theorem ordinaryRange :
    Subcomplex.range simplicialObjectAugmentationInclusion.{u} =
      fullSubcategory Aug.{u} ordinaryProperty.{u} := by
  let F := ordinaryInclusionFunctor.{u}
  have h : simplicialObjectAugmentationInclusion.{u} =
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap F := rfl
  rw [h, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro a
    change 0 ≤ augmentedSimplexDegree (WithInitial.of (AsSmall.down.obj (a.obj 0).unop))
    exact Int.natCast_nonneg _
  · rintro ⟨⟨m⟩⟩ x hx
    change ∃ y : (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) _⦋m⦌, (nerveMap F).app (op ⦋m⦌) y = x
    have hObj (j : Fin (m + 1)) : ∃ a, F.obj a = x.obj j := by
      have hj : 0 ≤ augmentedSimplexDegree (AsSmall.down.obj (x.obj j).unop) :=
        hx (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)
      cases hxj : AsSmall.down.obj (x.obj j).unop with
      | star =>
        rw [hxj] at hj
        exact (by decide : ¬ (0 : ℤ) ≤ -1) hj |>.elim
      | of a =>
        refine ⟨op (AsSmall.up.obj a), ?_⟩
        exact Opposite.unop_injective (ULift.ext hxj.symm)
    obtain ⟨y, hy⟩ := lift_chain F x hObj
    exact ⟨y, hy⟩

private def ordinaryIso : Ord.{u} ≅ (fullSubcategory Aug.{u} ordinaryProperty.{u} : SSet.{u}) := by
  let F := ordinaryInclusionFunctor.{u}
  let : Mono (nerveMap F) := nerveMap_mono_of_injective F (fun a b h ↦ by
    apply Opposite.unop_injective
    apply ULift.ext
    have hh := congrArg
      (fun z : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ↦ AsSmall.down.obj z.unop) h
    exact WithInitial.of.inj hh)
  let : Mono simplicialObjectAugmentationInclusion.{u} := by
    change Mono ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap F)
    infer_instance
  exact asIso (Subcomplex.toRange simplicialObjectAugmentationInclusion.{u}) ≪≫
    Subcomplex.eqToIso ordinaryRange

@[reassoc]
private theorem ordinaryIso_inclusion :
    ordinaryIso.{u}.hom ≫ (fullSubcategory Aug.{u} ordinaryProperty.{u}).ι =
      simplicialObjectAugmentationInclusion := by
  simp only [ordinaryIso, Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

private def oppositeOrdinaryIso :
    Ord.{u}.op ≅ (fullSubcategory Aug.{u}.op nonemptyProperty.{u} : SSet.{u}) :=
  SSet.opFunctor.mapIso ordinaryIso.{u} ≪≫ fullSubcategoryOppositeIso ordinaryProperty.{u}

@[reassoc]
private theorem oppositeOrdinaryIso_inclusion :
    oppositeOrdinaryIso.{u}.hom ≫ (fullSubcategory Aug.{u}.op nonemptyProperty.{u}).ι =
      SSet.opFunctor.map simplicialObjectAugmentationInclusion := by
  rw [oppositeOrdinaryIso, Iso.trans_hom, Category.assoc,
    fullSubcategoryOppositeIso_hom_ι, Functor.mapIso_hom, ← CategoryTheory.Functor.map_comp,
    ordinaryIso_inclusion]

private theorem nonemptyProperty_closed
    (e : (Δ[1] : SSet.{u}) ⟶ Aug.{u}.op) :
    nonemptyProperty (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e))) →
    nonemptyProperty (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))) := by
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
  let z := SSet.opObjEquiv (SSet.yonedaEquiv e)
  change 0 ≤ augmentedSimplexDegree (AsSmall.down.obj (z.obj 1).unop) →
    0 ≤ augmentedSimplexDegree (AsSmall.down.obj (z.obj 0).unop)
  intro h
  cases h₀ : AsSmall.down.obj (z.obj 0).unop with
  | of a => exact Int.natCast_nonneg _
  | star =>
    cases h₁ : AsSmall.down.obj (z.obj 1).unop with
    | star => rwa [h₁] at h
    | of b =>
      have f := AsSmall.down.map (z.map' 0 1).unop
      change AsSmall.down.obj (z.obj 1).unop ⟶ AsSmall.down.obj (z.obj 0).unop at f
      rw [h₀, h₁] at f
      exact (f : PEmpty).elim

private theorem vertex_eq_empty_of_not_nonempty (x : Aug.{u}.op _⦋0⦌)
    (hx : ¬ nonemptyProperty (HomotopyCategory.mk x)) :
    SSet.opObjEquiv x = augmentedEmptyVertex := by
  change ¬ 0 ≤ augmentedSimplexDegree (augObject (SSet.opObjEquiv x)) at hx
  apply ComposableArrows.ext₀
  apply Opposite.unop_injective
  apply ULift.ext
  change augObject (SSet.opObjEquiv x) = WithInitial.star
  cases h : augObject (SSet.opObjEquiv x) with
  | star => rfl
  | of a => exact (hx (by rw [h]; exact Int.natCast_nonneg _)).elim

private theorem final_augmentation_initial_op {X : SSet.{u}}
    (V : AugmentedSimplicialObjectIn X) (hV : IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex))
    (x : Aug.{u}.op _⦋0⦌) (hx : ¬ nonemptyProperty (HomotopyCategory.mk x)) :
    IsInitial X.op ((SSet.opFunctor.map V).app (op ⦋0⦌) x) := by
  change IsInitial X.op (SSet.opObjEquiv.symm (V.app (op ⦋0⦌) (SSet.opObjEquiv x)))
  rw [vertex_eq_empty_of_not_nonempty x hx]
  exact isInitial_op_of_isFinal hV


private theorem zeroProperty_on_ordinary :
    zeroProperty.{u}.inverseImage
        (mapHomotopyCategory (SSet.opFunctor.map simplicialObjectAugmentationInclusion)) =
      oppositeObjectProperty (SimplicialCoskeleton.diagramDegreeAtMost 0) := by
  funext c
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective c
  obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective x
  obtain ⟨z, rfl⟩ := SSet.opObjEquiv.symm.surjective y
  obtain ⟨⟨⟨m⟩⟩, rfl⟩ := nerveVertex_surjective z
  have hy : simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌)
      (simplexDegreeVertex m) = augmentedSimplexVertex m := by
    let V : AugmentedSimplicialObjectIn Aug.{u} := 𝟙 _
    have h := V.forget.yonedaEquiv_degree m
    rw [V.forget_degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    change V.app (op ⦋0⦌) (augmentedSimplexVertex m) =
      (simplicialObjectAugmentationInclusion ≫ V).app (op ⦋0⦌) (simplexDegreeVertex m) at h
    rw [show V = 𝟙 Aug.{u} from rfl, Category.comp_id] at h
    exact h.symm
  apply propext
  rw [show HomotopyCategory.objEquiv.symm _ = HomotopyCategory.mk _ from rfl,
    ObjectProperty.inverseImage, mapHomotopyCategory_obj_mk]
  change zeroProperty (HomotopyCategory.mk
    ((SSet.opFunctor.map simplicialObjectAugmentationInclusion).app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (simplexDegreeVertex m)))) ↔ _
  rw [oppositeObjectProperty_mk]
  change (0 ≤ augmentedSimplexDegree (augObject
    (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) (simplexDegreeVertex m))) ∧
    augmentedSimplexDegree (augObject
      (simplicialObjectAugmentationInclusion.app (op ⦋0⦌) (simplexDegreeVertex m))) ≤ 0) ↔ _
  rw [hy]
  change (0 ≤ (m : ℤ) ∧ (m : ℤ) ≤ 0) ↔ ((m : ℕ) : WithBot ℕ) ≤ (0 : ℕ)
  simp

/-- A zero-coskeletal simplicial object augmented to a final object is a Čech nerve.
The augmentation is the actual diagram supplied to the theorem. -/
theorem isCechNerve_of_zeroCoskeletal_forget {X : SSet.{u}} [X.Quasicategory]
    (V : AugmentedSimplicialObjectIn X)
    (hV : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost 0) V.forget)
    (hFinal : IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex)) :
    IsCechNerve V := by
  let B := Aug.{u}.op
  let F := SSet.opFunctor.map V
  let O := nonemptyProperty.{u}
  let P := zeroProperty.{u}
  let Q := cechProperty.{u}
  let : X.op.Quasicategory := quasicategory_op
  let : Aug.{u}.Quasicategory := inferInstanceAs (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).Quasicategory
  let : B.Quasicategory := quasicategory_op
  let iO := (fullSubcategory B O).ι
  let iQ := (fullSubcategory B Q).ι
  have hP₁ : P ≤ O := fun _ h ↦ h.1
  have hP₂ : P ≤ Q := fun _ h ↦ h.2
  have h1 : LeftKan O F :=
    leftKan_of_initial_outside O F nonemptyProperty_closed (final_augmentation_initial_op V hFinal)
  have h2 : LeftKan (P.inverseImage (mapHomotopyCategory iO)) (iO ≫ F) := by
    apply (leftKan_precomp_iso_iff oppositeOrdinaryIso _ _).1
    have hProperty :
        (P.inverseImage (mapHomotopyCategory iO)).inverseImage
          (mapHomotopyCategory oppositeOrdinaryIso.hom) =
        oppositeObjectProperty (SimplicialCoskeleton.diagramDegreeAtMost 0) := by
      rw [← zeroProperty_on_ordinary, ← oppositeOrdinaryIso_inclusion]
      funext z
      obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
      change P ((mapHomotopyCategory iO).obj
        ((mapHomotopyCategory oppositeOrdinaryIso.hom).obj (HomotopyCategory.mk z))) =
        P ((mapHomotopyCategory (oppositeOrdinaryIso.hom ≫ iO)).obj (HomotopyCategory.mk z))
      simp only [mapHomotopyCategory_obj_mk, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rfl
    rw [hProperty, ← Category.assoc, oppositeOrdinaryIso_inclusion,
      ← CategoryTheory.Functor.map_comp]
    exact (rightKan_iff_leftKan_op _ _).1 hV
  have h3 : LeftKan P F := (leftKan_trans_iff hP₁ F h2).1 h1
  have h4 : LeftKan (P.inverseImage (mapHomotopyCategory iQ)) (iQ ≫ F) := by
    let : (fullSubcategory B Q : SSet.{u}).Quasicategory := fullSubcategory_quasicategory Q
    apply leftKan_of_initial_outside
    · intro e h₀
      have hQ :
          Q (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (e ≫ iQ)))) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact (mem_fullSubcategory_obj_zero Q _).1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)).property
      have hO :
          O (HomotopyCategory.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (e ≫ iQ)))) := by
        apply nonemptyProperty_closed
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        rw [ObjectProperty.inverseImage, mapHomotopyCategory_obj_mk] at h₀
        exact h₀.1
      rw [ObjectProperty.inverseImage, mapHomotopyCategory_obj_mk, ← SSet.yonedaEquiv_comp,
        Category.assoc]
      exact ⟨hO, hQ⟩
    · intro x h
      apply final_augmentation_initial_op V hFinal
      intro hO
      apply h
      rw [ObjectProperty.inverseImage, mapHomotopyCategory_obj_mk]
      exact ⟨hO, (mem_fullSubcategory_obj_zero Q _).1 x.property⟩
  exact (rightKan_iff_leftKan_op _ _).2 ((leftKan_trans_iff hP₂ F h4).2 h3)

/-- The original degree-zero coskeletal hypercover is the underlying
diagram of a Čech nerve of its actual degree-zero matching map. -/
theorem exists_cechNerveOf_matchingMap_zero {X : SSet.{u}} [X.Quasicategory]
    (R : ∀ k, MatchingAdjunction k X) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost 0) U) :
    ∃ V : AugmentedSimplicialObjectIn X, V.forget = U ∧
      IsCechNerveOf V (matchingMap R U 0) := by
  let f := matchingMap R U 0
  have ht := matchingTarget_zero_isFinal R U
  obtain ⟨V, hV, hEdge⟩ := exists_augmentation_fixed_at_zero U ht f
  have hApex : V.app (op ⦋0⦌) augmentedEmptyVertex =
      SSet.yonedaEquiv (((R (matchingCutoff 0)).cosk U).degree 0) := by
    rw [← augmentationEdge_δ_zero, ← f.tgt_eq, ← hEdge]
    exact ConcreteCategory.congr_hom (V.naturality (SimplexCategory.δ (0 : Fin 2)).op) augmentationEdge
  exact ⟨V, hV, isCechNerve_of_zeroCoskeletal_forget V (hV.symm ▸ hU) (hApex.symm ▸ ht), hEdge⟩


/-- The base case of HTT 6.5.3.9, with the original Čech nerve as the
realizing augmentation and its matching object as the final apex. -/
theorem exists_geometricRealization_of_zeroCoskeletal_hypercover
    {X : SSet.{u}} [X.Quasicategory]
    (R : ∀ k, MatchingAdjunction k X) (U : SimplicialObjectIn X)
    (hU : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost 0) U)
    (hCover : IsHypercover R U) :
    ∃ V : AugmentedSimplicialObjectIn X, IsGeometricRealization U V ∧
      IsFinal X (SSet.yonedaEquiv V.augmentationVertex) := by
  obtain ⟨V, hV, hCech⟩ := exists_cechNerveOf_matchingMap_zero R U hU
  have hReal := (isSimplicialResolution_iff_isGeometricRealization V).1
    ((hCover 0).isSimplicialResolution hCech)
  refine ⟨V, hV ▸ hReal, ?_⟩
  change IsFinal X (SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ V))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hCech.augmentation]
  exact matchingTarget_zero_isFinal R U

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
