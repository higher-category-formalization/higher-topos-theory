import HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter4.RepresentableSpacesFunctors
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
The identity right fibration of the walking arrow is classified by the
constant point diagram. Its terminal vertex represents the diagram, including
on the fiber over the nonterminal endpoint. The projection from its product
with the walking isomorphism tests all three clauses with a nonmonomorphic
right fibration classified by the constant diagram in the spaces quasicategory.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty MonoidalCategory
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev base := (Δ[1] : SSet.{0})
private abbrev label := 𝟙 (coherentRealization.obj base)
private abbrev target : base _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
private abbrev source : base _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev F := SimplicialPresheafDiagram.terminalDiagram (coherentRealization.obj base)
private abbrev U := (coherentUnstraighteningFunctor label).obj F

private theorem rightFibration_identity : rightFibrations (𝟙 base) :=
  MorphismProperty.of_isIso _ _

private def classifierIso : Over.mk (𝟙 base) ≅ U :=
  Over.mkIdTerminal.uniqueUpToIso (terminalUnstraighteningIsTerminal label)

private theorem pointwise_classifierIso : RightFibrationPointwiseEquivalence classifierIso.hom := by
  intro v
  have h :
      vertexFiberMap (𝟙 base) U.hom classifierIso.hom.left classifierIso.hom.w v =
        ((Over.pullback v).mapIso classifierIso).hom.left := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso ((Over.pullback v).mapIso classifierIso).hom.left :=
    Functor.map_isIso (Over.forget Δ[0]) ((Over.pullback v).mapIso classifierIso).hom
  change HasSimplicialHomotopyInverse
    (vertexFiberMap (𝟙 base) U.hom classifierIso.hom.left classifierIso.hom.w v)
  rw [h]
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.of_isIso _ _)

example :
    IsIso (toKanHomotopyCategory.map
      (rightFibrationEnrichedRepresentingMap F source ((𝟙 base : base ⟶ base).app (Opposite.op ⦋0⦌) target)
        (rightFibrationClassifiedPoint (𝟙 base) target F classifierIso.hom))) := by
  have (b : coherentRealization.obj base) : (F.presheaf.value b).KanComplex := by
    change IsFibrant (𝟙_ SSet.{0})
    exact (isFibrant_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance
  exact (isFinal_iff_isIso_rightFibrationEnrichedRepresentingMap (𝟙 base) rightFibration_identity
    target F classifierIso.hom pointwise_classifierIso).1 isFinal_stdSimplexOne_one source

private abbrev discretePair : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev discretePoint : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev discreteProjection : discretePair ⟶ discretePoint := SSet.const PUnit.unit

-- The strict fiber over the point has two components, and the chosen vertex has
-- no incoming edge from the second component.
example : ¬ contravariantHEquivalences discretePoint
    (rightFibrationPointInclusion discreteProjection (0 : Fin 2)) := by
  have hT : IsTerminal discretePoint := Functor.isTerminalConst _ Types.isTerminalPUnit
  have : discretePoint.KanComplex := (isFibrant_iff_of_isTerminal (𝟙 discretePoint) hT).2
    inferInstance
  have hp := (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const discreteProjection)
  rw [kanFibrations_eq_left_inf_right] at hp
  intro h
  have hFinal := isFinal_of_contravariantHEquivalences_rightFibrationPointInclusion
    discreteProjection hp.2 (0 : Fin 2) h
  obtain ⟨e, h₁, h₀⟩ := hFinal.exists_hom (1 : Fin 2)
  exact (by decide : (0 : Fin 2) ≠ 1) (h₀.symm.trans h₁)

namespace SpacesClassifier

open EnrichedCategory Opposite
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex)

private abbrev B : SSet.{1} := Δ[1]
private abbrev J : SSet.{1} := SSet.coherentIso
private abbrev p : B ⨯ J ⟶ B := prod.fst
private abbrev s : B _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
private abbrev t : B _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
private def chosenPoint (j : J _⦋0⦌) : (Δ[0] : SSet.{1}) ⟶ B ⨯ J :=
  prod.lift (SSet.const t) (SSet.const j)

private abbrev x : (B ⨯ J) _⦋0⦌ := SSet.yonedaEquiv (chosenPoint SSet.coherentIso.x₁)

set_option backward.isDefEq.respectTransparency false in
private theorem image_x : p.app (op ⦋0⦌) x = t := by
  rw [← SSet.yonedaEquiv_comp, chosenPoint, prod.lift_fst, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
private def liftedPointTerminal : IsTerminal ((SSet.uliftFunctor.{1, 0}).obj onePointSpace.{0}.obj) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ ULift.up PUnit.unit, naturality := fun _ _ _ ↦ rfl })
    (fun _ _ ↦ by
      ext d v
      change (_ : ULift.{1} PUnit.{1}) = _
      exact Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private def liftedPointHomTerminal : IsTerminal
    (coherentOppositeSpacesPoint.{0} ⟶[SSet.{1}] coherentOppositeSpacesPoint.{0}) :=
  liftedPointTerminal.ofIso (coherentPointedRepresentableValueIso coherentOppositeSpacesPoint).symm

private def constantLabel : coherentRealization.obj B ⟶ coherentOppositeSpaces.{0} where
  obj _ := coherentOppositeSpacesPoint
  map _ _ := liftedPointHomTerminal.from _
  map_id _ := liftedPointHomTerminal.hom_ext _ _
  map_comp _ _ _ := liftedPointHomTerminal.hom_ext _ _

private def b : B ⟶ spaces.{0}.op :=
  (coherentRealizationAdjunction.homEquiv B _) constantLabel ≫
    (simplicialNerveEnrichmentULiftIso.{0, 1} (KanCat.{0}ᵒᵖ)).hom ≫
      (simplicialNerveOppositeIso KanCat.{0}).inv

private theorem label_eq : coherentOppositeSpacesLabel b = constantLabel := by
  apply (coherentRealizationAdjunction.homEquiv B _).injective
  rw [rightFibrationClassifierLabel_adjunct]
  simp [b, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private def actualValueTerminal (a : coherentRealization.obj B) :
    IsTerminal ((SSet.uliftFunctor.{1, 0}).obj
      ((show KanCat.{0}ᵒᵖ from (coherentOppositeSpacesLabel b).obj a).unop).obj) := by
  rw [label_eq]
  exact liftedPointTerminal

private def actualDiagramTerminal (a : coherentRealization.obj B) :
    IsTerminal ((rightFibrationClassifierPresheaf b).presheaf.value a) :=
  (actualValueTerminal a).ofIso (rightFibrationClassifierValueIso b a).symm

private def actualPresheafTerminal : IsTerminal (rightFibrationClassifierPresheaf b) :=
  IsTerminal.ofUniqueHom
    (fun F ↦ SimplicialPresheaf.Transformation.ofAction
      (fun a ↦ (actualDiagramTerminal a).from (F.presheaf.value a))
      (fun a _ ↦ (actualDiagramTerminal a).hom_ext _ _))
    (fun _ _ ↦ SimplicialPresheafDiagram.hom_ext (fun a ↦ (actualDiagramTerminal a).hom_ext _ _))

private def identityToPullback :
    Over.mk (𝟙 B) ≅ rightFibrationClassifierPullback b := by
  let I := 𝟙 (coherentRealization.obj B)
  letI := (coherentStraighteningAdjunction I).rightAdjoint_preservesLimits
  exact Over.mkIdTerminal.uniqueUpToIso
    ((actualPresheafTerminal.isTerminalObj (coherentUnstraighteningFunctor I) _).ofIso
      (rightFibrationClassifierIso b))

private def classify : Over.mk p ⟶ rightFibrationClassifierPullback b :=
  (Over.homMk p (Category.comp_id _) : Over.mk p ⟶ Over.mk (𝟙 B)) ≫ identityToPullback.hom

private theorem projection_rlp : (monomorphisms SSet.{1}).rlp p := by
  exact (monomorphisms SSet.{1}).rlp.of_isPullback
    (IsPullback.of_hasBinaryProduct' B J).flip SSet.coherentIso.rlp_terminal_from

private theorem projection_rightFibration : rightFibrations p := by
  rintro _ _ _ @⟨n, i, hi⟩
  exact projection_rlp _ inferInstance

private def classifyAmbient : Over.mk p ⟶ rightFibrationAmbientClassifierPullback b :=
  classify ≫ (rightFibrationAmbientClassifierIso b).inv

set_option backward.isDefEq.respectTransparency false in
private theorem classifyAmbient_categoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence classifyAmbient.left := by
  let e := rightFibrationAmbientClassifierIso b
  have : IsIso e.inv.left := ((Over.forget B).mapIso e).isIso_inv
  have : IsIso identityToPullback.hom.left := ((Over.forget B).mapIso identityToPullback).isIso_hom
  change SimplicialMap.IsCategoricalEquivalence
    ((p ≫ identityToPullback.hom.left) ≫ e.inv.left)
  exact ((SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms projection_rlp).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)).comp
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

private theorem classifyAmbient_comp :
    classifyAmbient ≫ (rightFibrationAmbientClassifierIso b).hom = classify := by
  simp [classifyAmbient]

-- The original map has distinct vertices over the same vertex of the walking arrow.
example : ¬ Mono p := by
  intro h
  have he : chosenPoint SSet.coherentIso.x₀ ≫ p = chosenPoint SSet.coherentIso.x₁ ≫ p := by
    simp [chosenPoint, p]
  have h := congrArg (fun k : (Δ[0] : SSet.{1}) ⟶ B ⨯ J ↦
    SSet.yonedaEquiv (k ≫ (prod.snd : B ⨯ J ⟶ J))) ((cancel_mono p).1 he)
  simp only [chosenPoint, prod.lift_snd, SSet.yonedaEquiv_const] at h
  exact coherentIso_x₀_ne_x₁ h

set_option backward.isDefEq.respectTransparency false in
private theorem chosenFinal : IsFinal (B ⨯ J) x := by
  intro n f hf
  have ht : (f ≫ p).app (op ⦋0⦌) (boundaryLastVertex n) = t :=
    (congrArg (p.app (op ⦋0⦌)) hf).trans image_x
  obtain ⟨g, hg⟩ := isFinal_stdSimplexOne_one n (f ≫ p) ht
  let j : (∂Δ[n + 1] : SSet.{1}) ⟶ Δ[n + 1] := ∂Δ[n + 1].ι
  let q := terminal.from J
  let sq : CommSq (f ≫ prod.snd) j q (terminal.from (Δ[n + 1] : SSet.{1})) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let := (SSet.coherentIso.rlp_terminal_from j inferInstance).sq_hasLift sq
  refine ⟨prod.lift g sq.lift, ?_⟩
  apply prod.hom_ext
  · simpa only [Category.assoc, prod.lift_fst] using hg
  · simpa only [Category.assoc, prod.lift_snd] using sq.fac_left

-- At the nonterminal endpoint, the representing map is the original action of b.
example : IsIso (toKanHomotopyCategory.map (rightFibrationClassifierRepresentingMap x classify s)) := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ projection_rightFibration)
  let : (B ⨯ J).Quasicategory := SSet.quasicategory_of_innerFibration p
  have h := representableRightFibration_ambient_tfae_of_categoricalEquivalence p projection_rightFibration x b
    classifyAmbient classifyAmbient_categoricalEquivalence
  rw [classifyAmbient_comp] at h
  have hs : ∀ v, IsIso (toKanHomotopyCategory.map (rightFibrationClassifierRepresentingMap x classify v)) :=
    (h.out 1 2).2 ((SimplicialMap.isHFinal_iff_isFinal x).2 chosenFinal)
  exact hs s

example : contravariantHEquivalences B (rightFibrationPointInclusion p x) := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ projection_rightFibration)
  let : (B ⨯ J).Quasicategory := SSet.quasicategory_of_innerFibration p
  have h := representableRightFibration_ambient_tfae_of_categoricalEquivalence p projection_rightFibration x b
    classifyAmbient classifyAmbient_categoricalEquivalence
  exact (h.out 2 3).1 ((SimplicialMap.isHFinal_iff_isFinal x).2 chosenFinal)

example :
    toKanHomotopyCategory.map (rightFibrationClassifierValuePoint x classify ≫
      rightFibrationClassifierFiberComparison b (p.app (op ⦋0⦌) x)) =
    toKanHomotopyCategory.map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{1}) ≫
      pullback.lift (SSet.const x ≫ classify.left) (𝟙 _) (by
        rw [Category.assoc, Over.w classify, SSet.const_comp, Category.id_comp]
        rfl)) :=
  rightFibrationClassifierValuePoint_comp_fiberComparison x classify

-- Change only the chosen vertex. The very same nonmonomorphic fibration and
-- classification now give false representability and point-inclusion clauses.
private def sectionAtX₁ : B ⟶ B ⨯ J :=
  prod.lift (𝟙 B) (SSet.stdSimplex.isTerminalObj₀.from B ≫ SSet.const SSet.coherentIso.x₁)

private abbrev bad : (B ⨯ J) _⦋0⦌ := sectionAtX₁.app (op ⦋0⦌) s

private theorem sectionAtX₁_comp : sectionAtX₁ ≫ p = 𝟙 B := by
  simp [sectionAtX₁, p]

private theorem bad_not_final : ¬ IsFinal (B ⨯ J) bad := by
  intro h
  apply not_isFinal_stdSimplexOne_zero
  intro n a ha
  have hl : (a ≫ sectionAtX₁).app (op ⦋0⦌) (boundaryLastVertex n) = bad :=
    congrArg (sectionAtX₁.app (op ⦋0⦌)) ha
  obtain ⟨g, hg⟩ := h n (a ≫ sectionAtX₁) hl
  refine ⟨g ≫ p, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, sectionAtX₁_comp, Category.comp_id]

example :
    (¬ ∀ v : B _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (rightFibrationClassifierRepresentingMap bad classify v))) ∧
    ¬ contravariantHEquivalences B (rightFibrationPointInclusion p bad) := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ projection_rightFibration)
  let : (B ⨯ J).Quasicategory := SSet.quasicategory_of_innerFibration p
  have h := representableRightFibration_ambient_tfae_of_categoricalEquivalence p projection_rightFibration bad b
    classifyAmbient classifyAmbient_categoricalEquivalence
  rw [classifyAmbient_comp] at h
  have hn : ¬ SimplicialMap.IsHFinal bad := fun hf ↦
    bad_not_final ((SimplicialMap.isHFinal_iff_isFinal bad).1 hf)
  exact ⟨fun h₁ ↦ hn ((h.out 1 2).1 h₁), fun h₃ ↦ hn ((h.out 2 3).2 h₃)⟩


-- In the terms of Definition 4.4.4.4 the constant functor is representable, by the terminal
-- vertex, and the pair of the source vertex and the component of `bad` does not represent it.
example : IsRepresentableSpacesPresheaf b ∧
    IsRepresentedBySpacesPair b (p.app (op ⦋0⦌) x) (rightFibrationClassifierComponent x classify) ∧
    ¬ IsRepresentedBySpacesPair b (p.app (op ⦋0⦌) bad)
      (rightFibrationClassifierComponent bad classify) := by
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ projection_rightFibration)
  let : (B ⨯ J).Quasicategory := SSet.quasicategory_of_innerFibration p
  have h (v : (B ⨯ J) _⦋0⦌) : IsRepresentedBySpacesPair b (p.app (op ⦋0⦌) v)
      (rightFibrationClassifierComponent v classify) ↔ IsFinal (B ⨯ J) v := by
    have h := representableRightFibration_ambient_tfae_of_categoricalEquivalence p
      projection_rightFibration v b classifyAmbient classifyAmbient_categoricalEquivalence
    rw [classifyAmbient_comp, ← isRepresentedBySpacesPair_classifierComponent_iff] at h
    exact (h.out 1 2).trans (SimplicialMap.isHFinal_iff_isFinal v)
  have hx := (h x).2 chosenFinal
  exact ⟨(isRepresentableSpacesPresheaf_iff b).2 ⟨_, _, hx⟩, hx,
    fun hb ↦ bad_not_final ((h bad).1 hb)⟩

end SpacesClassifier
