module

public import HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
public import HigherToposTheory.Chapter6.LocalModelStructure.ProjectivePresheafComparison
import all HigherToposTheory.Chapter4.OriginalThinConeHomTest
import all HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.ProjectivePresheafComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import all HigherToposTheory.Chapter7.CompletedHypercoverColimit
import all HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter6.AdjunctionCounits
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Naturality of the bounded comparison in Kan tests
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping SliceClassification
open FilteredDiagonalBaseChange HoyoisLocalizedComparison

universe u

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {X : C}

public theorem constantCoefficient_bifibrant (hX : IsTerminal X) (K : KanCat.{u}) :
    BifibrantFor (projectiveKanQuillenModelCategory Cᵒᵖ) (constantCoefficient K.obj) := by
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  let adj := constantPresheafAdj SSet.{u} hX
  let D : SSet.{u} ⥤ (Cᵒᵖ ⥤ SSet.{u}) := Functor.const Cᵒᵖ
  change IsCofibrant (D.obj K.obj) ∧ IsFibrant (D.obj K.obj)
  constructor
  · let : D.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
    have hi : IsInitial (D.obj (⊥_ SSet.{u})) := initialIsInitial.isInitialObj D
    apply (isCofibrant_iff_of_isInitial (D.map (initial.to K.obj)) hi).2
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro P Q p hp
    apply (adj.hasLiftingProperty_iff (initial.to K.obj) p).2
    have hpX : trivialFibrations SSet.{u} (p.app (op X)) := by
      rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
        projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hp
      exact ⟨(fibration_iff _).1 ((SSet.modelCategoryQuillen.fibration_iff _).2 (hp.1 (op X))),
        hp.2 (op X)⟩
    have : Cofibration (initial.to K.obj) := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
    obtain ⟨hP, hW⟩ := (mem_trivialFibrations_iff _).1 hpX
    exact ModelCategory.cm4b (initial.to K.obj) (p.app (op X))
  · rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    intro j
    exact (SSet.modelCategoryQuillen.fibration_iff _).1
      ((isFibrant_iff_of_isTerminal ((terminal.from (D.obj K.obj)).app j)
        (terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj j))).1 K.property)

/-- The literal constant Kan test, as a functor into projectively bifibrant presheaves. -/
@[expose] public def projectiveKanTestCoefficient (hX : IsTerminal X) :
    KanCat.{u} ⥤
      ObjectProperty.FullSubcategory (BifibrantFor (projectiveKanQuillenModelCategory Cᵒᵖ) :
        ObjectProperty (Cᵒᵖ ⥤ SSet.{u})) where
  obj K := ⟨constantCoefficient K.obj, constantCoefficient_bifibrant hX K⟩
  map f := ⟨(Functor.const Cᵒᵖ).map f.hom⟩

/-- A map of tests acts on the original coefficient by that map at every site object. -/
public theorem projectiveKanTestCoefficient_map_app (hX : IsTerminal X) {K T : KanCat.{u}}
    (f : K ⟶ T) (j : Cᵒᵖ) :
    ((projectiveKanTestCoefficient hX).map f).hom.app j = f.hom :=
  rfl


section ProjectiveNerve

open StrictSimplicialDiagrams EnrichedFunctorCategory

attribute [local instance] diagramSimplicialEnrichment

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false

local notation "M" => presheafProjectiveModel C
local notation "I" => presheafIndex C
set_option hygiene false in
local notation "U" => (⊤ : ObjectProperty SSet.{u})
local notation "T" => bifibrantObjects U
local notation "P" => bifibrantDiagrams I U

private theorem constantStrictObj (K : SSet.{u}) :
    (strictToPresheaf C).obj ((nativeEnrichedDiagonal I).obj K) = (Functor.const Cᵒᵖ).obj K := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun j k f ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  ext n t
  rfl

private theorem constantStrict_bifibrant (hX : IsTerminal X) (K : ObjectProperty.FullSubcategory T) :
    letI := (M).model
    P ((nativeEnrichedDiagonal I).obj K.obj) := by
  have kKan : K.obj.KanComplex := K.property.2.2
  obtain ⟨hc, hf⟩ := constantCoefficient_bifibrant hX ⟨K.obj, kKan⟩
  have he : (presheafToStrict C).obj ((Functor.const Cᵒᵖ).obj K.obj) =
      (nativeEnrichedDiagonal I).obj K.obj := by
    rw [← constantStrictObj, ← EnrichedFunctor.comp_obj,
      strictToPresheaf_comp_presheafToStrict]
    rfl
  rw [← he]
  exact ⟨fun _ ↦ trivial, (isCofibrant_projective_iff C _).1 hc, (isFibrant_projective_iff C _).1 hf⟩

/-- The literal enriched constant presheaf takes values in the projectively
bifibrant diagram category. -/
public def projectiveKanTestNerve (hX : IsTerminal X) :
    spaces.{u} ⟶ (letI := (M).model; enrichedNerve (ObjectProperty.FullSubcategory P)) :=
  letI := (M).model
  kanBifibrantNerveIso.inv ≫ supportedEnrichedDiagonalNerve I P T (constantStrict_bifibrant hX)

/-- The projective constant diagram induces the actual coherent test functor
on the whole Kan test space. -/
public theorem projectiveKanTestNerve_comp (hX : IsTerminal X) :
    projectiveKanTestNerve hX ≫ projectivePresheafComparison C M = testPresheaf C := by
  let := (M).model
  unfold projectiveKanTestNerve projectivePresheafComparison
  simp only [Category.assoc]
  change kanBifibrantNerveIso.inv ≫
    (supportedEnrichedDiagonalNerve I P T (constantStrict_bifibrant hX) ≫
      restriction I P T _ (coherentRealizationOrdinaryAugmentation Cᵒᵖ)) ≫
    (projectivePresheafTargetIso C).hom = _
  rw [restriction_supportedEnrichedDiagonalNerve]
  apply uncurry_injective
  unfold testPresheaf HigherToposTheory.FilteredDiagonalBaseChange.diagonalFunctor
  rw [uncurry_curry]
  let A := (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)
  let A' := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op
  let i : A ≅ A' := (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso C)
  let e := kanBifibrantNerveIso.{u}
  change uncurry (((e.inv ≫ curry (CartesianMonoidalCategory.snd A _)) ≫
    (pre i.inv).app _) ≫ (ihom A').map e.hom) = _
  rw [uncurry_natural_right, uncurry_pre_app, uncurry_natural_left, uncurry_curry]
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
    CartesianMonoidalCategory.whiskerRight_snd, Iso.inv_hom_id, Category.comp_id, A']

end ProjectiveNerve

variable (J : GrothendieckTopology C) (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison giving the directed pro-space edge is natural in a literal Kan map. -/
public theorem boundedActualComponent_naturality {K T : KanCat.{u}} (f : K ⟶ T) :
    let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
    let N := boundedNaturalComparison J hX a L ha hL haLex hLLex H
    let e := spacesEdgeOfHom f
    homMk (e.map (boundedMappingFunctor J X)) ≫ homMk (homEdge N (spaces.ofKan T)) =
      homMk (homEdge N (spaces.ofKan K)) ≫ homMk (e.map (namedShape J hX a L ha hL haLex hLLex)) :=
  homEdge_naturality _ _


set_option backward.isDefEq.respectTransparency false in
/-- On fixed coordinates, the very same varying comparison intertwines the
actions of the Kan map transported along the displayed readback isomorphisms. -/
public theorem boundedActualComponent_fixedMate_naturality {K T : KanCat.{u}} (f : K ⟶ T) :
    let V := boundedMappingFunctor J X
    let W := namedShape J hX a L ha hL haLex hLLex
    let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
    let N := boundedNaturalComparison J hX a L ha hL haLex hLLex H
    let x := spaces.ofKan K
    let y := spaces.ofKan T
    let e := spacesEdgeOfHom f
    ∀ {v₀ v₁ w₀ w₁ : spaces.{u}.HomotopyCategory}
      (s₀ : HomotopyCategory.mk (V.app (op ⦋0⦌) x) ≅ v₀)
      (s₁ : HomotopyCategory.mk (V.app (op ⦋0⦌) y) ≅ v₁)
      (t₀ : HomotopyCategory.mk (W.app (op ⦋0⦌) x) ≅ w₀)
      (t₁ : HomotopyCategory.mk (W.app (op ⦋0⦌) y) ≅ w₁)
      (d₀ : v₀ ⟶ w₀) (d₁ : v₁ ⟶ w₁),
      homMk (homEdge N x) ≫ t₀.hom = s₀.hom ≫ d₀ →
      homMk (homEdge N y) ≫ t₁.hom = s₁.hom ≫ d₁ →
      (s₀.inv ≫ homMk (e.map V) ≫ s₁.hom) ≫ d₁ =
        d₀ ≫ (t₀.inv ≫ homMk (e.map W) ≫ t₁.hom) := by
  dsimp only
  intro v₀ v₁ w₀ w₁ s₀ s₁ t₀ t₁ d₀ d₁ h₀ h₁
  let e := spacesEdgeOfHom f
  let V := boundedMappingFunctor J X
  let W := namedShape J hX a L ha hL haLex hLLex
  have h := boundedActualComponent_naturality J hX a L ha hL haLex hLLex f
  dsimp only at h
  change (s₀.inv ≫ homMk (e.map V) ≫ s₁.hom) ≫ d₁ =
    d₀ ≫ (t₀.inv ≫ homMk (e.map W) ≫ t₁.hom)
  let N := boundedNaturalComparison J hX a L ha hL haLex hLLex
    (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex)
  have hd₀ : d₀ = s₀.inv ≫ homMk (homEdge N (spaces.ofKan K)) ≫ t₀.hom := by
    rw [h₀, Iso.inv_hom_id_assoc]
  have hd₁ : d₁ = s₁.inv ≫ homMk (homEdge N (spaces.ofKan T)) ≫ t₁.hom := by
    rw [h₁, Iso.inv_hom_id_assoc]
  rw [hd₀, hd₁]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (homMk (e.map V)), h, Category.assoc]

/-- The chosen local replacement unit is natural on the underlying projective test maps. -/
public theorem projectiveKanTestCoefficient_unit_naturality
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (dM : letI := M; MorphismProperty.FunctorialFactorizationData
      (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    {K T : KanCat.{u}} (f : K ⟶ T) :
    let m := ((projectiveKanTestCoefficient hX).map f).hom
    let R := letI := M; fibrantReplacement dM
    m ≫ coefficientUnit M dM T.obj = coefficientUnit M dM K.obj ≫ R.map m := by
  exact coefficientUnit_naturality M dM f.hom

end

end HigherToposTheory.HoyoisTestSpaceNaturality
