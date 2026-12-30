module

public import HigherToposTheory.Chapter4.EnrichedChunkHomotopyClasses
public import HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport

/-!
# Small presentations of the original enriched evaluation

The evaluation uses the original hom simplices. Shrinking the object types
and lifting the resulting nerves gives the original restriction map on the
actual large nerves.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedChunkPathObject
open HigherToposTheory.SimplicialCategoryProduct
open scoped Simplicial

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- Shrinking the objects retains the original nerve after lifting its
universe. The isomorphism composes with the original enriched presentation
functor on every thickened simplex. -/
def smallChunkNerveIso (B : Type a) [EnrichedCategory SSet.{s} B] [Small.{s} B] :
    (SSet.uliftFunctor.{a, s}).obj (simplicialNerveFunctor.obj (smallModel B)) ≅
      enrichedNerve B := by
  refine NatIso.ofComponents (fun n ↦ ?_) (fun θ ↦ ?_)
  · let J := cosimplicialThickening.{s}.obj n.unop
    let e : (J ⟶ smallModel B) ≃ EnrichedFunctor SSet.{s} J B :=
      ⟨fun f ↦ f.comp SSet.{s} (toOriginal B), shrinkTarget,
        toOriginal_shrinkTarget, shrinkTarget_toOriginal⟩
    exact (Equiv.ulift.trans e).toIso
  · apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    apply EnrichedFunctor.ext _ (fun _ ↦ rfl)
    intro _ _
    exact Category.comp_id _

@[simp]
theorem smallChunkNerveIso_hom_app (B : Type a) [EnrichedCategory SSet.{s} B] [Small.{s} B]
    (n : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{a, s}).obj (simplicialNerveFunctor.obj (smallModel B))).obj n) :
    (smallChunkNerveIso B).hom.app n x = x.down.comp SSet.{s} (toOriginal B) :=
  rfl

section Presentations

variable (C : SmallSimplicialCategory.{s}) {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory SSet.{s} A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} C A)) (Q : ObjectProperty A)
  [Small.{s} P.FullSubcategory] [Small.{s} Q.FullSubcategory]
  (hPQ : ∀ (F : P.FullSubcategory) (x : C), Q (F.obj.toEnrichedFunctor.obj x))

local notation "E" => smallModel P.FullSubcategory
local notation "B" => smallModel Q.FullSubcategory

/-- The source comparison uses the universe lift of the ambient object
type, including when the type of diagrams is already in the larger universe. -/
def smallDiagramChunkNerveIso :
    (SSet.uliftFunctor.{a, s}).obj (simplicialNerveFunctor.obj E) ≅ enrichedNerve P.FullSubcategory :=
  let e : (SSet.uliftFunctor.{a, s}).obj (simplicialNerveFunctor.obj E) ≅
      (SSet.uliftFunctor.{max a s, s}).obj (simplicialNerveFunctor.obj E) :=
    NatIso.ofComponents (fun _ ↦ (Equiv.ulift.trans Equiv.ulift.symm).toIso) (fun _ ↦ rfl)
  e ≪≫ smallChunkNerveIso P.FullSubcategory

/-- Evaluate the original enriched functors, using small presentations on
the diagram and coefficient object types. -/
def presentedEvaluation : SimplicialCategoryProduct.obj C E ⟶ B :=
  shrinkTarget (evaluate C P Q hPQ ((π₂ C E).comp SSet.{s} (toOriginal P.FullSubcategory))
    (π₁ C E))

/-- The nerve of the presented evaluation recovers the original evaluation
after composing with the two presentation functors. -/
theorem presentedEvaluation_comp_toOriginal {D : SmallSimplicialCategory.{s}}
    (α : D ⟶ E) (β : D ⟶ C) :
    ((SimplicialCategoryProduct.pair β α ≫ presentedEvaluation C P Q hPQ) :
        D ⟶ B).comp SSet.{s} (toOriginal Q.FullSubcategory) =
      evaluate C P Q hPQ (α.comp SSet.{s} (toOriginal P.FullSubcategory)) β := by
  change (SimplicialCategoryProduct.pair β α).comp SSet.{s}
      ((presentedEvaluation C P Q hPQ).comp SSet.{s} (toOriginal Q.FullSubcategory)) = _
  rw [presentedEvaluation, shrinkTarget_toOriginal, ← evaluate_precomp]
  change evaluate C P Q hPQ
    (((SimplicialCategoryProduct.pair β α) ≫ π₂ C E).comp SSet.{s}
      (toOriginal P.FullSubcategory)) ((SimplicialCategoryProduct.pair β α) ≫ π₁ C E) = _
  rw [pair_π₁, pair_π₂]

/-- Applying presented evaluation to a strict family retains the literal
evaluation on the original product, including its hom maps. -/
theorem presentedEvaluation_map_shrinkTarget {D : SmallSimplicialCategory.{s}}
    (F : EnrichedFunctor SSet.{s} D P.FullSubcategory) :
    SimplicialCategoryProduct.map (𝟙 C) (shrinkTarget F) ≫ presentedEvaluation C P Q hPQ =
      shrinkTarget (evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} F) (π₁ C D)) := by
  have hmap : SimplicialCategoryProduct.map (𝟙 C) (shrinkTarget F) =
      SimplicialCategoryProduct.pair (π₁ C D) (π₂ C D ≫ shrinkTarget F) := by
    apply (SimplicialCategoryProduct.isLimit C E).hom_ext
    rintro ⟨j⟩
    cases j
    · exact (map_π₁ _ _).trans ((Category.comp_id _).trans (pair_π₁ _ _).symm)
    · exact (map_π₂ _ _).trans (pair_π₂ _ _).symm
  rw [hmap]
  apply (Function.LeftInverse.injective toOriginal_shrinkTarget)
  change (SimplicialCategoryProduct.pair (π₁ C D) (π₂ C D ≫ shrinkTarget F) ≫
    presentedEvaluation C P Q hPQ : _ ⟶ B).comp SSet.{s} (toOriginal Q.FullSubcategory) =
      (shrinkTarget (evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} F) (π₁ C D))).comp
        SSet.{s} (toOriginal Q.FullSubcategory)
  rw [presentedEvaluation_comp_toOriginal, shrinkTarget_toOriginal]
  change evaluate C P Q hPQ ((π₂ C D).comp SSet.{s}
    ((shrinkTarget F).comp SSet.{s} (toOriginal P.FullSubcategory))) (π₁ C D) = _
  exact congrArg (fun e ↦ evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} e) (π₁ C D))
    (shrinkTarget_toOriginal F)

/-- The original evaluation on localized Hom sets, with its two target
object types presented in the universe of the test shape. -/
def presentedLocalizedEvaluation (D : SmallSimplicialCategory.{s}) :
    (JoyalBergner.bergnerWeakEquivalences.Q.obj D ⟶ JoyalBergner.bergnerWeakEquivalences.Q.obj E) →
      (JoyalBergner.bergnerWeakEquivalences.Q.obj (SimplicialCategoryProduct.obj C D) ⟶
        JoyalBergner.bergnerWeakEquivalences.Q.obj B) :=
  fun f ↦ (localizedLeftIso C).inv.app D ≫ (localizedLeft C).map f ≫
    (localizedLeftIso C).hom.app E ≫
      JoyalBergner.bergnerWeakEquivalences.Q.map (presentedEvaluation C P Q hPQ)

@[simp]
theorem presentedLocalizedEvaluation_map {D : SmallSimplicialCategory.{s}} (f : D ⟶ E) :
    presentedLocalizedEvaluation C P Q hPQ D (JoyalBergner.bergnerWeakEquivalences.Q.map f) =
      JoyalBergner.bergnerWeakEquivalences.Q.map
        (SimplicialCategoryProduct.map (𝟙 C) f ≫ presentedEvaluation C P Q hPQ) := by
  let e := localizedLeftIso C
  change e.inv.app D ≫ (JoyalBergner.bergnerWeakEquivalences.Q ⋙ localizedLeft C).map f ≫
    e.hom.app E ≫ JoyalBergner.bergnerWeakEquivalences.Q.map (presentedEvaluation C P Q hPQ) = _
  rw [← e.inv.naturality_assoc f, e.inv_hom_id_app_assoc, Functor.map_comp]
  rfl

/-- The presented localized evaluation commutes with literal change of test
shape. -/
theorem presentedLocalizedEvaluation_precomp {D D' : SmallSimplicialCategory.{s}}
    (p : D' ⟶ D) (z : JoyalBergner.bergnerWeakEquivalences.Q.obj D ⟶
      JoyalBergner.bergnerWeakEquivalences.Q.obj E) :
    presentedLocalizedEvaluation C P Q hPQ D'
      (JoyalBergner.bergnerWeakEquivalences.Q.map p ≫ z) =
      JoyalBergner.bergnerWeakEquivalences.Q.map (SimplicialCategoryProduct.map (𝟙 C) p) ≫
        presentedLocalizedEvaluation C P Q hPQ D z := by
  let e := localizedLeftIso C
  simp only [presentedLocalizedEvaluation, Functor.map_comp, Category.assoc]
  exact (e.inv.naturality_assoc p _).symm

/-- The restriction on the small presentations, before lifting the shape
and the two endpoints to the universe of the original nerves. -/
def presentedRestriction {S : SSet.{s}} (u : coherentRealization.obj S ⟶ C) :
    simplicialNerveFunctor.obj E ⟶ functorSimplicialSet S (simplicialNerveFunctor.obj B) :=
  curry (coherentRealizationAdjunction.homEquiv _ _ u ▷ simplicialNerveFunctor.obj E ≫
    (coherentNerveProductIso C E).hom ≫ simplicialNerveFunctor.map (presentedEvaluation C P Q hPQ))

/-- The coherent mate of a test map followed by the presented restriction
uses the supplied shape map and the original enriched evaluation. -/
theorem presentedRestriction_adjunct {S K : SSet.{s}} (u : coherentRealization.obj S ⟶ C)
    (f : K ⟶ simplicialNerveFunctor.obj E) :
    (coherentRealizationAdjunction.homEquiv (S ⊗ K) B).symm
        (uncurry (f ≫ presentedRestriction C P Q hPQ u)) =
      coherentRealizationProductComparison S K ≫
        SimplicialCategoryProduct.map u ((coherentRealizationAdjunction.homEquiv K E).symm f) ≫
          presentedEvaluation C P Q hPQ := by
  let N := simplicialNerveFunctor.{s}
  let adj := coherentRealizationAdjunction.{s}
  let cmp := coherentRealizationProductComparison S K
  let g := (adj.homEquiv K E).symm f
  have hg : adj.homEquiv K E g = f := Equiv.apply_symm_apply _ _
  apply (adj.homEquiv _ B).injective
  rw [Equiv.apply_symm_apply, uncurry_natural_left, presentedRestriction, uncurry_curry,
    ← Category.assoc cmp, Adjunction.homEquiv_naturality_right]
  have hp : adj.homEquiv (S ⊗ K) (SimplicialCategoryProduct.obj C E)
      (cmp ≫ SimplicialCategoryProduct.map u g) =
        S ◁ f ≫ adj.homEquiv S C u ▷ N.obj E ≫ (coherentNerveProductIso C E).hom := by
    let : Limits.PreservesLimits N := adj.rightAdjoint_preservesLimits
    apply (Limits.mapIsLimitOfPreservesOfIsLimit N _ _
      (SimplicialCategoryProduct.isLimit C E)).hom_ext
    rintro ⟨j⟩
    cases j
    · change adj.homEquiv _ _ (cmp ≫ SimplicialCategoryProduct.map u g) ≫ N.map (π₁ C E) =
        (S ◁ f ≫ adj.homEquiv S C u ▷ N.obj E ≫ (coherentNerveProductIso C E).hom) ≫
          N.map (π₁ C E)
      rw [Category.assoc, Category.assoc, coherentNerveProductIso_π₁,
        CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
        ← Adjunction.homEquiv_naturality_right, Category.assoc, map_π₁,
        coherentRealizationProductComparison_π₁_assoc, Adjunction.homEquiv_naturality_left]
    · change adj.homEquiv _ _ (cmp ≫ SimplicialCategoryProduct.map u g) ≫ N.map (π₂ C E) =
        (S ◁ f ≫ adj.homEquiv S C u ▷ N.obj E ≫ (coherentNerveProductIso C E).hom) ≫
          N.map (π₂ C E)
      rw [Category.assoc, Category.assoc, coherentNerveProductIso_π₂,
        CartesianMonoidalCategory.whiskerRight_snd, CartesianMonoidalCategory.whiskerLeft_snd,
        ← Adjunction.homEquiv_naturality_right, Category.assoc, map_π₂,
        coherentRealizationProductComparison_π₂_assoc, Adjunction.homEquiv_naturality_left, hg]
  rw [hp]
  rfl

/-- The two presentation isomorphisms identify the small restriction with
the original strict restriction along the given coherent-realization map. -/
theorem presentedRestriction_comm {S : SSet.{s}} (u : coherentRealization.obj S ⟶ C) :
    (smallDiagramChunkNerveIso C P).hom ≫ restriction C P Q hPQ u =
      (SSet.uliftFunctor.{a, s}).map (presentedRestriction C P Q hPQ u) ≫
      simplicialULiftExpComparison.{s, a} S (simplicialNerveFunctor.obj B) ≫
      (ihom ((SSet.uliftFunctor.{a, s}).obj S)).map (smallChunkNerveIso Q.FullSubcategory).hom := by
  apply uncurry_injective
  rw [← Category.assoc, uncurry_natural_left, uncurry_restriction, uncurry_natural_right,
    uncurry_map_simplicialULiftExpComparison]
  rw [presentedRestriction, uncurry_curry]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  simp only [NatTrans.comp_app, types_comp_apply]
  rw [uliftTensor_app]
  let β := (coherentRealizationAdjunction.homEquiv _ _ u).app n x.down
  let t := (coherentNerveProductIso C E).hom.app n (β, y.down)
  have h₁ : t ≫ π₁ C E = β := congr($(coherentNerveProductIso_π₁ C E).app n (β, y.down))
  have h₂ : t ≫ π₂ C E = y.down := congr($(coherentNerveProductIso_π₂ C E).app n (β, y.down))
  have ht : t = SimplicialCategoryProduct.pair β y.down := by
    apply (SimplicialCategoryProduct.isLimit C E).hom_ext
    rintro ⟨j⟩
    cases j
    · exact h₁.trans (pair_π₁ β y.down).symm
    · exact h₂.trans (pair_π₂ β y.down).symm
  change evaluate C P Q hPQ (y.down.comp SSet.{s} (toOriginal P.FullSubcategory)) β =
    (t ≫ presentedEvaluation C P Q hPQ : _ ⟶ B).comp SSet.{s} (toOriginal Q.FullSubcategory)
  rw [ht]
  exact (presentedEvaluation_comp_toOriginal C P Q hPQ y.down β).symm

end Presentations

section CommonUniverse

variable (C : SmallSimplicialCategory.{s}) {A : Type s} [Category.{s} A]
  [EnrichedOrdinaryCategory SSet.{s} A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} C A)) (Q : ObjectProperty A)
  (hPQ : ∀ (F : P.FullSubcategory) (x : C), Q (F.obj.toEnrichedFunctor.obj x))

local notation "L" => MorphismProperty.Q JoyalBergner.bergnerWeakEquivalences
local notation "E" => smallModel P.FullSubcategory
local notation "B" => smallModel Q.FullSubcategory
local notation "E₀" => EnrichedCat.of SSet P.FullSubcategory
local notation "B₀" => EnrichedCat.of SSet Q.FullSubcategory

/-- In the common universe the presented localized evaluation commutes with
the original localized evaluation on the literal full enriched categories. -/
theorem presentedLocalizedEvaluation_comp_toOriginal (D : SmallSimplicialCategory.{s})
    (z : (L).obj D ⟶ (L).obj E) :
    presentedLocalizedEvaluation C P Q hPQ D z ≫ (L).map
      (show B ⟶ B₀ from toOriginal Q.FullSubcategory) =
      localizedEvaluation C P Q hPQ D
        (z ≫ (L).map (show E ⟶ E₀ from toOriginal P.FullSubcategory)) := by
  let j : E ⟶ E₀ := toOriginal P.FullSubcategory
  let k : B ⟶ B₀ := toOriginal Q.FullSubcategory
  let j' := SimplicialCategoryProduct.map (𝟙 C) j
  have h : j' ≫ enrichedEvaluation C P Q hPQ = presentedEvaluation C P Q hPQ ≫ k := by
    have h₁ : j' ≫ π₁ C E₀ = π₁ C E := (map_π₁ _ _).trans (Category.comp_id _)
    have h₂ : j' ≫ π₂ C E₀ = π₂ C E ≫ j := map_π₂ _ _
    change j'.comp SSet.{s} (evaluate C P Q hPQ (π₂ C E₀) (π₁ C E₀)) =
      (presentedEvaluation C P Q hPQ).comp SSet.{s} (toOriginal Q.FullSubcategory)
    rw [← evaluate_precomp]
    change evaluate C P Q hPQ (j' ≫ π₂ C E₀) (j' ≫ π₁ C E₀) = _
    rw [h₁, h₂, presentedEvaluation, shrinkTarget_toOriginal]
    rfl
  let e := localizedLeftIso C
  simp only [presentedLocalizedEvaluation, localizedEvaluation, Functor.map_comp, Category.assoc]
  change e.inv.app D ≫ (localizedLeft C).map z ≫ e.hom.app E ≫
        (L).map (presentedEvaluation C P Q hPQ) ≫ (L).map k =
      e.inv.app D ≫ (localizedLeft C).map z ≫
        ((L) ⋙ localizedLeft C).map j ≫ e.hom.app E₀ ≫
          (L).map (enrichedEvaluation C P Q hPQ)
  rw [e.hom.naturality_assoc]
  have hm : (L).map (presentedEvaluation C P Q hPQ) ≫ (L).map k =
      (L).map j' ≫ (L).map (enrichedEvaluation C P Q hPQ) := by
    rw [← (L).map_comp, ← (L).map_comp, h]
  exact congrArg (fun t ↦ e.inv.app D ≫ (localizedLeft C).map z ≫ e.hom.app E ≫ t) hm

end CommonUniverse

end

end HigherToposTheory.StrictSimplicialDiagrams
