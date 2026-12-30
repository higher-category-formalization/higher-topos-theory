module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
import all LeanFormalizations.Quasicategories.SimplicialComponentCategory

/-!
# The Bergner localization test for strict diagram restriction

The comparison with the homotopy category of simplicial categories in the
proof of HTT Proposition 4.2.4.4 uses the original coherent realization of
the restriction map. This module records the equivalence test that turns a
bijection on localized Hom sets into full faithfulness and essential
surjectivity of the map of simplicial sets.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open HigherToposTheory.SimplicialCategoryProduct (map_π₁ map_π₂)

universe u

set_option autoImplicit false

namespace HigherToposTheory

/-- Testing postcomposition with the literal coherent realization in the
Bergner localization detects full faithfulness and essential surjectivity. -/
theorem simplicialMap_fullyFaithful_essSurj_iff_bergnerHom_bijective
    [ModelCategory SmallSimplicialCategory.{u}]
    (hW : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SimplicialMap.IsFullyFaithful f ∧ SimplicialMap.IsEssentiallySurjective f) ↔
      ∀ D : SmallSimplicialCategory.{u},
        Function.Bijective (fun (g : (weakEquivalences SmallSimplicialCategory.{u}).Q.obj D ⟶
          (weakEquivalences SmallSimplicialCategory.{u}).Q.obj (coherentRealization.obj X)) ↦
          g ≫ (weakEquivalences SmallSimplicialCategory.{u}).Q.map (coherentRealization.map f)) := by
  let W := weakEquivalences SmallSimplicialCategory.{u}
  let Q := (W).Q
  let r := coherentRealization.map f
  let q := Q.map r
  have he : (SimplicialMap.IsFullyFaithful f ∧ SimplicialMap.IsEssentiallySurjective f) ↔
      JoyalBergner.bergnerWeakEquivalences r :=
    (SimplicialMap.isGeometricEquivalence_iff f).symm.trans
      (JoyalBergner.bergnerWeakEquivalences_iff r).symm
  have hc : IsIso q ↔ JoyalBergner.bergnerWeakEquivalences r := by
    rw [← hW]
    exact (weakEquivalence_iff_localization_isIso r).symm.trans (weakEquivalence_iff r)
  rw [he, ← hc]
  change IsIso q ↔ ∀ D, Function.Bijective (fun (g : Q.obj D ⟶ Q.obj _) ↦ g ≫ q)
  rw [isIso_iff_yoneda_map_bijective]
  constructor
  · exact fun h D ↦ h (Q.obj D)
  · intro h D
    obtain ⟨D, rfl⟩ := (Localization.Construction.objEquiv W).surjective D
    exact h D

namespace SimplicialCategoryProduct

noncomputable section

open LeanFormalizations.Quasicategories.SimplicialComponents

private abbrev componentsComparison (C D : SmallSimplicialCategory.{u}) :
    ComponentCategory.{u} (obj C D) ⥤ ComponentCategory.{u} C × ComponentCategory.{u} D :=
  (componentFunctor (π₁ C D)).prod' (componentFunctor (π₂ C D))

private def componentsComparisonFullyFaithful (C D : SmallSimplicialCategory.{u}) :
    (componentsComparison C D).FullyFaithful where
  preimage {x y} f :=
    (π₀ProdEquiv (x.1 ⟶[SSet.{u}] y.1) (x.2 ⟶[SSet.{u}] y.2)).symm f
  map_preimage {x y} f :=
    (π₀ProdEquiv (x.1 ⟶[SSet.{u}] y.1) (x.2 ⟶[SSet.{u}] y.2)).apply_symm_apply f
  preimage_map {x y} f :=
    (π₀ProdEquiv (x.1 ⟶[SSet.{u}] y.1) (x.2 ⟶[SSet.{u}] y.2)).symm_apply_apply f

/-- Products preserve Bergner weak equivalences, with essential surjectivity
tested on the actual component categories. -/
theorem map_bergnerWeakEquivalences {A B C D : SmallSimplicialCategory.{u}} (f : A ⟶ C)
    (g : B ⟶ D) (hf : JoyalBergner.bergnerWeakEquivalences f)
    (hg : JoyalBergner.bergnerWeakEquivalences g) :
    JoyalBergner.bergnerWeakEquivalences (map f g) := by
  refine ⟨fun x y ↦ ?_, ⟨fun z ↦ ?_⟩⟩
  · rw [map_hom]
    exact simplicialGeometricWeakEquivalences_tensor _ _ (hf.1 x.1 y.1) (hg.1 x.2 y.2)
  · obtain ⟨x, ⟨ex⟩⟩ := hf.2.mem_essImage z.1
    obtain ⟨y, ⟨ey⟩⟩ := hg.2.mem_essImage z.2
    refine ⟨of (x, y), ⟨(componentsComparisonFullyFaithful C D).preimageIso ?_⟩⟩
    exact { hom := (ex.hom, ey.hom), inv := (ex.inv, ey.inv)
            hom_inv_id := Prod.ext ex.hom_inv_id ey.hom_inv_id
            inv_hom_id := Prod.ext ex.inv_hom_id ey.inv_hom_id }

@[reassoc]
theorem map_comp_map {A₁ A₂ A₃ B₁ B₂ B₃ : SmallSimplicialCategory.{u}}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    map f₁ g₁ ≫ map f₂ g₂ = map (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply (isLimit A₃ B₃).hom_ext
  rintro ⟨i⟩
  cases i <;> simp [Category.assoc]

@[expose] def productLeft (C : SmallSimplicialCategory.{u}) :
    SmallSimplicialCategory.{u} ⥤ SmallSimplicialCategory.{u} where
  obj D := obj C D
  map f := map (𝟙 C) f
  map_id D := by
    apply (isLimit C D).hom_ext
    rintro ⟨i⟩
    cases i <;> simp
  map_comp f g := by
    rw [map_comp_map, Category.id_comp]

local notation "W" => JoyalBergner.bergnerWeakEquivalences

private theorem productLeft_inverts (C : SmallSimplicialCategory.{u}) :
    (W).IsInvertedBy (productLeft C ⋙ (W).Q) :=
  fun _ _ f hf ↦ Localization.inverts (W).Q W _ (map_bergnerWeakEquivalences (𝟙 C) f
    ((W).id_mem C) hf)

/-- Taking the product with a fixed category on the left descends to the
Bergner localization. -/
def localizedLeft (C : SmallSimplicialCategory.{u}) :
    (W).Localization ⥤ (W).Localization :=
  Localization.lift (productLeft C ⋙ (W).Q) (productLeft_inverts C) (W).Q

/-- The comparison identifies the localized product with the actual product
on every original simplicial category. -/
def localizedLeftIso (C : SmallSimplicialCategory.{u}) :
    (W).Q ⋙ localizedLeft C ≅ productLeft C ⋙ (W).Q :=
  Localization.fac (productLeft C ⋙ (W).Q) (productLeft_inverts C) (W).Q

end

end SimplicialCategoryProduct

namespace StrictSimplicialDiagrams

noncomputable section

variable (C : SmallSimplicialCategory.{u}) {A : Type u} [Category.{u} A]
  [EnrichedOrdinaryCategory SSet.{u} A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} C A)) (Q : ObjectProperty A)
  (hPQ : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X))

local notation "E" => EnrichedCat.of SSet P.FullSubcategory
local notation "B" => EnrichedCat.of SSet Q.FullSubcategory
local notation "N" => simplicialNerveFunctor
local notation "R" => coherentRealization
local notation "adj" => coherentRealizationAdjunction

/-- The actual enriched evaluation on the product of the indexing category
with the full category of the chosen diagrams. -/
def enrichedEvaluation : SimplicialCategoryProduct.obj C E ⟶ B :=
  evaluate C P Q hPQ (SimplicialCategoryProduct.π₂ C E) (SimplicialCategoryProduct.π₁ C E)

local notation "W" => JoyalBergner.bergnerWeakEquivalences

/-- The function on localized morphisms of HTT A.3.4.14, using the original
enriched evaluation after taking the product with the index category. -/
def localizedEvaluation (D : SmallSimplicialCategory.{u}) :
    ((W).Q.obj D ⟶ (W).Q.obj E) →
      ((W).Q.obj (SimplicialCategoryProduct.obj C D) ⟶ (W).Q.obj B) :=
  fun f ↦ (SimplicialCategoryProduct.localizedLeftIso C).inv.app D ≫
    (SimplicialCategoryProduct.localizedLeft C).map f ≫
      (SimplicialCategoryProduct.localizedLeftIso C).hom.app E ≫
        (W).Q.map (enrichedEvaluation C P Q hPQ)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem localizedEvaluation_map {D : SmallSimplicialCategory.{u}} (f : D ⟶ E) :
    localizedEvaluation C P Q hPQ D ((W).Q.map f) =
      (W).Q.map (SimplicialCategoryProduct.map (𝟙 C) f ≫ enrichedEvaluation C P Q hPQ) := by
  let e := SimplicialCategoryProduct.localizedLeftIso C
  change e.inv.app D ≫ ((W).Q ⋙ SimplicialCategoryProduct.localizedLeft C).map f ≫
    e.hom.app E ≫ (W).Q.map (enrichedEvaluation C P Q hPQ) = _
  rw [← e.inv.naturality_assoc f, e.inv_hom_id_app_assoc, Functor.map_comp]
  rfl

theorem uncurry_restrictionSmall_eq_nerveEvaluation {S : SSet.{u}} (u : (R).obj S ⟶ C) :
    uncurry (restrictionSmall C P Q hPQ u) =
      (adj).homEquiv S C u ▷ (N).obj E ≫ (coherentNerveProductIso C E).hom ≫
        (N).map (enrichedEvaluation C P Q hPQ) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  rw [uncurry_restrictionSmall_app]
  let b := ((adj).homEquiv S C u).app n x
  let p := (coherentNerveProductIso C E).hom.app n (b, y)
  have h₁ : p ≫ SimplicialCategoryProduct.π₁ C E = b :=
    congr($(coherentNerveProductIso_π₁ C E).app n (b, y))
  have h₂ : p ≫ SimplicialCategoryProduct.π₂ C E = y :=
    congr($(coherentNerveProductIso_π₂ C E).app n (b, y))
  change evaluate C P Q hPQ y b = p ≫ enrichedEvaluation C P Q hPQ
  rw [← h₂, ← h₁]
  exact evaluate_precomp C P Q hPQ (SimplicialCategoryProduct.π₂ C E)
    (SimplicialCategoryProduct.π₁ C E) p

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of the uncurried restriction is composition of the original
shape map and the nerve counit with actual enriched evaluation. -/
theorem uncurry_restrictionSmall_adjunct {S : SSet.{u}} (u : (R).obj S ⟶ C) :
    ((adj).homEquiv _ B).symm (uncurry (restrictionSmall C P Q hPQ u)) =
      coherentRealizationProductComparison S ((N).obj E) ≫
        SimplicialCategoryProduct.map u ((adj).counit.app E) ≫ enrichedEvaluation C P Q hPQ := by
  let cmp := coherentRealizationProductComparison S ((N).obj E)
  let p := SimplicialCategoryProduct.map u ((adj).counit.app E)
  have hε : (adj).homEquiv _ E ((adj).counit.app E) = 𝟙 _ := by
    rw [← (adj).homEquiv_symm_id E, Equiv.apply_symm_apply]
  have h₁ : cmp ≫ p ≫ SimplicialCategoryProduct.π₁ C E =
      (R).map (fst S ((N).obj E)) ≫ u :=
    (congrArg (fun q ↦ cmp ≫ q) (map_π₁ u ((adj).counit.app E))).trans
      (coherentRealizationProductComparison_π₁_assoc S ((N).obj E) u)
  have h₂ : cmp ≫ p ≫ SimplicialCategoryProduct.π₂ C E =
      (R).map (snd S ((N).obj E)) ≫ (adj).counit.app E :=
    (congrArg (fun q ↦ cmp ≫ q) (map_π₂ u ((adj).counit.app E))).trans
      (coherentRealizationProductComparison_π₂_assoc S ((N).obj E) ((adj).counit.app E))
  have hp : (adj).homEquiv _ _ (cmp ≫ p) =
      (adj).homEquiv S C u ▷ (N).obj E ≫ (coherentNerveProductIso C E).hom := by
    let : PreservesLimits N := (adj).rightAdjoint_preservesLimits
    apply (mapIsLimitOfPreservesOfIsLimit N _ _ (SimplicialCategoryProduct.isLimit C E)).hom_ext
    rintro ⟨i⟩
    cases i
    · change (adj).homEquiv _ _ (cmp ≫ p) ≫ (N).map (SimplicialCategoryProduct.π₁ C E) =
        ((adj).homEquiv S C u ▷ (N).obj E) ≫ (coherentNerveProductIso C E).hom ≫
          (N).map (SimplicialCategoryProduct.π₁ C E)
      rw [coherentNerveProductIso_π₁, ← Adjunction.homEquiv_naturality_right,
        Category.assoc, h₁,
        Adjunction.homEquiv_naturality_left, CartesianMonoidalCategory.whiskerRight_fst]
    · change (adj).homEquiv _ _ (cmp ≫ p) ≫ (N).map (SimplicialCategoryProduct.π₂ C E) =
        ((adj).homEquiv S C u ▷ (N).obj E) ≫ (coherentNerveProductIso C E).hom ≫
          (N).map (SimplicialCategoryProduct.π₂ C E)
      rw [coherentNerveProductIso_π₂, ← Adjunction.homEquiv_naturality_right,
        Category.assoc, h₂,
        Adjunction.homEquiv_naturality_left, hε,
        CartesianMonoidalCategory.whiskerRight_snd, Category.comp_id]
  apply ((adj).homEquiv _ B).injective
  rw [Equiv.apply_symm_apply]
  change uncurry (restrictionSmall C P Q hPQ u) =
    (adj).homEquiv (S ⊗ (N).obj E) B ((cmp ≫ p) ≫ enrichedEvaluation C P Q hPQ)
  rw [Adjunction.homEquiv_naturality_right, hp, Category.assoc]
  exact uncurry_restrictionSmall_eq_nerveEvaluation C P Q hPQ u

set_option backward.isDefEq.respectTransparency false in
/-- On a strict representative of a test morphism, the localized evaluation
map computes the adjoint of the uncurried literal restriction. -/
theorem localized_uncurry_restrictionSmall {S K : SSet.{u}} (u : (R).obj S ⟶ C)
    (f : K ⟶ (N).obj E) :
    (W).Q.map (((adj).homEquiv _ B).symm (uncurry (f ≫ restrictionSmall C P Q hPQ u))) =
      (W).Q.map (coherentRealizationProductComparison S K ≫
        SimplicialCategoryProduct.map u (𝟙 ((R).obj K))) ≫
          localizedEvaluation C P Q hPQ ((R).obj K) ((W).Q.map (((adj).homEquiv _ E).symm f)) := by
  let q := ((adj).homEquiv K E).symm f
  have hf : (R).map f ≫ (adj).counit.app E = q :=
    ((adj).homEquiv_counit K E f).symm
  have hmap :
      SimplicialCategoryProduct.map (𝟙 ((R).obj S)) ((R).map f) ≫
          SimplicialCategoryProduct.map u ((adj).counit.app E) =
        SimplicialCategoryProduct.map u (𝟙 ((R).obj K)) ≫
          SimplicialCategoryProduct.map (𝟙 C) q := by
    rw [SimplicialCategoryProduct.map_comp_map, SimplicialCategoryProduct.map_comp_map,
      Category.id_comp, Category.id_comp, Category.comp_id, hf]
  rw [localizedEvaluation_map, ← Functor.map_comp]
  congr 1
  have ha : ((adj).homEquiv (S ⊗ (N).obj E) B).symm
      (uncurry (restrictionSmall C P Q hPQ u)) =
        coherentRealizationProductComparison S ((N).obj E) ≫
          SimplicialCategoryProduct.map u ((adj).counit.app E) ≫ enrichedEvaluation C P Q hPQ :=
    uncurry_restrictionSmall_adjunct C P Q hPQ u
  rw [uncurry_natural_left, Adjunction.homEquiv_naturality_left_symm, ha]
  have hc : (R).map (S ◁ f) ≫ coherentRealizationProductComparison S ((N).obj E) =
      coherentRealizationProductComparison S K ≫
        SimplicialCategoryProduct.map (𝟙 ((R).obj S)) ((R).map f) := by
    have hid : (R).map (𝟙 S) = 𝟙 ((R).obj S) := (R).map_id S
    simpa only [id_tensorHom, hid] using coherentRealizationProductComparison_naturality (𝟙 S) f
  rw [← Category.assoc _ (coherentRealizationProductComparison S ((N).obj E)), hc]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ (enrichedEvaluation C P Q hPQ), hmap, Category.assoc]

end

end StrictSimplicialDiagrams

end HigherToposTheory
