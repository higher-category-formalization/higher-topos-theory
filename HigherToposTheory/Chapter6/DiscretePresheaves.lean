module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.TruncatedObjects

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter6.OrdinaryNerveFunctors
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.SkyscraperSheaves
import HigherToposTheory.Chapter7.SpacesConnectivity
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import all HigherToposTheory.Chapter5.IndNCategories

/-!
# Presheaves of sets on an ∞-category

Let `C` be a small ∞-category. The `0`-truncated objects of the ∞-category of presheaves of spaces
on `C` are the presheaves with discrete values. They form the nerve of an ordinary category, the
category of functors from the homotopy category of `Cᵒᵖ` to sets. This is used in
[HTT §6.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657) for the comparison of
`1`-topoi with ordinary topoi.

For the nerve `C = N(I)` of a category, `HigherToposTheory.Chapter5.IndOrdinaryCategories` describes
the morphisms between such presheaves. Here `C` is arbitrary, and the result is an equivalence of
∞-categories.

## Main results

- `isIso_pre_nerveAdjunction_unit`: `Fun(N(hK), N(E)) ⟶ Fun(K, N(E))` is an isomorphism, for every
  simplicial set `K` and every category `E`. The homotopy category commutes with products, and this
  gives the statement in families.
- `exists_categoricalEquivalence_truncatedPresheaves_nerve`: the description of the presheaves of
  sets.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Diagrams in the nerve of a category -/

private theorem isIso_hoFunctor_map_unit (K : SSet.{w}) :
    IsIso (hoFunctor.map (nerveAdjunction.unit.app K)) :=
  have h := nerveAdjunction.left_triangle_components K
  have : IsIso (hoFunctor.map (nerveAdjunction.unit.app K) ≫
      nerveAdjunction.counit.app (hoFunctor.obj K)) := by rw [h]; exact IsIso.id _
  IsIso.of_isIso_comp_right _ (nerveAdjunction.counit.app (hoFunctor.obj K))

private theorem isIso_hoFunctor_map_whiskerRight {K L : SSet.{w}} (f : K ⟶ L)
    [IsIso (hoFunctor.map f)] (X : SSet.{w}) : IsIso (hoFunctor.map (f ▷ X)) := by
  let := Functor.Monoidal.ofChosenFiniteProducts hoFunctor.{w}
  rw [Functor.Monoidal.map_whiskerRight]
  infer_instance

private theorem bijective_comp_of_isIso_hoFunctor_map {K L : SSet.{w}} (f : K ⟶ L)
    [IsIso (hoFunctor.map f)] (E : Type w) [SmallCategory E] :
    Function.Bijective fun g : L ⟶ nerve E ↦ f ≫ g := by
  let a (Y : SSet.{w}) : (hoFunctor.obj Y ⟶ Cat.of E) ≃ (Y ⟶ nerve E) :=
    nerveAdjunction.homEquiv Y (Cat.of E)
  have h (g : hoFunctor.obj L ⟶ Cat.of E) : f ≫ a L g = a K (hoFunctor.map f ≫ g) :=
    (nerveAdjunction.homEquiv_naturality_left f g).symm
  have h' : Function.Bijective fun g : hoFunctor.obj L ⟶ Cat.of E ↦ hoFunctor.map f ≫ g :=
    ⟨fun _ _ hg ↦ (cancel_epi _).1 hg, fun g ↦ ⟨inv (hoFunctor.map f) ≫ g, by simp⟩⟩
  refine (Function.Bijective.of_comp_iff _ (a L).bijective).1 ?_
  convert (a K).bijective.comp h' using 1
  exact funext h

/-- **Diagrams in the nerve of a category.** A functor from `K` to the nerve of a category `E`
factors uniquely through the nerve of the homotopy category of `K`, also in families. -/
theorem isIso_pre_nerveAdjunction_unit (K : SSet.{w}) (E : Type w) [SmallCategory E] :
    IsIso ((pre (nerveAdjunction.unit.app K)).app (nerve E)) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro X
  have := isIso_hoFunctor_map_unit K
  have := isIso_hoFunctor_map_whiskerRight (nerveAdjunction.unit.app K) X
  let e₁ := (ihom.adjunction (nerve K.HomotopyCategory)).homEquiv X (nerve E)
  let e₂ := (ihom.adjunction K).homEquiv X (nerve E)
  have h := e₂.bijective.comp (bijective_comp_of_isIso_hoFunctor_map
    (nerveAdjunction.unit.app K ▷ X) E)
  have he : (fun g ↦ g ≫ (pre (nerveAdjunction.unit.app K)).app (nerve E)) ∘ e₁ =
      e₂ ∘ fun g ↦ nerveAdjunction.unit.app K ▷ X ≫ g :=
    funext fun g ↦ curry_pre_app (nerveAdjunction.unit.app K) (X := nerve E) (Y := X) g
  exact (Function.Bijective.of_comp_iff _ e₁.bijective).1 (he ▸ h)

/-! ### Sets and discrete spaces -/

/-- A `0`-truncated space is equivalent to the discrete space of its path components. -/
private theorem exists_iso_discreteKan_of_truncated {y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    ∃ A : Type u, Nonempty (HomotopyCategory.mk y ≅ .mk (spaces.ofKan (discreteKan A))) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, spaces.ofKan Y = y := ⟨_, spaces.ofKan_vertexEquiv y⟩
  have : Y.obj.KanComplex := Y.property
  have h := isHomotopyTruncated_zero_iff_componentLabel.1
    ((isTruncatedObject_spaces_iff 0 Y.obj).1 hy)
  let f : Y ⟶ discreteKan (π₀ Y.obj) := ObjectProperty.homMk (componentLabel Y.obj)
  have := isIso_homMk_spacesEdgeOfHom f h
  exact ⟨_, ⟨asIso (homMk (spacesEdgeOfHom f))⟩⟩

/-- Morphisms to a `0`-truncated space are the maps on path components. -/
private theorem bijective_spacesπ₀_map_of_truncated {x y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    Function.Bijective fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦ spacesπ₀.map f := by
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_discreteKan_of_truncated hy
  have h₁ : Function.Bijective fun f : HomotopyCategory.mk x ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan A)) ↦ spacesπ₀.map f := by
    constructor
    · intro f g h
      exact (bijective_spacesπ₀_map rfl).1 (funext fun c ↦ ConcreteCategory.congr_hom h c)
    · intro φ
      obtain ⟨f, hf⟩ := (bijective_spacesπ₀_map (x := x) (A := A) rfl).2 fun c ↦ φ c
      exact ⟨f, by ext c; exact congrFun hf c⟩
  have h₂ := h₁.comp ((Iso.refl _).homCongr e).bijective
  refine (Function.Bijective.of_comp_iff'
    ((Iso.refl _).homCongr (spacesπ₀.mapIso e)).bijective _).1 ?_
  convert h₂ using 1
  funext f
  simp [Iso.homCongr_apply]

/-- The ∞-category of `0`-truncated spaces. -/
private abbrev DiscreteSpaces : SSet.{u + 1} := (truncatedObjects 0 spaces.{u}).toSSet

private instance : DiscreteSpaces.{u}.Quasicategory := fullSubcategory_quasicategory _

/-- The path components of a `0`-truncated space. -/
private def discreteSpacesπ₀ : DiscreteSpaces.{u}.HomotopyCategory ⥤ Type u :=
  mapHomotopyCategory (truncatedObjects 0 spaces.{u}).ι ⋙ spacesπ₀

/-- The homotopy category of `0`-truncated spaces is the category of sets. -/
private instance : discreteSpacesπ₀.{u}.IsEquivalence := by
  obtain ⟨hι⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 spaces.{u})).ordinary
  have hff : discreteSpacesπ₀.{u}.FullyFaithful :=
    ((Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun X Y ↦
      (bijective_spacesπ₀_map_of_truncated
        (isTruncatedObject_val (HomotopyCategory.objEquiv Y))).comp (hι.map_bijective X Y)).some
  refine ⟨hff.faithful, hff.full, ⟨fun A ↦ ?_⟩⟩
  refine ⟨.mk ⟨spaces.ofKan (discreteKan A), (mem_fullSubcategory_obj_zero _ _).2
    (isTruncatedObject_ofKan_discreteKan A)⟩, ⟨(π₀DiscreteKanEquiv A).toIso⟩⟩

/-! ### Presheaves of discrete spaces -/

variable (C : SSet.{u})

/-- The index of presheaves on `C`. -/
private abbrev PresheafIndex : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op

private theorem truncatedObjects_eq_fullVertexImage :
    truncatedObjects 0 (printedPresheaves C) =
      fullVertexImage ((ihom (PresheafIndex C)).map (truncatedObjects 0 spaces.{u}).ι) := by
  have key (F : (printedPresheaves C) _⦋0⦌) : IsTruncatedObject 0 F ↔
      F ∈ Set.range (((ihom (PresheafIndex C)).map (truncatedObjects 0 spaces.{u}).ι).app
        (op ⦋0⦌)) := by
    rw [isTruncatedObject_presheaf_iff_value]
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective F
    simp only [eval_functionSpaceVertex]
    constructor
    · intro h
      let g : PresheafIndex C ⟶ DiscreteSpaces.{u} := Subcomplex.lift f
        (range_le_fullSubcategory_of_vertices _ _ fun x ↦ h (SSet.opObjEquiv x.down))
      refine ⟨functionSpaceVertexEquiv _ _ g, ?_⟩
      rw [functionSpaceVertexEquiv_post, Subcomplex.lift_ι]
    · rintro ⟨g, hg⟩ x
      obtain ⟨g, rfl⟩ := (functionSpaceVertexEquiv _ _).surjective g
      rw [functionSpaceVertexEquiv_post] at hg
      rw [← (functionSpaceVertexEquiv _ _).injective hg]
      exact isTruncatedObject_val _
  exact congrArg (fullSubcategory (printedPresheaves C))
    (funext fun F ↦ propext (key (HomotopyCategory.objEquiv F)))

/-- **Presheaves of sets.** The `0`-truncated presheaves of spaces on a small ∞-category `C` form
the nerve of the ordinary category of presheaves of sets on the homotopy category of `C`. The
latter is written as the category of functors from the homotopy category of `Cᵒᵖ`. -/
theorem exists_categoricalEquivalence_truncatedPresheaves_nerve :
    ∃ e : (truncatedObjects 0 (printedPresheaves C)).toSSet ⟶
      nerve (AsSmall.{u + 1} (C.op.HomotopyCategory ⥤ Type u)), categoricalEquivalences e := by
  let K := PresheafIndex C
  let E := DiscreteSpaces.{u}.HomotopyCategory
  let j := (ihom K).map (truncatedObjects 0 spaces.{u}).ι
  have : IsIso (toFullVertexImage j) := isIso_toFullVertexImage_ihom_fullSubcategory K _
  have := isIso_pre_nerveAdjunction_unit K E
  let e₁ : (truncatedObjects 0 (printedPresheaves C)).toSSet ≅ (ihom K).obj DiscreteSpaces.{u} :=
    Subcomplex.eqToIso (truncatedObjects_eq_fullVertexImage C) ≪≫ (asIso (toFullVertexImage j)).symm
  let u₂ : DiscreteSpaces.{u} ⟶ nerve E := nerveAdjunction.unit.app _
  have h₂ : categoricalEquivalences u₂ :=
    (isCategoricalEquivalence_truncatedObjects_zero_nerveUnit spaces.{u}).categoricalEquivalences
  let e₃ : (ihom K).obj (nerve E) ≅ nerve (K.HomotopyCategory ⥤ E) :=
    (asIso ((pre (nerveAdjunction.unit.app K)).app (nerve E))).symm ≪≫
      (nerveFunctorCategoryIso K.HomotopyCategory E).symm
  let W : (K.HomotopyCategory ⥤ E) ≌ AsSmall.{u + 1} (C.op.HomotopyCategory ⥤ Type u) :=
    ((homotopyCategoryULiftEquivalence C.op).congrLeft.trans
      discreteSpacesπ₀.{u}.asEquivalence.congrRight).trans AsSmall.equiv
  refine ⟨e₁.hom ≫ (ihom K).map u₂ ≫ e₃.hom ≫ nerveMap W.functor, ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (h₂.ihom_map K)
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences_nerveMap W.functor)))

end

end HigherToposTheory
