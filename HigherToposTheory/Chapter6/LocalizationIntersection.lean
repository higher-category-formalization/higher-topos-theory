module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Intersections of accessible left exact localizations

[HTT Lemma 6.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)
(April 9, 2017, printed p. 605) states that for an ∞-topos `X` and a small family of
accessible left exact localization functors `Lα : X → X`, the intersection `⋂ Lα X` is an
accessible left exact localization of `X`.

The printed proof builds a transfinite sequence of functors `Fγ` and then says: *it suffices to
verify* (a) that for every `X` and every `Y ∈ ⋂ Lα X` the map `X → F X` induces an equivalence
`Map(F X, Y) → Map(X, Y)`, and (b) that `F X ∈ ⋂ Lα X`. This file formalizes that reduction and
the successor step of (a):

* `IsAccessibleLeftExactLocalizationEndofunctor`: a localization endofunctor
  (HTT Proposition 5.2.7.4(1)) which is left exact and `κ`-continuous for some `u`-small regular
  cardinal `κ` (accessibility as in Definition 6.1.0.4). For `X : SSet.{u + 1}` it corresponds to
  `IsAccessibleLeftExactLocalization` (HTT Definition 6.5.2.17) for the corestriction to the
  essential image, see
  `IsAccessibleLeftExactLocalizationEndofunctor.isAccessibleLeftExactLocalization_iff`.
* `localizationIntersection`: the full subcategory `⋂ Lα X`, as an object property of the
  homotopy category. It is closed under isomorphisms.
* `LocalizationUnit.isIso_precompose_of_mem_localizationIntersection`: an object of
  `⋂ Lα X` is `Lα`-local, i.e. precomposition with the unit `X → Lα X` is an isomorphism
  of mapping spaces (the successor step of (a)).
* `isLocalizationEndofunctor_of_isLocalizationMorphism`: a transformation `id → F` whose
  components are localization morphisms for a replete full subcategory `P` makes `F` a
  localization endofunctor with essential image `P`.
* `isAccessibleLeftExactLocalizationEndofunctor_of_suffices`: the printed reduction. A left exact
  `κ`-continuous endofunctor with a transformation `id → F` satisfying (a) and (b) is an
  accessible left exact localization with essential image `⋂ Lα X`.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "vtx" => SimplicialMap.homotopyEnrichmentVertex

variable {X : SSet.{v}}

/-- An accessible left exact localization endofunctor of `X`: a localization endofunctor
(HTT Proposition 5.2.7.4(1)) which is left exact and commutes with `κ`-filtered colimits
indexed by `u`-small diagrams, for some regular `κ` (HTT Definition 6.1.0.4, Proposition
5.5.1.2(3)). -/
def IsAccessibleLeftExactLocalizationEndofunctor (L : X ⟶ X) : Prop :=
  IsLocalizationEndofunctor L ∧ IsLeftExact L ∧ ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize L κ

/-- The intersection `⋂ Lα X` of the essential images of a family of endofunctors. -/
def localizationIntersection {ι : Sort w} (L : ι → (X ⟶ X)) :
    ObjectProperty X.HomotopyCategory :=
  fun y ↦ ∀ a, essentialImageProperty (L a) y

instance localizationIntersection_isClosedUnderIsomorphisms {ι : Sort w} (L : ι → (X ⟶ X)) :
    (localizationIntersection L).IsClosedUnderIsomorphisms where
  of_iso e hy a := (essentialImageProperty (L a)).prop_of_iso e (hy a)

/-- For a single localization the intersection is its essential image. -/
theorem localizationIntersection_unique {ι : Sort w} [Unique ι] (L : ι → (X ⟶ X)) :
    localizationIntersection L = essentialImageProperty (L default) := by
  funext y
  apply propext
  exact ⟨fun h ↦ h default, fun h a ↦ Unique.eq_default a ▸ h⟩

/-- The intersection is contained in each essential image. -/
theorem localizationIntersection_le {ι : Sort w} (L : ι → (X ⟶ X)) (a : ι) :
    localizationIntersection L ≤ essentialImageProperty (L a) :=
  fun _ h ↦ h a

/-- **Successor step of (a) in the proof of HTT Lemma 6.3.3.4.** Let `η : id → Lα` be a unit
with invertible whiskerings (HTT Proposition 5.2.7.4(3)). For every object `x` and every `z`
in `⋂ Lα X`, precomposition with `ηₓ : x → Lα x` is an isomorphism
`Map(Lα x, z) → Map(x, z)` in the homotopy category of spaces: `z` is `Lα`-local. -/
theorem LocalizationUnit.isIso_precompose_of_mem_localizationIntersection [X.Quasicategory]
    {ι : Sort w} {L : ι → (X ⟶ X)} {a : ι} (η : LocalizationUnit (L a))
    (hη : η.HasInvertibleWhiskerings) (x : X _⦋0⦌) {z : X _⦋0⦌}
    (hz : localizationIntersection L (SSet.HomotopyCategory.mk z)) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (η.app x)) (vtx X z)) :=
  ((isLocalizationMorphism_iff_isIso_precompose_edge _ _).1
    (η.isLocalizationMorphism_app hη x)).2 z (hz a)

/-- The same statement on Hom sets of the homotopy category. -/
theorem LocalizationUnit.bijective_homMk_comp_of_mem_localizationIntersection [X.Quasicategory]
    {ι : Sort w} {L : ι → (X ⟶ X)} {a : ι} (η : LocalizationUnit (L a))
    (hη : η.HasInvertibleWhiskerings) (x : X _⦋0⦌) {z : X _⦋0⦌}
    (hz : localizationIntersection L (SSet.HomotopyCategory.mk z)) :
    Function.Bijective fun s : SSet.HomotopyCategory.mk ((L a).app (op ⦋0⦌) x) ⟶
        SSet.HomotopyCategory.mk z ↦ SSet.HomotopyCategory.homMk (η.app x) ≫ s :=
  (η.isLocalizationMorphism_app hη x).bijective_homMk_comp (hz a)

/-- A localization morphism whose source already lies in the full subcategory is an
isomorphism in the homotopy category. -/
theorem IsLocalizationMorphism.isIso_homMk_of_mem [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory} {a b : X _⦋0⦌} {e : Edge a b}
    (h : IsLocalizationMorphism P (SSet.yonedaEquiv.symm e.edge))
    (ha : P (SSet.HomotopyCategory.mk a)) : IsIso (SSet.HomotopyCategory.homMk e) := by
  have hb : P (SSet.HomotopyCategory.mk b) :=
    ((isLocalizationMorphism_iff_isIso_precompose_edge P e).1 h).1
  obtain ⟨r, hr⟩ := (h.bijective_homMk_comp ha).2 (𝟙 _)
  refine ⟨r, hr, (h.bijective_homMk_comp hb).1 ?_⟩
  simp only at hr ⊢
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

/-- Let `P` be a replete full subcategory and `η : id → F` a transformation whose components
`x → F x` are `P`-localizations (HTT Definition 5.2.7.6). Then `F` is a localization
endofunctor (HTT Proposition 5.2.7.4(1)) with essential image `P`. -/
theorem isLocalizationEndofunctor_of_isLocalizationMorphism [X.Quasicategory]
    {P : ObjectProperty X.HomotopyCategory} [P.IsClosedUnderIsomorphisms] {F : X ⟶ X}
    (η : LocalizationUnit F)
    (hη : ∀ x, IsLocalizationMorphism P (SSet.yonedaEquiv.symm (η.app x).edge)) :
    IsLocalizationEndofunctor F ∧ essentialImageProperty F = P := by
  have hEq : essentialImageProperty F = P := by
    funext y
    apply propext
    constructor
    · rintro ⟨x, ⟨e⟩⟩
      induction x using SSet.HomotopyCategory.rec with
      | mk x =>
        exact P.prop_of_iso e
          ((isLocalizationMorphism_iff_isIso_precompose_edge P (η.app x)).1 (hη x)).1
    · intro hy
      induction y using SSet.HomotopyCategory.rec with
      | mk z =>
        have := (hη z).isIso_homMk_of_mem hy
        exact ⟨SSet.HomotopyCategory.mk z,
          ⟨(asIso (SSet.HomotopyCategory.homMk (η.app z))).symm⟩⟩
  refine ⟨?_, hEq⟩
  have hη' : ∀ x, IsLocalizationMorphism (essentialImageProperty F)
      (SSet.yonedaEquiv.symm (η.app x).edge) := hEq ▸ hη
  obtain ⟨η', hη'u, -⟩ := isAdjunctionUnit_of_components_localize η hη'
  exact ((localizationUnitCriterion F).out 1 2).2
    ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η', hη'u⟩)

/-- **The reduction in the proof of HTT Lemma 6.3.3.4.** Let `F : X → X` be left exact and
`κ`-continuous, with a transformation `η : id → F`, such that
(a) for every `x` and every `z ∈ ⋂ Lα X`, precomposition with `ηₓ` is an isomorphism
`Map(F x, z) → Map(x, z)`, and (b) `F x ∈ ⋂ Lα X` for every `x`.
Then `F` is an accessible left exact localization with essential image `⋂ Lα X`. -/
theorem isAccessibleLeftExactLocalizationEndofunctor_of_suffices [X.Quasicategory] {ι : Sort w}
    {L : ι → (X ⟶ X)} {F : X ⟶ X} (η : LocalizationUnit F)
    (ha : ∀ x z, localizationIntersection L (SSet.HomotopyCategory.mk z) →
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (η.app x)) (vtx X z)))
    (hb : ∀ x, localizationIntersection L (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x)))
    (hlex : IsLeftExact F) {κ : Cardinal.{u}} (hκ : IsKappaContinuousOfSize F κ) :
    IsAccessibleLeftExactLocalizationEndofunctor.{u} F ∧
      essentialImageProperty F = localizationIntersection L := by
  have hη : ∀ x, IsLocalizationMorphism (localizationIntersection L)
      (SSet.yonedaEquiv.symm (η.app x).edge) := fun x ↦
    (isLocalizationMorphism_iff_isIso_precompose_edge _ (η.app x)).2 ⟨hb x, ha x⟩
  obtain ⟨hF, hEq⟩ := isLocalizationEndofunctor_of_isLocalizationMorphism η hη
  exact ⟨⟨hF, hlex, κ, hκ⟩, hEq⟩

end

end HigherToposTheory
