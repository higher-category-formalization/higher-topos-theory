module

public import HigherToposTheory.Chapter1.SpacesComponents
public import HigherToposTheory.Chapter5.Localizations
public import HigherToposTheory.Chapter6.SphereHomotopyGroups
public import HigherToposTheory.Chapter7.SpacesPointClasses

import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.SkyscraperSheaves
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The `0`-truncation of a space is its set of path components

Let `X` be a Kan complex, regarded as an object of the ∞-category of spaces
([HTT Definition 1.2.16.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=69)). Its
`0`-truncation in the sense of
[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515) is the discrete
space on the set `π₀ X` of path components, and the map `X ⟶ π₀ X` sending a point to its component
exhibits it. This computes `π₀` in the sense of HTT Definition 6.5.1.1 in degree zero. We prove it
as an auxiliary result for
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) (Hub #3245).

As everywhere in this library, a `0`-truncation is a morphism `e : x ⟶ y` with
`IsLocalizationMorphism (truncatedObjectProperty 0 spaces) e`: `y` is `0`-truncated and every
morphism from `x` to a `0`-truncated object factors uniquely through `e` in the homotopy category.

## Main results

- `bijective_homMk_comp_of_bijective_spacesπ₀_map`: a morphism of spaces which is bijective on path
  components induces bijections on homotopy classes of maps to `0`-truncated spaces.
- `isLocalizationMorphism_zero_spaces_iff`: a morphism `e : x ⟶ y` of spaces is a `0`-truncation if
  and only if `y` is `0`-truncated and `e` is bijective on path components. In particular
  `0`-truncation preserves path components (`IsLocalizationMorphism.bijective_spacesπ₀_map`).
- `isLocalizationMorphism_spacesEdgeOfHom_iff`: the same statement for a map of Kan complexes.
- `isLocalizationMorphism_spacesComponentsEdge`: the map `X ⟶ π₀ X` to the discrete space on the
  path components is a `0`-truncation.
- `exists_iso_of_isLocalizationMorphism_zero_spaces`: every `0`-truncation of `X` is equivalent to
  this one, under `X`.
- `isPointedZeroTruncation_spacesComponentsEdge`: for a point `x₀` of `X`, the component of `x₀`,
  as a point of the discrete space, is the pointed `0`-truncation of `x₀` in the sense of
  `IsPointedZeroTruncation`, the notion used in HTT Definition 6.5.1.1.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Maps to `0`-truncated spaces -/

private theorem spacesπ₀_map_comp' {y z w : spaces.{u}.HomotopyCategory} (f : y ⟶ z) (g : z ⟶ w)
    (c : spacesπ₀.obj y) : spacesπ₀.map (f ≫ g) c = spacesπ₀.map g (spacesπ₀.map f c) :=
  Functor.map_comp_apply spacesπ₀ f g c

/-- The class of a map of Kan complexes acts on path components as the map does. -/
theorem spacesπ₀_map_homMk_spacesEdgeOfHom {X Y : KanCat.{u}} (f : X ⟶ Y) (c : π₀ X.obj) :
    spacesπ₀.map (homMk (spacesEdgeOfHom f)) c = mapπ₀ f.hom c :=
  (spacesπ₀_map_homMk (spacesEdgeOfHom f) c).trans
    (congrArg (fun g : X ⟶ Y ↦ mapπ₀ g.hom c) (spacesHom_spacesEdgeOfHom f))

/-- A `0`-truncated space is equivalent to the discrete space on its path components. -/
theorem exists_iso_discreteKan_of_isTruncatedObject {y : spaces.{u} _⦋0⦌}
    (hy : IsTruncatedObject 0 y) :
    ∃ A : Type u, Nonempty (HomotopyCategory.mk y ≅
      HomotopyCategory.mk (spaces.ofKan (discreteKan A))) := by
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  let : Y.obj.KanComplex := Y.property
  have h := isHomotopyTruncated_zero_iff_componentLabel.1 ((isTruncatedObject_spaces_iff 0 _).1 hy)
  let f : Y ⟶ discreteKan (π₀ Y.obj) := ObjectProperty.homMk (componentLabel Y.obj)
  have := isIso_homMk_spacesEdgeOfHom f h
  exact ⟨_, ⟨@asIso _ _ _ _ _ this⟩⟩

/-- **Maps to `0`-truncated spaces.** A morphism `m` of spaces which is bijective on path
components induces bijections on homotopy classes of maps to every `0`-truncated space `W`. -/
theorem bijective_homMk_comp_of_bijective_spacesπ₀_map {y z W : spaces.{u} _⦋0⦌}
    {m : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (hm : Function.Bijective (spacesπ₀.map m))
    (hW : IsTruncatedObject 0 W) :
    Function.Bijective fun φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk W ↦ m ≫ φ := by
  obtain ⟨A, ⟨i⟩⟩ := exists_iso_discreteKan_of_isTruncatedObject hW
  have h (y : spaces.{u} _⦋0⦌) := bijective_spacesπ₀_map (x := y) (A := A) rfl
  constructor
  · intro φ ψ hφ
    rw [← cancel_mono i.hom]
    refine (h z).1 (funext fun c ↦ ?_)
    obtain ⟨c, rfl⟩ := hm.2 c
    refine (spacesπ₀_map_comp' _ _ _).symm.trans (Eq.trans ?_ (spacesπ₀_map_comp' _ _ _))
    exact congrArg (fun f ↦ spacesπ₀.map f c) (by
      simpa only [Category.assoc] using congrArg (· ≫ i.hom) hφ)
  · intro φ
    obtain ⟨ψ, hψ⟩ := (h z).2 fun c ↦
      spacesπ₀.map (φ ≫ i.hom) ((Equiv.ofBijective _ hm).symm c)
    refine ⟨ψ ≫ i.inv, ?_⟩
    dsimp only
    rw [← Category.assoc, Iso.comp_inv_eq]
    refine (h y).1 (funext fun c ↦ ?_)
    refine (spacesπ₀_map_comp' _ _ _).trans ((congrFun hψ _).trans ?_)
    exact congrArg (spacesπ₀.map (φ ≫ i.hom)) ((Equiv.ofBijective _ hm).symm_apply_apply c)

/-- A morphism of spaces to a `0`-truncated space which is bijective on path components is a
`0`-truncation. -/
theorem isLocalizationMorphism_zero_spaces_of_bijective {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (hy : IsTruncatedObject 0 y) (he : Function.Bijective (spacesπ₀.map (homMk e))) :
    IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u}) (SSet.yonedaEquiv.symm e.edge) :=
  isLocalizationMorphism_zero_of_bijective e hy fun _ hz ↦
    bijective_homMk_comp_of_bijective_spacesπ₀_map he hz

/-! ### The discrete space of path components -/

/-- The map from a Kan complex `X` to the discrete space on its path components, sending each point
to its component. -/
abbrev spacesComponentsMap (X : KanCat.{u}) : X ⟶ discreteKan (π₀ X.obj) :=
  toDiscreteKan id

/-- The map `X ⟶ π₀ X` as an edge of `spaces`. -/
abbrev spacesComponentsEdge (X : KanCat.{u}) :
    Edge (spaces.ofKan X) (spaces.ofKan (discreteKan (π₀ X.obj))) :=
  spacesEdgeOfHom (spacesComponentsMap X)

/-- On path components the map `X ⟶ π₀ X` is the inverse of `π₀DiscreteKanEquiv`. -/
theorem mapπ₀_spacesComponentsMap (X : KanCat.{u}) :
    mapπ₀ (spacesComponentsMap X).hom = (π₀DiscreteKanEquiv (π₀ X.obj)).symm := by
  funext c
  rw [Equiv.eq_symm_apply]
  exact π₀DiscreteKanEquiv_toDiscreteKan id c

/-- The map `X ⟶ π₀ X` is bijective on path components. -/
theorem bijective_spacesπ₀_map_spacesComponentsEdge (X : KanCat.{u}) :
    Function.Bijective (spacesπ₀.map (homMk (spacesComponentsEdge X))) := by
  have h : (spacesπ₀.map (homMk (spacesComponentsEdge X)) : π₀ X.obj → _) =
      (π₀DiscreteKanEquiv (π₀ X.obj)).symm :=
    funext fun c ↦ (spacesπ₀_map_homMk_spacesEdgeOfHom _ c).trans
      (congrFun (mapπ₀_spacesComponentsMap X) c)
  exact h ▸ (π₀DiscreteKanEquiv (π₀ X.obj)).symm.bijective

/-- **The `0`-truncation of a space.** For a Kan complex `X`, the map `X ⟶ π₀ X` to the discrete
space on its path components is a `0`-truncation in the ∞-category of spaces. -/
theorem isLocalizationMorphism_spacesComponentsEdge (X : KanCat.{u}) :
    IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u})
      (SSet.yonedaEquiv.symm (spacesComponentsEdge X).edge) :=
  isLocalizationMorphism_zero_spaces_of_bijective _ (isTruncatedObject_ofKan_discreteKan _)
    (bijective_spacesπ₀_map_spacesComponentsEdge X)

/-- **Uniqueness.** Every `0`-truncation `e : X ⟶ y` of a Kan complex is equivalent, under `X`, to
the map to the discrete space on its path components. -/
theorem exists_iso_of_isLocalizationMorphism_zero_spaces {X : KanCat.{u}} {y : spaces.{u} _⦋0⦌}
    {e : Edge (spaces.ofKan X) y}
    (he : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u})
      (SSet.yonedaEquiv.symm e.edge)) :
    ∃ i : HomotopyCategory.mk y ≅ HomotopyCategory.mk (spaces.ofKan (discreteKan (π₀ X.obj))),
      homMk e ≫ i.hom = homMk (spacesComponentsEdge X) := by
  have h₁ : IsPointedZeroTruncation (Edge.id _) e :=
    ⟨e, he, by rw [HomotopyCategory.homMk_id, Category.id_comp]⟩
  have h₂ : IsPointedZeroTruncation (Edge.id _) (spacesComponentsEdge X) :=
    ⟨_, isLocalizationMorphism_spacesComponentsEdge X,
      by rw [HomotopyCategory.homMk_id, Category.id_comp]⟩
  exact h₁.exists_iso h₂

/-- **`0`-truncations of spaces.** A morphism `e : x ⟶ y` of spaces is a `0`-truncation if and only
if `y` is `0`-truncated and `e` is bijective on path components. -/
theorem isLocalizationMorphism_zero_spaces_iff {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u}) (SSet.yonedaEquiv.symm e.edge) ↔
      IsTruncatedObject 0 y ∧ Function.Bijective (spacesπ₀.map (homMk e)) := by
  refine ⟨fun he ↦ ⟨((isLocalizationMorphism_zero_iff_bijective e).1 he).1, ?_⟩,
    fun h ↦ isLocalizationMorphism_zero_spaces_of_bijective e h.1 h.2⟩
  obtain ⟨X, rfl⟩ : ∃ X, spaces.ofKan X = x := ⟨_, spaces.ofKan_vertexEquiv x⟩
  obtain ⟨i, hi⟩ := exists_iso_of_isLocalizationMorphism_zero_spaces (X := X) he
  have hc : spacesπ₀.map (homMk e) ≫ spacesπ₀.map i.hom =
      spacesπ₀.map (homMk (spacesComponentsEdge X)) := by
    exact (Functor.map_comp _ _ _).symm.trans (congrArg spacesπ₀.map hi)
  have hb : Function.Bijective (spacesπ₀.map (homMk e) ≫ spacesπ₀.map i.hom) :=
    hc ▸ bijective_spacesπ₀_map_spacesComponentsEdge X
  have hi' : Function.Bijective (spacesπ₀.map i.hom) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (spacesπ₀.mapIso i).hom))
  exact (Function.Bijective.of_comp_iff' hi' _).1 hb

/-- **`0`-truncation preserves path components.** -/
theorem IsLocalizationMorphism.bijective_spacesπ₀_map {x y : spaces.{u} _⦋0⦌} {e : Edge x y}
    (he : IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u})
      (SSet.yonedaEquiv.symm e.edge)) :
    Function.Bijective (spacesπ₀.map (homMk e)) :=
  ((isLocalizationMorphism_zero_spaces_iff e).1 he).2

/-- **`0`-truncations of Kan complexes.** A map `f : X ⟶ Y` of Kan complexes is a `0`-truncation in
`spaces` if and only if `Y` is `0`-truncated and `f` is bijective on path components. -/
theorem isLocalizationMorphism_spacesEdgeOfHom_iff {X Y : KanCat.{u}} (f : X ⟶ Y) :
    IsLocalizationMorphism (truncatedObjectProperty 0 spaces.{u})
        (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) ↔
      IsHomotopyTruncated 0 Y.obj ∧ Function.Bijective (mapπ₀ f.hom) := by
  let : Y.obj.KanComplex := Y.property
  rw [isLocalizationMorphism_zero_spaces_iff, ← isTruncatedObject_spaces_iff]
  have h : (spacesπ₀.map (homMk (spacesEdgeOfHom f)) : π₀ X.obj → π₀ Y.obj) = mapπ₀ f.hom :=
    funext (spacesπ₀_map_homMk_spacesEdgeOfHom f)
  exact Iff.rfl.and (by rw [← h]; rfl)

/-- **Pointed `0`-truncation.** Let `x₀` be a point of a Kan complex `X`. The point of the discrete
space `π₀ X` given by the component of `x₀` is the pointed `0`-truncation of `x₀ : * ⟶ X`, in the
sense of `IsPointedZeroTruncation` (the notion of HTT Definition 6.5.1.1). -/
theorem isPointedZeroTruncation_spacesComponentsEdge {X : KanCat.{u}} (x₀ : X.obj _⦋0⦌) :
    IsPointedZeroTruncation (spacesEdgeOfHom (pointHom x₀))
      (spacesEdgeOfHom (pointHom (Y := discreteKan (π₀ X.obj)) (π₀.mk x₀))) := by
  refine ⟨_, isLocalizationMorphism_spacesComponentsEdge X, ?_⟩
  rw [← homMk_spacesEdgeOfHom_comp]
  congr 2
  apply ObjectProperty.hom_ext
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact π₀DiscreteKanEquiv_toDiscreteKan (X := X) id (π₀.mk x₀)

end

end HigherToposTheory
