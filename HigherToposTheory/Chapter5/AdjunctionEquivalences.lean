module

public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter2.HomotopicMorphisms

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Adjunctions and equivalences of ∞-categories

An adjunction of ∞-categories is given by a natural transformation `η` from the identity to `f ≫ g`
which is a unit, i.e. for all `x` and `y` the composite
```
  Map(f x, y) ⟶ Map(g f x, g y) ⟶ Map(x, g y)
```
of `g` and precomposition with `η` is an equivalence
([HTT Proposition 5.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361)). We use this to
recognize adjunctions with an invertible counit, and to show that adjunctions are invariant under
homotopies and equivalences.

## Main results

- `AdjunctionUnitTransformation.isUnit_of_isIso`: if `g ≫ f` is homotopic to the identity, then `η`
  is a unit as soon as `f` inverts `η` and `η` is invertible on the image of `g`.
  `AdjunctionUnitTransformation.isUnit_of_strict` is the case in which all these conditions hold
  as equalities.
- `IsQuasicategoryLeftAdjoint.of_areHomotopic_left` and
  `IsQuasicategoryLeftAdjoint.of_areHomotopic_right`: adjunctions depend on both functors only up to
  homotopy.
- `isQuasicategoryLeftAdjoint_of_areHomotopic_id`: an equivalence is left adjoint to its inverse.
  `isQuasicategoryLeftAdjoint_of_iso` is the case of an isomorphism.
- `IsQuasicategoryLeftAdjoint.of_categoricalEquivalences`: transport of an adjunction along
  equivalences of the two ∞-categories, if the functors correspond up to homotopy.
- `IsQuasicategoryLeftAdjoint.nonempty_adjunction`: the adjunction of homotopy categories.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk

variable {A C D : SSet.{u}}

/-! ### Homotopies of functors on mapping objects -/

private abbrev mapHom (f : A ⟶ C) (x y : A _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of a homotopy `β` from `f` to `g` on the mapping objects. -/
private theorem mapHom_naturality {f g : A ⟶ C} (β : SSet.Homotopy f g) (x y : A _⦋0⦌) :
    mapHom f x y ≫ postHom (eVertex C (f.app (op ⦋0⦌) x)) (eEdge (atVertex β y)) =
      mapHom g x y ≫ preHom (eEdge (atVertex β x)) (eVertex C (g.app (op ⦋0⦌) y)) :=
  homotopyEnrichment_cylinder_naturality β.h f g x y
    (by rw [unit_cylinder_end_zero, β.h₀]) (by rw [unit_cylinder_end_one, β.h₁])
    (atVertex β x) (atVertex β y) (simplicialHomotopy_component_yoneda β x).symm
    (simplicialHomotopy_component_yoneda β y).symm

set_option backward.isDefEq.respectTransparency false in
private theorem mapHom_id (x y : C _⦋0⦌) : mapHom (𝟙 C) x y = 𝟙 _ := by
  unfold mapHom homotopyHomMap
  rw [LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_id _ _ rfl]
  exact (Q).map_id _

private theorem mapHom_comp (f : A ⟶ C) (g : C ⟶ D) (x y : A _⦋0⦌) :
    mapHom f x y ≫ mapHom g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) = mapHom (f ≫ g) x y :=
  homotopyHomMap_comp f g _ rfl rfl rfl rfl rfl rfl rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_mapHom_iff [C.Quasicategory] {f g : A ⟶ C} (β : SSet.Homotopy f g)
    (hβ : ∀ x, IsIso (ho (atVertex β x))) (x y : A _⦋0⦌) :
    IsIso (mapHom f x y) ↔ IsIso (mapHom g x y) := by
  have := (isIso_eEdge_iff _).2 (hβ x)
  have := (isIso_eEdge_iff _).2 (hβ y)
  have := isIso_postHom (eVertex C (f.app (op ⦋0⦌) x)) (eEdge (atVertex β y))
  have := isIso_preHom (eEdge (atVertex β x)) (eVertex C (g.app (op ⦋0⦌) y))
  exact (isIso_comp_right_iff (mapHom f x y)
    (postHom (eVertex C (f.app (op ⦋0⦌) x)) (eEdge (atVertex β y)))).symm.trans
      ((iff_of_eq (congrArg (fun m ↦ IsIso m) (mapHom_naturality β x y))).trans
        (isIso_comp_right_iff _ _))

/-- Homotopic functors are related by a homotopy whose components are equivalences. -/
theorem AreHomotopic.exists_homotopy [C.Quasicategory] {f g : A ⟶ C} (h : AreHomotopic f g) :
    ∃ β : SSet.Homotopy f g, ∀ x : A _⦋0⦌,
      IsIso (ho (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x)) :=
  isIso_atVertex_of_naturallyEquivalent (naturallyEquivalent_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h))

private def homotopyWhiskerLeft {B : SSet.{u}} (k : A ⟶ B) {f g : B ⟶ C}
    (β : SSet.Homotopy f g) : SSet.Homotopy (k ≫ f) (k ≫ g) :=
  simplicialHomotopyOfCylinder ((k ▷ (Δ[1] : SSet.{u})) ≫ β.h)
    ((Category.assoc k SSet.ι₀ β.h).trans (congrArg (k ≫ ·) β.h₀))
    ((Category.assoc k SSet.ι₁ β.h).trans (congrArg (k ≫ ·) β.h₁))

private theorem homotopyWhiskerLeft_app {B : SSet.{u}} (k : A ⟶ B) {f g : B ⟶ C}
    (β : SSet.Homotopy f g) (x : A _⦋0⦌) :
    atVertex (homotopyWhiskerLeft k β) x = atVertex β (k.app (op ⦋0⦌) x) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
  exact vertexEvaluation_whiskerRight x k β.h

private def homotopyWhiskerRight {f g : A ⟶ C} (β : SSet.Homotopy f g) (k : C ⟶ D) :
    SSet.Homotopy (f ≫ k) (g ≫ k) :=
  simplicialHomotopyOfCylinder (β.h ≫ k) (by rw [← Category.assoc, β.h₀])
    (by rw [← Category.assoc, β.h₁])

private theorem homotopyWhiskerRight_app {f g : A ⟶ C} (β : SSet.Homotopy f g) (k : C ⟶ D)
    (x : A _⦋0⦌) : atVertex (homotopyWhiskerRight β k) x = (atVertex β x).map k := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    simplicialHomotopy_component_yoneda]
  exact vertexEvaluation_postcomp x β.h k

/-! ### Recognition of units -/

variable [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

/-- **Recognition of reflective adjunctions.** Let `η` be a natural transformation from the identity
to `f ≫ g`. Suppose that `g ≫ f` is homotopic to the identity, that `f` sends all components of `η`
to equivalences, and that the components of `η` at the objects `g(y)` are equivalences. Then `η` is
the unit of an adjunction between `f` and `g`. -/
theorem AdjunctionUnitTransformation.isUnit_of_isIso (η : AdjunctionUnitTransformation f g)
    (h : AreHomotopic (g ≫ f) (𝟙 D)) (h₁ : ∀ x : C _⦋0⦌, IsIso (ho ((η.component x).map f)))
    (h₂ : ∀ y : D _⦋0⦌, IsIso (ho (η.component (g.app (op ⦋0⦌) y)))) : η.IsUnit := by
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  have hη : LocalizationUnit.HasInvertibleWhiskerings η := fun x ↦ by
    have := h₁ x
    refine ⟨?_, h₂ (f.app (op ⦋0⦌) x)⟩
    change IsIso ((mapHomotopyCategory g).map (ho ((η.component x).map f)))
    infer_instance
  -- The functor `g` is fully faithful.
  have hg (z y : D _⦋0⦌) : IsIso (mapHom g z y) := by
    let a := mapHom g z y
    let b := mapHom f (g.app (op ⦋0⦌) z) (g.app (op ⦋0⦌) y)
    let c := mapHom g (f.app (op ⦋0⦌) (g.app (op ⦋0⦌) z)) (f.app (op ⦋0⦌) (g.app (op ⦋0⦌) y))
    have hab : IsIso (a ≫ b) := by
      rw [show a ≫ b = mapHom (g ≫ f) z y from mapHom_comp g f z y]
      refine (isIso_mapHom_iff β hβ z y).2 ?_
      rw [show mapHom (𝟙 D) z y = 𝟙 _ from mapHom_id z y]
      infer_instance
    have hbc : IsIso (b ≫ c) := by
      have hz := (isIso_eEdge_iff _).2 (h₂ z)
      have hy := (isIso_eEdge_iff _).2 (h₂ y)
      rw [show b ≫ c = mapHom (f ≫ g) _ _ from mapHom_comp f g _ _]
      have := isIso_preHom (eEdge (η.component (g.app (op ⦋0⦌) z)))
        (eVertex C ((f ≫ g).app (op ⦋0⦌) (g.app (op ⦋0⦌) y)))
      have := isIso_postHom (eVertex C (g.app (op ⦋0⦌) z))
        (eEdge (η.component (g.app (op ⦋0⦌) y)))
      apply (isIso_comp_right_iff _ (preHom (eEdge (η.component (g.app (op ⦋0⦌) z)))
        (eVertex C ((f ≫ g).app (op ⦋0⦌) (g.app (op ⦋0⦌) y))))).1
      exact (preHom_naturality η (g.app (op ⦋0⦌) z) (g.app (op ⦋0⦌) y)) ▸ this
    have : Mono b := mono_of_mono b c
    have : IsSplitEpi b := IsSplitEpi.mk' ⟨inv (a ≫ b) ≫ a, by
      rw [Category.assoc, IsIso.inv_hom_id]⟩
    have : IsIso b := isIso_of_mono_of_isSplitEpi b
    exact IsIso.of_isIso_comp_right a b
  refine η.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  have := hg (f.app (op ⦋0⦌) x) y
  have := isIso_preHom_of_invertibleWhiskerings η hη x (g.app (op ⦋0⦌) y) (h₂ y)
  exact (isIso_comp_left_iff (mapHom g (f.app (op ⦋0⦌) x) y) _).2 this

omit [C.Quasicategory] in
private theorem isIso_edge_of_const {x y : D _⦋0⦌} (e : Edge x y) (z : D _⦋0⦌)
    (h : SSet.yonedaEquiv.symm e.edge = SSet.const z) : IsIso (ho e) := by
  have hσ : (Edge.id z).edge = SSet.yonedaEquiv (SSet.const z : (Δ[1] : SSet.{u}) ⟶ D) := by
    change D.map (SimplexCategory.σ 0).op z = D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z
    congr 3
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  refine isIso_homMk_of_edge_eq (Edge.id z) e ?_ ?_
  · rw [hσ, ← h, Equiv.apply_symm_apply]
  · rw [HomotopyCategory.homMk_id]
    infer_instance

/-- **Recognition of strict reflective adjunctions.** Suppose that `g ≫ f` is the identity, and let
`η` be a natural transformation from the identity to `f ≫ g` which becomes constant after
composition with `f` and after restriction along `g`. Then `η` is the unit of an adjunction. -/
theorem AdjunctionUnitTransformation.isUnit_of_strict (η : AdjunctionUnitTransformation f g)
    (h : g ≫ f = 𝟙 D) (h₁ : η.h ≫ f = fst C Δ[1] ≫ f)
    (h₂ : (g ▷ (Δ[1] : SSet.{u})) ≫ η.h = fst D Δ[1] ≫ g) : η.IsUnit := by
  refine η.isUnit_of_isIso (h ▸ AreHomotopic.refl _) (fun x ↦ ?_) fun y ↦ ?_
  · refine isIso_edge_of_const _ (f.app (op ⦋0⦌) x) ?_
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, component_yoneda]
    exact (vertexEvaluation_postcomp x η.h f).symm.trans
      ((congrArg (vertexEvaluation x) h₁).trans (vertexEvaluation_fst x f))
  · refine isIso_edge_of_const _ (g.app (op ⦋0⦌) y) ?_
    rw [component_yoneda]
    exact (vertexEvaluation_whiskerRight y g η.h).symm.trans
      ((congrArg (vertexEvaluation y) h₂).trans (vertexEvaluation_fst y g))

/-! ### Invariance under homotopy -/

omit [D.Quasicategory] in
/-- A unit followed by a homotopy. -/
private theorem exists_unit_comp {f' : C ⟶ D} {g' : D ⟶ C} (η : AdjunctionUnitTransformation f g)
    (θ : SSet.Homotopy (f ≫ g) (f' ≫ g')) : ∃ η' : AdjunctionUnitTransformation f' g',
      ∀ x, eEdge (η'.component x) = eEdge (η.component x) ≫ eEdge (atVertex θ x) := by
  obtain ⟨η', h⟩ := exists_comp_homotopies η θ
  exact ⟨η', fun x ↦ (eEdge_comp (h x).some).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Adjunctions only depend on the right adjoint up to homotopy.** -/
theorem IsQuasicategoryLeftAdjoint.of_areHomotopic_right {g' : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (hg : AreHomotopic g g') :
    IsQuasicategoryLeftAdjoint f g' := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  obtain ⟨β, hβ⟩ := hg.exists_homotopy
  obtain ⟨η', hη'⟩ := exists_unit_comp (g' := g') η (homotopyWhiskerLeft f β)
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g').2
    ⟨η', η'.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_⟩
  have := η.isIso_geometricHomMap hη x y
  have := (isIso_eEdge_iff _).2 (hβ y)
  have := isIso_postHom (eVertex C x) (eEdge (atVertex β y))
  have he : η'.geometricHomMap x y =
      η.geometricHomMap x y ≫ postHom (eVertex C x) (eEdge (atVertex β y)) := by
    have hc : preHom (eEdge (η'.component x)) (eVertex C (g'.app (Opposite.op ⦋0⦌) y)) =
        preHom (eEdge (atVertex β (f.app (Opposite.op ⦋0⦌) x))) _ ≫
          preHom (eEdge (η.component x)) _ := by
      rw [hη', homotopyWhiskerLeft_app, eHomWhiskerRight_comp]
    exact (congrArg (mapHom g' (f.app (Opposite.op ⦋0⦌) x) y ≫ ·) hc).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ preHom (eEdge (η.component x)) _) (mapHom_naturality β _ y).symm).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (mapHom g (f.app (Opposite.op ⦋0⦌) x) y ≫ ·)
              (eHom_whisker_exchange H (eEdge (η.component x)) (eEdge (atVertex β y)))).trans
                (Category.assoc _ _ _).symm))))
  rw [he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- **Adjunctions only depend on the left adjoint up to homotopy.** -/
theorem IsQuasicategoryLeftAdjoint.of_areHomotopic_left {f' : C ⟶ D}
    (h : IsQuasicategoryLeftAdjoint f g) (hf : AreHomotopic f f') :
    IsQuasicategoryLeftAdjoint f' g := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  obtain ⟨α, hα⟩ := hf.exists_homotopy
  obtain ⟨η', hη'⟩ := exists_unit_comp (f' := f') η (homotopyWhiskerRight α g)
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f' g).2
    ⟨η', η'.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_⟩
  have := η.isIso_geometricHomMap hη x y
  have := (isIso_eEdge_iff _).2 (hα x)
  have := isIso_preHom (eEdge (atVertex α x)) (eVertex D y)
  have he : η'.geometricHomMap x y =
      preHom (eEdge (atVertex α x)) (eVertex D y) ≫ η.geometricHomMap x y := by
    have hc : preHom (eEdge (η'.component x)) (eVertex C (g.app (Opposite.op ⦋0⦌) y)) =
        preHom (eEdge ((atVertex α x).map g)) _ ≫ preHom (eEdge (η.component x)) _ := by
      rw [hη', homotopyWhiskerRight_app, eHomWhiskerRight_comp]
    exact (congrArg (mapHom g (f'.app (Opposite.op ⦋0⦌) x) y ≫ ·) hc).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ preHom (eEdge (η.component x)) _)
          (preHom_map g (atVertex α x) y).symm).trans (Category.assoc _ _ _)))
  rw [he]
  infer_instance

/-! ### Equivalences -/

/-- **An equivalence is left adjoint to its inverse.** -/
theorem isQuasicategoryLeftAdjoint_of_areHomotopic_id (h₁ : AreHomotopic (f ≫ g) (𝟙 C))
    (h₂ : AreHomotopic (g ≫ f) (𝟙 D)) : IsQuasicategoryLeftAdjoint f g := by
  obtain ⟨η, hη⟩ := h₁.symm.exists_homotopy
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2
    ⟨η, AdjunctionUnitTransformation.isUnit_of_isIso η h₂ (fun x ↦ ?_) fun y ↦ hη _⟩
  have := hη x
  change IsIso ((mapHomotopyCategory f).map (ho (atVertex η x)))
  infer_instance

/-- An isomorphism of ∞-categories is left adjoint to its inverse. -/
theorem isQuasicategoryLeftAdjoint_of_iso {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) : IsQuasicategoryLeftAdjoint e.hom e.inv :=
  isQuasicategoryLeftAdjoint_of_areHomotopic_id (e.hom_inv_id ▸ .refl _) (e.inv_hom_id ▸ .refl _)

/-- **Transport of adjunctions along equivalences.** Let `f : C ⟶ D` be left adjoint to `g`, and let
`a : C' ⟶ C` and `b : D' ⟶ D` be equivalences of ∞-categories. Let `f' : C' ⟶ D'` and `g' : D' ⟶ C'`
be functors which correspond to `f` and `g` under these equivalences, up to homotopy. Then `f'` is
left adjoint to `g'`. -/
theorem IsQuasicategoryLeftAdjoint.of_categoricalEquivalences {C' D' : SSet.{u}}
    [C'.Quasicategory] [D'.Quasicategory] (h : IsQuasicategoryLeftAdjoint f g)
    {a : C' ⟶ C} {b : D' ⟶ D} (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    {f' : C' ⟶ D'} {g' : D' ⟶ C'} (hf : AreHomotopic (f' ≫ b) (a ≫ f))
    (hg : AreHomotopic (g' ≫ a) (b ≫ g)) : IsQuasicategoryLeftAdjoint f' g' := by
  obtain ⟨a', ha₁, ha₂⟩ := exists_homotopyInverse ha
  obtain ⟨b', hb₁, hb₂⟩ := exists_homotopyInverse hb
  have h₁ := isQuasicategoryLeftAdjoint_of_areHomotopic_id ha₁ ha₂
  have h₂ := isQuasicategoryLeftAdjoint_of_areHomotopic_id hb₂ hb₁
  have h₃ := isQuasicategoryLeftAdjoint_comp _ _ _ _ h₁
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ h h₂)
  refine (h₃.of_areHomotopic_left ?_).of_areHomotopic_right ?_
  · have h₄ := (hf.symm.comp_right b').trans
      (by simpa only [Category.assoc, Category.comp_id] using hb₁.comp_left f')
    rwa [Category.assoc] at h₄
  · have h₄ := (hg.symm.comp_right a').trans
      (by simpa only [Category.assoc, Category.comp_id] using ha₁.comp_left g')
    exact h₄

/-! ### Homotopy categories -/

/-- An adjunction of ∞-categories induces an adjunction of homotopy categories. -/
theorem IsQuasicategoryLeftAdjoint.nonempty_adjunction (h : IsQuasicategoryLeftAdjoint f g) :
    Nonempty (mapHomotopyCategory f ⊣ mapHomotopyCategory g) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  exact ⟨ordinaryAdjunction η hη⟩

end

end HigherToposTheory
