module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Fully faithful left adjoints

Let `f : C ⟶ D` be a functor of ∞-categories with a right adjoint `g`. Then `f` is fully faithful if
and only if the unit `x ⟶ g(f(x))` is an equivalence for every object `x` of `C`. This is dual to
the description by the counit of the localizations of [HTT Definition
5.2.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=383), the functors with a fully
faithful right adjoint.

* `AdjunctionUnitTransformation.isFullyFaithful_iff_isIso_component`: the statement for a unit
  transformation.
* `IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_isIso_unit`: the statement for an adjunction of
  the homotopy categories. It follows that `f` is fully faithful as soon as the functor of homotopy
  categories is, see `IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_nonempty_fullyFaithful`.
* `IsQuasicategoryLeftAdjoint.isCategoricalEquivalence_of_reflects`: if moreover `g ≫ f` is the
  identity and `f` detects equivalences, then `f` is an equivalence.
* `IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_areHomotopic_id`: `f` is fully faithful if and
  only if `f ≫ g` is homotopic to the identity.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

private abbrev homMap {A B : SSet.{u}} (k : A ⟶ B) (x y : A _⦋0⦌) :=
  homotopyHomMap k (x := x) (y := y) rfl rfl

omit [C.Quasicategory] [D.Quasicategory] in
private theorem homMap_comp_geometricHomMap (η : AdjunctionUnitTransformation f g) (x y : C _⦋0⦌) :
    homMap f x y ≫ η.geometricHomMap x (f.app (op ⦋0⦌) y) =
      postHom (eVertex C x) (eEdge (η.component y)) := by
  have h : homMap f x y ≫ homMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) = homMap (f ≫ g) x y :=
    homotopyHomMap_comp f g _ rfl rfl rfl rfl rfl rfl rfl
  refine Eq.trans ?_ (preHom_naturality (L := f ≫ g) η x y).symm
  refine Eq.trans ?_
    (congrArg (· ≫ preHom (eEdge (η.component x)) (eVertex C ((f ≫ g).app (op ⦋0⦌) y))) h)
  exact (Category.assoc _ _ _).symm

private theorem isIso_unit_app_of_fullyFaithful {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) (ff : L.FullyFaithful) (x : A) :
    IsIso (adj.unit.app x) := by
  let := ff.full
  let := ff.faithful
  infer_instance

/-- **Fully faithful left adjoints.** Let `η` be the unit of an adjunction between `f` and `g`. Then
`f` is fully faithful if and only if all components `x ⟶ g(f(x))` of `η` are equivalences. -/
theorem AdjunctionUnitTransformation.isFullyFaithful_iff_isIso_component
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    SimplicialMap.IsFullyFaithful f ↔ ∀ x : C _⦋0⦌, IsIso (homMk (η.component x)) := by
  constructor
  · intro hf x
    obtain ⟨ff⟩ := hf.ordinary
    rw [← ordinaryAdjunction_unit_app η hη]
    exact isIso_unit_app_of_fullyFaithful _ ff _
  · intro h
    refine (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory f).2
      fun x y ↦ ?_
    have h₁ := η.isIso_geometricHomMap hη x (f.app (op ⦋0⦌) y)
    have h₂ := (isIso_eEdge_iff _).2 (h y)
    have := isIso_postHom (eVertex C x) (eEdge (η.component y))
    have h₃ : IsIso (homMap f x y ≫ η.geometricHomMap x (f.app (op ⦋0⦌) y)) := by
      rwa [homMap_comp_geometricHomMap]
    change IsIso (homMap f x y)
    exact IsIso.of_isIso_comp_right _ (η.geometricHomMap x (f.app (op ⦋0⦌) y))

/-- A left adjoint `f` is fully faithful if the functor of homotopy categories is. -/
theorem IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_nonempty_fullyFaithful
    (h : IsQuasicategoryLeftAdjoint f g) :
    SimplicialMap.IsFullyFaithful f ↔ Nonempty (mapHomotopyCategory f).FullyFaithful := by
  refine ⟨fun hf ↦ hf.ordinary, fun ⟨ff⟩ ↦ ?_⟩
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  refine (η.isFullyFaithful_iff_isIso_component hη).2 fun x ↦ ?_
  rw [← ordinaryAdjunction_unit_app η hη]
  exact isIso_unit_app_of_fullyFaithful _ ff _

/-- **Fully faithful left adjoints**, in terms of the homotopy categories: `f` is fully faithful if
and only if the unit of the adjunction of homotopy categories is an isomorphism at every object. -/
theorem IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_isIso_unit
    (h : IsQuasicategoryLeftAdjoint f g) (adj : mapHomotopyCategory f ⊣ mapHomotopyCategory g) :
    SimplicialMap.IsFullyFaithful f ↔ ∀ x, IsIso (adj.unit.app x) := by
  rw [h.isFullyFaithful_iff_nonempty_fullyFaithful]
  constructor
  · exact fun ⟨ff⟩ x ↦ isIso_unit_app_of_fullyFaithful adj ff x
  · intro h
    have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
    exact ⟨adj.fullyFaithfulLOfIsIsoUnit⟩

/-- Let `f` be left adjoint to `g` such that `g ≫ f` is the identity. If `f` detects equivalences,
then `f` is an equivalence of ∞-categories. -/
theorem IsQuasicategoryLeftAdjoint.isCategoricalEquivalence_of_reflects
    (h : IsQuasicategoryLeftAdjoint f g) (hgf : g ≫ f = 𝟙 D)
    (hf : ∀ {x y : C _⦋0⦌} (e : Edge x y), IsIso (homMk (e.map f)) → IsIso (homMk e)) :
    SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨adj⟩ := h.nonempty_adjunction
  have hcomp : mapHomotopyCategory g ⋙ mapHomotopyCategory f = 𝟭 _ :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp g f)).symm.trans
      ((congrArg mapHomotopyCategory hgf).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id D)))
  have hcounit : IsIso adj.counit := adj.isIso_counit_of_iso (eqToIso hcomp)
  have : (mapHomotopyCategory f).ReflectsIsomorphisms := by
    refine ⟨fun {a b} k hk ↦ ?_⟩
    induction a using HomotopyCategory.rec with | mk x => ?_
    induction b using HomotopyCategory.rec with | mk y => ?_
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    exact hf e hk
  refine (SimplicialMap.isGeometricEquivalence_iff f).2
    ⟨(h.isFullyFaithful_iff_isIso_unit adj).2 fun x ↦ ?_, ⟨fun y ↦ ?_⟩⟩
  · have hx := adj.left_triangle_components x
    have : IsIso ((mapHomotopyCategory f).map (adj.unit.app x)) :=
      IsIso.of_isIso_fac_right (h := 𝟙 _) hx
    exact isIso_of_reflects_iso _ (mapHomotopyCategory f)
  · exact ⟨(mapHomotopyCategory g).obj y, ⟨asIso (adj.counit.app y)⟩⟩

/-- If the left adjoint `f` is fully faithful, then `f ≫ g` is homotopic to the identity. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_id_of_isFullyFaithful
    (h : IsQuasicategoryLeftAdjoint f g) (hf : SimplicialMap.IsFullyFaithful f) :
    AreHomotopic (f ≫ g) (𝟙 C) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  have hiso := (η.isFullyFaithful_iff_isIso_component hη).1 hf
  refine ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (isoClass_of_equivalenceCylinder η.h
    η.h₀ η.h₁ ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff _).2
      fun x ↦ ?_))).symm
  refine isIso_homMk_of_edge_eq _ _ ?_ (hiso x)
  exact SSet.yonedaEquiv.symm.injective ((η.component_yoneda x).trans
    (Equiv.symm_apply_apply _ _).symm)

/-- **Homotopies of the unit.** A left adjoint `f` is fully faithful if and only if `f ≫ g` is
homotopic to the identity. The homotopy is arbitrary: it need not be the unit. -/
theorem IsQuasicategoryLeftAdjoint.isFullyFaithful_iff_areHomotopic_id
    (h : IsQuasicategoryLeftAdjoint f g) :
    SimplicialMap.IsFullyFaithful f ↔ AreHomotopic (f ≫ g) (𝟙 C) := by
  refine ⟨h.areHomotopic_id_of_isFullyFaithful, fun h' ↦ ?_⟩
  obtain ⟨adj⟩ := h.nonempty_adjunction
  obtain ⟨e⟩ := h'.nonempty_mapHomotopyCategory_iso
  let e' : mapHomotopyCategory f ⋙ mapHomotopyCategory g ≅ 𝟭 _ :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm ≪≫ e ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id C))
  have := adj.isIso_unit_of_iso e'
  exact (h.isFullyFaithful_iff_isIso_unit adj).2 fun x ↦ inferInstance

end

end HigherToposTheory
