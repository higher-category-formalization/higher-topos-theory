module

import HigherToposTheory.Chapter3.EnrichedModel.FilteredInvertibleClassifiers
import HigherToposTheory.Chapter3.EnrichedModel.ImageInvertibleClassifiers
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# A classifier that acquires an inverse at the second stage

The first stage is the walking arrow in sets. The second is the walking
isomorphism. A localized inverse can appear at the second stage only.
-/

open CategoryTheory Limits ConcreteCategory Opposite MonoidalCategory HomotopicalAlgebra
  MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace FilteredInvertibleClassifiersExamples

noncomputable section

attribute [local instance] enrichedCategory trivialModelStructure

local instance : (weakEquivalences (Type)).IsMonoidal := weakEquivalences_isMonoidal_trivial _
local instance : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0

private abbrev A := EnrichedCat.{0, 1, 0} (Type)
private abbrev arrow : A := walkingArrow (𝟙_ (Type))
private abbrev inclusion : arrow ⟶ walkingIsomorphism (Type) := walkingArrowToIsomorphism (Type)
private abbrev diagram : Fin 2 ⥤ A := ComposableArrows.mk₁ inclusion
private abbrev apex := coconeOfDiagramTerminal (Fin.isTerminalLast 1) diagram
private abbrev edge : arrow ⟶ diagram.obj 0 := 𝟙 _

private theorem localPointsAccessible :
    (localizedPoints (𝟙_ (Type))).IsCardinalAccessible Cardinal.aleph0 := by
  let Q := (weakEquivalences (Type)).Q
  have := Functor.IsLocalization.for_id (weakEquivalences (Type))
    (trivialModelStructure_weakEquivalences (Type)).le
  let e := Localization.compUniqFunctor (𝟭 (Type)) Q (weakEquivalences (Type))
  let : Q.Full := Functor.Full.of_iso e
  let : Q.Faithful := Functor.Faithful.of_iso e
  let hQ := Functor.FullyFaithful.ofFullyFaithful Q
  let : IsCardinalPresentable (𝟙_ (Type)) Cardinal.aleph0 :=
    ((hasCardinalLT_aleph0_iff (PUnit : Type)).2 inferInstance).isCardinalPresentable
  let iso : coyoneda.obj (op (𝟙_ (Type))) ≅ localizedPoints (𝟙_ (Type)) :=
    NatIso.ofComponents (fun Y ↦
      (hQ.homEquiv.trans (shrinkLocalizedHom (𝟙_ (Type)) Y)).toIso) (by
      intro Y Z f
      apply ConcreteCategory.hom_ext
      intro a
      change shrinkLocalizedHom (𝟙_ (Type)) Z (Q.map (a ≫ f)) =
        shrinkLocalizedHom (𝟙_ (Type)) Z
          ((shrinkLocalizedHom (𝟙_ (Type)) Y).symm
            (shrinkLocalizedHom (𝟙_ (Type)) Y (Q.map a)) ≫ Q.map f)
      rw [Equiv.symm_apply_apply, Q.map_comp])
  exact Functor.isCardinalAccessible_of_natIso iso Cardinal.aleph0

private theorem initialEdge_not_invertible : ¬ IsIso (localizedClassifiedEdge edge) := by
  intro h
  have hn : IsEnrichedEquivalence (homotopyBase (Type))
      (edge.map WalkingArrow.Obj.source WalkingArrow.Obj.target) := h
  obtain ⟨g, _, _⟩ := exists_strictInverse_of_isEnrichedEquivalence _ hn
  exact (Types.initialIso.hom (g PUnit.unit)).elim

/-- The actual classifier and its inverse require the second stage. -/
example :
    ∃ (k : Fin 2) (u : 0 ⟶ k), k = 1 ∧ IsIso (localizedClassifiedEdge (edge ≫ diagram.map u)) := by
  let := localPointsAccessible
  let excellent := isExcellentModelCategory_trivial (Type)
  let := excellent.preservesColimits_tensorLeft
  let := excellent.preservesColimits_tensorRight
  let : IsCardinalFiltered (Fin 2) Cardinal.aleph0 :=
    (Fin.isTerminalLast 1).isCardinalFiltered Cardinal.aleph0
  let : IsIso (localizedClassifiedEdge (edge ≫ apex.ι.app 0)) := by
    have h : edge ≫ apex.ι.app 0 = inclusion := by
      rw [Category.id_comp]
      rfl
    rw [h]
    exact isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  obtain ⟨k, u, h⟩ := exists_invertibleClassifier_at_stage (κ := Cardinal.aleph0)
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) diagram) 0 edge
  refine ⟨k, u, ?_, h⟩
  fin_cases k
  · exact False.elim (initialEdge_not_invertible (by
      rw [Subsingleton.elim u (𝟙 (0 : Fin 2)), diagram.map_id, Category.comp_id] at h
      exact h))
  · decide

/-- A prescribed classifier with distinct endpoints factors through a finitely
presentable-stage presentation. Its two endpoints remain distinct at the image stage. -/
example : ∃ (Y : A) (g : arrow ⟶ Y) (q : Y ⟶ walkingIsomorphism (Type)),
    g ≫ q = inclusion ∧ IsIso (localizedClassifiedEdge g) ∧
      g.obj WalkingArrow.Obj.source ≠ g.obj WalkingArrow.Obj.target := by
  let excellent := isExcellentModelCategory_trivial (Type)
  let := excellent.preservesColimits_tensorLeft
  let := excellent.preservesColimits_tensorRight
  let := excellent.hasColimitsOfSize_enrichedCat
  let := localPointsAccessible
  let : IsCardinalPresentable (𝟙_ (Type)) Cardinal.aleph0 :=
    (hasCardinalLT_of_finite (PUnit : Type) Cardinal.aleph0 le_rfl).isCardinalPresentable
  let P := ObjectProperty.singleton (PUnit : Type)
  let : ObjectProperty.Small.{0} P := inferInstance
  let : Small.{0} (Option (Subtype P)) :=
    small_of_injective ((equivShrink.{0} (Subtype P)).optionCongr).injective
  let : IsCardinalLocallyPresentable A Cardinal.aleph0 :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator _ _).2
      ⟨ObjectProperty.ofObj (generatorFamily P), inferInstance,
        generatorFamily_isStrongGenerator Types.isStrongGenerator_punit, by
          rintro _ ⟨_ | K⟩
          · exact point_isCardinalPresentable Cardinal.aleph0
          · have : IsCardinalPresentable K.val Cardinal.aleph0 := by
              have hK := (ObjectProperty.singleton_iff _ _).1 K.property
              rw [← hK]
              exact (hasCardinalLT_of_finite (PUnit : Type) Cardinal.aleph0 le_rfl).isCardinalPresentable
            exact walking_isCardinalPresentable Cardinal.aleph0 K.val⟩
  let : IsIso (localizedClassifiedEdge inclusion) := isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
  obtain ⟨Y, g, q, hg, hIso⟩ := exists_image_factorization_of_invertibleClassifier
    (𝟭 A) Cardinal.aleph0 (fun Y _ ↦ ⟨Y, ⟨Iso.refl _⟩⟩) inclusion
  refine ⟨Y, g, q, hg, hIso, ?_⟩
  intro h
  have hs := congrArg (fun F : arrow ⟶ walkingIsomorphism (Type) ↦ F.obj WalkingArrow.Obj.source) hg
  have ht := congrArg (fun F : arrow ⟶ walkingIsomorphism (Type) ↦ F.obj WalkingArrow.Obj.target) hg
  change q.obj (g.obj WalkingArrow.Obj.source) = WalkingIsomorphismObject.source at hs
  change q.obj (g.obj WalkingArrow.Obj.target) = WalkingIsomorphismObject.target at ht
  cases hs.symm.trans ((congrArg q.obj h).trans ht)

end

end FilteredInvertibleClassifiersExamples
