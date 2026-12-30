module

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.StrictEquivalenceLifts
import HigherToposTheory.Chapter3.EnrichedModel.DerivedEnrichedWeakEquivalences
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalization
import HigherToposTheory.Chapter3.EnrichedModel.KanLocalFibrations

/-!
# Strict equivalence lifts over simplicial sets

Over simplicial sets with the Kan–Quillen model structure and the Cartesian product, using
the derived right-lax homotopy category:

* the collapse `[1]^~ → [0]` of the enriched walking isomorphism is a local fibration. Its
  equivalence lifts move the endpoint: the identity of the point lifts from the source to
  the target of `[1]^~`, which are distinct objects;
* the inclusion `[0] → [1]^~` of the source satisfies condition (i) but not (ii'): the
  equivalence from the source to the target does not lift, since the target is missed;
* both answers are the same for the strong monoidal localization.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory HigherToposTheory.EnrichedModel

namespace StrictEquivalenceLiftsExamples

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan

private theorem pushoutProduct (P Q : Arrow SSet.{0}) (hP : Cofibration P.hom)
    (hQ : Cofibration Q.hom) :
    Cofibration (P □ Q).hom ∧
      (WeakEquivalence P.hom ∨ WeakEquivalence Q.hom →
        trivialCofibrations SSet.{0} (P □ Q).hom) :=
  kanQuillen_cartesian_monoidal_model.{0, 0, 0}.1
    (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom) hP hQ

local instance : MonoidalModelPushoutProduct SSet.{0} where
  cofibration P Q hP hQ := (pushoutProduct P Q hP hQ).1
  weakEquivalence_left P Q hP hQ hW :=
    ((mem_trivialCofibrations_iff _).1 ((pushoutProduct P Q hP hQ).2 (.inl hW))).2
  weakEquivalence_right P Q hP hQ hW :=
    ((mem_trivialCofibrations_iff _).1 ((pushoutProduct P Q hP hQ).2 (.inr hW))).2

private theorem allCofibrant (X : SSet.{0}) : IsCofibrant X :=
  (modelCategoryQuillen.cofibration_iff _).mpr inferInstance

local instance (X : SSet.{0}) : IsCofibrant X := allCofibrant X


private noncomputable abbrev Iso1 := walkingIsomorphism.{0} SSet.{0}
private noncomputable abbrev Pt := point.{0} SSet.{0}
private abbrev src : Iso1 := WalkingIsomorphismObject.source
private abbrev tgt : Iso1 := WalkingIsomorphismObject.target

private noncomputable abbrev arrow (x y : Iso1) : 𝟙_ SSet.{0} ⟶ (x ⟶[SSet.{0}] y) :=
  𝟙 (𝟙_ SSet.{0})

private theorem arrow_isEquivalence {H : Type*} [Category* H] [MonoidalCategory H]
    (L : SSet.{0} ⥤ H) [L.LaxMonoidal] (x y : Iso1) :
    IsEnrichedEquivalence L (arrow x y) := by
  have h (x y : Iso1) :
      (λ_ (𝟙_ SSet.{0})).inv ≫ (arrow x y ⊗ₘ arrow y x) ≫ eComp SSet.{0} x y x =
        eId SSet.{0} x := by
    change (λ_ (𝟙_ SSet.{0})).inv ≫ (𝟙 (𝟙_ SSet.{0}) ⊗ₘ 𝟙 (𝟙_ SSet.{0})) ≫
      (λ_ (𝟙_ SSet.{0})).hom = 𝟙 (𝟙_ SSet.{0})
    simp
  exact isEnrichedEquivalence_of_inverse _ (arrow y x) (h x y) (h y x)

private theorem src_ne_tgt : src ≠ tgt := walkingIsomorphism_source_ne_target SSet.{0}

private noncomputable abbrev collapse : Iso1 ⟶ Pt := walkingIsomorphismToPoint SSet.{0}

private noncomputable abbrev atSource : Pt ⟶ Iso1 :=
  selectObject SSet.{0} WalkingIsomorphismObject.source

private theorem unit_subsingleton (f g : 𝟙_ SSet.{0} ⟶ 𝟙_ SSet.{0}) : f = g :=
  CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext f g

private theorem unit_isFibrant : IsFibrant (𝟙_ SSet.{0}) :=
  (isFibrant_iff_of_isTerminal (𝟙 (𝟙_ SSet.{0}))
    CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance

private theorem pt_locallyFibrant : IsLocallyFibrant SSet.{0} Pt := fun _ _ ↦
  unit_isFibrant

private theorem iso_locallyFibrant : IsLocallyFibrant SSet.{0} Iso1 := fun _ _ ↦
  unit_isFibrant

private theorem collapse_hasHomFibrations : HasHomFibrations collapse := fun _ _ ↦
  inferInstanceAs (Fibration (𝟙 (𝟙_ SSet.{0})))

/-- The collapse has strict equivalence lifts, and the lift of the identity of the point at
the source of `[1]^~` lands at the distinct target object. -/
example : HasEquivalenceLifts (DerivedMonoidalLocalization.homotopyBase SSet.{0}) collapse ∧
    ∃ (h : collapse.obj tgt = PUnit.unit) (g : 𝟙_ SSet.{0} ⟶ (src ⟶[SSet.{0}] tgt)),
      src ≠ tgt ∧ IsEnrichedEquivalence (DerivedMonoidalLocalization.homotopyBase SSet.{0}) g ∧
        g ≫ mapHomToEndpoint collapse h = eId SSet.{0} (C := Pt) PUnit.unit := by
  refine ⟨fun x y f _ ↦ ?_, rfl, arrow src tgt, src_ne_tgt, arrow_isEquivalence _ _ _,
    unit_subsingleton _ _⟩
  classical
  let y' : Iso1 := if x = src then tgt else src
  exact ⟨y', rfl, arrow x y', arrow_isEquivalence _ _ _, unit_subsingleton _ _⟩

/-- The collapse is a local fibration for the derived and the strong localization. -/
example : IsLocalFibration (DerivedMonoidalLocalization.homotopyBase SSet.{0}) collapse ∧ IsLocalFibration (homotopyBase SSet.{0}) collapse := by
  have h : IsLocalFibration (DerivedMonoidalLocalization.homotopyBase SSet.{0}) collapse :=
    (isLocalFibration_derived_iff collapse pt_locallyFibrant).2
      ⟨collapse_hasHomFibrations, fun x _ _ _ ↦
        ⟨x, rfl, arrow x x, arrow_isEquivalence _ _ _, unit_subsingleton _ _⟩⟩
  exact ⟨h, (isLocalFibration_derived_iff_strong allCofibrant collapse).1 h⟩

/-- The inclusion of the source satisfies (i) but not (ii'), for either localization. -/
example : HasHomFibrations atSource ∧ ¬ HasEquivalenceLifts (DerivedMonoidalLocalization.homotopyBase SSet.{0}) atSource ∧
    ¬ IsLocalFibration (homotopyBase SSet.{0}) atSource := by
  have hi : HasHomFibrations atSource := fun _ _ ↦
    inferInstanceAs (Fibration (𝟙 (𝟙_ SSet.{0})))
  have hii : ¬ HasEquivalenceLifts (DerivedMonoidalLocalization.homotopyBase SSet.{0}) atSource := by
    intro hl
    obtain ⟨_, hx, _⟩ := hl PUnit.unit tgt (arrow src tgt) (arrow_isEquivalence _ _ _)
    exact src_ne_tgt hx
  refine ⟨hi, hii, fun hs ↦ hii ?_⟩
  have := (isLocalFibration_derived_iff_strong allCofibrant atSource).2 hs
  exact ((isLocalFibration_derived_iff atSource iso_locallyFibrant).1 this).2

/-- HTT Definition A.3.2.1 with the derived homotopy category: the inclusion of the source
of `[1]^~` misses the target object, but it is a weak equivalence, since the target is
isomorphic to the source in the homotopy category. -/
example : (∃ y : Iso1, ∀ x, atSource.obj x ≠ y) ∧
    LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
      (LeanFormalizations.Quasicategories.enrichedFunctorTransport
        (DerivedMonoidalLocalization.homotopyBase SSet.{0}) atSource) := by
  refine ⟨⟨tgt, fun _ h ↦ src_ne_tgt h⟩, (derivedEnrichedEquivalence_iff atSource).2
    ⟨fun _ _ ↦ inferInstanceAs (WeakEquivalence (𝟙 _)), ⟨fun y ↦ ⟨PUnit.unit, ⟨?_⟩⟩⟩⟩⟩
  exact @asIso _ _ _ _ (homotopyArrow (C := Iso1) (DerivedMonoidalLocalization.homotopyBase SSet.{0})
    (arrow src (show Iso1 from y))) (arrow_isEquivalence _ src _)

/-- HTT Remark A.3.2.3 for simplicial sets with the derived homotopy category: the weak
equivalences of simplicial categories are stable under filtered colimits and perfect, and
the inclusion of the source of `[1]^~`, which is not surjective on objects, is one. -/
example : enrichedWeakEquivalencesAlong (DerivedMonoidalLocalization.homotopyBase SSet.{0})
      atSource ∧
    (enrichedWeakEquivalencesAlong
      (DerivedMonoidalLocalization.homotopyBase SSet.{0})).IsStableUnderFilteredColimits.{0, 0} ∧
    IsPerfectMorphismClass.{0}
      (enrichedWeakEquivalencesAlong (DerivedMonoidalLocalization.homotopyBase SSet.{0})) := by
  have h := isExcellentModelCategory_kan.{0}
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have := h.weakEquivalences_isStableUnderFilteredColimits
  obtain ⟨I, A, B, i, J, _, -, hI, -, hJ⟩ := h.exists_generators
  refine ⟨(enrichedWeakEquivalencesAlong_derived_iff atSource).2 ?_,
    derivedEnrichedWeakEquivalences_isStableUnderFilteredColimits,
    derivedEnrichedWeakEquivalences_perfect (MorphismProperty.ofHoms i) J hI hJ⟩
  refine (derivedEnrichedEquivalence_iff atSource).2
    ⟨fun _ _ ↦ inferInstanceAs (WeakEquivalence (𝟙 _)), ⟨fun y ↦ ⟨PUnit.unit, ⟨?_⟩⟩⟩⟩
  exact @asIso _ _ _ _ (homotopyArrow (C := Iso1) (DerivedMonoidalLocalization.homotopyBase SSet.{0})
    (arrow src (show Iso1 from y))) (arrow_isEquivalence _ src _)

end StrictEquivalenceLiftsExamples
