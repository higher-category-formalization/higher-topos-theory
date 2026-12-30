module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftLimits
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeOfBaseQuillen
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.LargeEnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.LocalFibrations

/-!
# Weak equivalences after enlarging an enriched model

A strong monoidal functor preserving base weak equivalences induces a monoidal
functor on the localized bases. Changing enrichment along its localized comparison
carries the original isomorphisms of homotopy categories to the enlarged model.
The Hom maps and object labels are those of the original enriched functor.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra
open Functor.LaxMonoidal
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open LeanFormalizations.Quasicategories.EnrichedEquivalence

universe w v u u' o o'

namespace HigherToposTheory.EnrichedModel

noncomputable section

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{max w v} W]
  [MonoidalCategory V] [MonoidalCategory W] [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  (J : V ⥤ W) [J.Monoidal]

variable (hJ : ∀ {X Y : V} (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (J.map f))

omit [MonoidalCategory V] [(weakEquivalences V).IsMonoidal] [J.Monoidal] in
include hJ in
/-- A functor preserving base weak equivalences inverts them after localization
of its target. This supplies the factorization through the source localization. -/
theorem baseChange_inverts_weakEquivalences :
    (weakEquivalences V).IsInvertedBy (J ⋙ homotopyBase W) := by
  intro X Y f hf
  exact (weakEquivalence_iff_localization_map_isIso (homotopyBase W) (J.map f)).1
    (hJ f ((weakEquivalence_iff f).2 hf))

omit [J.Monoidal] in
/-- The localization of the original base functor when it preserves weak equivalences. -/
def localizedBaseChangeOfWeakEquivalences : localizedModelBase V ⥤ localizedModelBase W :=
  Localization.lift (J ⋙ homotopyBase W) (baseChange_inverts_weakEquivalences J hJ)
    (homotopyBase V)

omit [J.Monoidal] in
instance localizedBaseChangeOfWeakEquivalences_lifting :
    Localization.Lifting (homotopyBase V) (weakEquivalences V) (J ⋙ homotopyBase W)
      (localizedBaseChangeOfWeakEquivalences J hJ) := by
  unfold localizedBaseChangeOfWeakEquivalences
  exact Localization.liftingLift _ _ _

instance localizedBaseChangeOfWeakEquivalences_monoidal :
    (localizedBaseChangeOfWeakEquivalences J hJ).Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp (homotopyBase V) (weakEquivalences V)
    (localizedBaseChangeOfWeakEquivalences J hJ) (J ⋙ homotopyBase W)

omit [J.Monoidal] in
/-- The monoidal localization comparison has the original changed-base functor on its right. -/
def localizedBaseChangeOfWeakEquivalencesIso :
    homotopyBase V ⋙ localizedBaseChangeOfWeakEquivalences J hJ ≅ J ⋙ homotopyBase W :=
  Localization.Lifting.iso (homotopyBase V) (weakEquivalences V) (J ⋙ homotopyBase W)
    (localizedBaseChangeOfWeakEquivalences J hJ)

instance localizedBaseChangeOfWeakEquivalencesIso_monoidal :
    (localizedBaseChangeOfWeakEquivalencesIso J hJ).hom.IsMonoidal := by
  unfold localizedBaseChangeOfWeakEquivalencesIso
  exact Localization.Monoidal.lifting_isMonoidal (homotopyBase V) (weakEquivalences V)
    (localizedBaseChangeOfWeakEquivalences J hJ) (J ⋙ homotopyBase W)

/-- The ordinary comparison of the original homotopy enrichment with the actual
homotopy enrichment after changing base. It retains the original objects. -/
def localizedUnderlyingChangeBase (C : Type o) [EnrichedCategory V C] :
    homotopyCategory (homotopyBase V) C ⥤
      homotopyCategory (homotopyBase W) (TransportEnrichment J C) :=
  underlyingChangeBase (localizedBaseChangeOfWeakEquivalences J hJ)
      (TransportEnrichment (homotopyBase V) C) ⋙
    (successiveChangeComparison (homotopyBase V) C
      (localizedBaseChangeOfWeakEquivalences J hJ) (J ⋙ homotopyBase W)
      (localizedBaseChangeOfWeakEquivalencesIso J hJ).hom).forget ⋙
    (transportComp J C (homotopyBase W)).forget

/-- The homotopy comparison commutes with the original enriched functor. Its
natural comparison has identity components at the original objects. -/
def localizedUnderlyingChangeBase_naturality
    {C : Type o} {D : Type o'} [EnrichedCategory V C] [EnrichedCategory V D]
    (f : EnrichedFunctor V C D) :
    homotopyFunctor (homotopyBase V) f ⋙ localizedUnderlyingChangeBase J hJ D ≅
      localizedUnderlyingChangeBase J hJ C ⋙
        homotopyFunctor (homotopyBase W) (enrichedFunctorTransport J f) := by
  refine NatIso.ofComponents (fun _ ↦ Iso.refl _) ?_
  intro x y g
  simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  let L := localizedBaseChangeOfWeakEquivalences J hJ
  let e := localizedBaseChangeOfWeakEquivalencesIso J hJ
  let g' := ForgetEnrichment.homTo (localizedModelBase V) g
  let m := f.map (show C from x) (show C from y)
  have h : L.map ((homotopyBase V).map m) ≫ e.hom.app _ =
      e.hom.app _ ≫ (homotopyBase W).map (J.map m) := e.hom.naturality m
  change ((ε L ≫ L.map (g' ≫ (homotopyBase V).map m)) ≫ e.hom.app _) ≫ 𝟙 _ =
    (((ε L ≫ L.map g') ≫ e.hom.app _) ≫ 𝟙 _) ≫ (homotopyBase W).map (J.map m)
  simp only [Category.comp_id, Functor.map_comp, Category.assoc]
  rw [h]
  rfl

include hJ in
/-- Preservation of both weak-equivalence tests under monoidal change of base,
with independent object universes. -/
theorem isEnrichedWeakEquivalence_transport_of_base
    {C : Type o} {D : Type o'} [EnrichedCategory V C] [EnrichedCategory V D]
    {f : EnrichedFunctor V C D}
    (hf : IsEnrichedWeakEquivalence (homotopyBase V) (weakEquivalences V) f) :
    IsEnrichedWeakEquivalence (homotopyBase W) (weakEquivalences W)
      (enrichedFunctorTransport J f) := by
  refine ⟨fun x y ↦ (weakEquivalence_iff _).1
    (hJ _ ((weakEquivalence_iff _).2 (hf.1 x y))), ⟨?_⟩⟩
  intro y
  obtain ⟨x, ⟨e⟩⟩ := hf.2.mem_essImage (show homotopyCategory (homotopyBase V) D from y)
  let T₁ := localizedUnderlyingChangeBase J hJ C
  let T₂ := localizedUnderlyingChangeBase J hJ D
  exact ⟨T₁.obj x, ⟨((localizedUnderlyingChangeBase_naturality J hJ f).app x).symm ≪≫
    T₂.mapIso e⟩⟩

include hJ in
/-- Monoidal base weak-equivalence preservation implies enriched weak-equivalence
preservation for the universe-lifting base change. -/
theorem enrichedWeakEquivalences_changeBaseLift
    {C D : EnrichedCat.{w, u, w} V} {f : C ⟶ D} (hf : enrichedWeakEquivalences V f) :
    enrichedWeakEquivalences W ((changeBaseLift.{w, v} J).map f) := by
  have hf' : IsEnrichedWeakEquivalence (homotopyBase V) (weakEquivalences V) f :=
    ⟨fun x y ↦ (weakEquivalence_iff _).1 (hf.1 x y), hf.2⟩
  have h := isEnrichedWeakEquivalence_transport_of_base J hJ hf'
  have h' := (isEnrichedWeakEquivalence_objectULift_iff.{max w v, _, u', _, w, w, v, v}
    (homotopyBase W) (weakEquivalences W) (enrichedFunctorTransport J f)).2 h
  exact ⟨fun x y ↦ (weakEquivalence_iff _).2 (h'.1 x y), h'.2⟩

include hJ in
/-- Universe-lifting base change carries a genuine enriched equivalence in the
original homotopy enrichment to one in the enlarged homotopy enrichment. -/
theorem localizedEnrichedEquivalence_changeBaseLift
    {C D : EnrichedCat.{w, u, w} V} {f : C ⟶ D}
    (hf : IsEquivalence (transport (homotopyBase V) f)) :
    IsEquivalence (transport (homotopyBase W) ((changeBaseLift.{w, v} J).map f)) :=
  (enrichedWeakEquivalences_iff_localizedEnrichedEquivalence (V := W) _).1
    (enrichedWeakEquivalences_changeBaseLift J hJ
      ((enrichedWeakEquivalences_iff_localizedEnrichedEquivalence (V := V) _).2 hf))

section Excellent

variable [SymmetricCategory V] [SymmetricCategory W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]

include hJ in
/-- The induced functor between the actual excellent enriched models preserves
weak equivalences whenever the monoidal base functor does. -/
theorem IsExcellentModelCategory.weakEquivalence_changeBaseLift
    (hV : IsExcellentModelCategory V) (hW : IsExcellentModelCategory W)
    {C D : EnrichedCat.{w, u, w} V} (f : C ⟶ D) :
    letI := hV.enrichedModel
    letI := hW.enrichedModel
    WeakEquivalence f → WeakEquivalence ((changeBaseLift.{w, v} J).map f) := by
  let := hV.enrichedModel
  let := hW.enrichedModel
  simp only [weakEquivalence_iff, hV.enrichedModel_weakEquivalences,
    hW.enrichedModel_weakEquivalences]
  exact enrichedWeakEquivalences_changeBaseLift J hJ

variable [HasLimitsOfSize.{w, w} (EnrichedCat.{w, u, w} V)]
  [HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} W)]

open Opposite HigherToposTheory.WeakExponentialLimit in
include hJ in
/-- The compatible top-cone preservation criterion for the original excellent
models, using weak-equivalence preservation of the base functor itself. -/
theorem IsExcellentModelCategory.changeBaseLift_preservesHomotopyLimit_topCone_of_base
    (hV : IsExcellentModelCategory V) (hW : IsExcellentModelCategory W)
    [PreservesLimitsOfSize.{w, w} J] {A : Type w} [PartialOrder A] [OrderTop A]
    (hReplace :
      letI := hV.enrichedModel
      letI := hW.enrichedModel
      ∀ (P : (BelowTop A)ᵒᵖ ⥤ EnrichedCat.{w, u, w} V), IsInjectivelyFibrant P →
        ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} J),
          WeakEquivalence (limMap T.hom))
    (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} V) :
    letI := hV.enrichedModel
    letI := hW.enrichedModel
    IsHomotopyLimit (topCone D) → IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J)) := by
  let := hV.enrichedModel
  let := hW.enrichedModel
  let := hV.isLocallyPresentable
  let := hW.isLocallyPresentable
  let : HasLimitsOfSize.{w, w} V := hasLimitsOfSize_of_isLocallyPresentable
  let : HasLimitsOfSize.{max w v, max w v} W := hasLimitsOfSize_of_isLocallyPresentable
  exact changeBaseLift_preservesHomotopyLimit_topCone_of_compatibleReplacements J
    (IsExcellentModelCategory.weakEquivalence_changeBaseLift J hJ hV hW) hReplace D

end Excellent

end

end HigherToposTheory.EnrichedModel
