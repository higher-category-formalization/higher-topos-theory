module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftWeakEquivalences

/-!
# Reflection of enriched cofibrations and trivial cofibrations under compatible enlargements

For [HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923)
(April 9, 2017, printed p. 905; Hub `#3707`), `CompatibleEnlargementStability.lean` proves that
under a compatible same-model enlargement `h : CompatibleModelEnlargement hS hS' J`, the
universe-lifting base-change functor `changeBaseLift.{w, v} J : Cat_S ⥤ Cat_{S'}` is fully
faithful, preserves enriched cofibrations, and preserves and reflects enriched weak equivalences.

This module completes the enriched model-class reflection interface for `changeBaseLift.{w, v} J`:

1. **Preservation and reflection of enriched trivial fibrations**
   (`enrichedCells_rlp_changeBaseLift_iff`, `trivialFibrations_changeBaseLift`,
   `trivialFibrations_of_changeBaseLift`, `trivialFibrations_changeBaseLift_iff`):
   using the explicit cell-lifting characterization (`enrichedCells_rlp_iff`), surjectivity of the
   lifted object map `ULift.up ∘ p.obj ∘ ULift.down`, and `h.trivialFibrations_map_iff` on each
   mapping object, `changeBaseLift.{w, v} J` preserves and reflects enriched trivial fibrations.
2. **Reflection (and iff) of enriched cofibrations**
   (`cofibrations_of_changeBaseLift`, `cofibrations_changeBaseLift_iff`,
   `enrichedModel_cofibrations_changeBaseLift_iff`, `isCofibrant_changeBaseLift_iff`):
   given `i : A ⟶ B` in `Cat_S` whose image `(changeBaseLift J).map i` is an enriched cofibration
   in `Cat_{S'}`, we test its left lifting property against any enriched trivial fibration
   `p : X ⟶ Y` in `Cat_S` by pushing the lifting square forward along `changeBaseLift J`,
   lifting in `Cat_{S'}` against `(changeBaseLift J).map p`, and pulling the diagonal lift back
   through `fullyFaithful_changeBaseLift`.
3. **Preservation and reflection of enriched trivial cofibrations (and reflection of fibrations)**
   (`trivialCofibrations_changeBaseLift`, `trivialCofibrations_of_changeBaseLift`,
   `trivialCofibrations_changeBaseLift_iff`, `enrichedModel_weakEquivalences_changeBaseLift_iff`,
   `fibrations_of_changeBaseLift`):
   combining enriched cofibration reflection with `h.enrichedWeakEquivalences_changeBaseLift_iff`
   yields preservation and reflection of enriched trivial cofibrations, and testing right lifting
   against preserved enriched trivial cofibrations yields reflection of enriched fibrations.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w v u u'

attribute [local instance] enrichedCategory

section CofibrationReflection

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{max w v} W]
  [MonoidalCategory V] [MonoidalCategory W] [ModelCategory V] [ModelCategory W]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorLeft X)]
  [∀ X : W, PreservesColimit (Functor.empty.{0} W) (tensorRight X)]
  (J : V ⥤ W) [J.Monoidal]

/-- The enriched cell tests are preserved when change of base preserves base trivial fibrations. -/
theorem enrichedCells_rlp_changeBaseLift
    (hJ : trivialFibrations V ≤ (trivialFibrations W).inverseImage J)
    {C D : EnrichedCat.{w, u, w} V} {p : C ⟶ D} (hp : (enrichedCells V).rlp p) :
    (enrichedCells W).rlp ((changeBaseLift.{w, v} J).map p) := by
  obtain ⟨hs, hh⟩ := (enrichedCells_rlp_iff p).1 hp
  refine (enrichedCells_rlp_iff _).2 ⟨?_, fun ⟨x⟩ ⟨y⟩ ↦ hJ _ (hh x y)⟩
  rintro ⟨y⟩
  obtain ⟨x, hx⟩ := hs y
  exact ⟨ULift.up x, congrArg ULift.up hx⟩

/-- A fully faithful change of enrichment reflects cofibrations if it preserves base
trivial fibrations. The two cofibration classes are defined by the enriched cell tests. -/
theorem enrichedCofibrations_of_changeBaseLift
    (hL : (changeBaseLift.{w, v} J).FullyFaithful)
    (hJ : trivialFibrations V ≤ (trivialFibrations W).inverseImage J)
    {A B : EnrichedCat.{w, u, w} V} {i : A ⟶ B}
    (hi : enrichedCofibrations W ((changeBaseLift.{w, v} J).map i)) :
    enrichedCofibrations V i := by
  let L := changeBaseLift.{w, v} J
  intro X Y p hp
  have hlift := hi (L.map p) (enrichedCells_rlp_changeBaseLift J hJ hp)
  constructor
  intro f g sq
  obtain ⟨m⟩ := (hlift.sq_hasLift (L.map_commSq sq)).exists_lift
  exact CommSq.HasLift.mk' ⟨hL.preimage m.l,
    hL.map_injective (by rw [L.map_comp, hL.map_preimage]; exact m.fac_left),
    hL.map_injective (by rw [L.map_comp, hL.map_preimage]; exact m.fac_right)⟩

end CofibrationReflection

section WeakEquivalenceReflection

variable {V : Type u} {W : Type u'} [Category.{w} V] [Category.{max w v} W]
  [MonoidalCategory V] [MonoidalCategory W] [ModelCategory V] [ModelCategory W]
  [(weakEquivalences V).IsMonoidal] [(weakEquivalences W).IsMonoidal]
  (J : V ⥤ W) [J.Monoidal]
  (hJ : ∀ {X Y : V} (f : X ⟶ Y), WeakEquivalence f → WeakEquivalence (J.map f))

set_option backward.isDefEq.respectTransparency false in
/-- A fully faithful comparison on the localized bases reflects the localized
isomorphism witnesses. Together with reflection on the base Hom maps this gives
reflection of native enriched weak equivalences on the original enriched arrows. -/
theorem enrichedWeakEquivalences_of_changeBaseLift
    (hL : ∀ X Y : V, Function.Bijective
      (fun g : (homotopyBase V).obj X ⟶ (homotopyBase V).obj Y ↦
        (localizedBaseChangeOfWeakEquivalences J hJ).map g))
    (hReflect : (weakEquivalences W).inverseImage J ≤ weakEquivalences V)
    {C D : EnrichedCat.{w, u, w} V} {f : C ⟶ D}
    (hf : enrichedWeakEquivalences W ((changeBaseLift.{w, v} J).map f)) :
    enrichedWeakEquivalences V f := by
  let L := localizedBaseChangeOfWeakEquivalences J hJ
  have hL' : Nonempty L.FullyFaithful :=
    (Functor.FullyFaithful.nonempty_iff_map_bijective L).2 (by
      intro X Y
      obtain ⟨X, rfl⟩ := (Localization.Construction.objEquiv (weakEquivalences V)).surjective X
      obtain ⟨Y, rfl⟩ := (Localization.Construction.objEquiv (weakEquivalences V)).surjective Y
      exact hL X Y)
  let e := localizedBaseChangeOfWeakEquivalencesIso J hJ
  let compare := successiveChangeComparison (homotopyBase V) D L (J ⋙ homotopyBase W) e.hom
  let hD : (localizedUnderlyingChangeBase J hJ D).FullyFaithful :=
    (underlyingChangeBaseFullyFaithful L (TransportEnrichment (homotopyBase V) D) hL'.some).comp
      ((underlyingFullyFaithful compare (fun x y ↦ by
        change IsIso (e.hom.app ((show D from x) ⟶[V] (show D from y)))
        infer_instance)).comp
        (underlyingFullyFaithful (transportComp J D (homotopyBase W)) (fun _ _ ↦ by
          change IsIso (𝟙 _)
          infer_instance)))
  have hf' : IsEnrichedWeakEquivalence (homotopyBase W) (weakEquivalences W)
      (enrichedFunctorTransport J f) :=
    (isEnrichedWeakEquivalence_objectULift_iff.{max w v, _, u', _, w, w, v, v}
      (homotopyBase W) (weakEquivalences W) (enrichedFunctorTransport J f)).1
      ⟨fun x y ↦ (weakEquivalence_iff _).1 (hf.1 x y), hf.2⟩
  refine ⟨fun x y ↦ (weakEquivalence_iff _).2 (hReflect _ (hf'.1 x y)), ⟨fun y ↦ ?_⟩⟩
  obtain ⟨x, ⟨i⟩⟩ := hf'.2.mem_essImage ((localizedUnderlyingChangeBase J hJ D).obj y)
  let x₀ : homotopyCategory (homotopyBase V) C := x
  exact ⟨x₀, ⟨hD.preimageIso ((localizedUnderlyingChangeBase_naturality J hJ f).app x₀ ≪≫ i)⟩⟩

end WeakEquivalenceReflection

private theorem trivialFibrations_enrichedCat_iff
    {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    [(weakEquivalences V).IsMonoidal]
    {C D : EnrichedCat.{w, u, w} V} (p : C ⟶ D) :
    (letI := hV.enrichedModel; trivialFibrations (EnrichedCat.{w, u, w} V) p) ↔
      (enrichedCells V).rlp p := by
  let := hV.enrichedModel
  rw [← cofibrations_rlp, hV.enrichedModel_cofibrations, enrichedCofibrations]
  exact ⟨fun hp _ _ i hi ↦ hp i (le_llp_rlp (enrichedCells V) i hi),
         fun hp _ _ i hi ↦ hi p hp⟩

namespace CompatibleModelEnlargement

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [CartesianMonoidalCategory S] [SymmetricCategory S] [ModelCategory S]
  [CartesianMonoidalCategory S'] [SymmetricCategory S'] [ModelCategory S']
  {hS : IsExcellentModelCategory S} {hS' : IsExcellentModelCategory S'}
  {J : S ⥤ S'} [J.Monoidal] (h : CompatibleModelEnlargement hS hS' J)
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]

include h

/-! ### Part 1: Preservation and reflection of enriched trivial fibrations -/

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves and reflects
the right lifting property against `enrichedCells` (i.e. surjectivity on objects together with
trivial fibrations on all mapping objects). -/
theorem enrichedCells_rlp_changeBaseLift_iff
    {C D : EnrichedCat.{w, u, w} S} (p : C ⟶ D) :
    (enrichedCells S').rlp ((changeBaseLift.{w, v} J).map p) ↔
      (enrichedCells S).rlp p := by
  refine ⟨?_, enrichedCells_rlp_changeBaseLift J
    (fun _ _ f hf ↦ (h.trivialFibrations_map_iff f).2 hf)⟩
  intro hp
  obtain ⟨hs, hh⟩ := (enrichedCells_rlp_iff _).1 hp
  refine (enrichedCells_rlp_iff p).2 ⟨?_, fun x y ↦
    (h.trivialFibrations_map_iff (p.map x y)).1 (hh (ULift.up x) (ULift.up y))⟩
  intro y
  obtain ⟨⟨x⟩, hx⟩ := hs (ULift.up y)
  exact ⟨x, congrArg ULift.down hx⟩

/-! ### Part 2: Reflection (and iff) of enriched cofibrations -/

/-- Under a compatible same-model enlargement, `changeBaseLift J` reflects enriched cofibrations:
if `(changeBaseLift J).map i` is an enriched cofibration in `Cat_{S'}`, then `i` is an enriched
cofibration in `Cat_S`. -/
theorem cofibrations_of_changeBaseLift
    {A B : EnrichedCat.{w, u, w} S} {i : A ⟶ B}
    (hi : enrichedCofibrations S' ((changeBaseLift.{w, v} J).map i)) :
    enrichedCofibrations S i := by
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  exact enrichedCofibrations_of_changeBaseLift J (fullyFaithful_changeBaseLift J h.core.fullyFaithful)
    (fun _ _ f hf ↦ (h.trivialFibrations_map_iff f).2 hf) hi

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves and reflects
enriched cofibrations. -/
theorem cofibrations_changeBaseLift_iff
    {A B : EnrichedCat.{w, u, w} S} (i : A ⟶ B) :
    enrichedCofibrations S' ((changeBaseLift.{w, v} J).map i) ↔
      enrichedCofibrations S i :=
  ⟨h.cofibrations_of_changeBaseLift, h.cofibrations_changeBaseLift⟩

/-! ### Part 3: Model-structure trivial fibrations, cofibrations, trivial cofibrations, and fibrations -/

section EnrichedModelClasses

variable [(weakEquivalences S).IsMonoidal] [(weakEquivalences S').IsMonoidal]

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves and reflects
trivial fibrations in the enriched model structures of HTT Proposition A.3.2.4. -/
theorem trivialFibrations_changeBaseLift_iff
    {C D : EnrichedCat.{w, u, w} S} (p : C ⟶ D) :
    (letI := hS'.enrichedModel;
      trivialFibrations (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map p)) ↔
      (letI := hS.enrichedModel;
        trivialFibrations (EnrichedCat.{w, u, w} S) p) := by
  rw [trivialFibrations_enrichedCat_iff hS', trivialFibrations_enrichedCat_iff hS]
  exact h.enrichedCells_rlp_changeBaseLift_iff p

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves enriched trivial
fibrations. -/
theorem trivialFibrations_changeBaseLift
    {C D : EnrichedCat.{w, u, w} S} {p : C ⟶ D}
    (hp : letI := hS.enrichedModel; trivialFibrations (EnrichedCat.{w, u, w} S) p) :
    letI := hS'.enrichedModel
    trivialFibrations (EnrichedCat.{max w v, u', max w v} S')
      ((changeBaseLift.{w, v} J).map p) :=
  (h.trivialFibrations_changeBaseLift_iff p).2 hp

/-- Under a compatible same-model enlargement, `changeBaseLift J` reflects enriched trivial
fibrations. -/
theorem trivialFibrations_of_changeBaseLift
    {C D : EnrichedCat.{w, u, w} S} {p : C ⟶ D}
    (hp : letI := hS'.enrichedModel;
      trivialFibrations (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map p)) :
    letI := hS.enrichedModel
    trivialFibrations (EnrichedCat.{w, u, w} S) p :=
  (h.trivialFibrations_changeBaseLift_iff p).1 hp

/-- Model-structure form of `cofibrations_changeBaseLift_iff`: `changeBaseLift J` preserves and
reflects cofibrations in `hS.enrichedModel` / `hS'.enrichedModel`. -/
theorem enrichedModel_cofibrations_changeBaseLift_iff
    {A B : EnrichedCat.{w, u, w} S} (i : A ⟶ B) :
    (letI := hS'.enrichedModel;
      cofibrations (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map i)) ↔
      (letI := hS.enrichedModel;
        cofibrations (EnrichedCat.{w, u, w} S) i) := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  rw [hS'.enrichedModel_cofibrations, hS.enrichedModel_cofibrations]
  exact h.cofibrations_changeBaseLift_iff i

/-- Model-structure form of `enrichedWeakEquivalences_changeBaseLift_iff`: `changeBaseLift J`
preserves and reflects weak equivalences in `hS.enrichedModel` / `hS'.enrichedModel`. -/
theorem enrichedModel_weakEquivalences_changeBaseLift_iff
    {C D : EnrichedCat.{w, u, w} S} (F : C ⟶ D) :
    (letI := hS'.enrichedModel;
      weakEquivalences (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map F)) ↔
      (letI := hS.enrichedModel;
        weakEquivalences (EnrichedCat.{w, u, w} S) F) := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  rw [hS'.enrichedModel_weakEquivalences, hS.enrichedModel_weakEquivalences]
  exact h.enrichedWeakEquivalences_changeBaseLift_iff F

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves and reflects
cofibrant objects in `hS.enrichedModel` / `hS'.enrichedModel`. -/
theorem isCofibrant_changeBaseLift_iff (C : EnrichedCat.{w, u, w} S) :
    (letI := hS'.enrichedModel; IsCofibrant ((changeBaseLift.{w, v} J).obj C)) ↔
      (letI := hS.enrichedModel; IsCofibrant C) := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  let hInitS : IsInitial (empty.{w, w, u} S) := EnrichedCoproducts.emptyIsInitial S
  let hInitS' : IsInitial ((changeBaseLift.{w, v} J).obj (empty.{w, w, u} S)) :=
    (EnrichedCoproducts.emptyIsInitial S').ofIso (changeBaseLift_emptyIso J).symm
  rw [isCofibrant_iff_of_isInitial ((changeBaseLift.{w, v} J).map (hInitS.to C)) hInitS',
    isCofibrant_iff_of_isInitial (hInitS.to C) hInitS,
    cofibration_iff, cofibration_iff]
  exact h.enrichedModel_cofibrations_changeBaseLift_iff (hInitS.to C)

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves and reflects
enriched trivial cofibrations. -/
theorem trivialCofibrations_changeBaseLift_iff
    {A B : EnrichedCat.{w, u, w} S} (i : A ⟶ B) :
    (letI := hS'.enrichedModel;
      trivialCofibrations (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map i)) ↔
      (letI := hS.enrichedModel;
        trivialCofibrations (EnrichedCat.{w, u, w} S) i) := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  exact and_congr (h.enrichedModel_cofibrations_changeBaseLift_iff i)
    (h.enrichedModel_weakEquivalences_changeBaseLift_iff i)

/-- Under a compatible same-model enlargement, `changeBaseLift J` preserves enriched trivial
cofibrations. -/
theorem trivialCofibrations_changeBaseLift
    {A B : EnrichedCat.{w, u, w} S} {i : A ⟶ B}
    (hi : letI := hS.enrichedModel; trivialCofibrations (EnrichedCat.{w, u, w} S) i) :
    letI := hS'.enrichedModel
    trivialCofibrations (EnrichedCat.{max w v, u', max w v} S')
      ((changeBaseLift.{w, v} J).map i) :=
  (h.trivialCofibrations_changeBaseLift_iff i).2 hi

/-- Under a compatible same-model enlargement, `changeBaseLift J` reflects enriched trivial
cofibrations. -/
theorem trivialCofibrations_of_changeBaseLift
    {A B : EnrichedCat.{w, u, w} S} {i : A ⟶ B}
    (hi : letI := hS'.enrichedModel;
      trivialCofibrations (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map i)) :
    letI := hS.enrichedModel
    trivialCofibrations (EnrichedCat.{w, u, w} S) i :=
  (h.trivialCofibrations_changeBaseLift_iff i).1 hi

/-- Under a compatible same-model enlargement, `changeBaseLift J` reflects enriched fibrations:
testing right lifting against any enriched trivial cofibration in `Cat_S`, pushing the lifting
square forward via `trivialCofibrations_changeBaseLift`, and pulling back via
`fullyFaithful_changeBaseLift`. -/
theorem fibrations_of_changeBaseLift
    {X Y : EnrichedCat.{w, u, w} S} {p : X ⟶ Y}
    (hp : letI := hS'.enrichedModel;
      fibrations (EnrichedCat.{max w v, u', max w v} S')
        ((changeBaseLift.{w, v} J).map p)) :
    letI := hS.enrichedModel
    fibrations (EnrichedCat.{w, u, w} S) p := by
  let := hS.enrichedModel
  let := hS'.enrichedModel
  have := hS.isLocallyPresentable
  have := hS'.isLocallyPresentable
  let L := changeBaseLift.{w, v} J
  let ff := fullyFaithful_changeBaseLift J h.core.fullyFaithful
  rw [← trivialCofibrations_rlp]
  intro A B i hi
  have hi' : trivialCofibrations (EnrichedCat.{max w v, u', max w v} S') (L.map i) :=
    h.trivialCofibrations_changeBaseLift hi
  have hlift : HasLiftingProperty (L.map i) (L.map p) :=
    (trivialCofibrations_rlp (C := EnrichedCat.{max w v, u', max w v} S') ▸ hp) (L.map i) hi'
  constructor
  intro f g sq
  let sq' : CommSq (L.map f) (L.map i) (L.map p) (L.map g) :=
    ⟨by rw [← L.map_comp, ← L.map_comp, sq.w]⟩
  obtain ⟨m⟩ := (hlift.sq_hasLift sq').exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage m.l,
    ff.map_injective (by rw [L.map_comp, ff.map_preimage]; exact m.fac_left),
    ff.map_injective (by rw [L.map_comp, ff.map_preimage]; exact m.fac_right)⟩

end EnrichedModelClasses

end CompatibleModelEnlargement

end

end HigherToposTheory.EnrichedModel
