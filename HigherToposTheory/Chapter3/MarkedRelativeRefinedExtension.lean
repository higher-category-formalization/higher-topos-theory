module

public import HigherToposTheory.Chapter3.MarkedRelativeRefinedSection
public import HigherToposTheory.Chapter3.MarkedRelativeActionExtensionCore
public import HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
import all HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
import all HigherToposTheory.Chapter3.MarkedRelativeRefinedSection
import all HigherToposTheory.Chapter3.MarkedRelativeRefinedValues
import all HigherToposTheory.Chapter3.MarkedRelativeActionExtensionCore
import all HigherToposTheory.Chapter3.MarkedSmallSharpImage
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction

public section

open CategoryTheory MonoidalCategory Opposite Limits SSet MorphismProperty
open HigherToposTheory.NativeCoherentOpposite HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private theorem refinedAction_toMarked (B : SmallSimplicialCategory.{u})
    (G : MarkedSimplicialPresheafDiagram B) (P : B → MarkedSSet.{u}) (p : ∀ b, P b ⟶ G.value b)
    (K : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u})
    (hobj : ∀ x, K.obj x = refinedValues P x)
    (hcomm : ∀ x y : Bᵒᵖ,
      (toSharpEnrichedFunctor G).map x y ≫ enrichedPrecomposePoint (refinedPoints G P p x) =
      (K.map x y ≫ eqToHom (congrArg₂ (fun X Y : SharpEnrichment.{u} ↦ X ⟶[SSet.{u}] Y)
        (hobj x) (hobj y))) ≫ enrichedPostcomposePoint (refinedPoints G P p y))
    (hp : ∀ b, MarkedSSet.cofibrations.rlp (p b)) :
    ∃ q : ofSharpEnrichedFunctor K ⟶ G, projectiveTrivialFibrations B q ∧
      ∀ b, component q b = eqToHom (hobj (op b)) ≫ p b := by
  let H := ofSharpEnrichedFunctor K
  let c (b : B) : H.value b ⟶ G.value b := eqToHom (hobj (op b)) ≫ p b
  have ha (x y : B) :
      toSharpEnrichedAction G x y ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u}
        (X := (show SharpEnrichment.{u} from H.value y)) (Y := G.value y) (c y)) =
      toSharpEnrichedAction H x y ≫ enrichedPostcomposePoint (eHomEquiv SSet.{u}
        (X := (show SharpEnrichment.{u} from H.value x)) (Y := G.value x) (c x)) := by
    have hmap : (toSharpEnrichedFunctor H).map (op y) (op x) = K.map (op y) (op x) := by
      have hh := enrichedMap_transport_of_eq (to_ofSharpEnrichedFunctor K) (op y) (op x)
      simpa only [eqToHom_refl, Category.comp_id] using hh
    change (toSharpEnrichedFunctor G).map (op y) (op x) ≫ _ =
      (toSharpEnrichedFunctor H).map (op y) (op x) ≫ _
    rw [hmap]
    let X := K.obj (op y)
    let Y := K.obj (op x)
    let a := K.map (op y) (op x)
    let b := (toSharpEnrichedFunctor G).map (op y) (op x)
    have hc := hcomm (op y) (op x)
    change b ≫ _ = (a ≫ _) ≫ _ at hc
    change b ≫ _ = a ≫ _
    have compatible (U V : SharpEnrichment.{u})
        (eU : X = U) (eV : Y = V)
        (f : U ⟶ G.value y) (g : V ⟶ G.value x)
        (hh : b ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u} f) =
          (a ≫ eqToHom (congrArg₂ (fun J L : SharpEnrichment.{u} ↦ J ⟶[SSet.{u}] L) eU eV)) ≫
            enrichedPostcomposePoint (eHomEquiv SSet.{u} g)) :
        b ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u} (eqToHom eU ≫ f)) =
          a ≫ enrichedPostcomposePoint (eHomEquiv SSet.{u} (eqToHom eV ≫ g)) := by
      subst U V
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hh
    exact compatible _ _ (hobj (op y)) (hobj (op x)) (p y) (p x) hc
  let q := homOfSharpComponents H G c ha
  refine ⟨q, (fun b ↦ ?_), fun b ↦ component_homOfSharpComponents H G c ha b⟩
  change MarkedSSet.cofibrations.rlp (component q b)
  rw [component_homOfSharpComponents]
  exact (MarkedSSet.cofibrations.rlp).comp_mem _ _ ((MarkedSSet.cofibrations.rlp).of_isIso _) (hp b)

variable {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
  (G : MarkedSimplicialPresheafDiagram B) (F : MarkedSimplicialPresheafDiagram A)
  (p : F ⟶ (restrict i).obj G)

/-- A given objectwise trivial-fibrant refinement of a restriction
extends over an object-injective Bergner cellular label map. The result
has the exact input diagram on the old labels. -/
private theorem exists_relativeMarkedRefinement_with_components
    (hi : weakSaturation.{u} bergnerGenerators i) (hinj : Function.Injective i.obj)
    (hp : projectiveTrivialFibrations A p) :
    ∃ (H : MarkedSimplicialPresheafDiagram B) (q : H ⟶ G),
      ∃ (e : (restrict i).obj H = F)
        (hObj : ∀ b, H.value b = (relativeRefinedValue i G F p b).1),
        projectiveTrivialFibrations B q ∧ eqToHom e.symm ≫ (restrict i).map q = p ∧
        ∀ b, component q b = eqToHom (hObj b) ≫ (relativeRefinedValue i G F p b).2 := by
  let P := relativeRefinedMarked i G F p
  let f := relativeRefinedHom i G F p
  let a := toSharpEnrichedFunctor F
  have ha (x : Aᵒᵖ) : a.obj x = refinedValues P ((opHom i).obj x) :=
    (congrArg Sigma.fst (relativeRefinedValue_at_image i G F p hinj x.unop)).symm
  have hw (x y : Aᵒᵖ) :
      (opHom i).map x y ≫ ((toSharpEnrichedFunctor G).map ((opHom i).obj x) ((opHom i).obj y) ≫
        enrichedPrecomposePoint (refinedPoints G P f ((opHom i).obj x))) =
      refinedInitialMap i P a ha x y ≫ enrichedPostcomposePoint (refinedPoints G P f ((opHom i).obj y)) :=
    relativeRefinedCommutesAt i G F p x y
      (relativeRefinedValue i G F p (i.obj x.unop)) (relativeRefinedValue i G F p (i.obj y.unop))
      (relativeRefinedValue_at_image i G F p hinj x.unop) (relativeRefinedValue_at_image i G F p hinj y.unop)
  have hf (b : B) : MarkedSSet.cofibrations.rlp (f b) := rlp_relativeRefinedValue i G F p hp b
  obtain ⟨K, hv, he, hc⟩ :=
    exists_extendRefinedSharpAction i G P f a ha hw (weakSaturation_bergnerGenerators_op i hi) hf
  obtain ⟨q, hq, hqMap⟩ := refinedAction_toMarked B G P f K hv hc hf
  let H := ofSharpEnrichedFunctor K
  have hH : (restrict i).obj H = F := by
    apply toSharpEnrichedFunctor_injective
    rw [toSharpEnrichedFunctor_restrict, to_ofSharpEnrichedFunctor]
    exact he
  exact ⟨H, q, hH, (fun b ↦ hv (op b)), hq,
    relativeRefinement_restrictMap i G F p hinj q hH (fun b ↦ hv (op b)) hqMap, hqMap⟩

/-- The relative extension agrees with the prescribed transformation
itself on the old labels. -/
theorem exists_relativeMarkedRefinement_exact
    (hi : weakSaturation.{u} bergnerGenerators i) (hinj : Function.Injective i.obj)
    (hp : projectiveTrivialFibrations A p) :
    ∃ (H : MarkedSimplicialPresheafDiagram B) (q : H ⟶ G),
      ∃ e : (restrict i).obj H = F, projectiveTrivialFibrations B q ∧
        eqToHom e.symm ≫ (restrict i).map q = p := by
  obtain ⟨H, q, e, _, hq, hmap, _⟩ := exists_relativeMarkedRefinement_with_components i G F p hi hinj hp
  exact ⟨H, q, e, hq, hmap⟩

/-- The original two output diagrams and the actual projective trivial
fibration underlying the relative extension. -/
theorem exists_relativeMarkedRefinement
    (hi : weakSaturation.{u} bergnerGenerators i) (hinj : Function.Injective i.obj)
    (hp : projectiveTrivialFibrations A p) :
    ∃ (H : MarkedSimplicialPresheafDiagram B) (q : H ⟶ G),
      (restrict i).obj H = F ∧ projectiveTrivialFibrations B q := by
  obtain ⟨H, q, e, hq, _⟩ := exists_relativeMarkedRefinement_exact i G F p hi hinj hp
  exact ⟨H, q, e, hq⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
