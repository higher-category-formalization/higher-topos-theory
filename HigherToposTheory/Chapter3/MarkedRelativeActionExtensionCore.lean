module

public import HigherToposTheory.Chapter3.MarkedRelativeLabelCategory
public import HigherToposTheory.Chapter3.MarkedEnrichedObjectTransport
public import HigherToposTheory.Chapter3.RelativeSimplicialActionFunctor
import all HigherToposTheory.Chapter3.MarkedRelativeLabelCategory
import all HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction
import all HigherToposTheory.Chapter3.MarkedEnrichedObjectTransport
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
set_option maxHeartbeats 1150000

variable {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
  (G : MarkedSimplicialPresheafDiagram B)
  (P : B → MarkedSSet.{u}) (p : ∀ b, P b ⟶ G.value b)

private abbrev refinedValues (b : Bᵒᵖ) : SharpEnrichment.{u} := P b.unop

private abbrev refinedPoints (b : Bᵒᵖ) :
    𝟙_ SSet.{u} ⟶ (refinedValues P b ⟶[SSet.{u}] (toSharpEnrichedFunctor G).obj b) :=
  eHomEquiv SSet.{u} (p b.unop)

private abbrev refinedProjection : markedRelativeLabelCategory G P p ⟶ O B :=
  markedRelativeLabelCategoryProjection G P p

private abbrev refinedValuesFunctor :
    EnrichedFunctor SSet.{u} (markedRelativeLabelCategory G P p) SharpEnrichment.{u} :=
  relativeSimplicialActionFunctor (toSharpEnrichedFunctor G) (refinedValues P) (refinedPoints G P p)

private def normalizeRefinedSection
    (k : O B ⟶ markedRelativeLabelCategory G P p)
    (hk : k ≫ refinedProjection G P p = 𝟙 _) :
    O B ⟶ markedRelativeLabelCategory G P p :=
  transportEnrichedObjects k (fun b ↦ b)
    (fun b ↦ congrArg (fun (f : O B ⟶ O B) ↦ f.obj b) hk)

private def refinedSectionAction
    (k : O B ⟶ markedRelativeLabelCategory G P p)
    (hk : k ≫ refinedProjection G P p = 𝟙 _) :
    EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u} :=
  (normalizeRefinedSection G P p k hk).comp SSet.{u} (refinedValuesFunctor G P p)

private theorem refinedSectionAction_restrict
    (a : O A ⟶ markedRelativeLabelCategory G P p)
    (k : O B ⟶ markedRelativeLabelCategory G P p)
    (hk : k ≫ refinedProjection G P p = 𝟙 _)
    (h : opHom i ≫ k = a) :
    (opHom i).comp SSet.{u} (refinedSectionAction G P p k hk) =
      a.comp SSet.{u} (refinedValuesFunctor G P p) := by
  unfold refinedSectionAction normalizeRefinedSection
  rw [transportEnrichedObjects_eq, ← comp_enrichedFunctor_assoc]
  exact congrArg (fun f : O A ⟶ markedRelativeLabelCategory G P p ↦
    f.comp SSet.{u} (refinedValuesFunctor G P p)) h

private theorem refinedSectionAction_commutes
    (k : O B ⟶ markedRelativeLabelCategory G P p)
    (hk : k ≫ refinedProjection G P p = 𝟙 _) (x y : Bᵒᵖ) :
    (toSharpEnrichedFunctor G).map x y ≫ enrichedPrecomposePoint (refinedPoints G P p x) =
    (refinedSectionAction G P p k hk).map x y ≫ enrichedPostcomposePoint (refinedPoints G P p y) := by
  let n := normalizeRefinedSection G P p k hk
  have hn : n ≫ refinedProjection G P p = 𝟙 (O B) := by
    unfold n normalizeRefinedSection
    rw [transportEnrichedObjects_eq]
    exact hk
  have h := relativeActionFunctor_commutes (toSharpEnrichedFunctor G)
    (refinedValues P) (refinedPoints G P p) n x y
  change (n ≫ refinedProjection G P p).map x y ≫
    ((toSharpEnrichedFunctor G).map x y ≫ enrichedPrecomposePoint (refinedPoints G P p x)) =
    (refinedSectionAction G P p k hk).map x y ≫
      enrichedPostcomposePoint (refinedPoints G P p y) at h
  have hm : (n ≫ refinedProjection G P p).map x y = 𝟙 _ := by
    have ht := enrichedMap_transport_of_eq hn x y
    change _ ≫ 𝟙 _ = 𝟙 _ at ht
    rwa [Category.comp_id] at ht
  rwa [hm, Category.id_comp] at h

variable (a : EnrichedFunctor SSet.{u} Aᵒᵖ SharpEnrichment.{u})
  (ha : ∀ x : Aᵒᵖ, a.obj x = (show SharpEnrichment.{u} from P ((opHom i).obj x).unop))

private abbrev refinedInitialMap (x y : Aᵒᵖ) :
    (x ⟶[SSet.{u}] y) ⟶ (refinedValues P ((opHom i).obj x) ⟶[SSet.{u}] refinedValues P ((opHom i).obj y)) :=
  a.map x y ≫ eqToHom (congrArg₂ (fun X Y : SharpEnrichment.{u} ↦ X ⟶[SSet.{u}] Y) (ha x) (ha y))

private theorem refinedInitialMap_id (x : Aᵒᵖ) :
    eId SSet.{u} x ≫ refinedInitialMap i P a ha x x = eId SSet.{u} (refinedValues P ((opHom i).obj x)) :=
  transportEnrichedId a x _ (ha x)

private theorem refinedInitialMap_comp (x y z : Aᵒᵖ) :
    eComp SSet.{u} x y z ≫ refinedInitialMap i P a ha x z =
      (refinedInitialMap i P a ha x y ⊗ₘ refinedInitialMap i P a ha y z) ≫
        eComp SSet.{u} (refinedValues P ((opHom i).obj x)) (refinedValues P ((opHom i).obj y))
          (refinedValues P ((opHom i).obj z)) :=
  transportEnrichedComp a x y z _ _ _ (ha x) (ha y) (ha z)

private def refinedInitialCommutes : Prop :=
  ∀ x y : Aᵒᵖ,
    (opHom i).map x y ≫ ((toSharpEnrichedFunctor G).map ((opHom i).obj x) ((opHom i).obj y) ≫
      enrichedPrecomposePoint (refinedPoints G P p ((opHom i).obj x))) =
    refinedInitialMap i P a ha x y ≫
      enrichedPostcomposePoint (refinedPoints G P p ((opHom i).obj y))

private def refinedInitialSection
    (w : refinedInitialCommutes i G P p a ha) :
    EnrichedFunctor SSet.{u} Aᵒᵖ
      (RelativeSimplicialAction (toSharpEnrichedFunctor G) (refinedValues P) (refinedPoints G P p)) :=
  @relativeActionFunctorOfAction Aᵒᵖ Bᵒᵖ SharpEnrichment.{u} _ _ _
    (toSharpEnrichedFunctor G) (refinedValues P) (refinedPoints G P p)
    (opHom i) (refinedInitialMap i P a ha) w (refinedInitialMap_id i P a ha)
    (refinedInitialMap_comp i P a ha)

private theorem refinedInitialSection_projection
    (w : refinedInitialCommutes i G P p a ha) :
    refinedInitialSection i G P p a ha w ≫ refinedProjection G P p = opHom i :=
  relativeActionFunctorOfAction_projection _ _ _ _ _ _ _ _

private theorem refinedInitialSection_values
    (w : refinedInitialCommutes i G P p a ha) :
    (refinedInitialSection i G P p a ha w).comp SSet.{u} (refinedValuesFunctor G P p) = a := by
  trans transportEnrichedObjects a _ ha
  · refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    rw [eqToHom_refl, Category.comp_id]
    exact relativeActionFunctorOfAction_valueMap _ _ _ _ _ _ _ _ x y
  · exact transportEnrichedObjects_eq _ _ _

private theorem exists_extendRefinedSharpAction
    (w : refinedInitialCommutes i G P p a ha)
    (hi : weakSaturation.{u} bergnerGenerators (opHom i))
    (hp : ∀ b, MarkedSSet.cofibrations.rlp (p b)) :
    ∃ (K : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u})
      (hv : ∀ x, K.obj x = refinedValues P x),
      (opHom i).comp SSet.{u} K = a ∧
      ∀ x y : Bᵒᵖ,
        (toSharpEnrichedFunctor G).map x y ≫ enrichedPrecomposePoint (refinedPoints G P p x) =
          (K.map x y ≫ eqToHom (congrArg₂ (fun X Y : SharpEnrichment.{u} ↦ X ⟶[SSet.{u}] Y)
            (hv x) (hv y))) ≫ enrichedPostcomposePoint (refinedPoints G P p y) := by
  let s := refinedInitialSection i G P p a ha w
  let lift := exists_markedRelativeLabelSection_of_bergnerCofibration G P p hp (opHom i) hi s
    (refinedInitialSection_projection i G P p a ha w)
  let k := lift.choose
  have hk := lift.choose_spec.2
  have hs := (refinedSectionAction_restrict i G P p s k hk lift.choose_spec.1).trans
    (refinedInitialSection_values i G P p a ha w)
  refine ⟨refinedSectionAction G P p k hk, fun _ ↦ rfl, hs, fun x y ↦ ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  exact refinedSectionAction_commutes G P p k hk x y

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
