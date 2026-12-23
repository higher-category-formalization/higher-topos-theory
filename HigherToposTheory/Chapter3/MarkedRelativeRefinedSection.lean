module

public import HigherToposTheory.Chapter3.MarkedRelativeRefinedValues
public import HigherToposTheory.Chapter3.MarkedEnrichedObjectTransport
public import HigherToposTheory.Chapter3.RelativeSimplicialActionFunctor
public import HigherToposTheory.Chapter3.MarkedSharpEnrichedReconstruction
import all HigherToposTheory.Chapter3.MarkedRelativeRefinedValues
import all HigherToposTheory.Chapter3.MarkedRelativeLabelCategory
import all HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction
import all HigherToposTheory.Chapter3.MarkedSharpActionNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import all HigherToposTheory.Chapter3.MarkedEnrichedObjectTransport

public section

open CategoryTheory MonoidalCategory Opposite Limits SSet MorphismProperty
open HigherToposTheory.NativeCoherentOpposite HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
  (G : MarkedSimplicialPresheafDiagram B) (F : MarkedSimplicialPresheafDiagram A)
  (p : F ⟶ (restrict i).obj G)

private theorem relativeRefinedCommutesAt (x y : Aᵒᵖ)
    (a : Σ Z : MarkedSSet.{u}, Z ⟶ G.value (i.obj x.unop))
    (b : Σ Z : MarkedSSet.{u}, Z ⟶ G.value (i.obj y.unop))
    (ha : a = ⟨F.value x.unop, component p x.unop⟩)
    (hb : b = ⟨F.value y.unop, component p y.unop⟩) :
    (opHom i).map x y ≫ ((toSharpEnrichedFunctor G).map ((opHom i).obj x) ((opHom i).obj y) ≫
      enrichedPrecomposePoint
        (eHomEquiv SSet.{u} (X := (show SharpEnrichment.{u} from a.1)) a.2)) =
    ((toSharpEnrichedFunctor F).map x y ≫ eqToHom (by
      rw [congrArg Sigma.fst ha, congrArg Sigma.fst hb]
      rfl)) ≫
        enrichedPostcomposePoint
          (eHomEquiv SSet.{u} (X := (show SharpEnrichment.{u} from b.1)) b.2) := by
  subst a b
  rw [eqToHom_refl, Category.comp_id, ← Category.assoc]
  exact (congrArg (· ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u}
    (X := (show SharpEnrichment.{u} from F.value x.unop)) (component p x.unop)))
    (toSharpEnrichedAction_restrict i G y.unop x.unop)).symm.trans
      (toSharpEnrichedAction_naturality p y.unop x.unop)

private abbrev relativeRefinedMarked (b : B) : MarkedSSet.{u} :=
  (relativeRefinedValue i G F p b).1

private abbrev relativeRefinedHom (b : B) : relativeRefinedMarked i G F p b ⟶ G.value b :=
  (relativeRefinedValue i G F p b).2

private abbrev relativeRefinedSharp (b : Bᵒᵖ) : SharpEnrichment.{u} :=
  relativeRefinedMarked i G F p b.unop

private abbrev relativeRefinedPoint (b : Bᵒᵖ) :
    𝟙_ SSet.{u} ⟶ (relativeRefinedSharp i G F p b ⟶[SSet.{u}] (toSharpEnrichedFunctor G).obj b) :=
  eHomEquiv SSet.{u} (relativeRefinedHom i G F p b.unop)

private def relativeRefinedOldAction (hi : Function.Injective i.obj) :
    EnrichedFunctor SSet.{u} Aᵒᵖ SharpEnrichment.{u} :=
  transportEnrichedObjects (toSharpEnrichedFunctor F)
    (relativeRefinedSharp i G F p ∘ (opHom i).obj)
    (fun x ↦ (congrArg Sigma.fst (relativeRefinedValue_at_image i G F p hi x.unop)).symm)

private theorem relativeRefinedOldAction_commutes (hi : Function.Injective i.obj)
    (x y : Aᵒᵖ) :
    (opHom i).map x y ≫ ((toSharpEnrichedFunctor G).map ((opHom i).obj x) ((opHom i).obj y) ≫
      enrichedPrecomposePoint (relativeRefinedPoint i G F p ((opHom i).obj x))) =
    (relativeRefinedOldAction i G F p hi).map x y ≫
      enrichedPostcomposePoint (relativeRefinedPoint i G F p ((opHom i).obj y)) :=
  relativeRefinedCommutesAt i G F p x y
    (relativeRefinedValue i G F p (i.obj x.unop)) (relativeRefinedValue i G F p (i.obj y.unop))
    (relativeRefinedValue_at_image i G F p hi x.unop) (relativeRefinedValue_at_image i G F p hi y.unop)


end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
