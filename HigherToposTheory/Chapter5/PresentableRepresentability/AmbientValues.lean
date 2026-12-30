module

public import HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedNerveMapping
import all HigherToposTheory.Chapter5.PresentableRepresentability.FullyFaithfulYonedaRestriction
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter1.EnrichedExponentialComparison
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientNerve

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet SimplicialThickening
open Functor.LaxMonoidal (ε μ)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableRepresentability

noncomputable section

private abbrev L := SSet.uliftFunctor.{w, u}
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}
local instance (priority := 2000) : EnrichedCategory SSet.{w} SSet.{w} :=
  MonoidalClosed.enrichedCategorySelf SSet.{w}

private abbrev Comparison := simplicialULiftExpComparison.{u, w}

private theorem comparison_comp (X Y Z : SSet.{u}) :
    (μ L ((ihom X).obj Y) ((ihom Y).obj Z) ≫ L.map (MonoidalClosed.comp X Y Z)) ≫ Comparison X Z =
      (Comparison X Y ⊗ₘ Comparison Y Z) ≫
        MonoidalClosed.comp (L.obj X) (L.obj Y) (L.obj Z) := by
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    uncurry_tensorHom_closedComp]
  conv_lhs => rw [comp_eq, uncurry_curry, compTranspose_eq]
  simp only [Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← comp_whiskerRight_assoc]
  simp only [simplicialULiftExpComparison, uncurry_curry]
  rfl

private theorem comparison_id (X : SSet.{u}) :
    (ε L ≫ L.map (MonoidalClosed.id X)) ≫ Comparison X X = MonoidalClosed.id (L.obj X) := by
  rw [← curry'_id, ← curry'_id]
  apply uncurry'_injective
  rw [uncurry'_curry', Category.assoc]
  change (ρ_ (L.obj X)).inv ≫ uncurry (ε L ≫ L.map (curry' (𝟙 X)) ≫ Comparison X X) = _
  rw [uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← L.map_comp]
  change L.map (uncurry' (curry' (𝟙 X))) = _
  rw [uncurry'_curry', L.map_id]

set_option backward.isDefEq.respectTransparency false in
private def ambientKanLift :
    EnrichedFunctor SSet.{max u w} (TransportEnrichment L.{u,w} KanCat.{u}) KanCat.{max u w} where
  obj X := ⟨L.obj X.obj, (kanComplex_ulift_iff X.obj).2 X.property⟩
  map X Y := Comparison X.obj Y.obj
  map_id X := comparison_id X.obj
  map_comp X Y Z := comparison_comp X.obj Y.obj Z.obj


private abbrev V := SSet.uliftFunctor.{(max u w)+1,u+1}

private def spacesOrdinalPrecomp (d : SimplexCategory) :=
  EnrichedFunctor.precompEquiv (C := KanCat.{max u w})
    (uliftOrdinalEnrichedFunctor.{u,w} d.len) (ordinalComparison.{u,w} d)
    (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u,w} d.len x.as.down y.as.down).hom
      infer_instance)

set_option backward.isDefEq.respectTransparency false in
/-- Include the original spaces in the classifier for spaces in a larger
value universe by lifting the enriched Kan diagrams. -/
def ambientSpacesValueLift : (SSet.uliftFunctor.{(max u w)+1,u+1}).obj spaces.{u} ⟶ spaces.{max u w} where
  app d := ↾fun s ↦ (spacesOrdinalPrecomp.{u,w} d.unop).symm
    ((enrichedFunctorTransport L.{u,w} s.down).comp _ ambientKanLift.{u,w})
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro s
    let h := spacesOrdinalPrecomp.{u,w} d.unop
    let G := (h.symm ((enrichedFunctorTransport L.{u,w} s.down).comp _ ambientKanLift.{u,w}))
    change (spacesOrdinalPrecomp.{u,w} e.unop).symm
        ((enrichedFunctorTransport L.{u,w} ((cosimplicialThickening.{u}.map f.unop).comp _ s.down)).comp _
          ambientKanLift.{u,w}) = (cosimplicialThickening.{max u w}.map f.unop).comp _ G
    apply (spacesOrdinalPrecomp.{u,w} e.unop).injective
    rw [Equiv.apply_symm_apply, spacesOrdinalPrecomp, EnrichedFunctor.precompEquiv_apply,
      ← EnrichedFunctor.comp_assoc]
    change _ = (((uliftOrdinalEnrichedFunctor.{u,w} e.unop.len).comp _
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap)).comp _ G)
    rw [← uliftOrdinalEnrichedFunctor_naturality, EnrichedFunctor.comp_assoc]
    have hG := h.apply_symm_apply ((enrichedFunctorTransport L.{u,w} s.down).comp _ ambientKanLift.{u,w})
    rw [show h = spacesOrdinalPrecomp.{u,w} d.unop from rfl, spacesOrdinalPrecomp,
      EnrichedFunctor.precompEquiv_apply] at hG
    change (uliftOrdinalEnrichedFunctor.{u,w} d.unop.len).comp _ G = _ at hG
    rw [hG, ← EnrichedFunctor.comp_assoc, ← enrichedFunctorTransport_comp]
    rfl

end
end HigherToposTheory.PresentableRepresentability
