module

import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone

/-! Lift a strict prism triangle through the actual Book Kan value lift. -/

open CategoryTheory EnrichedCategory Opposite SSet
open CategoryTheory.SimplicialThickening
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open OriginalOrdinaryStrictModelComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] uliftCategory

private abbrev D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
private abbrev G := ForgetEnrichment.equivInverse SSet.{u} KanCat.{u} ⋙
  (SplitUniverseQuillen.ordinaryEquiv.{u, u + 1} KanCat.{u}).functor
private abbrev Q : EnrichedFunctor SSet.{u + 1} (ForgetEnrichment SSet.{u + 1} D.{u}) KanCat.{u + 1} :=
  kanValueUniverseLift.{u}
private abbrev K := underlyingFunctor Q.{u}

private theorem ordinaryChainSimplex_forget {n : ℕ} (c : ComposableArrows KanCat.{u} n) :
    ordinaryChainSimplex c =
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u}
        from ordinaryChainSimplex (C := ForgetEnrichment SSet.{u} KanCat.{u})
          (c ⋙ ForgetEnrichment.equivInverse SSet.{u} KanCat.{u})) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
  simp only [eqToHom_refl, Category.comp_id]
  let c' := c ⋙ ForgetEnrichment.equivInverse SSet.{u} KanCat.{u}
  by_cases hij : i.as.down ≤ j.as.down
  · refine (ordinaryChainSimplex_map c i j hij).trans ?_
    refine Eq.trans ?_ (ordinaryChainSimplex_map (C := ForgetEnrichment SSet.{u} KanCat.{u}) c' i j hij).symm
    exact congrArg (CartesianMonoidalCategory.toUnit _ ≫ ·) (ForgetEnrichment.homTo_homOf _ _).symm
  · exact eq_of_map_to_downwardHom (lt_of_not_ge hij) (𝟙 _) _ _

/-- The inverse comparison with the lifted enrichment sends an ordinary
chain to the ordinary chain with the transported Hom points. -/
private theorem inverseEnrichmentLift_strict {n : ℕ} (c : ComposableArrows KanCat.{u} n) :
    E.{u}.inv.app (op ⦋n⦌) ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋n⦌) c) =
      (show EnrichedFunctor SSet.{u + 1} (SimplicialThickening (ULift.{u + 1} (Fin (n + 1)))) D.{u}
        from ordinaryChainSimplex (c ⋙ G.{u})) := by
  let O := uliftOrdinalEnrichedFunctor.{u, u + 1} n
  let H := EnrichedFunctor.precompEquiv (C := D.{u}) O
    (ordinalObjectEquiv.{u, u + 1} n) (fun _ => rfl) (fun x y => by
      change IsIso (uliftOrdinalHomIso.{u, u + 1} n x.as.down y.as.down).hom
      infer_instance)
  apply H.injective
  let τ := E.{u}.inv.app (op ⦋n⦌) ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋n⦌) c)
  dsimp only [H]
  rw [EnrichedFunctor.precompEquiv_apply, EnrichedFunctor.precompEquiv_apply]
  change O.comp _ τ = O.comp _ (ordinaryChainSimplex (c ⋙ G.{u}))
  rw [← nerveSimplexEquiv_transport KanCat.{u} (op ⦋n⦌) τ]
  have h : nerveSimplexEquiv KanCat.{u} (op ⦋n⦌) τ = ordinaryChainSimplex c :=
    E.{u}.inv_hom_id_app_apply _ _
  rw [h]
  let up : ComposableArrows (AsSmall.{u} (Fin (n + 1))) n := AsSmall.up
  let down : AsSmall.{u} (Fin (n + 1)) ⥤ Fin (n + 1) := AsSmall.down
  rw [ordinaryChainSimplex_forget]
  exact transport_chain.{u, u + 1} (down ⋙ c ⋙ ForgetEnrichment.equivInverse SSet.{u} KanCat.{u}) up

/-- The Book value lift sends the underlying simplex of a strict chain
to a strict chain in the enlarged Kan universe. -/
private theorem spacesValueUniverseLift_strict {n : ℕ} (c : ComposableArrows KanCat.{u} n) :
    spacesValueUniverseLift.{u}.app (op ⦋n⦌)
      (ULift.up ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋n⦌) c)) =
      (ordinaryToSimplicialNerve KanCat.{u + 1}).app (op ⦋n⦌) (c ⋙ G.{u} ⋙ K.{u}) := by
  change (E.{u}.inv.app (op ⦋n⦌) ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋n⦌) c)).comp
    SSet.{u + 1} (kanValueUniverseLift.{u}) = _
  rw [inverseEnrichmentLift_strict]
  exact ordinaryChainSimplex_comp Q.{u} (c ⋙ G.{u})

end

end HigherToposTheory.HoyoisEquivalenceRecognition
