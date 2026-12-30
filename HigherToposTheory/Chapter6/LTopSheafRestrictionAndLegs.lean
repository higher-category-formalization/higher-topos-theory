module

public import HigherToposTheory.Chapter6.LTopSheafSlicePullbackCharts
public import HigherToposTheory.Chapter6.LTopUniversalColimitLegs
import HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Theorem

/-!
# Restriction of large sheaves and universal colimit legs

For HTT Lemma 6.3.5.21 we apply full faithfulness of the étale slice functor
to the slice chart argument. This uses the accessible-localization proof
in `LTopSheafSlicePullbackCharts`. The printed proof on pp. 628–629 uses
sections. The restriction theorem supplies the colimit comparison in the
proof of Remark 6.3.5.24.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves
open scoped Simplicial

universe u

namespace HigherToposTheory.LTopSheafSlicePullbackCharts

/-- **HTT Lemma 6.3.5.21.** Large sheaves form an ∞-topos, and restriction to
each ∞-topos preserves small colimits and finite limits. -/
public theorem lemma_6_3_5_21 :
    IsInfinityTopos.{u + 1, u + 2} (lTopSheaves.{u} : SSet.{u + 2}) ∧
      IsLeftExact lTopSheafReflector.{u} ∧
      ∀ (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X),
        PresheafAmbient.PreservesSmallColimits.{u + 1} (lTopSheafRestriction.{u} hX) ∧
          IsLeftExact (lTopSheafRestriction.{u} hX) :=
  lemma_6_3_5_21_of_etaleSliceFullFaithful
    (fun {_} hX ↦ EtaleSliceFullFaithfulness.isFullyFaithful_etaleSliceFunctor hX)

/-- **HTT Remark 6.3.5.24.** Every leg of a small colimit cone is universal
if every edge of its indexing diagram is universal. -/
public theorem isUniversal_colimitLeg
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u + 1} K]
    (p : simplicialRightCone K ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hp : IsColimitDiagram p)
    (hEdges : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ K,
      IsUniversalLTopSheafMorphism.{u} (e ≫ simplicialRightConeDiagram.app K ≫ p))
    (v : K _⦋0⦌) :
    IsUniversalLTopSheafMorphism.{u} (colimitLeg p v) :=
  LTopUniversalColimitLegs.isUniversalLTopSheafMorphism_colimitLeg
    (fun hZ ↦ (lemma_6_3_5_21.{u}.2.2 _ hZ).1) p hp hEdges v

end HigherToposTheory.LTopSheafSlicePullbackCharts
