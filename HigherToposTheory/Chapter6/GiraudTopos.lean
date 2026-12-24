module

public import HigherToposTheory.Chapter6.GiraudFiniteSite
public import HigherToposTheory.Chapter6.GiraudLeftExactness
public import HigherToposTheory.Chapter6.GeometricMorphismComposition

import all HigherToposTheory.Chapter5.SimpsonPresentability
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.PresheafGiraudColimits

/-!
# The finite-limit Giraud presentation

[HTT Proposition 6.1.5.3, April 2017, p. 565](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=583).
Starting from the four Giraud axioms, we use the original compact site and
apply Proposition 6.1.5.2 to its presheaf reflector. The site, presheaf values,
and small colimit shapes are bounded by `u`, with independent ambient `w`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u w

namespace HigherToposTheory

open IndAmbient (ambientInd ambientSource ambientYoneda lift)
open TauCompactSmallLimits (kappaCompactFullSubcategory)

namespace GiraudPresheafPresentation

/-- At any supplied cutoff, the original small site models the full
subcategory of compact objects at the chosen regular rank. The actual
presheaf reflector is left exact and its localization endofunctor is
accessible at that same rank. -/
public theorem exists_finiteSiteLocalization_withCompactModel_above
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsIndPresentableQuasicategory.{u,w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U)
    (μ : Cardinal.{u}) :
    ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular), Cardinal.aleph0 < τ ∧ μ < τ ∧
      ∃ (B : SSet.{u}) (_ : B.Quasicategory), AdmitsFiniteColimits B.op ∧
      ∃ (F : ambientInd.{u,u,w} B τ ⟶ X) (_ : categoricalEquivalences F)
        (i : ambientSource.{u,w} B ⟶ X),
        ambientYoneda.{u,u,w} hτ ≫ F = i ∧ IsLeftExact i ∧ SimplicialMap.IsFullyFaithful i ∧
        (∀ x : X _⦋0⦌, IsKappaCompactObject.{max (u+1) w,u,u} τ x →
          ∃ y : (ambientSource.{u,w} B) _⦋0⦌,
            Nonempty (HomotopyCategory.mk (i.app (op ⦋0⦌) y) ≅ HomotopyCategory.mk x)) ∧
        AdmitsFiniteColimits (ambientSource.{u,w} B).op ∧
        (∃ q : ambientSource.{u,w} B ⟶ (kappaCompactFullSubcategory.{max (u+1) w,u,u} X τ).toSSet,
          categoricalEquivalences q ∧ q ≫ (kappaCompactFullSubcategory.{max (u+1) w,u,u} X τ).ι = i) ∧
        ∃ (g : X ⟶ ambientInd.{u,u,w} B τ) (L : PresheafAmbient.presheaves.{u,w} B ⟶ X),
          let G := g ≫ lift.{u+1,w}.map (indObjects B τ).ι
          IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
            AreHomotopic (PresheafAmbient.yoneda.{u,w} B ≫ L) i ∧
            IsLeftExact (PresheafAmbient.yoneda.{u,w} B ≫ L) ∧
            IsLeftExact L ∧ IsKappaContinuousOfSize (L ≫ G) τ := by
  obtain ⟨τ, hτ, hUncountable, hAbove, B, hB, hFinite, F, hF, i, hFi, hi, hFull, hCover, hSource, hModel,
    g, L, hAdj, hG, hCont, hYonedaComparison, hYoneda⟩ :=
    exists_finiteSiteReflection_withCompactModel_above hX μ
  let G := g ≫ lift.{u+1,w}.map (indObjects B τ).ι
  let : B.Quasicategory := hB
  let : (printedPresheaves B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u,w} B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hL : PresheafAmbient.PreservesSmallColimits.{u} L :=
    fun c hc ↦ hAdj.isColimitDiagram_comp c hc
  have hLex := PresheafAmbient.isLeftExact_of_yoneda_giraud
    hFinite hX.2 hUniversal hDisjoint hEffective L hL hYoneda
  have hAccessible : IsKappaContinuousOfSize (L ≫ G) τ := by
    refine ⟨inferInstance, inferInstance, hτ, ?_, ?_⟩
    · intro K _ _ d
      exact PresheafAmbient.admitsSmallColimits B d
    · intro K _ hK c hc
      rw [← Category.assoc]
      exact hCont hK (c ≫ L) (hL c hc)
  exact ⟨τ, hτ, hUncountable, hAbove, B, hB, hFinite, F, hF, i, hFi, hi, hFull, hCover, hSource, hModel,
    g, L, hAdj, hG, hYonedaComparison, hYoneda, hLex, hAccessible⟩

/-- HTT Proposition 6.1.5.3. The four Giraud axioms give a small category
with finite limits and an accessible left exact localization from its
original presheaf category to the given `X`. -/
public theorem exists_finiteLimitPresheafLocalization
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsIndPresentableQuasicategory.{u,w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory), AdmitsFiniteColimits B.op ∧
      ∃ (L : PresheafAmbient.presheaves.{u,w} B ⟶ X) (G : X ⟶ PresheafAmbient.presheaves.{u,w} B),
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧ IsLeftExact L ∧
          ∃ τ : Cardinal.{u}, IsKappaContinuousOfSize (L ≫ G) τ := by
  obtain ⟨τ, _, _, _, B, hB, hFinite, _, _, _, _, _, _, _, _, _, g, L, hAdj, hG, _, _, hLex, hAccessible⟩ :=
    exists_finiteSiteLocalization_withCompactModel_above hX hUniversal hDisjoint hEffective 0
  exact ⟨B, hB, hFinite, L, g ≫ lift.{u+1,w}.map (indObjects B τ).ι, hAdj, hG, hLex, τ, hAccessible⟩

end GiraudPresheafPresentation

/-- The original category satisfying the four Giraud axioms is an ∞-topos. -/
public theorem isInfinityTopos_of_giraud
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsIndPresentableQuasicategory.{u,w} X)
    (hUniversal : HasSmallUniversalColimits.{max (u+1) w,u} X)
    (hDisjoint : DisjointCoproductPullback.HasDisjointCoproducts X)
    (hEffective : ∀ U : SimplicialObjectIn X, IsGroupoidObject U → IsEffectiveGroupoid U) :
    IsInfinityTopos.{u,w} X := by
  obtain ⟨B, hB, _, L, G, hAdj, hG, hLex, hAccessible⟩ :=
    GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization hX hUniversal hDisjoint hEffective
  exact ⟨B, hB, L, G, hAdj, hG, hLex, hAccessible⟩

end HigherToposTheory
