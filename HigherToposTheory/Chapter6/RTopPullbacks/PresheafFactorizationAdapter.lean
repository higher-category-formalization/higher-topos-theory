module

public import HigherToposTheory.Chapter5.Presheaves
public import HigherToposTheory.Chapter6.OriginalGeometricPresheafFactorization
public import HigherToposTheory.Chapter6.RTopPullbacks

import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

/-!
# Adapter from HTT Lemma 6.3.4.5 to `GeometricPresheafFactorizationHypothesis`

This module bridges the exact statement of HTT Lemma 6.3.4.5 proved in PR #1752
(`HigherToposTheory.GeometricPresheafFactorization.exists_geometricTriangle`) to
`HigherToposTheory.RTopPullbacks.GeometricPresheafFactorizationHypothesis`, unconditionally
discharging the `h6345` hypothesis of HTT Proposition 6.3.4.6 (`exists_isPullbackSquare_rTop`
and `admitsPullbacks_rTop`).

The four interface bridges are:

1. `presheavesSelfIso`: the canonical isomorphism
   `PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C` (induced by
   `uliftFunctorSelfIso`), promoted to mutually inverse geometric morphisms
   `presheavesSelfIsoGeometricMorphism` and `presheavesSelfIsoSymmGeometricMorphism`.
2. `exists_isInfinityLimit_of_admitsFiniteColimits_op`: conversion between
   `AdmitsFiniteColimits C.op` and `#1752`'s finite-limit form
   `∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, IsInfinityLimit p c`.
3. `geometricMorphism_of_compactSitePresentation`: extraction of a fully faithful
   `GeometricMorphism.{u, u + 1} X (printedPresheaves P.site)` from a
   `GeometricPresheafFactorization.CompactSitePresentation.{u, u + 1} X τ`.
4. `restrict_comp_presheavesSelfIso_hom`: strict compatibility between
   `GeometricPresheafFactorization.restrict.{u, u + 1} g` and
   `covPresheafRestriction (SSet.opFunctor.map g)` under `presheavesSelfIso`, proved via
   `GeometricPresheafFactorization.restrict_eq_ambientLift_map_pre`.
-/

public section

open CategoryTheory MonoidalCategory SSet
open HigherToposTheory.GeometricPresheafFactorization
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.RTopPullbacks

noncomputable section

/-- Bridge 1: canonical isomorphism identifying the ambient-lifted presheaves at universe `u + 1`
with `printedPresheaves C`. -/
def presheavesSelfIso (C : SSet.{u}) :
    PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
  uliftFunctorSelfIso.{u + 1} (printedPresheaves C)

/-- `PresheafAmbient.presheaves.{u, u + 1} C` is an ∞-topos for every small quasicategory `C`. -/
theorem isInfinityTopos_presheavesSelf (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C) :=
  presheaves_isInfinityTopos.{u, u + 1} C

/-- The canonical isomorphism `PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C` as a
geometric morphism. -/
def presheavesSelfIsoGeometricMorphism (C : SSet.{u}) [C.Quasicategory] :
    GeometricMorphism.{u, u + 1} (PresheafAmbient.presheaves.{u, u + 1} C)
      (printedPresheaves C) := by
  let e := presheavesSelfIso C
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact
    { sourceTopos := isInfinityTopos_presheavesSelf C
      targetTopos := isInfinityTopos_printedPresheaves C
      pushforward := e.hom
      inverseImage := e.inv
      adjunction := isQuasicategoryLeftAdjoint_of_iso e.symm
      leftExact := isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv) }

/-- The inverse of `presheavesSelfIsoGeometricMorphism C`. -/
def presheavesSelfIsoSymmGeometricMorphism (C : SSet.{u}) [C.Quasicategory] :
    GeometricMorphism.{u, u + 1} (printedPresheaves C)
      (PresheafAmbient.presheaves.{u, u + 1} C) := by
  let e := presheavesSelfIso C
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact
    { sourceTopos := isInfinityTopos_printedPresheaves C
      targetTopos := isInfinityTopos_presheavesSelf C
      pushforward := e.inv
      inverseImage := e.hom
      adjunction := isQuasicategoryLeftAdjoint_of_iso e
      leftExact := isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom) }

@[simp]
theorem presheavesSelfIsoGeometricMorphism_pushforward (C : SSet.{u}) [C.Quasicategory] :
    (presheavesSelfIsoGeometricMorphism C).pushforward = (presheavesSelfIso C).hom := by
  rfl

@[simp]
theorem presheavesSelfIsoGeometricMorphism_inverseImage (C : SSet.{u}) [C.Quasicategory] :
    (presheavesSelfIsoGeometricMorphism C).inverseImage = (presheavesSelfIso C).inv := by
  rfl

@[simp]
theorem presheavesSelfIsoSymmGeometricMorphism_pushforward (C : SSet.{u}) [C.Quasicategory] :
    (presheavesSelfIsoSymmGeometricMorphism C).pushforward = (presheavesSelfIso C).inv := by
  rfl

@[simp]
theorem presheavesSelfIsoSymmGeometricMorphism_inverseImage (C : SSet.{u}) [C.Quasicategory] :
    (presheavesSelfIsoSymmGeometricMorphism C).inverseImage = (presheavesSelfIso C).hom := by
  rfl

/-- Bridge 2: `AdmitsFiniteColimits C.op` implies the finite-limit form used by
`OriginalGeometricPresheafFactorization.exists_geometricTriangle`. -/
theorem exists_isInfinityLimit_of_admitsFiniteColimits_op {C : SSet.{u}}
    (hC : AdmitsFiniteColimits C.op) (K : SSet.{u}) [K.Finite] (p : K ⟶ C) :
    ∃ c, IsInfinityLimit p c :=
  admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC K p

/-- Bridge 3: a `CompactSitePresentation` of an ∞-topos `X` yields a geometric morphism
`X ⟶ printedPresheaves P.site`. -/
def geometricMorphism_of_compactSitePresentation
    {X : SSet.{u + 1}} {τ : Cardinal.{u}} (hX : IsInfinityTopos.{u, u + 1} X)
    (P : CompactSitePresentation.{u, u + 1} X τ) :
    GeometricMorphism.{u, u + 1} X (printedPresheaves P.site) := by
  let : P.site.Quasicategory := P.siteQuasicategory
  let iAmb : GeometricMorphism.{u, u + 1} X (PresheafAmbient.presheaves.{u, u + 1} P.site) :=
    { sourceTopos := hX
      targetTopos := isInfinityTopos_presheavesSelf P.site
      pushforward := P.embedding
      inverseImage := P.reflector
      adjunction := P.adjunction
      leftExact := P.leftExact }
  exact iAmb.comp (presheavesSelfIsoGeometricMorphism P.site)

@[simp]
theorem geometricMorphism_of_compactSitePresentation_pushforward
    {X : SSet.{u + 1}} {τ : Cardinal.{u}} (hX : IsInfinityTopos.{u, u + 1} X)
    (P : CompactSitePresentation.{u, u + 1} X τ) :
    (geometricMorphism_of_compactSitePresentation hX P).pushforward =
      P.embedding ≫ (presheavesSelfIso P.site).hom := by
  rfl

/-- The geometric morphism extracted from a `CompactSitePresentation` has a fully faithful
pushforward. -/
theorem isFullyFaithful_geometricMorphism_of_compactSitePresentation
    {X : SSet.{u + 1}} {τ : Cardinal.{u}} (hX : IsInfinityTopos.{u, u + 1} X)
    (P : CompactSitePresentation.{u, u + 1} X τ) :
    SimplicialMap.IsFullyFaithful
      (geometricMorphism_of_compactSitePresentation hX P).pushforward := by
  let : X.Quasicategory := hX.quasicategory
  let : P.site.Quasicategory := P.siteQuasicategory
  let : (printedPresheaves P.site).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} P.site).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  exact SimplicialMap.IsFullyFaithful.comp_of_quasicategories P.fullyFaithful
    (categoricalEquivalences.fullyFaithful
      (categoricalEquivalences.of_isIso (presheavesSelfIso P.site).hom))

/-- Bridge 4: literal presheaf restriction `GeometricPresheafFactorization.restrict` agrees
strictly with `covPresheafRestriction (SSet.opFunctor.map g)` under `presheavesSelfIso`. -/
@[reassoc]
theorem restrict_comp_presheavesSelfIso_hom {C D : SSet.{u}} (g : C ⟶ D) :
    GeometricPresheafFactorization.restrict.{u, u + 1} g ≫ (presheavesSelfIso C).hom =
      (presheavesSelfIso D).hom ≫ covPresheafRestriction (SSet.opFunctor.map g) := by
  rw [GeometricPresheafFactorization.restrict_eq_ambientLift_map_pre]
  rfl

/-- Inverse-direction form of `restrict_comp_presheavesSelfIso_hom`. -/
@[reassoc]
theorem presheavesSelfIso_inv_comp_restrict {C D : SSet.{u}} (g : C ⟶ D) :
    (presheavesSelfIso D).inv ≫ GeometricPresheafFactorization.restrict.{u, u + 1} g =
      covPresheafRestriction (SSet.opFunctor.map g) ≫ (presheavesSelfIso C).inv := by
  rw [GeometricPresheafFactorization.restrict_eq_ambientLift_map_pre]
  rfl

/-- **Adapter theorem:** PR #1752's exact HTT Lemma 6.3.4.5 theorem
(`HigherToposTheory.GeometricPresheafFactorization.exists_geometricTriangle`) unconditionally
implies `HigherToposTheory.RTopPullbacks.GeometricPresheafFactorizationHypothesis.{u}`. -/
theorem geometricPresheafFactorizationHypothesis_of_pr1752 :
    GeometricPresheafFactorizationHypothesis.{u} := by
  intro C _ hC X G
  let GAmb : GeometricMorphism.{u, u + 1} X (PresheafAmbient.presheaves.{u, u + 1} C) :=
    G.comp (presheavesSelfIsoSymmGeometricMorphism C)
  obtain ⟨τ, P, g, -, -, -, hgLex, -, -, -, hRight, -⟩ :=
    exists_geometricTriangle.{u, u + 1}
      (exists_isInfinityLimit_of_admitsFiniteColimits_op hC) GAmb
  let : P.site.Quasicategory := P.siteQuasicategory
  refine ⟨P.site, P.siteQuasicategory, P.siteLimits, g, hgLex,
    geometricMorphism_of_compactSitePresentation G.sourceTopos P,
    isFullyFaithful_geometricMorphism_of_compactSitePresentation G.sourceTopos P, ?_⟩
  have hPost := hRight.comp_right (presheavesSelfIso C).hom
  have hLHS :
      (P.embedding ≫ GeometricPresheafFactorization.restrict.{u, u + 1} g) ≫
          (presheavesSelfIso C).hom =
        (geometricMorphism_of_compactSitePresentation G.sourceTopos P).pushforward ≫
          covPresheafRestriction (SSet.opFunctor.map g) := by
    rw [Category.assoc, restrict_comp_presheavesSelfIso_hom, ← Category.assoc,
      geometricMorphism_of_compactSitePresentation_pushforward]
  have hRHS :
      GAmb.pushforward ≫ (presheavesSelfIso C).hom = G.pushforward := by
    change (G.pushforward ≫ (presheavesSelfIso C).inv) ≫ (presheavesSelfIso C).hom = G.pushforward
    rw [Category.assoc, (presheavesSelfIso C).inv_hom_id, Category.comp_id]
  simpa only [hLHS, hRHS] using hPost

/-- **HTT Proposition 6.3.4.6 (pullback squares in `RTop`, conditional only on HTT Lemma 6.3.4.4):**
unconditionally discharging `GeometricPresheafFactorizationHypothesis` from PR #1752's
`exists_geometricTriangle`. -/
theorem exists_isPullbackSquare_rTop_of_catInfinityLexAdmitsSmallColimits
    (h6344 : CatInfinityLexAdmitsSmallColimitsHypothesis.{u})
    {X Y Z : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} X Z) (f : GeometricMorphism.{u, u + 1} Y Z) :
    ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (wx : Edge w (toposVertex g.sourceTopos))
      (wy : Edge w (toposVertex f.sourceTopos))
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide g) (rTopSide f) :=
  exists_isPullbackSquare_rTop h6344 geometricPresheafFactorizationHypothesis_of_pr1752 g f

/-- **HTT Proposition 6.3.4.6 (`AdmitsPullbacks rTop`, conditional only on HTT Lemma 6.3.4.4):**
unconditionally discharging `GeometricPresheafFactorizationHypothesis` from PR #1752's
`exists_geometricTriangle`. -/
theorem admitsPullbacks_rTop_of_catInfinityLexAdmitsSmallColimits
    (h6344 : CatInfinityLexAdmitsSmallColimitsHypothesis.{u}) :
    AdmitsPullbacks (rTop.{u} : SSet.{u + 2}) :=
  admitsPullbacks_rTop h6344 geometricPresheafFactorizationHypothesis_of_pr1752

end

end HigherToposTheory.RTopPullbacks
