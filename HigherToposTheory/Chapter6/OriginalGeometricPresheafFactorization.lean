module
public import HigherToposTheory.Chapter6.GeometricFactorizationToposInputs
import HigherToposTheory.Chapter6.GiraudFiniteSite
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter5.PresheafAmbient

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.GeometricPresheafFactorization

noncomputable section

/-- The original compact-site model has the reflector required for the
geometric factorization once left exactness extends off the Yoneda image. -/
private theorem compactSitePresentations_of_presentable
    {X : SSet.{max (u+1) w}} [X.Quasicategory] (hX : IsPresentableQuasicategory.{u, max (u+1) w} X)
    (hReflector : ∀ (B : SSet.{u}) [B.Quasicategory], AdmitsFiniteColimits B.op →
      ∀ {L : PresheafAmbient.presheaves.{u,w} B ⟶ X}
        {G : X ⟶ PresheafAmbient.presheaves.{u,w} B},
        IsQuasicategoryLeftAdjoint L G → SimplicialMap.IsFullyFaithful G →
        IsLeftExact (PresheafAmbient.yoneda.{u,w} B ≫ L) → IsLeftExact L)
    (μ : Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ μ < τ ∧ Nonempty (CompactSitePresentation.{u,w} X τ) := by
  obtain ⟨τ, hτ, _, hμ, B, hB, hFinite, F, hF, i, hFi, hi, hFull, _, _,
    ⟨q, hq, hqi⟩, g, L, hAdj, hG, _, hYL, hYLex⟩ :=
    GiraudPresheafPresentation.exists_finiteSiteReflection_withCompactModel_above
      ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hX) μ
  let := hB
  let I := (TauCompactSmallLimits.kappaCompactFullSubcategory.{max (u+1) w,u,u} X τ).ι
  let G := g ≫ (SSet.uliftFunctor.{w,u+1}).map (indObjects B τ).ι
  refine ⟨τ, hτ, hμ, ⟨{
    site := B
    siteQuasicategory := hB
    siteLimits := hFinite
    model := q
    modelEquivalence := hq
    inclusionFullyFaithful := ?_
    reflector := L
    embedding := G
    adjunction := hAdj
    fullyFaithful := hG
    leftExact := hReflector B hFinite hAdj hG hYLex
    yonedaComparison := ?_ }⟩⟩
  · change SimplicialMap.IsFullyFaithful (q ≫ I)
    rwa [hqi]
  · change AreHomotopic (PresheafAmbient.yoneda.{u,w} B ≫ L) (q ≫ I)
    rwa [hqi]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Exact assembly over the private #3342 provider. The regular rank belongs
to the original compact site and also tests continuity of the pushforward.
The three faces are the original geometric maps in the common ambient. -/
private theorem exists_geometricTriangle_of_presentable
    {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, IsInfinityLimit p c)
    {X : SSet.{max (u+1) w}} [hXq : X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, max (u+1) w} X)
    {L : PresheafAmbient.presheaves.{u,w} C ⟶ X} {G : X ⟶ PresheafAmbient.presheaves.{u,w} C}
    (hAdj : IsQuasicategoryLeftAdjoint L G) (hL : IsLeftExact L)
    (hContinuous : ∃ μ : Cardinal.{u}, IsSmallKappaContinuous.{max (u+1) w,u,u} G μ)
    (hReflector : ∀ (B : SSet.{u}) [B.Quasicategory], AdmitsFiniteColimits B.op →
      ∀ {L' : PresheafAmbient.presheaves.{u,w} B ⟶ X}
        {G' : X ⟶ PresheafAmbient.presheaves.{u,w} B},
        IsQuasicategoryLeftAdjoint L' G' → SimplicialMap.IsFullyFaithful G' →
        IsLeftExact (PresheafAmbient.yoneda.{u,w} B ≫ L') → IsLeftExact L')
    (hExtension : ∀ D : SSet.{u}, PreservesLimitsOfYonedaExtension.{u,w} C D) :
    ∃ (τ : Cardinal.{u}) (P : CompactSitePresentation.{u,w} X τ) (g : C ⟶ P.site)
      (E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} P.site),
      τ.IsRegular ∧ IsLeftExact g ∧ IsLeftExact E ∧
      IsQuasicategoryLeftAdjoint E (restrict.{u,w} g) ∧
      AreHomotopic L (E ≫ P.reflector) ∧
      AreHomotopic (P.embedding ≫ restrict.{u,w} g) G ∧
      let X₀ : SmallQuasicategory.{max (u+1) w} := ⟨X, hXq⟩
      let P₀ : SmallQuasicategory.{max (u+1) w} :=
        ⟨PresheafAmbient.presheaves.{u,w} P.site, P.leftExact.1⟩
      let C₀ : SmallQuasicategory.{max (u+1) w} :=
        ⟨PresheafAmbient.presheaves.{u,w} C, hL.1⟩
      ∃ σ : (Δ[2] : SSet.{max (u+1) w + 1}) ⟶ catInfinity.{max (u+1) w},
        stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv X₀ P₀).symm P.embedding).val ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv P₀ C₀).symm (restrict g)).val ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv X₀ C₀).symm G).val := by
  obtain ⟨μ, hμ⟩ := hContinuous
  have hCompact (a : ambientSite.{u,w} C _⦋0⦌) :
      ∃ ν : Cardinal.{u}, ∀ τ : Cardinal.{u}, τ.IsRegular → ν < τ →
        IsKappaCompactObject.{max (u+1) w,u,u} τ ((PresheafAmbient.yoneda C ≫ L).app (Opposite.op ⦋0⦌) a) :=
    ⟨μ, fun τ hτ hlt ↦ compactImages_above_continuityRank hAdj hμ hτ hlt.le a⟩
  obtain ⟨τ, P, g, E, hτ, hg, hE, hER, hLeft, hRight⟩ :=
    exists_geometricPresheafFactorization (C := C) (X := X) (L := L) (G := G)
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 hC) hAdj hL hCompact
      (compactSitePresentations_of_presentable hX hReflector) hExtension
      (fun D ↦ hasRestrictionUnit C D)
  refine ⟨τ, P, g, E, hτ, hg, hE, hER, hLeft, hRight, ?_⟩
  exact exists_catInfinity_comparisonTriangle
    (A := ⟨X, hXq⟩) (B := ⟨PresheafAmbient.presheaves.{u,w} P.site, P.leftExact.1⟩)
    (C := ⟨PresheafAmbient.presheaves.{u,w} C, hL.1⟩) P.embedding (restrict g) G hRight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- **HTT Lemma 6.3.4.5.** The given geometric morphism to original
presheaves factors through the presheaves on a small finite-limit model of
the compact objects. The first pushforward is fully faithful. The second
is literal restriction along a left exact site map. The coherent triangle
has the supplied pushforward as its long edge. -/
theorem exists_geometricTriangle
    {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, IsInfinityLimit p c)
    {X : SSet.{max (u+1) w}}
    (f : GeometricMorphism.{u,w} X (PresheafAmbient.presheaves.{u,w} C)) :
    ∃ (τ : Cardinal.{u}) (P : CompactSitePresentation.{u,w} X τ) (g : C ⟶ P.site)
      (E : PresheafAmbient.presheaves.{u,w} C ⟶ PresheafAmbient.presheaves.{u,w} P.site),
      τ.IsRegular ∧ IsInfinityTopos.{u,w} (PresheafAmbient.presheaves.{u,w} P.site) ∧
      IsLeftExact g ∧ IsLeftExact E ∧
      IsQuasicategoryLeftAdjoint E (restrict.{u,w} g) ∧
      AreHomotopic f.inverseImage (E ≫ P.reflector) ∧
      AreHomotopic (P.embedding ≫ restrict.{u,w} g) f.pushforward ∧
      let X₀ : SmallQuasicategory.{max (u+1) w} := ⟨X, f.leftExact.2.1⟩
      let P₀ : SmallQuasicategory.{max (u+1) w} :=
        ⟨PresheafAmbient.presheaves.{u,w} P.site, P.leftExact.1⟩
      let C₀ : SmallQuasicategory.{max (u+1) w} :=
        ⟨PresheafAmbient.presheaves.{u,w} C, f.leftExact.1⟩
      ∃ σ : (Δ[2] : SSet.{max (u+1) w + 1}) ⟶ catInfinity.{max (u+1) w},
        stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv X₀ P₀).symm P.embedding).val ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv P₀ C₀).symm (restrict g)).val ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv X₀ C₀).symm f.pushforward).val := by
  let : X.Quasicategory := f.leftExact.2.1
  have hX := presentable_of_topos f.sourceTopos
  have hContinuous : ∃ μ : Cardinal.{u},
      IsSmallKappaContinuous.{max (u+1) w,u,u} f.pushforward μ := by
    obtain ⟨κ, hκX⟩ := hX.1.2
    obtain ⟨κC, hκP⟩ := (presentable_of_topos f.targetTopos).1.2
    obtain ⟨μ, _, _, hμ⟩ :=
      f.adjunction.exists_isSmallKappaContinuous_rightAdjoint hκX.1.isRegular hκP.1.isRegular
        hκX.isKappaAccessibleQuasicategoryInAmbient hκP.isKappaAccessibleQuasicategoryInAmbient
    exact ⟨μ, hμ⟩
  have hFinite := admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 hC
  obtain ⟨τ, P, g, E, hτ, hg, hE, hER, hLeft, hRight, hTriangle⟩ :=
    exists_geometricTriangle_of_presentable hC hX f.adjunction f.leftExact hContinuous
      (by
        intro B _ hB L' G' hAdj _ hYon
        exact leftExactReflector_of_topos f.sourceTopos B hB hAdj hYon)
      (fun D ↦ originalLimitsOfYonedaExtension (D := D) hFinite)
  let : P.site.Quasicategory := P.siteQuasicategory
  exact ⟨τ, P, g, E, hτ, presheaves_isInfinityTopos P.site, hg, hE, hER, hLeft, hRight, hTriangle⟩

end
end HigherToposTheory.GeometricPresheafFactorization
