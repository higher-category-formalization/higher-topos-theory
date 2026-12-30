module

public import HigherToposTheory.Chapter5.PresentableRightLimits
public import HigherToposTheory.Chapter5.StronglyReflectiveSubcategories
public import HigherToposTheory.Chapter5.PresentableAdjointFunctor
public import HigherToposTheory.Chapter5.CocartesianSectionPullback
public import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.AccessibleCoproducts
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresentableSmallLimits

/-!
# HTT Proposition 5.5.3.17 at the universe of `Pr^R`

[HTT Theorem 5.5.3.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=490) (April 9, 2017,
printed p. 472) cites
[HTT Proposition 5.5.3.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=489) (printed
p. 471) for presentable fibrations over `u`-small simplicial sets in `SSet.{u + 2}`, the universe
of `Pr^R ⊆ Ĉat∞ = largeCatInfinity.{u}`. In `PresentableRightLimits` it is the hypothesis
`SectionPresentability`, and `sectionPresentability_of_upstream` reduces it to the results its
printed proof cites, all in `SSet.{u + 2}`. This module supplies those results, except for
the accessibility of section ∞-categories (HTT Corollary 5.4.7.17).

* **HTT Lemmas 5.5.4.17 and 5.5.4.18** for quasicategories in `SSet.{max (u + 1) w}`
  (`IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint_ambient`,
  `IsStronglyReflectiveSubcategory.iInf_ambient`). Their proofs are the printed ones and go
  through the converse half of HTT Proposition 5.5.4.15 on printed p. 483: a strongly reflective
  subcategory consists of the `S`-local objects for a small set `S`
  (`IsStronglyReflectiveSubcategory.exists_small_isLocal_ambient`). The inclusion of a strongly
  reflective subcategory is a right adjoint between accessible ∞-categories, so it is accessible
  (HTT Proposition 5.4.7.7). The reflection is then an accessible localization, and HTT
  Proposition 5.5.4.2(3) gives `S`: the units at the compact generators.
* **Left adjoints of the edge restrictions** in the proof of HTT Proposition 5.5.3.17
  (`exists_leftAdjoint_edgeRestriction`), from HTT Corollary 5.5.2.9(2): an edge restriction
  preserves small limits and small colimits.
* **HTT Corollary 5.4.7.17**, coCartesian case, is the hypothesis
  `AmbientAccessibleSectionsStatement` (its first clause, with fibers and associated functors
  accessible in the ambient sense). A presentable fibration is a coCartesian fibration whose
  associated functors are left adjoints, so they preserve all small colimits and are accessible
  (`isAccessibleFunctorInAmbient_of_isAssociatedLeft`, HTT Proposition 5.2.3.5).

Main results:

* `sectionPresentability_of_ambientAccessibleSections`: HTT Proposition 5.5.3.17 at the universe
  of `Pr^R`, from HTT Corollary 5.4.7.17 at that universe.
* `prR_isClosedUnderSmallLimitDiagrams_of_ambientAccessibleSections` and
  `prR_admitsSmallLimits_and_preservesSmallLimits_of_ambientAccessibleSections`: HTT
  Theorem 5.5.3.18 from HTT Proposition 5.5.3.3(1) and HTT Corollary 5.4.7.17 at the universe of
  `Pr^R`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Strongly reflective subcategories are local (printed p. 483) -/

private theorem essentialImageProperty_fullSubcategory_ι_iff_ambient {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory) [P.IsClosedUnderIsomorphisms] (z : C _⦋0⦌) :
    essentialImageProperty (fullSubcategory C P).ι (HomotopyCategory.mk z) ↔
      P (HomotopyCategory.mk z) := by
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact P.prop_of_iso e ((mem_fullSubcategory_obj_zero P _).1 y.property)
  · intro hz
    exact ⟨HomotopyCategory.mk ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩, ⟨Iso.refl _⟩⟩

/-- **Strongly reflective subcategories are local (HTT §5.5.4, printed p. 483), ambient
universe.** Let `C : SSet.{max (u + 1) w}` be a presentable quasicategory. Every strongly
reflective subcategory of `C` is the subcategory of `S`-local objects for a `u`-small set `S` of
morphisms of `C`. -/
theorem PresentableSectionLocalization.IsStronglyReflectiveSubcategory.exists_small_isLocal_ambient
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStronglyReflectiveSubcategory.{u, max (u + 1) w} P) :
    ∃ S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C), Small.{u} S ∧ P = localObjects S := by
  obtain ⟨⟨L, hAdj⟩, hRep, hPres⟩ := hP
  let : P.IsClosedUnderIsomorphisms := hRep
  let ι := (fullSubcategory C P).ι
  obtain ⟨hLocC, κC, hκC⟩ := hC.1
  obtain ⟨-, κD, hκD⟩ := hPres.1
  -- The inclusion is accessible (HTT Proposition 5.4.7.7) and the reflection preserves colimits.
  obtain ⟨τ, -, -, hτ⟩ := hAdj.exists_isSmallKappaContinuous_rightAdjoint hκD.1.isRegular
    hκC.1.isRegular hκD.isKappaAccessibleQuasicategoryInAmbient
    hκC.isKappaAccessibleQuasicategoryInAmbient
  have hLι : IsSmallKappaContinuous.{max (u + 1) w, u, u} (L ≫ ι) τ :=
    ⟨⟨inferInstance, hτ.domain.isRegular, fun _ d ↦ hC.2 d⟩, inferInstance, fun {K} _ hK c hc ↦
      Eq.mp (congrArg (IsColimitDiagram (K := K)) (Category.assoc c L ι))
        (hτ.preserves_colimit hK (c ≫ L) (hAdj.isColimitDiagram_comp c hc))⟩
  -- A common rank for `C` and for the localization functor.
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κC τ)
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτ' : (Order.succ ((2 : Cardinal.{u}) ^ μ)).IsRegular :=
    Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
  have hC' := IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general.{u, max (u + 1) w}
    hLocC hκC hτ'
    (hasSharpCardinalBound_succ_two_pow ((le_max_left _ _).trans (le_max_right _ _)) hμ)
  have hL' := continuous_of_le hLι hτ'
    (((le_max_right _ _).trans (le_max_right _ _)).trans ((Cardinal.cantor μ).le.trans
      (Order.le_succ _)))
  have hL : IsLocalizationEndofunctor (L ≫ ι) :=
    ⟨_, inferInstance, L, ι, hAdj, isFullyFaithful_fullSubcategory_ι P, NaturallyEquivalent.refl _⟩
  obtain ⟨η, hη⟩ := ((localizationUnitCriterion (L ≫ ι)).out 1 3).1 hL
  -- HTT Proposition 5.5.4.2(3): the units at the generators.
  obtain ⟨S₀, hS₀, hsm, hloc⟩ := exists_small_generators_of_unit hη hC' hL'
  obtain ⟨ηa, hηa⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L ι).1 hAdj
  refine ⟨S₀, hsm, funext fun X ↦ propext ?_⟩
  induction X using HomotopyCategory.rec with | mk z =>
  have key : IsLocal (invertedArrows (L ≫ ι)) z ↔ P (HomotopyCategory.mk z) := by
    rw [hL.isLocal_invertedArrows_iff,
      essentialImageProperty_comp_eq_of_adjoint (isFullyFaithful_fullSubcategory_ι P) ηa hηa]
    exact essentialImageProperty_fullSubcategory_ι_iff_ambient P z
  exact ⟨fun h f hf ↦ key.2 h f (hS₀ hf), fun h ↦ key.1 (hloc z h)⟩

/-- **HTT Lemma 5.5.4.17, ambient universe.** Let `f : C ⟶ D` be a functor between presentable
quasicategories in `SSet.{max (u + 1) w}` with a right adjoint `g`, and let `C₀ ⊆ C` be strongly
reflective. Then the full subcategory `D₀ ⊆ D` of the objects `d` with `g d ∈ C₀` is strongly
reflective. -/
theorem PresentableSectionLocalization.IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint_ambient
    {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C)
    (hD : IsPresentableQuasicategory.{u, max (u + 1) w} D)
    (hfg : IsQuasicategoryLeftAdjoint f g) {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStronglyReflectiveSubcategory.{u, max (u + 1) w} P) :
    IsStronglyReflectiveSubcategory.{u, max (u + 1) w}
      (P.inverseImage (mapHomotopyCategory g)) := by
  obtain ⟨S, hS, rfl⟩ := hP.exists_small_isLocal_ambient hC
  refine isStronglyReflectiveSubcategory_of_eq_localObjects.{u, w} hD
    (SmallSetLocality.small_postcomp_image.{max (u + 1) w, u} f S) (funext fun X ↦ propext ?_)
  induction X using HomotopyCategory.rec with | mk d =>
  exact SmallSetLocality.isLocal_rightAdjoint_iff hfg S d

/-- **HTT Lemma 5.5.4.18, ambient universe.** Let `C : SSet.{max (u + 1) w}` be a presentable
quasicategory and let `P i` be a `u`-small family of strongly reflective subcategories of `C`.
Then their intersection is strongly reflective. -/
theorem PresentableSectionLocalization.IsStronglyReflectiveSubcategory.iInf_ambient
    {C : SSet.{max (u + 1) w}}
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {I : Type v} [Small.{u} I]
    (P : I → ObjectProperty C.HomotopyCategory)
    (hP : ∀ i, IsStronglyReflectiveSubcategory.{u, max (u + 1) w} (P i)) :
    IsStronglyReflectiveSubcategory.{u, max (u + 1) w} (fun x ↦ ∀ i, P i x) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  obtain ⟨S, hS, h⟩ := SmallSetLocality.exists_small_local_set_iInf.{max (u + 1) w, v, u} P
    fun i ↦ (hP i).exists_small_isLocal_ambient hC
  exact isStronglyReflectiveSubcategory_of_eq_localObjects.{u, w} hC hS h

/-! ### Left adjoints of the edge restrictions -/

/-- The standard `1`-simplex is degreewise `u`-small in any universe. -/
theorem small_stdSimplex_one_ambient : FunctorToTypes.Small.{u} (Δ[1] : SSet.{v}) := by
  intro ⟨n⟩
  refine small_of_injective (f := fun x : (Δ[1] : SSet.{v}).obj (op n) ↦
    fun i : Fin (n.len + 1) ↦ (stdSimplex.objEquiv x).toOrderHom i) ?_
  intro x y h
  apply stdSimplex.objEquiv.injective
  ext i
  exact congrArg Fin.val (congrFun h i)

/-- **Left adjoints of the edge restrictions in the proof of HTT Proposition 5.5.3.17.** Let
`p : X ⟶ S` be a presentable fibration over a `u`-small simplicial set, whose ∞-category of
sections is accessible, and let `e` be an edge of `S` such that the ∞-category of sections of
`p` over `e` is accessible. Then the edge restriction `θ_e` has a left adjoint. It preserves small
limits and small colimits (HTT Proposition 5.1.2.2), so HTT Corollary 5.5.2.9(2) applies. -/
theorem exists_leftAdjoint_edgeRestriction {X S : SSet.{max (u + 1) w}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, max (u + 1) w} p) [FunctorToTypes.Small.{u} S]
    (hAcc : ∃ κ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} (sectionSpace p (𝟙 S)) κ)
    (e : (Δ[1] : SSet.{max (u + 1) w}) ⟶ S)
    (hAccE : ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u}
      (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ) :
    ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e) := by
  have hpe := hp.pullback e
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{max (u + 1) w}) := small_stdSimplex_one_ambient
  have hC := isPresentableQuasicategory_sectionSpace_of_exists_isKappaAccessible hp hAcc
  have hD := isPresentableQuasicategory_sectionSpace_of_exists_isKappaAccessible hpe hAccE
  let : (sectionSpace p (𝟙 S)).Quasicategory := hp.quasicategory_sectionSpace
  let : (sectionSpace (pullback.snd p e) (𝟙 Δ[1])).Quasicategory := hpe.quasicategory_sectionSpace
  obtain ⟨κ, hκ⟩ := hAcc
  refine (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
    (edgeRestriction p e) hC hD).2 ⟨⟨κ, ⟨hκ.1, inferInstance, fun _ c hc ↦
      preservesSmallColimits_edgeRestriction hp e c hc⟩⟩, ?_⟩
  intro K _ q hq
  refine preservesSmallLimits_edgeRestriction hp.isCocartesian (fun s {K'} _ d ↦ ?_) e q hq
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s)).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hp.isCartesian s
  exact IsPresentableQuasicategory.exists_limitDiagram (hp.fiberPresentable s) d

/-! ### HTT Corollary 5.4.7.17 at an ambient universe -/

/-- **HTT Corollary 5.4.7.17** (printed p. 456), coCartesian case, first clause, for simplicial
sets in `SSet.{max (u + 1) w}`. Let `p : X ⟶ S` be a coCartesian fibration with (1) `S` small,
(2) every fiber `X_s` accessible, and (3) every functor associated to an edge of `S` accessible.
Then `Map_S(S, X)` is accessible. Accessibility of ∞-categories is `IsAccessibleQuasicategory`
(HTT Definition 5.4.2.1 in the form of Proposition 5.4.2.2) and accessibility of functors is
`IsAccessibleFunctorInAmbient` (HTT Definition 5.4.2.5). -/
def AmbientAccessibleSectionsStatement : Prop :=
  ∀ {X S : SSet.{max (u + 1) w}} (p : X ⟶ S), FunctorToTypes.Small.{u} S →
    IsCocartesianFibration p →
    (∀ s : S _⦋0⦌, IsAccessibleQuasicategory.{u, max (u + 1) w}
      (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) w})) s))) →
    (∀ (e : (Δ[1] : SSet.{max (u + 1) w}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
        correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
        IsAccessibleFunctorInAmbient.{u, w} F) →
    IsAccessibleQuasicategory.{u, max (u + 1) w} (sectionSpace p (𝟙 S))

/-- Over an edge of a Cartesian fibration, an associated left functor preserves all colimits
(HTT Proposition 5.2.3.5), so it is accessible. -/
theorem isAccessibleFunctorInAmbient_of_isAssociatedLeft {X S : SSet.{max (u + 1) w}}
    {p : X ⟶ S} (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{max (u + 1) w}) ⟶ S)
    {F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1}
    (hF : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F) :
    IsAccessibleFunctorInAmbient.{u, w} F := by
  have hpe : IsCartesianFibration (pullback.snd p e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hpe _
  let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory :=
    quasicategory_strictFiber_of_isCartesianFibration hpe _
  exact ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0, fun _ c hc ↦
    IntervalCorrespondence.IsAssociatedLeft.isColimitDiagram_comp
      (M := strictSectionIntervalCorrespondence (pullback.snd p e)) hpe hF c hc⟩

/-- HTT Corollary 5.4.7.17 at the universe `SSet.{max (u + 1) w}` gives the accessibility of the
∞-category of sections of a presentable fibration over a `u`-small simplicial set. -/
theorem exists_isKappaAccessible_sectionSpace_of_ambientAccessibleSections
    (h : AmbientAccessibleSectionsStatement.{u, w}) {X S : SSet.{max (u + 1) w}} {p : X ⟶ S}
    (hp : IsPresentableFibration.{u, max (u + 1) w} p) (hS : FunctorToTypes.Small.{u} S) :
    ∃ κ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{max (u + 1) w, u, u} (sectionSpace p (𝟙 S)) κ :=
  (h p hS hp.isCocartesian (fun s ↦ (hp.fiberPresentable s).1)
    (fun e _ hF ↦ isAccessibleFunctorInAmbient_of_isAssociatedLeft hp.isCartesian e hF)).2

/-! ### HTT Proposition 5.5.3.17 and HTT Theorem 5.5.3.18 -/

/-- **HTT Proposition 5.5.3.17 at the universe of `Pr^R`**, from HTT Corollary 5.4.7.17 at that
universe. The other results its printed proof cites are HTT Corollary 5.5.2.9 and HTT
Lemmas 5.5.4.17 and 5.5.4.18, proved above for `SSet.{u + 2}`. -/
theorem sectionPresentability_of_ambientAccessibleSections
    (h : AmbientAccessibleSectionsStatement.{u, u + 2}) : SectionPresentability.{u} := by
  have hAcc : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S →
      ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 2, u, u} (sectionSpace p (𝟙 S)) κ :=
    fun p hp hS ↦
      exists_isKappaAccessible_sectionSpace_of_ambientAccessibleSections.{u, u + 2} h hp hS
  have hAccEdge : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S → ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
      ∃ κ : Cardinal.{u}, IsKappaAccessibleQuasicategory.{u + 2, u, u}
        (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) κ :=
    fun p hp _ e ↦ hAcc _ (hp.pullback e) small_stdSimplex_one_ambient.{u, u + 2}
  have hLeft : ∀ {X S : SSet.{u + 2}} (p : X ⟶ S), IsPresentableFibration.{u, u + 2} p →
      FunctorToTypes.Small.{u} S → ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e) := by
    intro X S p hp hS e
    have : FunctorToTypes.Small.{u} S := hS
    exact exists_leftAdjoint_edgeRestriction.{u, u + 2} hp (hAcc p hp hS) e (hAccEdge p hp hS e)
  intro X S p hp hS
  exact sectionPresentability_of_upstream hAcc hAccEdge hLeft
    (fun hC hD hfg P hP ↦
      IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint_ambient.{u, u + 2} hC hD hfg hP)
    (by
      intro _ _ _ _ _ P hC hP
      exact IsStronglyReflectiveSubcategory.iInf_ambient.{u, u + 2, u + 2} hC P hP) p hp hS

/-- **HTT Theorem 5.5.3.18, closure form**, from HTT Proposition 5.5.3.3(1) and HTT
Corollary 5.4.7.17 at the universe of `Pr^R`: a small limit cone in `Ĉat∞` over a diagram in
`Pr^R` lies in `Pr^R`, together with the factorization property of
`prR_isClosedUnderSmallLimitDiagrams`. -/
theorem prR_isClosedUnderSmallLimitDiagrams_of_ambientAccessibleSections
    (h3 : PresentableFibrationClassification.{u})
    (h : AmbientAccessibleSectionsStatement.{u, u + 2}) :
    IsClosedUnderSmallLimitDiagrams prR.{u} :=
  prR_isClosedUnderSmallLimitDiagrams h3 (sectionPresentability_of_ambientAccessibleSections h)

/-- **HTT Theorem 5.5.3.18 from HTT Proposition 5.5.3.3(1) and HTT Corollary 5.4.7.17 at the
universe of `Pr^R`.** `Pr^R` admits small limits and the inclusion `Pr^R ⊆ Ĉat∞` preserves
them. -/
theorem prR_admitsSmallLimits_and_preservesSmallLimits_of_ambientAccessibleSections
    (h3 : PresentableFibrationClassification.{u})
    (h : AmbientAccessibleSectionsStatement.{u, u + 2}) :
    PresentableSectionLocalization.AdmitsSmallLimits.{u, u + 2} (prR.{u} : SSet.{u + 2}) ∧
      HigherToposTheory.PreservesSmallLimits.{u, u + 2} prR.{u}.ι :=
  prR_admitsSmallLimits_and_preservesSmallLimits h3
    (sectionPresentability_of_ambientAccessibleSections h)

end

end HigherToposTheory
