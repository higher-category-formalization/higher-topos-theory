module

public import HigherToposTheory.Chapter2.NCategories
public import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence
public import HigherToposTheory.Chapter6.MonomorphismClassLocalization
public import HigherToposTheory.Chapter6.NTopoi

import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedPresheaves
import HigherToposTheory.Chapter6.AccessiblePresheafLocalizations
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.LeftExactLocalizations.RightImageUnit
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TopologicalCotopologicalFactorization
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.GeometricMorphismImagePresentable
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter7.SieveSubobjects
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi
import all HigherToposTheory.Chapter6.HypercompletionLocalization
import all HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.InfinityToposSmallSetLocalization
import all HigherToposTheory.Chapter6.LeftExactDetection
import all HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
import all HigherToposTheory.Chapter6.NTopoi
import all HigherToposTheory.Chapter6.TopologicalStronglySaturated
import all HigherToposTheory.Chapter6.TruncatedPresheafColimits

/-!
# `n`-topoi as `n`-categories of sheaves on `n`-category sites (HTT Remark 6.4.1.7)

Formalization of [HTT Remark 6.4.1.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=659)
(April 9, 2017, printed p. 641):

> **Remark 6.4.1.7.** Theorem 6.4.1.5 is slightly stronger than its ∞-categorical analogue,
> Theorem 6.1.0.6: it asserts that every `n`-topos arises as an `n`-category of sheaves on some
> `n`-category `C` equipped with a Grothendieck topology.

## Main results

- `truncatedSiteSheaves`: for a small ∞-category `C`, a Grothendieck topology `J` on `C`, and
  `0 ≤ n < ∞`, the full subcategory `Shv_{≤n-1}(C, J) := τ_{≤n-1}(Shv(C, J))` of
  `(n - 1)`-truncated sheaves on `(C, J)`.
- `exists_topologicalLocalization_sheavesOnSite`, `isNTopos_truncatedSiteSheaves` (with
  `isInfinityTopos_sheavesOnSite` from `LocalicSheafEquivalence`): for every small ∞-category `C` and Grothendieck topology `J`,
  `Shv(C, J)` is an accessible, left exact, topological localization of `𝒫(C)` (hence an ∞-topos),
  and `Shv_{≤n-1}(C, J)` is an `n`-topos (and hence equivalent to an `n`-category).
- `IsNTopos.exists_nCategory_leftExactLocalization`: every `n`-topos `X` arises as a left exact
  localization of `𝒫_{≤n-1}(C)` for a small `n`-category `C` admitting finite limits.
- `IsNTopos.exists_siteSheafEquivalence`, `IsNTopos.exists_siteSheafEquivalence_with_finiteLimits`,
  `isNTopos_iff_exists_siteSheafEquivalence`: **HTT Remark 6.4.1.7**, showing that an ∞-category
  `X` is an `n`-topos if and only if it is categorically equivalent to `Shv_{≤n-1}(C, J)` for a
  small `n`-category `C` (which may even be chosen to admit finite limits) equipped with a
  Grothendieck topology `J`.
- `IsNTopos.exists_infinityTopos_truncatedObjects_equivalence`: immediate consequence matching
  HTT Theorem 6.4.1.5 `(3) ⇒ (2)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories
  (arrowEndpoint exists_edge_of_homotopyCategory_hom quasicategory_ulift_iff)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- **`(n - 1)`-truncated sheaves on a Grothendieck site (`Shv_{≤n-1}(C, J)`).**
For a small ∞-category `C`, a Grothendieck topology `J` on `C`, and `0 ≤ n < ∞`, this is the full
subcategory of `(n - 1)`-truncated objects of `SiteSheaves.sheavesOnSite J`. -/
abbrev truncatedSiteSheaves {C : SSet.{u}} [C.Quasicategory]
    (n : ℕ) (J : InfinityGrothendieckTopology C) : SSet.{u + 1} :=
  (truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).toSSet

/-! ### Section 1: Sheaves on a Grothendieck site form an ∞-topos -/

section SiteSheafTopos

variable {C : SSet.{u}} [C.Quasicategory]

/-- Locally surjective monomorphisms in `presheaves C` for a Grothendieck topology `J`. -/
private def locallySurjectiveMonomorphisms (J : InfinityGrothendieckTopology C) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :=
  { w | w ∈ monomorphismArrows (presheaves C) ∧ SiteSheaves.IsLocallySurjective J (edgeOfMap w) }

private theorem locallySurjectiveMonomorphisms_subset_monomorphismArrows
    (J : InfinityGrothendieckTopology C) :
    locallySurjectiveMonomorphisms J ⊆ monomorphismArrows (presheaves C) :=
  fun _ hw ↦ hw.1

private theorem isLocallySurjective_congr {J : InfinityGrothendieckTopology C}
    {a b a' b' : (presheaves C) _⦋0⦌} {p : (presheaves C).Edge a b}
    {p' : (presheaves C).Edge a' b'} (h : p.edge = p'.edge)
    (hp : SiteSheaves.IsLocallySurjective J p) : SiteSheaves.IsLocallySurjective J p' := by
  obtain rfl : a = a' := p.src_eq.symm.trans (h ▸ p'.src_eq)
  obtain rfl : b = b' := p.tgt_eq.symm.trans (h ▸ p'.tgt_eq)
  rwa [← Edge.ext h]

private theorem isPullbackStableArrowClass_locallySurjectiveMonomorphisms
    (J : InfinityGrothendieckTopology C) :
    IsPullbackStableArrowClass (locallySurjectiveMonomorphisms J) := by
  intro F hF h1
  refine ⟨isPullbackStableArrowClass_monomorphismArrows (presheaves C) F hF h1.1, ?_⟩
  have hCart : IsCartesianEdge (arrowEndpoint (presheaves C) 1) F :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF
  have h1' : SiteSheaves.IsLocallySurjective J
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    refine isLocallySurjective_congr ?_ h1.2
    change SSet.yonedaEquiv (arrowVertexEquiv (presheaves C)
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F))) = _
    rw [arrowVertexEdge_edge_eq]
    congr 1
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, edge_δ_zero]
  suffices h0 : SiteSheaves.IsLocallySurjective J
      (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) by
    refine isLocallySurjective_congr ?_ h0
    change (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge =
      SSet.yonedaEquiv (arrowVertexEquiv (presheaves C)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)))
    rw [arrowVertexEdge_edge_eq]
    congr 1
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, edge_δ_one]
  intro c η
  let bot := arrowSquareBotEdge F
  obtain ⟨R, hR, hlift⟩ := h1' c (η.comp bot)
  refine ⟨R, hR, fun d g hg ↦ ?_⟩
  obtain ⟨k, hk⟩ := hlift d g hg
  have hcomm : (homMk (SiteSheaves.yonedaEdge g) ≫ homMk η) ≫ homMk bot =
      k ≫ homMk (arrowVertexEdge (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    rw [hk, Category.assoc]
    exact congrArg (homMk (SiteSheaves.yonedaEdge g) ≫ ·)
      (HomotopyCategory.homMk_comp_homMk (η.compStruct bot))
  obtain ⟨χ, hχ, -⟩ := arrowSquare_pullback_exists_hom F hCart
    (homMk (SiteSheaves.yonedaEdge g) ≫ homMk η) k hcomm
  exact ⟨χ, hχ⟩

private theorem coveringSubobjectMaps_subset_locallySurjectiveMonomorphisms
    (J : InfinityGrothendieckTopology C) :
    SiteSheaves.coveringSubobjectMaps J ⊆ locallySurjectiveMonomorphisms J := by
  rintro w ⟨hm, c, R, hR, hCor⟩
  refine ⟨(isMonomorphism_congr (e := edgeOfMap w) (e' := Edge.mk' (SSet.yonedaEquiv w)) rfl).1 hm,
    ?_⟩
  intro d η
  have htgt : edgeVertex w 1 = printedYonedaVertex c := hCor.1
  let w' : (presheaves C).Edge (edgeVertex w 0) (printedYonedaVertex c) :=
    (edgeOfMap w).ofEq rfl htgt
  let η' : (presheaves C).Edge (printedYonedaVertex d) (printedYonedaVertex c) :=
    η.ofEq rfl htgt
  obtain ⟨e, he⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq (homMk η')
  let R₀ : Sieve (HomotopyCategory.mk c) := (sieveEquivObjectSieve c).symm R
  have hR₀ : R₀ ∈ infinityGrothendieckTopologyEquivHomotopy C J (HomotopyCategory.mk c) := by
    change sieveEquivObjectSieve c R₀ ∈ J.sieves c
    simpa [R₀] using hR
  let R' : Sieve (HomotopyCategory.mk d) := R₀.pullback (homMk e)
  have hR' : sieveEquivObjectSieve d R' ∈ J.sieves d :=
    (infinityGrothendieckTopologyEquivHomotopy C J).pullback_stable (homMk e) hR₀
  have hCor' : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve c R₀)
      (SSet.yonedaEquiv.symm w'.edge) := by
    have h1 : sieveEquivObjectSieve c R₀ = R := by simp [R₀]
    have h2 : SSet.yonedaEquiv.symm w'.edge = w := by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv w) = w
      exact Equiv.symm_apply_apply _ _
    rwa [h1, h2]
  refine ⟨R', hR', fun d' g hg ↦ ?_⟩
  have hge : R₀.arrows (homMk (g.comp e)) := by
    rw [← HomotopyCategory.homMk_comp_homMk (g.compStruct e)]
    exact hg
  obtain ⟨k, hk⟩ := ((SieveSubobjects.correspondsToSieve_iff R₀ w').1 hCor' d' (g.comp e)).1 hge
  refine ⟨k, ?_⟩
  have hcomp : homMk (SieveSubobjects.yonedaEdge (g.comp e)) =
      homMk (SieveSubobjects.yonedaEdge g) ≫ homMk (SieveSubobjects.yonedaEdge e) :=
    ((SieveSubobjects.homMk_yonedaEdge_comp_iff g e (g.comp e)).2
      (HomotopyCategory.homMk_comp_homMk (g.compStruct e))).symm
  have hw_eq : homMk w' = homMk (edgeOfMap w) ≫ eqToHom (congrArg HomotopyCategory.mk htgt) :=
    homMk_ofEq (edgeOfMap w) htgt
  have hη_eq : homMk η' = homMk η ≫ eqToHom (congrArg HomotopyCategory.mk htgt) :=
    homMk_ofEq η htgt
  have hstep : (k ≫ homMk (edgeOfMap w)) ≫ eqToHom (congrArg HomotopyCategory.mk htgt) =
      (homMk (SiteSheaves.yonedaEdge g) ≫ homMk η) ≫
        eqToHom (congrArg HomotopyCategory.mk htgt) := by
    rw [Category.assoc, ← hw_eq, hk, hcomp, he, hη_eq, Category.assoc]
    rfl
  exact (cancel_mono (eqToHom (congrArg HomotopyCategory.mk htgt))).1 hstep

private theorem localObjectsFor_locallySurjectiveMonomorphisms_eq
    (J : InfinityGrothendieckTopology C) :
    localObjectsFor (locallySurjectiveMonomorphisms J) =
      localObjectsFor (SiteSheaves.coveringSubobjectMaps J) := by
  funext F
  refine propext ⟨fun h w hw ↦ h w (coveringSubobjectMaps_subset_locallySurjectiveMonomorphisms J hw),
    fun h w hw ↦ ?_⟩
  have hm : IsMonomorphism (edgeOfMap w) :=
    (isMonomorphism_congr (e := Edge.mk' (SSet.yonedaEquiv w)) (e' := edgeOfMap w) rfl).1 hw.1
  have hloc := hw.2.isLocalEquivalence_of_isMonomorphism hm
  have heq : SSet.yonedaEquiv.symm (edgeOfMap w).edge = w := Equiv.symm_apply_apply _ _
  rw [heq] at hloc
  exact hloc (HomotopyCategory.objEquiv F) h

/-- **Sheafification localization.** For every small ∞-category `C` and Grothendieck topology `J`
on `C`, `SiteSheaves.sheavesOnSite J` is an accessible, left exact, topological localization of
`presheaves C`. -/
theorem exists_topologicalLocalization_sheavesOnSite (J : InfinityGrothendieckTopology C) :
    ∃ L : presheaves C ⟶ (SiteSheaves.sheavesOnSite J : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (localObjectsFor (SiteSheaves.coveringSubobjectMaps J)) L ∧
      IsTopologicalLocalization.{u + 1, u} L := by
  have hP : IsInfinityTopos.{u, u + 1} (presheaves C) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C))
  obtain ⟨L, -, hacc, htop⟩ := hP.exists_topologicalLocalization_localObjectsFor
    (locallySurjectiveMonomorphisms_subset_monomorphismArrows J)
    (isPullbackStableArrowClass_locallySurjectiveMonomorphisms J)
  change ∃ L : presheaves C ⟶
      (fullSubcategory (presheaves C) (localObjectsFor (SiteSheaves.coveringSubobjectMaps J)) :
        SSet.{u + 1}),
    IsAccessibleLeftExactLocalization (localObjectsFor (SiteSheaves.coveringSubobjectMaps J)) L ∧
    IsTopologicalLocalization.{u + 1, u} L
  rw [← localObjectsFor_locallySurjectiveMonomorphisms_eq J]
  exact ⟨L, hacc, htop⟩

/-- For every small ∞-category `C`, Grothendieck topology `J` on `C`, and `0 ≤ n < ∞`, the
∞-category `Shv_{≤n-1}(C, J)` (`truncatedSiteSheaves n J`) is an `n`-topos. -/
theorem isNTopos_truncatedSiteSheaves (n : ℕ) (J : InfinityGrothendieckTopology C) :
    IsNTopos.{u, u + 1} n (truncatedSiteSheaves n J) :=
  (isInfinityTopos_sheavesOnSite J).isNTopos_truncatedObjects n

end SiteSheafTopos

/-! ### Section 2: Presenting an `n`-topos as a localization of `𝒫_{≤n-1}(A)` for a small
`n`-category `A` with finite limits -/

section SmallNCategorySite

private theorem preservesSmallColimits_comp_ntopos {A B D : SSet.{u + 1}} {F : A ⟶ B} {G : B ⟶ D}
    (hF : PreservesSmallColimits.{u} F) (hG : PreservesSmallColimits.{u} G) :
    PreservesSmallColimits.{u} (F ≫ G) :=
  fun q hq ↦ (congrArg IsColimitDiagram (Category.assoc q F G)).mp (hG _ (hF q hq))

private theorem isLeftExact_restrict_of_isLeftExact_printedYonedaEmbedding_comp_nTopos
    {n : ℕ} {X : SSet.{u + 1}} (hX : IsNTopos.{u, u + 1} n X) {A : SSet.{u}} [A.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {R : printedPresheaves A ⟶ X}
    (hR : PreservesSmallColimits.{u} R) (hf : IsLeftExact (printedYonedaEmbedding A ≫ R)) :
    IsLeftExact ((truncatedObjects ((n : ℤ) - 1) (printedPresheaves A)).ι ≫ R) := by
  have := hX.quasicategory
  have hXC : AdmitsSmallColimits.{u} X := hX.isPresentableQuasicategory.2
  have hXL : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
  have : A.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 1, u}).obj A).op.Quasicategory := quasicategory_op
  have hLA : AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 1, u}).obj A).op :=
    admitsFiniteColimits_uliftFunctor.{u, u + 1} hA
  obtain ⟨D, hD, L₀, R₀, adj₀, hR₀, hL₀, -⟩ := hX
  let e : printedPresheaves D ≅ PresheafAmbient.presheaves.{u, u + 1} D :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let ek : (truncatedObjects ((n : ℤ) - 1) (printedPresheaves D) : SSet.{u + 1}) ≅
      (truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, u + 1} D) : SSet.{u + 1}) :=
    truncatedObjectsIsoOfIso e ((n : ℤ) - 1)
  have hek : SimplicialMap.IsCategoricalEquivalence ek.hom := .of_isIso _
  have hek' : SimplicialMap.IsCategoricalEquivalence ek.inv := .of_isIso _
  have hPD : AdmitsFiniteColimits (printedPresheaves D).op :=
    admitsFiniteColimits_op_functorSpaces _
  have hPA : AdmitsFiniteColimits (printedPresheaves A).op :=
    admitsFiniteColimits_op_functorSpaces _
  have hPAk : AdmitsFiniteColimits (truncatedObjects ((n : ℤ) - 1) (printedPresheaves A) :
      SSet.{u + 1}).op := admitsFiniteColimits_op_truncatedObjects hPA _
  let ιD := (truncatedObjects ((n : ℤ) - 1) (printedPresheaves D)).ι
  let ιA := (truncatedObjects ((n : ℤ) - 1) (printedPresheaves A)).ι
  have hιD : IsLeftExact ιD := isLeftExact_truncatedObjects_ι hPD _
  have hR₀L₀ : AreHomotopic (R₀ ≫ L₀) (𝟙 X) := adj₀.areHomotopic_counit hR₀
  obtain ⟨T, hT, hTf⟩ := (isFreeCocompletion_printedYonedaEmbedding A).exists_extension
    (D := printedPresheaves D) (fun {K} hK d ↦ @exists_colimitDiagram_functorSpaces K _ hK d)
    (g := (printedYonedaEmbedding A ≫ R) ≫ R₀ ≫ ek.inv ≫ ιD)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hTlex : IsLeftExact T := by
    refine isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_functorSpaces hA (@hT) ?_
    refine isLeftExact_of_areHomotopic_of_finiteLimits hLA hTf.symm (IsKappaLeftExact.comp hf
      (IsKappaLeftExact.comp (adj₀.isLeftExact_right hXL)
        (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence hek') hιD)))
  have hTtrunc : ∀ x : (printedPresheaves A) _⦋0⦌,
      IsTruncatedObject ((n : ℤ) - 1) x → IsTruncatedObject ((n : ℤ) - 1) (T.app (op ⦋0⦌) x) :=
    fun _ hx ↦ hTlex.isTruncatedObject_map
      (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPA K p) _ hx
  let Tk := truncatedObjectsMap T ((n : ℤ) - 1) hTtrunc
  have hTklex : IsLeftExact Tk := hTlex.restrict_truncatedObjects hPA _ hTtrunc
  obtain ⟨τD, hτD⟩ := (isInfinityTopos_of_iso_presheaves
    (Iso.refl (printedPresheaves D))).isReflectiveSubcategory_truncated (n := (n : ℤ) - 1) (by omega)
  have hιDτD : AreHomotopic (ιD ≫ τD) (𝟙 _) :=
    hτD.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)
  have hT'col : PreservesSmallColimits.{u} (T ≫ τD ≫ ek.hom ≫ L₀) :=
    preservesSmallColimits_comp_ntopos (fun {_} hK ↦ hT hK)
      (preservesSmallColimits_comp_ntopos (fun q hq ↦ hτD.isColimitDiagram_comp q hq)
        (preservesSmallColimits_comp_ntopos
          (fun q hq ↦ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hek q).2 hq)
          fun q hq ↦ adj₀.isColimitDiagram_comp q hq))
  have hYon : AreHomotopic (printedYonedaEmbedding A ≫ T ≫ τD ≫ ek.hom ≫ L₀)
      (printedYonedaEmbedding A ≫ R) := by
    have h₁ := hTf.comp_right (τD ≫ ek.hom ≫ L₀)
    have h₂ := (hιDτD.comp_left ((printedYonedaEmbedding A ≫ R) ≫ R₀ ≫ ek.inv)).comp_right
      (ek.hom ≫ L₀)
    have h₃ := hR₀L₀.comp_left (printedYonedaEmbedding A ≫ R)
    simp only [Category.assoc, Category.comp_id, ek.inv_hom_id_assoc] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)
  have hRT : AreHomotopic (T ≫ τD ≫ ek.hom ≫ L₀) R :=
    (isFreeCocompletion_printedYonedaEmbedding A).areHomotopic_of_comp
      (fun {K} hK d ↦ @hXC K hK d) (fun {K} hK ↦ @hT'col K hK) (fun {K} hK ↦ @hR K hK) hYon
  have hRestrict : AreHomotopic (Tk ≫ ek.hom ≫ L₀) (ιA ≫ R) := by
    have h₁ : AreHomotopic (Tk ≫ ek.hom ≫ L₀) (Tk ≫ ιD ≫ τD ≫ ek.hom ≫ L₀) := by
      have h := (hιDτD.symm.comp_left Tk).comp_right (ek.hom ≫ L₀)
      simpa only [Category.assoc, Category.comp_id] using h
    have h₂ : Tk ≫ ιD ≫ τD ≫ ek.hom ≫ L₀ = ιA ≫ T ≫ τD ≫ ek.hom ≫ L₀ := by
      rw [← Category.assoc, truncatedObjectsMap_ι, Category.assoc]
    exact h₁.trans (h₂ ▸ hRT.comp_left ιA)
  exact isLeftExact_of_areHomotopic_of_finiteLimits hPAk hRestrict
    (IsKappaLeftExact.comp hTklex
      (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence hek) hL₀))

private theorem isHomotopyTruncated_rightMappingSpace_iff_of_isFullyFaithful
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f) (x y : C _⦋0⦌) (k : ℤ) :
    IsHomotopyTruncated k (rightMappingSpace x y) ↔
      IsHomotopyTruncated k (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) :=
  isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
        hf x y)) k

private theorem isFullyFaithful_of_comp_right {C D E : SSet.{w}} {f : C ⟶ D} {g : D ⟶ E}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff_geometric] at hg hfg ⊢
  rw [coherentRealization.map_comp f g] at hfg
  intro x y
  have hcomp :
      (simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y ≫
        (simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
          ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
          ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y) =
      (simplicialGeometricHomotopyFunctor
        (coherentRealization.map f ≫ coherentRealization.map g)).map x y :=
    (Functor.map_comp toSimplicialGeometricHomotopyCategory _ _).symm
  have : IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y)) :=
    hg _ _
  have : IsIso ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y ≫
      (simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
        ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
        ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y)) :=
    hcomp ▸ hfg x y
  exact IsIso.of_isIso_comp_right
    ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).map x y)
    ((simplicialGeometricHomotopyFunctor (coherentRealization.map g)).map
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj x)
      ((simplicialGeometricHomotopyFunctor (coherentRealization.map f)).obj y))

private theorem isHomotopyTruncated_of_ulift_isFullyFaithful
    {A₀ : SSet.{u}} [A₀.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
    {f : (SSet.uliftFunctor.{u + 1, u}).obj A₀ ⟶ X} (hf : SimplicialMap.IsFullyFaithful f)
    {k : ℤ} (hX : ∀ y : X _⦋0⦌, IsTruncatedObject k y) (x y : A₀ _⦋0⦌) :
    IsHomotopyTruncated k (rightMappingSpace x y) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj A₀).Quasicategory :=
    (quasicategory_ulift_iff A₀).2 inferInstance
  have hTrU : IsTruncatedObject k (C := (SSet.uliftFunctor.{u + 1, u}).obj A₀) (ULift.up y) :=
    fun z ↦ (isHomotopyTruncated_rightMappingSpace_iff_of_isFullyFaithful hf z (ULift.up y) k).2
      (hX (f.app (op ⦋0⦌) (ULift.up y)) (f.app (op ⦋0⦌) z))
  exact (isTruncatedObject_uliftFunctor_iff.{u, u + 1} y).1 hTrU x

private theorem exists_presheaf_adjunction_of_nCategory_equiv {X : SSet.{u + 1}} [X.Quasicategory]
    (hloc : IsLocallySmallQuasicategory.{u} X) (hXc : AdmitsSmallColimits.{u} X) {τ : Cardinal.{u}}
    {B : SSet.{u + 1}} [B.Quasicategory] (hB : AdmitsFiniteColimits B.op)
    {g : B ⟶ X} (hg : SimplicialMap.IsFullyFaithful g) (hgl : IsLeftExact g)
    (hgx : ∀ y : X _⦋0⦌,
      essentialImageProperty g (HomotopyCategory.mk y) ↔
        IsKappaCompactObject.{u + 1, u, u} τ y)
    (hgen : ∀ y : X _⦋0⦌,
      kappaFilteredColimitObjects.{u} g τ (HomotopyCategory.mk y))
    {A₀ : SSet.{u}} [A₀.Quasicategory]
    (e₀ : PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A₀) ≅ B)
    {A : SSet.{u}} [A.Quasicategory] {eA : A ⟶ A₀}
    (heA : SimplicialMap.IsCategoricalEquivalence eA) :
    AdmitsFiniteColimits A.op ∧
      ∃ (R : PresheafAmbient.presheaves.{u, u + 1} A ⟶ X)
        (G : X ⟶ PresheafAmbient.presheaves.{u, u + 1} A),
        IsQuasicategoryLeftAdjoint R G ∧ SimplicialMap.IsFullyFaithful G ∧
        PreservesSmallColimits.{u} R ∧
        IsLeftExact (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) := by
  let LA₀ := (SSet.uliftFunctor.{u + 1, u}).obj A₀
  let iA₀ : LA₀ ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA₀ :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let LA := (SSet.uliftFunctor.{u + 1, u}).obj A
  let iA : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have : LA₀.Quasicategory := (quasicategory_ulift_iff A₀).2 inferInstance
  have : (PresheafAmbient.ambientLift.{u, u + 1}.obj LA₀).Quasicategory :=
    quasicategory_lifted.{u, u + 1} A₀
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have := quasicategory_lifted.{u, u + 1} A
  have : (PresheafAmbient.ambientLift.{u, u + 1}.obj LA).op.Quasicategory := quasicategory_op
  have : B.op.Quasicategory := quasicategory_op
  have : LA.op.Quasicategory := quasicategory_op
  have : LA₀.op.Quasicategory := quasicategory_op
  have hLeA : categoricalEquivalences ((SSet.uliftFunctor.{u + 1, u}).map eA) :=
    categoricalEquivalences_uliftFunctor_map heA.categoricalEquivalences
  obtain ⟨sA, hsA, -, hseA⟩ := exists_homotopyInverse' hLeA
  have hLA₀ : AdmitsFiniteColimits LA₀.op := admitsFiniteColimits_of_categoricalEquivalences
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (opFunctor.mapIso (iA₀ ≪≫ e₀).symm).hom).categoricalEquivalences hB
  have hLA : AdmitsFiniteColimits LA.op :=
    admitsFiniteColimits_of_categoricalEquivalences (categoricalEquivalences_op hsA) hLA₀
  have hA : AdmitsFiniteColimits A.op :=
    admitsFiniteColimits_of_uliftFunctor.{u, u + 1} (C := A.op) hLA
  have hLAlift : AdmitsFiniteColimits (PresheafAmbient.ambientLift.{u, u + 1}.obj LA).op :=
    admitsFiniteColimits_of_categoricalEquivalences
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (opFunctor.mapIso iA).hom).categoricalEquivalences hLA
  let gA : PresheafAmbient.ambientLift.{u, u + 1}.obj LA ⟶ X :=
    iA.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map eA ≫ iA₀.hom ≫ e₀.hom ≫ g
  have hgA_ff : SimplicialMap.IsFullyFaithful gA :=
    (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _)).comp
      ((isFullyFaithful_of_categoricalEquivalences hLeA).comp
        (isFullyFaithful_comp_iso (iA₀ ≪≫ e₀) hg))
  have hgA_lex : IsLeftExact gA :=
    IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso iA.inv))
      (IsKappaLeftExact.comp (isLeftExact_of_categoricalEquivalences hLeA)
        (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso iA₀.hom))
          (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso e₀.hom)) hgl)))
  obtain ⟨R, hR', hRg⟩ := (isFreeCocompletion_yoneda.{u, u + 1} A).exists_extension
    (D := X) (fun {K} hK d ↦ @hXc K hK d) (g := gA)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hR : PreservesSmallColimits.{u} R := fun {K} hK ↦ hR' hK
  have hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) :=
    isFullyFaithful_of_areHomotopic hRg.symm hgA_ff
  have hcompact (a) : IsKappaCompactObject.{u + 1, u, u} τ
      ((PresheafAmbient.yoneda.{u, u + 1} A ≫ R).app (op ⦋0⦌) a) := by
    obtain ⟨i⟩ := hRg.nonempty_iso_app a
    refine ((hgx _).1 ⟨HomotopyCategory.mk
      ((iA.inv ≫ (SSet.uliftFunctor.{u + 1, u}).map eA ≫ iA₀.hom ≫ e₀.hom).app (op ⦋0⦌) a),
      ⟨Iso.refl _⟩⟩).of_iso i.symm
  have hgenR (y : X _⦋0⦌) : kappaFilteredColimitObjects.{u}
      (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) τ (HomotopyCategory.mk y) := by
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen y
    refine kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hXc hff hK c hc fun k ↦ ?_)
    rw [hbase]
    let a : (PresheafAmbient.ambientLift.{u, u + 1}.obj LA) _⦋0⦌ :=
      (d ≫ e₀.inv ≫ iA₀.inv ≫ sA ≫ iA.hom).app (op ⦋0⦌) k
    obtain ⟨i₁⟩ := hRg.nonempty_iso_app a
    obtain ⟨i₂⟩ := hseA.nonempty_iso_app ((d ≫ e₀.inv ≫ iA₀.inv).app (op ⦋0⦌) k)
    have hstep : gA.app (op ⦋0⦌) a =
        (iA₀.hom ≫ e₀.hom ≫ g).app (op ⦋0⦌)
          ((sA ≫ (SSet.uliftFunctor.{u + 1, u}).map eA).app (op ⦋0⦌)
            ((d ≫ e₀.inv ≫ iA₀.inv).app (op ⦋0⦌) k)) := by
      change (iA.hom ≫ gA).app (op ⦋0⦌) (sA.app (op ⦋0⦌) ((d ≫ e₀.inv ≫ iA₀.inv).app (op ⦋0⦌) k)) = _
      dsimp only [gA]
      rw [iA.hom_inv_id_assoc]
      rfl
    have hstep2 : (iA₀.hom ≫ e₀.hom ≫ g).app (op ⦋0⦌) ((d ≫ e₀.inv ≫ iA₀.inv).app (op ⦋0⦌) k) =
        (d ≫ g).app (op ⦋0⦌) k := by
      change ((e₀.inv ≫ iA₀.inv) ≫ iA₀.hom ≫ e₀.hom ≫ g).app (op ⦋0⦌) (d.app (op ⦋0⦌) k) = _
      rw [Category.assoc, iA₀.inv_hom_id_assoc, e₀.inv_hom_id_assoc]
      rfl
    exact ⟨HomotopyCategory.mk a,
      ⟨i₁ ≪≫ eqToIso (congrArg HomotopyCategory.mk hstep) ≪≫
        (mapHomotopyCategory (iA₀.hom ≫ e₀.hom ≫ g)).mapIso i₂ ≪≫
        eqToIso (congrArg HomotopyCategory.mk hstep2)⟩⟩
  obtain ⟨G, adj, hG, -⟩ := exists_isFullyFaithful_rightAdjoint_of_presheaves hloc @hR hff
    hcompact hgenR
  have hYonLex : IsLeftExact (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) :=
    isLeftExact_of_areHomotopic_of_finiteLimits hLAlift hRg.symm hgA_lex
  exact ⟨hA, R, G, adj, hG, @hR, hYonLex⟩

private theorem restrict_presheaf_adjunction_to_truncated {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) {A : SSet.{u}} [A.Quasicategory] (hA : AdmitsFiniteColimits A.op)
    {R : PresheafAmbient.presheaves.{u, u + 1} A ⟶ X}
    {G : X ⟶ PresheafAmbient.presheaves.{u, u + 1} A}
    (adj : IsQuasicategoryLeftAdjoint R G) (hG : SimplicialMap.IsFullyFaithful G)
    (hR : PreservesSmallColimits.{u} R)
    (hYonR : IsLeftExact (PresheafAmbient.yoneda.{u, u + 1} A ≫ R)) :
    ∃ (L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X)
      (R' : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint L R' ∧ SimplicialMap.IsFullyFaithful R' ∧ IsLeftExact L := by
  have := hX.quasicategory
  let LA := (SSet.uliftFunctor.{u + 1, u}).obj A
  let iA : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let jA : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, u + 1} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  have := quasicategory_lifted.{u, u + 1} A
  let R' : printedPresheaves A ⟶ X := jA.hom ≫ R
  let G' : X ⟶ printedPresheaves A := G ≫ jA.inv
  have hAdj' : IsQuasicategoryLeftAdjoint R' G' :=
    IsQuasicategoryLeftAdjoint.of_endpointIso adj jA (Iso.refl X)
      (Category.comp_id _).symm (by simp [G'])
  have hG' : SimplicialMap.IsFullyFaithful G' :=
    hG.comp (isFullyFaithful_of_categoricalEquivalences (categoricalEquivalences.of_isIso _))
  have hG'trunc : Subcomplex.range G' ≤ truncatedObjects ((n : ℤ) - 1) (printedPresheaves A) :=
    range_le_fullSubcategory_of_vertices _ G' fun x ↦
      isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint hAdj' ((n : ℤ) - 1)
        (hX.isTruncatedObject x)
  let G'' : X ⟶ (truncatedObjects ((n : ℤ) - 1) (printedPresheaves A) : SSet.{u + 1}) :=
    Subcomplex.lift G' hG'trunc
  have hG''ι : G'' ≫ (truncatedObjects ((n : ℤ) - 1) (printedPresheaves A)).ι = G' :=
    Subcomplex.lift_ι G' hG'trunc
  have hAdj'' : IsQuasicategoryLeftAdjoint
      ((truncatedObjects ((n : ℤ) - 1) (printedPresheaves A)).ι ≫ R') G'' :=
    IsQuasicategoryLeftAdjoint.restrict (hG''ι.symm ▸ hAdj')
  have hG''ff : SimplicialMap.IsFullyFaithful G'' :=
    isFullyFaithful_of_comp_right (isFullyFaithful_fullSubcategory_ι _) (hG''ι.symm ▸ hG')
  have hR'col : PreservesSmallColimits.{u} R' := fun q hq ↦ by
    dsimp only [R']
    rw [← Category.assoc]
    exact hR _ ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence (.of_isIso jA.hom) q).2 hq)
  have hYonLex : IsLeftExact (printedYonedaEmbedding A ≫ R') := by
    have hij : iA.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A =
        printedYonedaEmbedding A ≫ jA.hom := rfl
    have hcomp : printedYonedaEmbedding A ≫ R' =
        iA.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A ≫ R := by
      dsimp only [R']
      rw [← Category.assoc, ← hij, Category.assoc]
    rw [hcomp]
    exact IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso iA.hom)) hYonR
  have hLex : IsLeftExact ((truncatedObjects ((n : ℤ) - 1) (printedPresheaves A)).ι ≫ R') :=
    isLeftExact_restrict_of_isLeftExact_printedYonedaEmbedding_comp_nTopos hX hA @hR'col hYonLex
  exact ⟨_, G'', hAdj'', hG''ff, hLex⟩

/-- **Small `n`-category site presentation of an `n`-topos.** Every `n`-topos `X` (`0 ≤ n < ∞`)
arises as a left exact localization `L : 𝒫_{≤n-1}(A) ⟶ X` (with fully faithful right adjoint `R`)
for a small `n`-category `A` admitting finite limits. -/
theorem IsNTopos.exists_nCategory_leftExactLocalization {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory), IsNCategory n A ∧ AdmitsFiniteColimits A.op ∧
      ∃ (L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X)
        (R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})),
        IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧ IsLeftExact L := by
  have := hX.quasicategory
  have hXl : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
  obtain ⟨⟨hloc, κ, hκ⟩, hXc⟩ := hX.isPresentableQuasicategory
  have := hκ.1.quasicategory
  obtain ⟨τ, hτ, -, hXτ, -, hfin⟩ := hκ.exists_compact_family_and_finiteLimits
    (I := PEmpty.{u + 2}) PEmpty.elim
  obtain ⟨I, r, hr, hrep⟩ := small_compactIsoClasses hXτ
  obtain ⟨B, _, _, g, hg, hgS⟩ :=
    hloc.exists_isFullyFaithful_essentialImageProperty (Set.range r)
  have hgx (y : X _⦋0⦌) : essentialImageProperty g (HomotopyCategory.mk y) ↔
      IsKappaCompactObject.{u + 1, u, u} τ y := by
    rw [hgS]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, ⟨e⟩⟩
      exact (hr i).of_iso e
    · intro h
      obtain ⟨i, ⟨e⟩⟩ := hrep y h
      exact ⟨_, ⟨i, rfl⟩, ⟨e.symm⟩⟩
  have hgfin : IsStableUnderFiniteLimits (essentialImageProperty g) := fun K _ c hc hk ↦
    (hgx _).2 (hfin c hc fun k ↦ (hgx _).1 (hk k))
  obtain ⟨hB, hgl⟩ := admitsFiniteColimits_op_of_isFullyFaithful hXl hg hgfin
  have hgen (y : X _⦋0⦌) : kappaFilteredColimitObjects.{u} g τ (HomotopyCategory.mk y) := by
    obtain ⟨-, B₀, _, _, g₀, -, hg₀, hgen₀⟩ := hXτ
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen₀ y
    refine kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hXc hg hK c hc fun k ↦ ?_)
    rw [hbase]
    exact (hgx _).2 (hg₀ (d.app (op ⦋0⦌) k))
  obtain ⟨A₀, _, ⟨e₀⟩⟩ := exists_smallModel_quasicategory.{u, u + 1} B
  let LA₀ := (SSet.uliftFunctor.{u + 1, u}).obj A₀
  let iA₀ : LA₀ ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA₀ :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  -- Replace `A₀` by a categorically equivalent small `n`-category `A`.
  have hA₀trunc : ∀ x y : A₀ _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y) :=
    isHomotopyTruncated_of_ulift_isFullyFaithful (f := (iA₀ ≪≫ e₀).hom ≫ g)
      (isFullyFaithful_comp_iso (iA₀ ≪≫ e₀) hg) hX.isTruncatedObject
  obtain ⟨A, eA, hAn, heA⟩ :=
    ((tfae_categoricalEquivalence_isNCategory (C := A₀) (n := n) (by omega)).out 3 2).1 hA₀trunc
  have := hAn.quasicategory
  obtain ⟨hA, R, G, adj, hG, hR, hYonR⟩ :=
    exists_presheaf_adjunction_of_nCategory_equiv hloc hXc hB hg hgl hgx hgen e₀ heA
  obtain ⟨L, R', hAdj, hR', hL⟩ :=
    restrict_presheaf_adjunction_to_truncated hX hA adj hG @hR hYonR
  exact ⟨A, inferInstance, hAn, hA, L, R', hAdj, hR', hL⟩

end SmallNCategorySite

/-! ### Section 3: Induced Grothendieck topology and Proposition 6.4.1.6 comparison -/

section InducedSiteEquivalence

variable {n : ℕ} {A : SSet.{u}} [A.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]

private theorem arrowCoherentSquare_postcomp_map {C D : SSet.{v}} (f : C ⟶ D)
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C) :
    arrowCoherentSquare (e ≫ (ihom Δ[1]).map f) = arrowCoherentSquare e ≫ f := by
  simp only [arrowCoherentSquare_eq, uncurry_natural_right, Category.assoc]

private theorem isHomotopyTruncated_rightMappingSpace_of_isNCategory
    (hAn : IsNCategory n A) :
    ∀ x y : A _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y) :=
  ((tfae_categoricalEquivalence_isNCategory (C := A) (n := n) (by omega)).out 2 3).1
    (show ∃ (D : SSet.{u}) (f : D ⟶ A),
        IsNCategory n D ∧ SimplicialMap.IsCategoricalEquivalence f from
      ⟨A, 𝟙 A, hAn, SimplicialMap.IsCategoricalEquivalence.of_isIso (𝟙 A)⟩)

private theorem isTruncatedObject_ulift_of_isHomotopyTruncated (a : A _⦋0⦌)
    (hrm : ∀ x y : A _⦋0⦌, IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y)) :
    IsTruncatedObject ((n : ℤ) - 1) (C := (SSet.uliftFunctor.{u + 1, u}).obj A) (ULift.up a) :=
  (isTruncatedObject_uliftFunctor_iff.{u, u + 1} a).2 fun x ↦ hrm x a

private theorem isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_of_ulift
    (a b : A _⦋0⦌)
    (h : IsHomotopyTruncated ((n : ℤ) - 1)
      (rightMappingSpace (C := (SSet.uliftFunctor.{u + 1, u}).obj A)
        (ULift.up b) (ULift.up a))) :
    IsHomotopyTruncated ((n : ℤ) - 1)
      (rightMappingSpace (printedYonedaVertex b) (printedYonedaVertex a)) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  exact (isHomotopyTruncated_rightMappingSpace_iff_of_isFullyFaithful
    (printedYonedaEmbedding_isFullyFaithful (A := A))
    (ULift.up b : ((SSet.uliftFunctor.{u + 1, u}).obj A) _⦋0⦌)
    (ULift.up a : ((SSet.uliftFunctor.{u + 1, u}).obj A) _⦋0⦌)
    ((n : ℤ) - 1)).1 h

/-- Every representable presheaf on an `n`-category is `(n - 1)`-truncated. -/
private theorem isTruncatedObject_printedYonedaVertex_of_isNCategory
    (hAn : IsNCategory n A) (a : A _⦋0⦌) :
    IsTruncatedObject ((n : ℤ) - 1) (printedYonedaVertex a) := by
  refine (isTruncatedObject_printedPresheaves_iff (printedYonedaVertex a) ((n : ℤ) - 1)).2 fun b ↦ ?_
  rw [← isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_iff]
  exact isHomotopyTruncated_rightMappingSpace_printedYonedaVertex_of_ulift a b
    (isTruncatedObject_ulift_of_isHomotopyTruncated a
      (isHomotopyTruncated_rightMappingSpace_of_isNCategory hAn) (ULift.up b))

omit [A.Quasicategory] in
/-- The source of a monomorphism into an `(n - 1)`-truncated presheaf is `(n - 1)`-truncated. -/
private theorem isTruncatedObject_source_of_isMonomorphism {U V : (presheaves A) _⦋0⦌}
    (m : (presheaves A).Edge U V) (hm : IsMonomorphism m)
    (hV : IsTruncatedObject ((n : ℤ) - 1) V) :
    IsTruncatedObject ((n : ℤ) - 1) U :=
  (isTruncatedObject_source_iff_isTruncatedMorphism hV m).2 (hm.mono (by omega))

omit [A.Quasicategory] in
/-- Lift an edge between `(n - 1)`-truncated presheaves into `truncatedObjects (n - 1) (presheaves A)`. -/
private def liftTruncEdge {U V : (presheaves A) _⦋0⦌} (m : (presheaves A).Edge U V)
    (hU : IsTruncatedObject ((n : ℤ) - 1) U) (hV : IsTruncatedObject ((n : ℤ) - 1) V) :
    (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).Edge
      ⟨U, (mem_fullSubcategory_obj_zero _ _).2 hU⟩
      ⟨V, (mem_fullSubcategory_obj_zero _ _).2 hV⟩ := by
  let f : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A := SSet.yonedaEquiv.symm m.edge
  have hf : Subcomplex.range f ≤ truncatedObjects ((n : ℤ) - 1) (presheaves A) := by
    refine range_le_fullSubcategory_of_vertices _ f fun v ↦ ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change IsTruncatedObject _ (edgeVertex f 0)
      rw [← edge_δ_one f, Equiv.apply_symm_apply, m.src_eq]; exact hU
    · change IsTruncatedObject _ (edgeVertex f 1)
      rw [← edge_δ_zero f, Equiv.apply_symm_apply, m.tgt_eq]; exact hV
  let f' := Subcomplex.lift f hf
  refine Edge.mk (SSet.yonedaEquiv f') ?_ ?_
  · apply Subtype.ext
    change ((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.app (op ⦋0⦌))
      ((truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv f')) = U
    have hnat := ConcreteCategory.congr_hom
      ((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (SSet.yonedaEquiv f')
    change ((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.app (op ⦋0⦌))
      ((truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv f')) =
      (presheaves A).δ 1 (((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.app (op ⦋1⦌))
        (SSet.yonedaEquiv f')) at hnat
    rw [hnat, ← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
    exact m.src_eq
  · apply Subtype.ext
    change ((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.app (op ⦋0⦌))
      ((truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv f')) = V
    have hnat := ConcreteCategory.congr_hom
      ((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (SSet.yonedaEquiv f')
    change ((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.app (op ⦋0⦌))
      ((truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv f')) =
      (presheaves A).δ 0 (((truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι.app (op ⦋1⦌))
        (SSet.yonedaEquiv f')) at hnat
    rw [hnat, ← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]
    exact m.tgt_eq

omit [A.Quasicategory] in
private theorem liftTruncEdge_map_ι {U V : (presheaves A) _⦋0⦌} (m : (presheaves A).Edge U V)
    (hU : IsTruncatedObject ((n : ℤ) - 1) U) (hV : IsTruncatedObject ((n : ℤ) - 1) V) :
    (liftTruncEdge m hU hV).map (truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι = m := by
  apply Edge.ext
  change ((truncatedObjects _ _).ι.app (op ⦋1⦌)) (SSet.yonedaEquiv (Subcomplex.lift _ _)) = m.edge
  rw [← SSet.yonedaEquiv_comp, Subcomplex.lift_ι, Equiv.apply_symm_apply]

omit [A.Quasicategory] [X.Quasicategory] in
private theorem isIso_map_of_iso_over {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) :
    SSet.{u + 1}) ⟶ X} {U U' V : (presheaves A) _⦋0⦌}
    {m : (presheaves A).Edge U V} {m' : (presheaves A).Edge U' V}
    (hU : IsTruncatedObject ((n : ℤ) - 1) U) (hU' : IsTruncatedObject ((n : ℤ) - 1) U')
    (hV : IsTruncatedObject ((n : ℤ) - 1) V)
    (φ : (HomotopyCategory.mk U : (presheaves A).HomotopyCategory) ≅ HomotopyCategory.mk U')
    (hφ : φ.hom ≫ homMk m' = homMk m) :
    IsIso (homMk ((liftTruncEdge m hU hV).map L)) ↔
      IsIso (homMk ((liftTruncEdge m' hU' hV).map L)) := by
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
    (truncatedObjectProperty ((n : ℤ) - 1) (presheaves A))).ordinary
  let U_k : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨U, (mem_fullSubcategory_obj_zero _ _).2 hU⟩
  let U'_k : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨U', (mem_fullSubcategory_obj_zero _ _).2 hU'⟩
  let ψ : HomotopyCategory.mk U_k ≅ HomotopyCategory.mk U'_k :=
    ff.preimageIso (X := HomotopyCategory.mk U_k) (Y := HomotopyCategory.mk U'_k) φ
  have hψ : ψ.hom ≫ homMk (liftTruncEdge m' hU' hV) = homMk (liftTruncEdge m hU hV) := by
    apply ff.map_injective
    simp only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, liftTruncEdge_map_ι, ψ]
    exact (congrArg (· ≫ homMk m')
      (ff.map_preimage (X := HomotopyCategory.mk U_k) (Y := HomotopyCategory.mk U'_k) φ.hom)).trans hφ
  have hLψ : (mapHomotopyCategory L).map ψ.hom ≫ homMk ((liftTruncEdge m' hU' hV).map L) =
      homMk ((liftTruncEdge m hU hV).map L) := by
    have h := congrArg (mapHomotopyCategory L).map hψ
    simpa only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] using h
  have : IsIso ((mapHomotopyCategory L).map ψ.hom) := inferInstance
  rw [← hLψ]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left ((mapHomotopyCategory L).map ψ.hom) _,
    fun _ ↦ inferInstance⟩

private theorem arrowVertexEquiv_map {Y Z : SSet.{w}} (g : Y ⟶ Z)
    (v : ((ihom (Δ[1] : SSet.{w})).obj Y) _⦋0⦌) :
    arrowVertexEquiv Z (((ihom (Δ[1] : SSet.{w})).map g).app (op ⦋0⦌) v) =
      arrowVertexEquiv Y v ≫ g := by
  change uncurry' ((SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{w})).map g).app (op ⦋0⦌) v)) =
    uncurry' ((SSet.unitHomEquiv _).symm v) ≫ g
  have h1 : (SSet.unitHomEquiv _).symm (((ihom (Δ[1] : SSet.{w})).map g).app (op ⦋0⦌) v) =
      (SSet.unitHomEquiv _).symm v ≫ (ihom (Δ[1] : SSet.{w})).map g := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (((ihom (Δ[1] : SSet.{w})).map g).app (op ⦋0⦌))
      (((SSet.unitHomEquiv _).symm v).app (op ⦋0⦌) PUnit.unit)
    have hv : ((SSet.unitHomEquiv _).symm v).app (op ⦋0⦌) PUnit.unit = v :=
      (SSet.unitHomEquiv _).apply_symm_apply v
    rw [hv]
  rw [h1]
  simp only [uncurry', uncurry_natural_right, Category.assoc]

private theorem isIso_homMk_map_iff_of_areHomotopic {Y Z : SSet.{w}} [Z.Quasicategory]
    {f g : Y ⟶ Z} (h : AreHomotopic f g) {a b : Y _⦋0⦌} (e : Y.Edge a b) :
    IsIso (homMk (e.map f)) ↔ IsIso (homMk (e.map g)) := by
  obtain ⟨α⟩ := h.nonempty_mapHomotopyCategory_iso
  have hnat := α.hom.naturality (homMk e)
  simp only [SSet.mapHomotopyCategory_map_homMk] at hnat
  constructor
  · intro _
    have : IsIso (α.hom.app (HomotopyCategory.mk a) ≫ homMk (e.map g)) :=
      hnat ▸ inferInstance
    exact IsIso.of_isIso_comp_left (α.hom.app (HomotopyCategory.mk a)) (homMk (e.map g))
  · intro _
    have : IsIso (homMk (e.map f) ≫ α.hom.app (HomotopyCategory.mk b)) :=
      hnat.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right (homMk (e.map f)) (α.hom.app (HomotopyCategory.mk b))

omit [A.Quasicategory] [X.Quasicategory] in
/-- Pullback of an equivalence in `𝒫_{≤n-1}(A)` along a pullback square in `𝒫(A)` between
`(n - 1)`-truncated objects is inverted by a left exact functor `L : 𝒫_{≤n-1}(A) ⟶ X`. -/
private theorem isIso_map_pullback_of_isMonoPullbackSquare
    {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X} (hL : IsLeftExact L)
    {U V W : (presheaves A) _⦋0⦌} {f : (presheaves A).Edge V W} {m : (presheaves A).Edge U W}
    (hm : IsMonomorphism m)
    {F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (presheaves A)}
    (hF : IsMonoPullbackSquare F f m)
    (hU : IsTruncatedObject ((n : ℤ) - 1) U) (hV : IsTruncatedObject ((n : ℤ) - 1) V)
    (hW : IsTruncatedObject ((n : ℤ) - 1) W)
    (hIso : IsIso (homMk ((liftTruncEdge m hU hW).map L))) :
    IsIso (homMk ((liftTruncEdge (pullbackEdge hF)
      (isTruncatedObject_source_of_isMonomorphism (pullbackEdge hF)
        (isMonomorphism_pullbackEdge hF hm) hV) hV).map L)) := by
  have := hL.2.1
  let P := presheaves A
  let Pk := (truncatedObjects ((n : ℤ) - 1) P : SSet.{u + 1})
  let ι := (truncatedObjects ((n : ℤ) - 1) P).ι
  have hU' : IsTruncatedObject ((n : ℤ) - 1) ((arrowEndpoint P 0).app _ (pullbackVertex F)) :=
    isTruncatedObject_source_of_isMonomorphism (pullbackEdge hF)
      (isMonomorphism_pullbackEdge hF hm) hV
  have hLimF : IsLimitDiagram (arrowCoherentSquare F) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF.1
  have hRange : Subcomplex.range (uncurry F) ≤ truncatedObjects ((n : ℤ) - 1) P := by
    refine range_le_fullSubcategory_of_vertices _ (uncurry F) fun v ↦ ?_
    obtain ⟨v₁, v₂⟩ := v
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
    have hev : (uncurry F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j, stdSimplex.obj₀Equiv.symm i) =
        (arrowEndpoint P j).app (op ⦋0⦌) (F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
      have h1 := LeanFormalizations.Quasicategories.curry_arrowEndpoint j (uncurry F)
      rw [curry_uncurry] at h1
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm i)
      exact h2.symm
    rw [hev]
    fin_cases i <;> fin_cases j
    · rw [app_obj₀Equiv_symm]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) = pullbackVertex F :=
        SSet.stdSimplex.yonedaEquiv_δ_comp _ _
      rw [h]; exact hU'
    · rw [app_obj₀Equiv_symm]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte]
      have h : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F) = pullbackVertex F :=
        SSet.stdSimplex.yonedaEquiv_δ_comp _ _
      rw [h, pullbackVertex_target hF]; exact hV
    · rw [app_obj₀Equiv_symm]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      have h : (arrowEndpoint P 0).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = U := by
        have h1 := evaluatedEdge_target_edge hF
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
        exact src_eq_of_edge_eq h1
      rw [h]; exact hU
    · rw [app_obj₀Equiv_symm]
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      have h : (arrowEndpoint P 1).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = W := by
        have h1 := evaluatedEdge_target_edge hF
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
        exact tgt_eq_of_edge_eq h1
      rw [h]; exact hW
  let Fk : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Pk :=
    curry (Subcomplex.lift (uncurry F) hRange)
  have hFkι : Fk ≫ (ihom (Δ[1] : SSet.{u + 1})).map ι = F := by
    rw [← curry_uncurry (Fk ≫ (ihom (Δ[1] : SSet.{u + 1})).map ι),
      ← curry_uncurry F]
    congr 1
    rw [uncurry_natural_right, uncurry_curry, Subcomplex.lift_ι]
  have hLimFk : IsLimitDiagram (arrowCoherentSquare Fk) := by
    refine IsLimitDiagram.isLimitDiagram_truncatedObjects ?_
    rw [← arrowCoherentSquare_postcomp_map ι Fk, hFkι]
    exact hLimF
  have hLimFL : IsLimitDiagram (arrowCoherentSquare (Fk ≫ (ihom (Δ[1] : SSet.{u + 1})).map L)) := by
    rw [arrowCoherentSquare_postcomp_map]
    exact hL.isLimitDiagram_postcomp (inferInstance : (Λ[2, 2] : SSet.{u + 1}).Finite) hLimFk
  have hSideEdge (i : Fin 2) :
      arrowVertexEquiv Pk (SSet.yonedaEquiv (stdSimplex.δ i ≫ Fk)) ≫ ι =
        arrowVertexEquiv P (SSet.yonedaEquiv (stdSimplex.δ i ≫ F)) := by
    rw [← hFkι, ← Category.assoc,
      SSet.yonedaEquiv_comp (stdSimplex.δ i ≫ Fk) ((ihom (Δ[1] : SSet.{u + 1})).map ι),
      arrowVertexEquiv_map]
  have hRight : arrowVertexEquiv Pk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ Fk)) =
      SSet.yonedaEquiv.symm (liftTruncEdge m hU hW).edge := by
    apply (cancel_mono ι).1
    rw [hSideEdge 0, hF.2.2, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (congrArg Edge.edge (liftTruncEdge_map_ι m hU hW)).symm
  have hLeft : arrowVertexEquiv Pk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ Fk)) =
      SSet.yonedaEquiv.symm (liftTruncEdge (pullbackEdge hF) hU' hV).edge := by
    apply (cancel_mono ι).1
    rw [hSideEdge 1, SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv.symm
      (congrArg Edge.edge (liftTruncEdge_map_ι (pullbackEdge hF) hU' hV)).symm)
    rw [pullbackEdge_edge, Equiv.symm_apply_apply]
  have hMapSide (i : Fin 2) :
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ i ≫
        Fk ≫ (ihom (Δ[1] : SSet.{u + 1})).map L)) =
        arrowVertexEquiv Pk (SSet.yonedaEquiv (stdSimplex.δ i ≫ Fk)) ≫ L := by
    rw [← Category.assoc,
      SSet.yonedaEquiv_comp (stdSimplex.δ i ≫ Fk) ((ihom (Δ[1] : SSet.{u + 1})).map L),
      arrowVertexEquiv_map]
  have hMem1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
      Fk ≫ (ihom (Δ[1] : SSet.{u + 1})).map L)) ∈ truncatedArrows X 0 := by
    rw [mem_truncatedArrows_zero_iff, hMapSide 0, hRight, SSet.yonedaEquiv_symm_comp]
    refine isIso_homMk_of_edge_eq ((liftTruncEdge m hU hW).map L) _ ?_ hIso
    exact (Equiv.apply_symm_apply _ _).symm
  have hMem0 := isPullbackStableArrowClass_truncatedArrows X 0
    (Fk ≫ (ihom (Δ[1] : SSet.{u + 1})).map L) hLimFL hMem1
  rw [mem_truncatedArrows_zero_iff, hMapSide 1, hLeft, SSet.yonedaEquiv_symm_comp] at hMem0
  exact isIso_homMk_of_edge_eq _ ((liftTruncEdge (pullbackEdge hF) hU' hV).map L)
    (Equiv.apply_symm_apply _ _) hMem0

set_option maxHeartbeats 800000 in
/-- **The Grothendieck topology on `hA` induced by a left exact localization `L : 𝒫_{≤n-1}(A) ⟶ X`.**
A sieve `S` on `a` is covering iff a (equivalently every) monomorphism `m : U ⟶ j(a)` in `𝒫(A)`
corresponding to `S` is inverted by `L`. -/
private def inducedHomotopyTopology (hAn : IsNCategory n A)
    {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X}
    {R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    (hXfin : AdmitsFiniteColimits X.op) :
    CategoryTheory.GrothendieckTopology A.HomotopyCategory where
  sieves c := Set.ofPred fun S : Sieve c ↦
    ∃ (U : (presheaves A) _⦋0⦌)
      (m : (presheaves A).Edge U (printedYonedaVertex (HomotopyCategory.objEquiv c)))
      (hm : IsMonomorphism m),
      (∀ (d : A _⦋0⦌) (e : A.Edge d (HomotopyCategory.objEquiv c)),
        S.arrows (homMk e ≫ eqToHom (HomotopyCategory.objEquiv.symm_apply_apply c)) ↔
          ∃ k, k ≫ homMk m = homMk (SieveSubobjects.yonedaEdge e)) ∧
      IsIso (homMk ((liftTruncEdge m
        (isTruncatedObject_source_of_isMonomorphism m hm
          (isTruncatedObject_printedYonedaVertex_of_isNCategory hAn _))
        (isTruncatedObject_printedYonedaVertex_of_isNCategory hAn _)).map L))
  top_mem' c := by
    let a := HomotopyCategory.objEquiv c
    have ha : IsTruncatedObject ((n : ℤ) - 1) (printedYonedaVertex a) :=
      isTruncatedObject_printedYonedaVertex_of_isNCategory hAn a
    refine ⟨printedYonedaVertex a, Edge.id _, isMonomorphism_of_isIso _ (by
      rw [HomotopyCategory.homMk_id]; infer_instance), fun d e ↦ ⟨fun _ ↦ ⟨homMk _, by
        rw [HomotopyCategory.homMk_id, Category.comp_id]⟩, fun _ ↦ trivial⟩, ?_⟩
    have hId : liftTruncEdge (Edge.id (printedYonedaVertex a)) ha ha = Edge.id _ := by
      apply Edge.ext
      apply Subtype.ext
      exact congrArg Edge.edge (liftTruncEdge_map_ι (Edge.id (printedYonedaVertex a)) ha ha)
    rw [hId, Edge.map_id]
    let x₀ : X _⦋0⦌ := L.app (op ⦋0⦌)
      ⟨printedYonedaVertex a, (mem_fullSubcategory_obj_zero _ _).2 ha⟩
    change IsIso (homMk (Edge.id x₀))
    rw [HomotopyCategory.homMk_id]
    infer_instance
  pullback_stable' c d S f hS := by
    obtain ⟨U, m, hm, hCor, hIso⟩ := hS
    let a := HomotopyCategory.objEquiv c
    let b := HomotopyCategory.objEquiv d
    have hc : HomotopyCategory.mk a = c := HomotopyCategory.objEquiv.symm_apply_apply c
    have hd : HomotopyCategory.mk b = d := HomotopyCategory.objEquiv.symm_apply_apply d
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (eqToHom hd ≫ f ≫ eqToHom hc.symm)
    have hp : IsCartesianFibration (arrowEndpoint (presheaves A) 1) :=
      (isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves A))).connectivityAmbient.isCartesianFibration
    obtain ⟨F, hF⟩ := exists_isMonoPullbackSquare hp (SieveSubobjects.yonedaEdge e) m
    have hm' : IsMonomorphism (pullbackEdge hF) := isMonomorphism_pullbackEdge hF hm
    refine ⟨_, pullbackEdge hF, hm', fun d' g ↦ ?_, ?_⟩
    · have hgf : homMk g ≫ eqToHom hd ≫ f = homMk (g.comp e) ≫ eqToHom hc := by
        rw [← Category.assoc, ← HomotopyCategory.homMk_comp_homMk (g.compStruct e), he]
        simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      change S.arrows ((homMk g ≫ eqToHom hd) ≫ f) ↔ _
      rw [Category.assoc, hgf, hCor d' (g.comp e)]
      have hcomp : homMk (SieveSubobjects.yonedaEdge (g.comp e)) =
          homMk (SieveSubobjects.yonedaEdge g) ≫ homMk (SieveSubobjects.yonedaEdge e) :=
        ((SieveSubobjects.homMk_yonedaEdge_comp_iff g e (g.comp e)).2
          (HomotopyCategory.homMk_comp_homMk (g.compStruct e))).symm
      rw [hcomp]
      constructor
      · rintro ⟨k, hk⟩
        exact exists_lift_of_isPullbackSquare hF _ k hk
      · rintro ⟨k, hk⟩
        exact ⟨k ≫ homMk (pullbackSourceEdge hF), by
          rw [Category.assoc, pullback_square hF, ← Category.assoc, hk]⟩
    · exact isIso_map_pullback_of_isMonoPullbackSquare hL hm hF _ _ _ hIso
  transitive' c S hS T hT := by
    let P := presheaves A
    let Pk := (truncatedObjects ((n : ℤ) - 1) P : SSet.{u + 1})
    let ι := (truncatedObjects ((n : ℤ) - 1) P).ι
    let a := HomotopyCategory.objEquiv c
    have hc : HomotopyCategory.mk a = c := HomotopyCategory.objEquiv.symm_apply_apply c
    have ha : IsTruncatedObject ((n : ℤ) - 1) (printedYonedaVertex a) :=
      isTruncatedObject_printedYonedaVertex_of_isNCategory hAn a
    obtain ⟨U, u, hu, hCorU, hIsoU⟩ := hS
    have hU : IsTruncatedObject ((n : ℤ) - 1) U :=
      isTruncatedObject_source_of_isMonomorphism u hu ha
    let T₀ : Sieve (HomotopyCategory.mk a) :=
      { arrows := fun {y} g ↦ T.arrows (g ≫ eqToHom hc)
        downward_closed := fun {y z} g hg h ↦ by
          simpa only [Category.assoc] using T.downward_closed hg h }
    obtain ⟨V, v, hv, hCorV⟩ := SieveSubobjects.exists_isMonomorphism_forall_iff T₀
    have hV : IsTruncatedObject ((n : ℤ) - 1) V :=
      isTruncatedObject_source_of_isMonomorphism v hv ha
    refine ⟨V, v, hv, hCorV, ?_⟩
    -- Pull `v : V ⟶ j(a)` back along `u : U ⟶ j(a)` to get `w : W ⟶ U`.
    have hPtop : IsInfinityTopos.{u, u + 1} P := isInfinityTopos_of_iso_presheaves (Iso.refl P)
    have hp : IsCartesianFibration (arrowEndpoint P 1) := hPtop.connectivityAmbient.isCartesianFibration
    obtain ⟨F, hF⟩ := exists_isMonoPullbackSquare hp u v
    let W := (arrowEndpoint P 0).app _ (pullbackVertex F)
    let w : P.Edge W U := pullbackEdge hF
    have hw : IsMonomorphism w := isMonomorphism_pullbackEdge hF hv
    have hW : IsTruncatedObject ((n : ℤ) - 1) W := isTruncatedObject_source_of_isMonomorphism w hw hU
    -- Show `L(w)` is an equivalence by pulling `w` back along the Yoneda density cone of `U`.
    obtain ⟨τA, hτA⟩ := hPtop.isReflectiveSubcategory_truncated (n := (n : ℤ) - 1) (by omega)
    have hιτ : AreHomotopic (ι ≫ τA) (𝟙 Pk) :=
      hτA.areHomotopic_counit (isFullyFaithful_fullSubcategory_ι _)
    have hAdjAll : IsQuasicategoryLeftAdjoint (τA ≫ L) (R ≫ ι) :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hτA hAdj
    have hIso_iff_τL {Y Z : P _⦋0⦌} (e : P.Edge Y Z)
        (hY : IsTruncatedObject ((n : ℤ) - 1) Y) (hZ : IsTruncatedObject ((n : ℤ) - 1) Z) :
        IsIso (homMk (e.map (τA ≫ L))) ↔ IsIso (homMk ((liftTruncEdge e hY hZ).map L)) := by
      have hcomm : AreHomotopic (ι ≫ τA ≫ L) L := by
        have h := hιτ.comp_right L
        dsimp only [Pk] at h
        rw [Category.assoc, Category.id_comp] at h
        exact h
      have h1 : (liftTruncEdge e hY hZ).map (ι ≫ τA ≫ L) = e.map (τA ≫ L) := by
        apply Edge.ext
        exact congrArg ((τA ≫ L).app (op ⦋1⦌)) (congrArg Edge.edge (liftTruncEdge_map_ι e hY hZ))
      rw [← h1]
      exact isIso_homMk_map_iff_of_areHomotopic hcomm (liftTruncEdge e hY hZ)
    have hIsoW : IsIso (homMk ((liftTruncEdge w hW hU).map L)) := by
      rw [← hIso_iff_τL w hW hU]
      let K := printedYonedaDensityIndex A U
      have : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A U
      let t : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ P := printedYonedaDensityCone A U
      have ht : IsColimitDiagram t := isColimitDiagram_printedYonedaDensityCone A U
      have hta : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ t = SSet.const U :=
        printedYonedaDensityCone_apex A U
      let vw := (arrowVertexEquiv P).symm (SSet.yonedaEquiv.symm w.edge)
      obtain ⟨β, hβ, hβt, hβa, hβs⟩ := exists_isCartesianTransformation_isColimitDiagram
        (SiteSheaves.presheaves_universal K) (fun d ↦ SiteSheaves.presheaves_exists_colimit d) ht
        (SSet.const vw) (by
          rw [arrowEndpoint_of_point, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
            edgeEndpointPoint_one, SSet.Edge.δ_zero_yonedaEquiv_symm, hta,
            SSet.yonedaEquiv_symm_zero])
      have hIsoApex := isIso_apex_of_isColimitDiagram (β ≫ (ihom (Δ[1] : SSet.{u + 1})).map (τA ≫ L))
        (by
          rw [Category.assoc, show (ihom (Δ[1] : SSet.{u + 1})).map (τA ≫ L) ≫ arrowEndpoint X 0 =
            arrowEndpoint P 0 ≫ (τA ≫ L) from rfl, ← Category.assoc]
          exact hAdjAll.isColimitDiagram_comp _ hβs)
        (by
          rw [Category.assoc, show (ihom (Δ[1] : SSet.{u + 1})).map (τA ≫ L) ≫ arrowEndpoint X 1 =
            arrowEndpoint P 1 ≫ (τA ≫ L) from rfl, ← Category.assoc, hβt]
          exact hAdjAll.isColimitDiagram_comp _ ht)
        (fun x ↦ ?_)
      · refine isIso_homMk_of_edge_eq _ (w.map (τA ≫ L)) ?_ hIsoApex
        change ((τA ≫ L).app (op ⦋1⦌)) (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ β))).edge = _
        congr 1
        rw [hβa, SSet.yonedaEquiv_const, arrowVertexEdge_edge_eq, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        rfl
      · -- At each base vertex `x : K₀`, the component of `β` is a pullback of `w` along `j(a_x) ⟶ U`.
        have hG : IsMonoPullbackSquare (joinConeLegMap x ≫ β)
            ((joinConeLeg t x).ofEq rfl
              ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _))) w := by
          refine ⟨(isCartesianTransformation_iff_cartesianEdges β).1 hβ _, ?_, ?_⟩
          · rw [Category.assoc, hβt]
            exact (yonedaEquiv_symm_joinConeLeg_edge t x).symm
          · rw [← Category.assoc, CechTruncation.δ_zero_comp_joinEdge, hβa, SSet.yonedaEquiv_const,
              Equiv.apply_symm_apply]
        have hx : (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ t).app (op ⦋0⦌) x =
            printedYonedaVertex (printedYonedaDensityVertex x) :=
          (congrArg (fun m ↦ (ConcreteCategory.hom (m.app (op ⦋0⦌))) x)
            (printedYonedaDensityCone_diagram A U)).trans rfl
        let ax := printedYonedaDensityVertex x
        let leg : P.Edge (printedYonedaVertex ax) U :=
          ((joinConeLeg t x).ofEq rfl ((congrArg SSet.yonedaEquiv hta).trans
            (SSet.yonedaEquiv_const _))).ofEq hx rfl
        obtain ⟨ex, hex⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq (homMk (leg.comp u))
        have hex_mem : S.arrows (homMk ex ≫ eqToHom hc) := (hCorU ax ex).2 ⟨homMk leg, by
          rw [hex, HomotopyCategory.homMk_comp_homMk (leg.compStruct u)]⟩
        have hRcov := hT hex_mem
        obtain ⟨Vx, mx, hmx, hCorMx, hIsoMx⟩ := hRcov
        let pbEdge : P.Edge _ (printedYonedaVertex ax) := (pullbackEdge hG).ofEq rfl hx
        have hpbMono : IsMonomorphism pbEdge :=
          (isMonomorphism_congr (e := pullbackEdge hG) (e' := pbEdge) rfl).1
            (isMonomorphism_pullbackEdge hG hw)
        -- Compare `pbEdge` with `mx` over `j(ax)` via `SieveSubobjects.exists_iso_of_forall_iff`.
        have hSame : ∀ (d : A _⦋0⦌) (g : HomotopyCategory.mk (printedYonedaVertex d) ⟶
            HomotopyCategory.mk (printedYonedaVertex ax)),
            (∃ k, k ≫ homMk pbEdge = g) ↔ ∃ k, k ≫ homMk mx = g := by
          intro d g
          obtain ⟨ge, rfl⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq g
          rw [← hCorMx d ge]
          change _ ↔ T.arrows ((homMk ge ≫ eqToHom rfl) ≫ homMk ex ≫ eqToHom hc)
          rw [eqToHom_refl, Category.comp_id, ← Category.assoc,
            HomotopyCategory.homMk_comp_homMk (ge.compStruct ex)]
          change _ ↔ T₀.arrows (homMk (ge.comp ex))
          rw [hCorV d (ge.comp ex)]
          have hge_comp : homMk (SieveSubobjects.yonedaEdge (ge.comp ex)) =
              homMk (SieveSubobjects.yonedaEdge ge) ≫ homMk (SieveSubobjects.yonedaEdge ex) :=
            ((SieveSubobjects.homMk_yonedaEdge_comp_iff ge ex (ge.comp ex)).2
              (HomotopyCategory.homMk_comp_homMk (ge.compStruct ex))).symm
          rw [hge_comp, hex, ← HomotopyCategory.homMk_comp_homMk (leg.compStruct u)]
          have hleg : eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
              homMk ((joinConeLeg t x).ofEq rfl
                ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _))) = homMk leg := by
            simpa only [eqToHom_refl, Category.comp_id] using
              (homMk_reindex (e := leg)
                (e' := (joinConeLeg t x).ofEq rfl
                  ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _)))
                hx.symm rfl rfl).symm
          constructor
          · rintro ⟨k, hk⟩
            have hk' : k ≫ homMk (pullbackEdge hG) =
                homMk (SieveSubobjects.yonedaEdge ge) ≫ eqToHom (congrArg HomotopyCategory.mk hx.symm) := by
              have h := homMk_ofEq (pullbackEdge hG) hx
              have h1 : (k ≫ homMk (pullbackEdge hG)) ≫ eqToHom (congrArg HomotopyCategory.mk hx) =
                  homMk (SieveSubobjects.yonedaEdge ge) := by
                rw [Category.assoc, ← h]; exact hk
              calc
                k ≫ homMk (pullbackEdge hG)
                  = (k ≫ homMk (pullbackEdge hG)) ≫
                      (eqToHom (congrArg HomotopyCategory.mk hx) ≫
                        eqToHom (congrArg HomotopyCategory.mk hx.symm)) := by
                    simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
                _ = ((k ≫ homMk (pullbackEdge hG)) ≫
                      eqToHom (congrArg HomotopyCategory.mk hx)) ≫
                      eqToHom (congrArg HomotopyCategory.mk hx.symm) := by
                    simp only [Category.assoc]
                _ = homMk (SieveSubobjects.yonedaEdge ge) ≫
                      eqToHom (congrArg HomotopyCategory.mk hx.symm) := by
                    rw [h1]
            refine ⟨k ≫ homMk (pullbackSourceEdge hG) ≫ homMk (pullbackSourceEdge hF), ?_⟩
            calc
              (k ≫ homMk (pullbackSourceEdge hG) ≫ homMk (pullbackSourceEdge hF)) ≫ homMk v
                = k ≫ homMk (pullbackSourceEdge hG) ≫ (homMk (pullbackSourceEdge hF) ≫ homMk v) := by
                  simp only [Category.assoc]
              _ = k ≫ (homMk (pullbackSourceEdge hG) ≫ homMk w) ≫ homMk u := by
                  rw [pullback_square hF]; simp only [Category.assoc]; rfl
              _ = (k ≫ homMk (pullbackEdge hG)) ≫
                    homMk ((joinConeLeg t x).ofEq rfl
                      ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _))) ≫
                    homMk u := by
                  rw [pullback_square hG]; simp only [Category.assoc]
              _ = homMk (SieveSubobjects.yonedaEdge ge) ≫
                    (eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
                      homMk ((joinConeLeg t x).ofEq rfl
                        ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _)))) ≫
                    homMk u := by
                  rw [hk']; simp only [Category.assoc]
              _ = homMk (SieveSubobjects.yonedaEdge ge) ≫ homMk leg ≫ homMk u := by
                  rw [hleg]
          · rintro ⟨k, hk⟩
            rw [← Category.assoc] at hk
            obtain ⟨k₁, hk₁⟩ := exists_lift_of_isPullbackSquare hF _ k hk
            have hk₁' : k₁ ≫ homMk w =
                (homMk (SieveSubobjects.yonedaEdge ge) ≫
                  eqToHom (congrArg HomotopyCategory.mk hx.symm)) ≫
                  homMk ((joinConeLeg t x).ofEq rfl
                    ((congrArg SSet.yonedaEquiv hta).trans (SSet.yonedaEquiv_const _))) := by
              rw [Category.assoc, hleg]; exact hk₁
            obtain ⟨k₂, hk₂⟩ := exists_lift_of_isPullbackSquare hG _ k₁ hk₁'
            refine ⟨k₂, ?_⟩
            have h := homMk_ofEq (pullbackEdge hG) hx
            change k₂ ≫ homMk ((pullbackEdge hG).ofEq rfl hx) = _
            rw [h, ← Category.assoc, hk₂, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
        obtain ⟨φ, hφ⟩ := SieveSubobjects.exists_iso_of_forall_iff hpbMono hmx hSame
        have hax := isTruncatedObject_printedYonedaVertex_of_isNCategory hAn ax
        have hIsoPb : IsIso (homMk ((liftTruncEdge pbEdge
            (isTruncatedObject_source_of_isMonomorphism pbEdge hpbMono hax) hax).map L)) :=
          (isIso_map_of_iso_over _ _ hax φ hφ).2 hIsoMx
        have hIsoPb' : IsIso (homMk (pbEdge.map (τA ≫ L))) :=
          (hIso_iff_τL pbEdge _ hax).2 hIsoPb
        refine isIso_homMk_of_edge_eq (pbEdge.map (τA ≫ L)) _ ?_ hIsoPb'
        change ((τA ≫ L).app (op ⦋1⦌)) (pullbackEdge hG).edge =
          ((τA ≫ L).app (op ⦋1⦌)) (arrowVertexEdge ((simplicialJoinInl K Δ[0] ≫ β).app (op ⦋0⦌) x)).edge
        congr 1
        rw [pullbackEdge_edge, arrowVertexEdge_edge_eq]
        congr 1
        rw [← Category.assoc, CechTruncation.δ_one_comp_joinEdge, Category.assoc,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    -- Now `L(v)` is a monomorphism in `X` with a section (since `w ≫ u = v' ≫ v`), hence an iso!
    have hLv_mono : IsMonomorphism ((liftTruncEdge v hV ha).map L) :=
      hL.isTruncatedMorphism_map
        (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
          (admitsFiniteColimits_op_truncatedObjects (admitsFiniteColimits_op_functorSpaces _) _) K p)
        (-1) (liftTruncEdge v hV ha)
        ((isMonomorphism_iff_isCartesianEdge_minSquare
          (isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op
            (admitsFiniteColimits_op_truncatedObjects
              (admitsFiniteColimits_op_functorSpaces _) _)) _).2 (by
          rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
          refine IsLimitDiagram.isLimitDiagram_truncatedObjects ?_
          have hsq : arrowCoherentSquare (minSquare (SSet.yonedaEquiv.symm
              (liftTruncEdge v hV ha).edge)) ≫ ι =
              arrowCoherentSquare (minSquare (SSet.yonedaEquiv.symm v.edge)) := by
            rw [← arrowCoherentSquare_postcomp_map]
            congr 1
          exact hsq.symm ▸ (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
            ((isMonomorphism_iff_isCartesianEdge_minSquare hp v).1 hv)))
    have hsq_Pk : homMk (liftTruncEdge (pullbackSourceEdge hF) hW hV) ≫
        homMk (liftTruncEdge v hV ha) =
        homMk (liftTruncEdge w hW hU) ≫ homMk (liftTruncEdge u hU ha) := by
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι
        (truncatedObjectProperty ((n : ℤ) - 1) (presheaves A))).ordinary
      apply ff.map_injective
      change homMk ((liftTruncEdge (pullbackSourceEdge hF) hW hV).map
          (truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι) ≫
        homMk ((liftTruncEdge v hV ha).map
          (truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι) =
        homMk ((liftTruncEdge w hW hU).map
          (truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι) ≫
        homMk ((liftTruncEdge u hU ha).map
          (truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι)
      rw [liftTruncEdge_map_ι, liftTruncEdge_map_ι, liftTruncEdge_map_ι, liftTruncEdge_map_ι]
      exact pullback_square hF
    have hsq_X := congrArg (mapHomotopyCategory L).map hsq_Pk
    simp only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] at hsq_X
    have : IsIso (homMk ((liftTruncEdge w hW hU).map L) ≫ homMk ((liftTruncEdge u hU ha).map L)) :=
      inferInstance
    have hSec : inv (homMk ((liftTruncEdge w hW hU).map L) ≫ homMk ((liftTruncEdge u hU ha).map L)) ≫
        homMk ((liftTruncEdge (pullbackSourceEdge hF) hW hV).map L) ≫
        homMk ((liftTruncEdge v hV ha).map L) = 𝟙 _ := by
      rw [hsq_X, IsIso.inv_hom_id]
    have hcartX : IsCartesianFibration (arrowEndpoint X 1) :=
      isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hXfin
    exact InfinityMonoOver.isIso_of_id_le hcartX ⟨_, (liftTruncEdge v hV ha).map L, hLv_mono⟩
      ⟨inv (homMk ((liftTruncEdge w hW hU).map L) ≫ homMk ((liftTruncEdge u hU ha).map L)) ≫
        homMk ((liftTruncEdge (pullbackSourceEdge hF) hW hV).map L), by
        change (inv (homMk ((liftTruncEdge w hW hU).map L) ≫ homMk ((liftTruncEdge u hU ha).map L)) ≫
          homMk ((liftTruncEdge (pullbackSourceEdge hF) hW hV).map L)) ≫
          homMk ((liftTruncEdge v hV ha).map L) = homMk (Edge.id _)
        rw [Category.assoc, HomotopyCategory.homMk_id]
        exact hSec⟩

/-- **HTT Proposition 6.4.1.6 / Remark 6.4.1.7 comparison.** If `A` is a small `n`-category and
`L : 𝒫_{≤n-1}(A) ⟶ X` is a left exact localization (with fully faithful right adjoint `R`), then
`X` is categorically equivalent to `Shv_{≤n-1}(A, J)` for the induced Grothendieck topology `J`. -/
private theorem exists_siteSheafEquivalence_of_nCategory_localization
    (hAn : IsNCategory n A)
    {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X}
    {R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hXfin : AdmitsFiniteColimits X.op) :
    ∃ (J : InfinityGrothendieckTopology A) (e : X ⟶ truncatedSiteSheaves n J),
      categoricalEquivalences e := by
  let P := presheaves A
  let Pk := (truncatedObjects ((n : ℤ) - 1) P : SSet.{u + 1})
  let ιk := (truncatedObjects ((n : ℤ) - 1) P).ι
  let J : InfinityGrothendieckTopology A :=
    (infinityGrothendieckTopologyEquivHomotopy A).symm (inducedHomotopyTopology hAn hAdj hL hXfin)
  -- Obtain the sheafification localization `Linf : P ⟶ Shv(A, J)` and restrict to `(n - 1)`-truncated objects.
  obtain ⟨Linf, hacc', -⟩ := exists_topologicalLocalization_sheavesOnSite J
  have : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOnSite J).quasicategory_ambient
  have hPfin : AdmitsFiniteColimits P.op := admitsFiniteColimits_op_functorSpaces _
  have hPkfin : AdmitsFiniteColimits Pk.op := admitsFiniteColimits_op_truncatedObjects hPfin _
  have hShvFin : AdmitsFiniteColimits (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).op :=
    SiteSheaves.admitsFiniteColimits_op_sheavesOnSite J
  obtain ⟨hL'tr, hR'tr, hAdj', hι'ff, hL'lex⟩ :=
    hacc'.adjunction.restrict_truncatedObjects (isFullyFaithful_fullSubcategory_ι _)
      hacc'.leftExact hPfin hShvFin ((n : ℤ) - 1)
  let L' : Pk ⟶ truncatedSiteSheaves n J := truncatedObjectsMap Linf ((n : ℤ) - 1) hL'tr
  let ι' : truncatedSiteSheaves n J ⟶ Pk :=
    truncatedObjectsMap (SiteSheaves.sheavesOnSite J).ι ((n : ℤ) - 1) hR'tr
  have hι'_comp : ι' ≫ ιk = (truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J :
      SSet.{u + 1})).ι ≫ (SiteSheaves.sheavesOnSite J).ι :=
    truncatedObjectsMap_ι _ _ _
  have hι'lex : IsLeftExact ι' :=
    (SiteSheaves.isLeftExact_sheavesOnSite_ι J).restrict_truncatedObjects hShvFin _ hR'tr
  -- Every object `R(x)` is a sheaf for `J`.
  have hR_sheaf : ∀ x : X _⦋0⦌,
      (R.app (op ⦋0⦌) x).val ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌) := by
    intro x
    rw [SiteSheaves.mem_sheavesOnSite_iff]
    rintro w ⟨hm, a, S, hS, hCor⟩
    have ha : IsTruncatedObject ((n : ℤ) - 1) (printedYonedaVertex a) :=
      isTruncatedObject_printedYonedaVertex_of_isNCategory hAn a
    let w' : P.Edge (edgeVertex w 0) (printedYonedaVertex a) := (edgeOfMap w).ofEq rfl hCor.1
    have hw'm : IsMonomorphism w' :=
      (isMonomorphism_congr (e := edgeOfMap w) (e' := w') rfl).1 hm
    have hU : IsTruncatedObject ((n : ℤ) - 1) (edgeVertex w 0) :=
      isTruncatedObject_source_of_isMonomorphism w' hw'm ha
    let S₀ : Sieve (HomotopyCategory.mk a) := (sieveEquivObjectSieve a).symm S
    have hS₀ : S₀ ∈ inducedHomotopyTopology hAn hAdj hL hXfin (HomotopyCategory.mk a) := by
      have : S₀ ∈ infinityGrothendieckTopologyEquivHomotopy A J (HomotopyCategory.mk a) := by
        change sieveEquivObjectSieve a S₀ ∈ J.sieves a
        simpa [S₀] using hS
      simpa [J] using this
    obtain ⟨U₀, m₀, hm₀, hCor₀, hIso₀⟩ := (show S₀ ∈ Set.ofPred _ from hS₀)
    have hCorW : SiteSheaves.CorrespondsToSieve (sieveEquivObjectSieve a S₀)
        (SSet.yonedaEquiv.symm w'.edge) := by
      have h1 : sieveEquivObjectSieve a S₀ = S := by simp [S₀]
      have h2 : SSet.yonedaEquiv.symm w'.edge = w := Equiv.symm_apply_apply _ _
      rwa [h1, h2]
    have hSame : ∀ (d : A _⦋0⦌) (g : HomotopyCategory.mk (printedYonedaVertex d) ⟶
        HomotopyCategory.mk (printedYonedaVertex a)),
        (∃ k, k ≫ homMk w' = g) ↔ ∃ k, k ≫ homMk m₀ = g := by
      intro d g
      obtain ⟨e, rfl⟩ := SieveSubobjects.exists_homMk_yonedaEdge_eq g
      rw [← (SieveSubobjects.correspondsToSieve_iff S₀ w').1 hCorW d e]
      simpa only [eqToHom_refl, Category.comp_id] using hCor₀ d e
    obtain ⟨φ, hφ⟩ := SieveSubobjects.exists_iso_of_forall_iff hw'm hm₀ hSame
    have hIsoW : IsIso (homMk ((liftTruncEdge w' hU ha).map L)) :=
      (isIso_map_of_iso_over hU _ ha φ hφ).2 hIso₀
    have hPre := (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj
      (liftTruncEdge w' hU ha)).1 hIsoW x
    -- Transfer `IsIso (eHomWhiskerRight ...)` along the fully faithful inclusion `ιk`.
    have hSeesPk : Sees (R.app (op ⦋0⦌) x) (SSet.yonedaEquiv.symm (liftTruncEdge w' hU ha).edge) :=
      (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge _ _).1
        ((isIso_preHom_eEdge_iff (liftTruncEdge w' hU ha) (R.app (op ⦋0⦌) x)).1 hPre)
    have hSeesP : Sees (R.app (op ⦋0⦌) x).val w := by
      have hwEq : SSet.yonedaEquiv.symm (liftTruncEdge w' hU ha).edge ≫ ιk = w := by
        rw [SSet.yonedaEquiv_symm_comp]
        exact (congrArg SSet.yonedaEquiv.symm
          (congrArg Edge.edge (liftTruncEdge_map_ι w' hU ha))).trans (Equiv.symm_apply_apply _ _)
      rw [← hwEq]
      exact (sees_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _)
        (R.app (op ⦋0⦌) x) _).2 hSeesPk
    exact hSeesP
  -- Factor `R` through `ι' : truncatedSiteSheaves n J ⟶ Pk` as a fully faithful functor `R'`.
  have hR_range : Subcomplex.range (R ≫ ιk) ≤ SiteSheaves.sheavesOnSite J :=
    range_le_fullSubcategory_of_vertices _ (R ≫ ιk) fun x ↦
      (mem_fullSubcategory_obj_zero _ _).1 (hR_sheaf x)
  let R_shv : X ⟶ (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) := Subcomplex.lift (R ≫ ιk) hR_range
  have hR_shv_ι : R_shv ≫ (SiteSheaves.sheavesOnSite J).ι = R ≫ ιk := Subcomplex.lift_ι _ _
  have hR_shv_tr : Subcomplex.range R_shv ≤
      truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :=
    range_le_fullSubcategory_of_vertices _ R_shv fun x ↦
      IsTruncatedObject.of_fullSubcategory (isTruncatedObject_val (R.app (op ⦋0⦌) x))
  let R' : X ⟶ truncatedSiteSheaves n J := Subcomplex.lift R_shv hR_shv_tr
  have hR'ι' : R' ≫ ι' = R := by
    apply (cancel_mono ιk).1
    rw [Category.assoc, hι'_comp, ← Category.assoc, Subcomplex.lift_ι, hR_shv_ι]
  have hR'ff : SimplicialMap.IsFullyFaithful R' :=
    isFullyFaithful_of_comp_right hι'ff (hR'ι'.symm ▸ hR)
  -- Every arrow inverted by `L'` is also inverted by `L`.
  have hL_of_L' : ∀ {a b : Pk _⦋0⦌} (f : Pk.Edge a b),
      IsIso (homMk (f.map L')) → IsIso (homMk (f.map L)) := by
    intro a b f hf
    rw [LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj]
    intro x
    have h1 : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge f)
        (eVertex Pk (ι'.app (op ⦋0⦌) (R'.app (op ⦋0⦌) x)))) :=
      (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj' f).1 hf
        (R'.app (op ⦋0⦌) x)
    have h2 : ι'.app (op ⦋0⦌) (R'.app (op ⦋0⦌) x) = R.app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hR'ι' (op ⦋0⦌)) x
    rwa [h2] at h1
  -- Base case of `(*)` (k = -1): every monomorphism in `Pk` inverted by `L` is inverted by `L'`.
  have hBase : ∀ {a b : Pk _⦋0⦌} (f : Pk.Edge a b),
      IsMonomorphism f → IsIso (homMk (f.map L)) → IsIso (homMk (f.map L')) := by
    intro a b f hfm hIsoF
    have hfP : IsMonomorphism (f.map ιk) :=
      (isLeftExact_truncatedObjects_ι hPfin ((n : ℤ) - 1)).isTruncatedMorphism_map
        (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPkfin K p) (-1) f hfm
    have hLocSurj : SiteSheaves.IsLocallySurjective J (f.map ιk) := by
      intro c η
      have hp : IsCartesianFibration (arrowEndpoint P 1) :=
        (isInfinityTopos_of_iso_presheaves (Iso.refl P)).connectivityAmbient.isCartesianFibration
      obtain ⟨F, hF⟩ := exists_isMonoPullbackSquare hp η (f.map ιk)
      have hc : IsTruncatedObject ((n : ℤ) - 1) (printedYonedaVertex c) :=
        isTruncatedObject_printedYonedaVertex_of_isNCategory hAn c
      have hLiftEq : liftTruncEdge (f.map ιk) (isTruncatedObject_val a) (isTruncatedObject_val b) = f := by
        apply Edge.ext
        apply Subtype.ext
        exact congrArg Edge.edge
          (liftTruncEdge_map_ι (f.map ιk) (isTruncatedObject_val a) (isTruncatedObject_val b))
      have hIsoPb : IsIso (homMk ((liftTruncEdge (pullbackEdge hF)
          (isTruncatedObject_source_of_isMonomorphism (pullbackEdge hF)
            (isMonomorphism_pullbackEdge hF hfP) hc) hc).map L)) :=
        isIso_map_pullback_of_isMonoPullbackSquare hL hfP hF (isTruncatedObject_val a) hc
          (isTruncatedObject_val b) (hLiftEq.symm ▸ hIsoF)
      let S : Sieve (HomotopyCategory.mk c) :=
        { arrows := fun {y} g ↦ ∃ (e : A.Edge (HomotopyCategory.objEquiv y) c), homMk e = g ∧
            ∃ k, k ≫ homMk (pullbackEdge hF) = homMk (SieveSubobjects.yonedaEdge e)
          downward_closed := by
            rintro y z g ⟨e, rfl, k, hk⟩ h
            obtain ⟨h', rfl⟩ := exists_edge_of_homotopyCategory_hom h
            refine ⟨h'.comp e, (HomotopyCategory.homMk_comp_homMk (h'.compStruct e)).symm,
              homMk (SieveSubobjects.yonedaEdge h') ≫ k, ?_⟩
            rw [Category.assoc, hk, ← (SieveSubobjects.homMk_yonedaEdge_comp_iff h' e (h'.comp e)).2
              (HomotopyCategory.homMk_comp_homMk (h'.compStruct e))] }
      have hSCov : sieveEquivObjectSieve c S ∈ J.sieves c := by
        have hmem : S ∈ inducedHomotopyTopology hAn hAdj hL hXfin (HomotopyCategory.mk c) := by
          refine ⟨_, pullbackEdge hF, isMonomorphism_pullbackEdge hF hfP, fun d e ↦ ?_, hIsoPb⟩
          simp only [eqToHom_refl, Category.comp_id]
          constructor
          · rintro ⟨e', he', k, hk⟩
            exact ⟨k, hk.trans (SieveSubobjects.homMk_yonedaEdge_eq_of_homMk_eq he')⟩
          · rintro ⟨k, hk⟩
            exact ⟨e, rfl, k, hk⟩
        have : S ∈ infinityGrothendieckTopologyEquivHomotopy A J (HomotopyCategory.mk c) := by
          simpa [J] using hmem
        exact this
      refine ⟨S, hSCov, fun d g hg ↦ ?_⟩
      obtain ⟨e', he', k, hk⟩ := hg
      refine ⟨k ≫ homMk (pullbackSourceEdge hF), ?_⟩
      rw [Category.assoc, pullback_square hF, ← Category.assoc, hk,
        SieveSubobjects.homMk_yonedaEdge_eq_of_homMk_eq he']
      rfl
    have hLocEq := hLocSurj.isLocalEquivalence_of_isMonomorphism hfP
    -- Every object of `truncatedSiteSheaves n J` is a sheaf, hence sees `f` as an equivalence.
    rw [LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj']
    intro z
    have hz : (ι'.app (op ⦋0⦌) z).val ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌) := by
      have h : (ι'.app (op ⦋0⦌) z).val = z.val.val := by
        change (ι' ≫ ιk).app (op ⦋0⦌) z =
          ((truncatedObjects ((n : ℤ) - 1) (SiteSheaves.sheavesOnSite J : SSet.{u + 1})).ι ≫
            (SiteSheaves.sheavesOnSite J).ι).app (op ⦋0⦌) z
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hι'_comp (op ⦋0⦌)) z
      rw [h]; exact z.val.property
    have hSeesP : Sees (ι'.app (op ⦋0⦌) z).val (SSet.yonedaEquiv.symm (f.map ιk).edge) :=
      hLocEq _ ((SiteSheaves.mem_sheavesOnSite_iff J _).1 hz)
    have hSeesPk : Sees (ι'.app (op ⦋0⦌) z) (SSet.yonedaEquiv.symm f.edge) := by
      have hcomp : SSet.yonedaEquiv.symm f.edge ≫ ιk = SSet.yonedaEquiv.symm (f.map ιk).edge :=
        SSet.yonedaEquiv_symm_comp f.edge ιk
      exact (sees_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) _ _).1
        (hcomp.symm ▸ hSeesP)
    exact (isIso_preHom_eEdge_iff f (ι'.app (op ⦋0⦌) z)).2
      ((LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge _ _).2 hSeesPk)
  -- Induction on `m : ℕ` for `(*)` (HTT Proposition 6.4.1.6, p. 641).
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L' ι').1 hAdj'
  have hStar : ∀ (m : ℕ) {a b : Pk _⦋0⦌} (f : Pk.Edge a b),
      IsTruncatedMorphism ((m : ℤ) - 1) f → IsIso (homMk (f.map L)) → IsIso (homMk (f.map L')) := by
    intro m
    induction m with
    | zero =>
      intro a b f hf hIsoF
      exact hBase f (by unfold IsMonomorphism; simpa using hf) hIsoF
    | succ m ih =>
      intro a b f hf hIsoF
      have hm : (-1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) - 1 := by omega
      obtain ⟨vQ, hvQ⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPkfin _ (cospanDiag f)
      let : (simplicialOvercategory (cospanDiag f)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      obtain ⟨δe, h₀, h₁⟩ := hvQ.exists_hom (selfPullbackVertex f)
      let δ : Edge (selfPullbackVertex f) vQ := Edge.mk δe h₀ h₁
      let δ₀ := δ.map (simplicialOvercategoryProjection (cospanDiag f))
      have hδ_tr : IsTruncatedMorphism ((m : ℤ) - 1) δ₀ := by
        have h := (isTruncatedMorphism_iff_diagonal hm f hvQ δ).1 hf
        simpa [show ((m + 1 : ℕ) : ℤ) - 1 - 1 = (m : ℤ) - 1 by omega] using h
      have hLδ : IsIso (homMk (δ₀.map L)) := by
        have h1 : IsTruncatedMorphism (-1) (f.map L) :=
          ((isTruncatedMorphism_neg_two_iff_isIso (f.map L)).2 hIsoF).mono (by norm_num)
        have h2 := (hL.isTruncatedMorphism_map_iff_diagonal (le_refl (-1)) f hvQ δ).1 h1
        exact (isTruncatedMorphism_neg_two_iff_isIso (δ₀.map L)).1 (by simpa using h2)
      have hL'δ : IsIso (homMk (δ₀.map L')) := ih δ₀ hδ_tr hLδ
      have hL'f_mono : IsMonomorphism (f.map L') := by
        refine (hL'lex.isTruncatedMorphism_map_iff_diagonal (le_refl (-1)) f hvQ δ).2 ?_
        simpa using (isTruncatedMorphism_neg_two_iff_isIso (δ₀.map L')).2 hL'δ
      have hShvTkFin : AdmitsFiniteColimits (truncatedSiteSheaves n J).op :=
        admitsFiniteColimits_op_truncatedObjects hShvFin _
      have hg_mono : IsMonomorphism ((f.map L').map ι') :=
        hι'lex.isTruncatedMorphism_map
          (fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hShvTkFin K p)
          (-1) (f.map L') hL'f_mono
      -- Naturality of `η' : 𝟙 Pk ⟹ L' ≫ ι'` shows `L` inverts `(f.map L').map ι'`.
      have hηa : IsIso (homMk ((η'.component a).map L)) :=
        hL_of_L' (η'.component a) (unit_inverted_by_localization η' hη' hι'ff a)
      have hηb : IsIso (homMk ((η'.component b).map L)) :=
        hL_of_L' (η'.component b) (unit_inverted_by_localization η' hη' hι'ff b)
      have hnat : homMk (f.map L) ≫ homMk ((η'.component b).map L) =
          homMk ((η'.component a).map L) ≫ homMk (((f.map L').map ι').map L) := by
        have h := congrArg (mapHomotopyCategory L).map ((ordinaryUnit η').naturality (homMk f))
        simpa only [Functor.map_comp, Functor.comp_map, Functor.id_map,
          SSet.mapHomotopyCategory_map_homMk, ordinaryUnit_app] using h
      have hLg : IsIso (homMk (((f.map L').map ι').map L)) := by
        have : IsIso (homMk ((η'.component a).map L) ≫ homMk (((f.map L').map ι').map L)) :=
          hnat ▸ inferInstance
        exact IsIso.of_isIso_comp_left (homMk ((η'.component a).map L)) _
      have hL'g : IsIso (homMk (((f.map L').map ι').map L')) := hBase _ hg_mono hLg
      have hCounit : AreHomotopic (ι' ≫ L') (𝟙 (truncatedSiteSheaves n J)) :=
        hAdj'.areHomotopic_counit hι'ff
      have hL'g' : IsIso (homMk ((f.map L').map (ι' ≫ L'))) :=
        isIso_homMk_of_edge_eq (((f.map L').map ι').map L') _ rfl hL'g
      exact (isIso_homMk_map_iff_of_areHomotopic hCounit (f.map L')).1 hL'g'
  -- Conclude `R' : X ⟶ truncatedSiteSheaves n J` is essentially surjective, hence an equivalence.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
  have hR'eq : SimplicialMap.IsCategoricalEquivalence R' := by
    refine (SimplicialMap.isGeometricEquivalence_iff R').2 ⟨hR'ff, ⟨fun y ↦ ?_⟩⟩
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    let f : Pk.Edge (ι'.app (op ⦋0⦌) z) (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z))) :=
      η.component (ι'.app (op ⦋0⦌) z)
    have hf_tr : IsTruncatedMorphism ((n : ℤ) - 1) f :=
      (isTruncatedObject_source_iff_isTruncatedMorphism
        ((isTruncatedObject_truncatedObjects_iff hPfin _).2 (isTruncatedObject_val _)) f).1
        ((isTruncatedObject_truncatedObjects_iff hPfin _).2 (isTruncatedObject_val _))
    have hLf : IsIso (homMk (f.map L)) := unit_inverted_by_localization η hη hR (ι'.app (op ⦋0⦌) z)
    have hL'f : IsIso (homMk (f.map L')) := hStar n f hf_tr hLf
    -- Since both endpoints of `f` lie in the essential image of `ι'`, `f` itself is an equivalence.
    have hηz : IsIso (homMk (η'.component (ι'.app (op ⦋0⦌) z))) :=
      (isIso_homMk_iff_nonempty_invStruct _).2
        (AdjunctionUnitTransformation.component_invStruct_at_right_image η' hη' hι'ff z)
    have hR_eq : R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z)) =
        ι'.app (op ⦋0⦌) (R'.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z))) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hR'ι' (op ⦋0⦌)) _).symm
    have hηRz : IsIso (homMk (η'.component (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z))))) := by
      rw [hR_eq]
      exact (isIso_homMk_iff_nonempty_invStruct _).2
        (AdjunctionUnitTransformation.component_invStruct_at_right_image η' hη' hι'ff _)
    have hnat : homMk f ≫ homMk (η'.component (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z)))) =
        homMk (η'.component (ι'.app (op ⦋0⦌) z)) ≫ homMk ((f.map L').map ι') := by
      simpa only [ordinaryUnit_app, Functor.comp_map, Functor.id_map,
        SSet.mapHomotopyCategory_map_homMk] using (ordinaryUnit η').naturality (homMk f)
    have hι'L'f : IsIso (homMk ((f.map L').map ι')) :=
      Functor.map_isIso (mapHomotopyCategory ι') (homMk (f.map L'))
    have hfIso : IsIso (homMk f) := by
      have : IsIso (homMk f ≫ homMk (η'.component (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z))))) := by
        rw [hnat]
        exact inferInstance
      exact IsIso.of_isIso_comp_right (homMk f)
        (homMk (η'.component (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z)))))
    obtain ⟨ff'⟩ := hι'ff.ordinary
    let i : (mapHomotopyCategory ι').obj
        (HomotopyCategory.mk (R'.app (op ⦋0⦌) (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z)))) ≅
        (mapHomotopyCategory ι').obj (HomotopyCategory.mk z) :=
      (eqToIso (congrArg HomotopyCategory.mk hR_eq.symm)) ≪≫ (asIso (homMk f)).symm
    exact ⟨HomotopyCategory.mk (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z)),
      ⟨ff'.preimageIso (X := HomotopyCategory.mk (R'.app (op ⦋0⦌)
          (L.app (op ⦋0⦌) (ι'.app (op ⦋0⦌) z)))) (Y := HomotopyCategory.mk z) i ≪≫
        eqToIso (HomotopyCategory.objEquiv.symm_apply_apply (HomotopyCategory.mk z))⟩⟩
  exact ⟨J, R', hR'eq.categoricalEquivalences⟩

end InducedSiteEquivalence

/-! ### Section 4: HTT Remark 6.4.1.7 -/

section MainTheorems

/-- **HTT Remark 6.4.1.7 (with finite limits on `C`, matching HTT Theorem 6.4.1.5 `(3) ⇒ (1)`).**
For every `0 ≤ n < ∞`, every `n`-topos `X` arises as the `n`-category `Shv_{≤n-1}(C, J)` of
`(n - 1)`-truncated sheaves on some small `n`-category `C` admitting finite limits equipped with
a Grothendieck topology `J`. -/
theorem IsNTopos.exists_siteSheafEquivalence_with_finiteLimits {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory n C ∧ AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : X ⟶ truncatedSiteSheaves n J),
        categoricalEquivalences e := by
  have := hX.quasicategory
  obtain ⟨C, _, hCn, hClim, L, R, hAdj, hR, hL⟩ := hX.exists_nCategory_leftExactLocalization
  obtain ⟨J, e, he⟩ := exists_siteSheafEquivalence_of_nCategory_localization hCn hAdj hR hL
    hX.admitsFiniteColimits_op
  exact ⟨C, inferInstance, hCn, hClim, J, e, he⟩

/-- **HTT Remark 6.4.1.7.** For every `0 ≤ n < ∞`, every `n`-topos `X` arises as the `n`-category
`Shv_{≤n-1}(C, J)` of `(n - 1)`-truncated sheaves on some small `n`-category `C` equipped with a
Grothendieck topology `J`. -/
theorem IsNTopos.exists_siteSheafEquivalence {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory n C ∧
      ∃ (J : InfinityGrothendieckTopology C) (e : X ⟶ truncatedSiteSheaves n J),
        categoricalEquivalences e := by
  obtain ⟨C, _, hCn, -, J, e, he⟩ := hX.exists_siteSheafEquivalence_with_finiteLimits
  exact ⟨C, inferInstance, hCn, J, e, he⟩

/-- **HTT Remark 6.4.1.7 (characterization).** For every `0 ≤ n < ∞`, an ∞-category `X` is an
`n`-topos if and only if it is categorically equivalent to `Shv_{≤n-1}(C, J)` for some small
`n`-category `C` equipped with a Grothendieck topology `J`. -/
theorem isNTopos_iff_exists_siteSheafEquivalence {n : ℕ} {X : SSet.{u + 1}} [X.Quasicategory] :
    IsNTopos.{u, u + 1} n X ↔
      ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory n C ∧
        ∃ (J : InfinityGrothendieckTopology C) (e : X ⟶ truncatedSiteSheaves n J),
          categoricalEquivalences e := by
  refine ⟨fun hX ↦ hX.exists_siteSheafEquivalence, ?_⟩
  rintro ⟨C, _, -, J, e, he⟩
  have hShv := isNTopos_truncatedSiteSheaves n J
  have := hShv.quasicategory
  exact (isNTopos_iff_of_categoricalEquivalences he).2 hShv

/-- **HTT Theorem 6.4.1.5, `(3) ⇒ (2)`.** Every `n`-topos `X` (`0 ≤ n < ∞`) is categorically
equivalent to `τ_{≤n-1} Y` for an ∞-topos `Y` (namely `Y = Shv(C, J)`). -/
theorem IsNTopos.exists_infinityTopos_truncatedObjects_equivalence {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) :
    ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory), IsInfinityTopos.{u, u + 1} Y ∧
      ∃ e : X ⟶ (truncatedObjects ((n : ℤ) - 1) Y).toSSet, categoricalEquivalences e := by
  obtain ⟨C, _, -, J, e, he⟩ := hX.exists_siteSheafEquivalence
  have hShv : IsInfinityTopos.{u, u + 1} (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) :=
    isInfinityTopos_sheavesOnSite J
  exact ⟨(SiteSheaves.sheavesOnSite J : SSet.{u + 1}), hShv.quasicategory_ambient, hShv, e, he⟩

end MainTheorems

end

end HigherToposTheory
