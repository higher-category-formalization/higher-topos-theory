module

public import HigherToposTheory.Chapter6.NToposRemarks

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
import HigherToposTheory.Chapter5.SmallSetLocalizations
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveMonomorphisms
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologicalClassCorrespondence
import HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import all HigherToposTheory.Chapter6.NToposRemarks

/-!
# Left exact localizations of `n`-topoi are topological (HTT Proposition 6.4.1.6)

Formalization of [HTT Proposition 6.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=658)
(April 9, 2017, printed p. 640):

> **Proposition 6.4.1.6.** Let `X` be an `n`-topos, where `0 ≤ n < ∞`, and let `L : X → Y` be a
> left-exact localization. Then `L` is a topological localization.

Here `n`-topoi are those of `IsNTopos` (HTT Definition 6.4.1.1), a left exact localization is a
left exact functor with a fully faithful right adjoint (`IsLocalizationFunctor`, `IsLeftExact`), and
topological localizations are those of `IsTopologicalLocalization` (HTT Definition 6.2.1.4).

## Proof

We follow the printed proof. Choose a left exact localization `L₀ : 𝒫_{≤n-1}(A) ⟶ X` with `A` a
small `n`-category (`IsNTopos.exists_nCategory_leftExactLocalization`). Let `J` be the topology on
`A` whose covering sieves are those whose monomorphism is inverted by `L₀ ≫ L`. The induction on
truncation levels `(∗)` of the printed proof shows that every `(n - 1)`-truncated `J`-sheaf is local
for the morphisms inverted by `L₀ ≫ L`. These sheaves are the objects local for the small set of
covering monomorphisms of `J`, and each of them is inverted by `L₀ ≫ L`. By HTT Proposition
5.5.4.15 in the presentable `𝒫_{≤n-1}(A)`, the morphisms inverted by `L₀ ≫ L` are generated by
monomorphisms. Since `L₀` preserves small colimits and monomorphisms, and `L₀` followed by its right
adjoint is equivalent to the identity, the morphisms inverted by `L` are generated by the
monomorphisms they contain. Pullback stability holds since `L` is left exact.

The induction `(∗)` and the construction of `J` are those of the proof of HTT Remark 6.4.1.7 in
`HigherToposTheory.Chapter6.NToposRemarks`.

## Main results

- `IsNTopos.isTopologicalLocalization`: HTT Proposition 6.4.1.6.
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

/-! ### Arrows and edges -/

private theorem mem_monomorphismArrows_iff_isMonomorphism {C : SSet.{v}} [C.Quasicategory]
    {a b : C _⦋0⦌} (s : Edge a b) :
    SSet.yonedaEquiv.symm s.edge ∈ monomorphismArrows C ↔ IsMonomorphism s := by
  obtain ⟨s, rfl, rfl⟩ := s
  exact Iff.of_eq (congrArg (fun x ↦ IsMonomorphism (Edge.mk' x)) (Equiv.apply_symm_apply _ _))

private theorem mem_invertedArrows_iff_isIso_map {C D : SSet.{v}} [D.Quasicategory] (F : C ⟶ D)
    {a b : C _⦋0⦌} (s : Edge a b) :
    SSet.yonedaEquiv.symm s.edge ∈ invertedArrows F ↔ IsIso (homMk (s.map F)) := by
  have h : (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s.edge ≫ F))).edge =
      (s.map F).edge := (SSet.yonedaEquiv_comp _ F).trans
    (congrArg (F.app (op ⦋1⦌)) (Equiv.apply_symm_apply _ _))
  refine (isIso_homMk_iff_nonempty_invStruct _).symm.trans ?_
  exact ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

private theorem mem_invertedArrows_iff_isEquivalenceEdge_comp {C D : SSet.{v}} [D.Quasicategory]
    (F : C ⟶ D)
    (f : (Δ[1] : SSet.{v}) ⟶ C) : f ∈ invertedArrows F ↔ IsEquivalenceEdge (f ≫ F) :=
  (isIso_homMk_iff_nonempty_invStruct _).symm

/-- `𝒫_{≤n-1}(A)`, in the presheaf model `presheaves A`, is an `n`-topos. -/
private theorem isNTopos_truncatedPresheaves_presheaves (A : SSet.{u}) [A.Quasicategory] (n : ℕ) :
    IsNTopos.{u, u + 1} n (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) := by
  have : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isNTopos_truncatedPresheaves.{u, u + 1} A n).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso (truncatedObjectsIsoOfIso (SheafPushforwardCriterion.presheavesIso A) _).hom)

/-- Membership in a strongly saturated class only depends on the homotopy class of an arrow. -/
private theorem mem_of_areHomotopic_arrow {C : SSet.{v}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : LocalEquivalences.IsStronglySaturated.{v, u} S)
    {f g : (Δ[1] : SSet.{v}) ⟶ C} (h : AreHomotopic f g) (hf : f ∈ S) : g ∈ S := by
  obtain ⟨i⟩ := h
  exact hS.mem_of_isEdgeRetract ⟨⟨i.inv, i.hom, i.inv_hom_id⟩⟩ hf

section Comparison

variable {n : ℕ} {A : SSet.{u}} [A.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]

set_option maxHeartbeats 1600000 in
/-- **The comparison `(∗)` in the proof of HTT Proposition 6.4.1.6.** Let `A` be a small
`n`-category and let `L : 𝒫_{≤n-1}(A) ⟶ X` be a left exact localization. Let `J` be the Grothendieck
topology on `A` whose covering sieves are those whose monomorphism is inverted by `L`. Every
`(n - 1)`-truncated `J`-sheaf sees each morphism inverted by `L` as an equivalence.

The proof is the induction on truncation levels of the printed proof, as formalized in
`exists_siteSheafEquivalence_of_nCategory_localization`. -/
private theorem sees_of_isIso_map_of_nCategory_localization (hAn : IsNCategory n A)
    {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X}
    {R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hXfin : AdmitsFiniteColimits X.op)
    {a₀ b₀ : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) _⦋0⦌}
    (f₀ : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}).Edge a₀ b₀)
    (hf₀ : IsIso (homMk (f₀.map L)))
    (z₀ : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) _⦋0⦌)
    (hz₀ : z₀.val ∈ (SiteSheaves.sheavesOnSite ((infinityGrothendieckTopologyEquivHomotopy A).symm
      (inducedHomotopyTopology hAn hAdj hL hXfin))).obj (op ⦋0⦌)) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z₀ (SSet.yonedaEquiv.symm f₀.edge)) := by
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
  -- Every morphism of `Pk` is `(n - 1)`-truncated, so `L'` inverts `f₀`.
  have hf₀_tr : IsTruncatedMorphism ((n : ℤ) - 1) f₀ :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      ((isTruncatedObject_truncatedObjects_iff hPfin _).2 (isTruncatedObject_val _)) f₀).1
      ((isTruncatedObject_truncatedObjects_iff hPfin _).2 (isTruncatedObject_val _))
  have hL'f₀ : IsIso (homMk (f₀.map L')) := hStar n f₀ hf₀_tr hf₀
  -- The sheaf `z₀` as an object of `Shv_{≤n-1}(A, J)`.
  let z₁ : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}) _⦋0⦌ := ⟨z₀.val, hz₀⟩
  have hz₁ : IsTruncatedObject ((n : ℤ) - 1) z₁ :=
    IsTruncatedObject.of_fullSubcategory (isTruncatedObject_val z₀)
  let z' : (truncatedSiteSheaves n J) _⦋0⦌ := ⟨z₁, (mem_fullSubcategory_obj_zero _ _).2 hz₁⟩
  have hι'z : ι'.app (op ⦋0⦌) z' = z₀ := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hι'_comp (op ⦋0⦌)) z'
  have hPre : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge f₀)
      (eVertex Pk z₀)) := by
    convert (LocalizationLeftAdjoints.isIso_map_edge_iff_preHom_rightAdjoint hAdj' f₀).1
      hL'f₀ z' using 3
    all_goals exact hι'z.symm
  exact (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge _ _).1
    ((isIso_preHom_eEdge_iff f₀ z₀).1 hPre)

/-- **Covering monomorphisms are inverted.** Let `J` be the topology induced by a left exact
localization `L : 𝒫_{≤n-1}(A) ⟶ X`. Every covering monomorphism of `J` lifts to a monomorphism of
`𝒫_{≤n-1}(A)` which `L` inverts. -/
private theorem exists_lift_of_mem_coveringSubobjectMaps (hAn : IsNCategory n A)
    {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X}
    {R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L) (hXfin : AdmitsFiniteColimits X.op)
    {w : (Δ[1] : SSet.{u + 1}) ⟶ presheaves A}
    (hw : w ∈ SiteSheaves.coveringSubobjectMaps ((infinityGrothendieckTopologyEquivHomotopy A).symm
      (inducedHomotopyTopology hAn hAdj hL hXfin))) :
    ∃ g : (Δ[1] : SSet.{u + 1}) ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}),
      g ≫ (truncatedObjects ((n : ℤ) - 1) (presheaves A)).ι = w ∧ g ∈ invertedArrows L ∧
        g ∈ monomorphismArrows _ := by
  let P := presheaves A
  let ιk := (truncatedObjects ((n : ℤ) - 1) P).ι
  let J : InfinityGrothendieckTopology A :=
    (infinityGrothendieckTopologyEquivHomotopy A).symm (inducedHomotopyTopology hAn hAdj hL hXfin)
  obtain ⟨hm, a, S, hS, hCor⟩ := hw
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
  have hwEq : SSet.yonedaEquiv.symm (liftTruncEdge w' hU ha).edge ≫ ιk = w := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact (congrArg SSet.yonedaEquiv.symm
      (congrArg Edge.edge (liftTruncEdge_map_ι w' hU ha))).trans (Equiv.symm_apply_apply _ _)
  refine ⟨_, hwEq, (mem_invertedArrows_iff_isIso_map L _).2 hIsoW,
    (mem_monomorphismArrows_iff_isMonomorphism _).2 ?_⟩
  apply TruncatedSubcategoryLocalMorphisms.isTruncatedMorphism_of_fullSubcategory
  change IsMonomorphism ((liftTruncEdge w' hU ha).map ιk)
  rw [liftTruncEdge_map_ι]
  exact hw'm

/-- **HTT Proposition 6.4.1.6 for `𝒫_{≤n-1}(A)`.** Let `A` be a small `n`-category and let
`L : 𝒫_{≤n-1}(A) ⟶ X` be a left exact localization. Every morphism inverted by `L` lies in the
strongly saturated class generated by the monomorphisms inverted by `L`.

As in the printed proof, the monomorphisms of the induced topology `J` are inverted by `L`, and the
comparison `(∗)` shows that every morphism inverted by `L` is a local equivalence for the
`(n - 1)`-truncated `J`-sheaves. These are the objects local for the small set of covering
monomorphisms of `J`, so HTT Proposition 5.5.4.15 applies in the presentable `𝒫_{≤n-1}(A)`. -/
private theorem invertedArrows_subset_of_nCategory_localization (hAn : IsNCategory n A)
    {L : (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1}) ⟶ X}
    {R : X ⟶ (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) (hXfin : AdmitsFiniteColimits X.op) :
    invertedArrows L ⊆ stronglySaturatedClosure.{u + 1, u} (invertedArrows L ∩
      monomorphismArrows (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})) := by
  let P := presheaves A
  let Pk := (truncatedObjects ((n : ℤ) - 1) P : SSet.{u + 1})
  let ιk := (truncatedObjects ((n : ℤ) - 1) P).ι
  let J : InfinityGrothendieckTopology A :=
    (infinityGrothendieckTopologyEquivHomotopy A).symm (inducedHomotopyTopology hAn hAdj hL hXfin)
  have hcov {c : A _⦋0⦌} {S : ObjectSieve c} (hS : S ∈ J.sieves c) :
      monoOfSieve S ∈ SiteSheaves.coveringSubobjectMaps J :=
    ⟨(isMonomorphism_congr (e := Edge.mk' (SSet.yonedaEquiv (monoOfSieve S)))
      (e' := edgeOfMap (monoOfSieve S)) rfl).1 (isMonomorphism_monoOfSieve S), c, S, hS,
      correspondsToSieve_monoOfSieve S⟩
  -- The covering monomorphisms of `J`, as arrows of `Pk`.
  let M₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ Pk) := {g | g ≫ ιk ∈ coveringMonos J}
  have : Small.{u} M₀ := by
    have : Small.{u} (coveringMonos J) := small_coveringMonos J
    refine small_of_injective (f := fun g : M₀ ↦ (⟨g.1 ≫ ιk, g.2⟩ : coveringMonos J)) ?_
    intro g g' h
    exact Subtype.ext ((cancel_mono ιk).1 (congrArg Subtype.val h))
  have hM₀ : M₀ ⊆ invertedArrows L ∩ monomorphismArrows Pk := by
    intro g hg
    obtain ⟨c, S, hS, hgS⟩ := hg
    obtain ⟨g', hg', hinv, hmono⟩ :=
      exists_lift_of_mem_coveringSubobjectMaps hAn hAdj hL hXfin (hgS ▸ hcov hS)
    obtain rfl : g' = g := (cancel_mono ιk).1 hg'
    exact ⟨hinv, hmono⟩
  have hPres : IsPresentableQuasicategory.{u, u + 1} Pk :=
    (isNTopos_truncatedPresheaves_presheaves A n).isPresentableQuasicategory
  intro f hf
  refine (stronglySaturatedClosure_subset_iff (isStronglySaturated_stronglySaturatedClosure _)).2
    (hM₀.trans (subset_stronglySaturatedClosure _)) ?_
  refine (hPres.isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u} M₀ f).1 ?_
  intro z hz
  -- An object local for `M₀` is a `J`-sheaf.
  have hzs : z.val ∈ (SiteSheaves.sheavesOnSite J).obj (op ⦋0⦌) := by
    rw [← siteSheaves_eq_sheavesOnSite]
    refine (mem_fullSubcategory_obj_zero _ _).2 ?_
    intro m hm
    obtain ⟨c, S, hS, rfl⟩ := hm
    obtain ⟨g, hg, -, -⟩ := exists_lift_of_mem_coveringSubobjectMaps hAn hAdj hL hXfin (hcov hS)
    have hgz := hz g (show g ≫ ιk ∈ coveringMonos J from hg ▸ ⟨c, S, hS, rfl⟩)
    rw [← hg]
    exact (sees_comp_iff_of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι _) z g).2 hgz
  have hf' : IsIso (homMk ((edgeOfMap f).map L)) :=
    (mem_invertedArrows_iff_isIso_map L (edgeOfMap f)).1
      ((congrArg (· ∈ invertedArrows L) (Equiv.symm_apply_apply SSet.yonedaEquiv f)).mpr hf)
  have h := sees_of_isIso_map_of_nCategory_localization hAn hAdj hR hL hXfin (edgeOfMap f) hf' z hzs
  rwa [show SSet.yonedaEquiv.symm (edgeOfMap f).edge = f from Equiv.symm_apply_apply _ _] at h

end Comparison

/-! ### HTT Proposition 6.4.1.6 -/

/-- **HTT Proposition 6.4.1.6.** Let `X` be an `n`-topos, where `0 ≤ n < ∞`, and let `L : X ⟶ Y` be a
left exact localization. Then `L` is a topological localization (HTT Definition 6.2.1.4): the
morphisms inverted by `L` form a strongly saturated class which is stable under pullback and is
generated by the monomorphisms it contains.

As in the printed proof, we choose a left exact localization `L₀ : 𝒫_{≤n-1}(A) ⟶ X` with `A` a small
`n`-category, prove the statement for `L₀ ≫ L`, and push the generators forward along `L₀`. -/
theorem IsNTopos.isTopologicalLocalization {n : ℕ} {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] (hX : IsNTopos.{u, u + 1} n X) {L : X ⟶ Y} (hLoc : IsLocalizationFunctor L)
    (hL : IsLeftExact L) : IsTopologicalLocalization.{u + 1, u} L := by
  obtain ⟨G, hAdj, hG⟩ := id hLoc
  obtain ⟨A, _, hAn, -, L₀, R₀, hAdj₀, hR₀, hL₀⟩ := hX.exists_nCategory_leftExactLocalization
  let Pk := (truncatedObjects ((n : ℤ) - 1) (presheaves A) : SSet.{u + 1})
  have : Pk.Quasicategory := fullSubcategory_quasicategory _
  have hXfin : AdmitsFiniteColimits X.op := hX.admitsFiniteColimits_op
  have hXlim : ∀ (K : SSet.{u + 1}) [K.Finite] (p : K ⟶ X), ∃ c, IsInfinityLimit p c :=
    fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hXfin K p
  have hYfin : AdmitsFiniteColimits Y.op := by
    refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ p ↦ ?_
    obtain ⟨q, hq, hlim⟩ := hAdj.exists_isLimitDiagram_of_leftExact hG hL p
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hXfin K _)
    refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
    rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  have hPkfin : AdmitsFiniteColimits Pk.op :=
    admitsFiniteColimits_op_truncatedObjects (admitsFiniteColimits_op_functorSpaces _) _
  have hXcol : AdmitsSmallColimits.{u} X := hX.isPresentableQuasicategory.2
  have hPkcol : AdmitsSmallColimits.{u} Pk :=
    (isNTopos_truncatedPresheaves_presheaves A n).isPresentableQuasicategory.2
  have hYcol : AdmitsSmallColimits.{u} Y := hAdj.admitsSmallColimits hG hXcol
  have hLcol : PreservesSmallColimits.{u} L := fun q hq ↦ hAdj.isColimitDiagram_comp q hq
  have hL₀col : PreservesSmallColimits.{u} L₀ := fun q hq ↦ hAdj₀.isColimitDiagram_comp q hq
  -- The morphisms inverted by `L` form a strongly saturated class.
  have hSsat : LocalEquivalences.IsStronglySaturated.{u + 1, u} (invertedArrows L) := by
    have h := isStronglySaturated_equivalenceKernel L hXcol hYcol hLcol
    have e : invertedArrows L = {f | IsEquivalenceEdge (f ≫ L)} :=
      Set.ext fun f ↦ mem_invertedArrows_iff_isEquivalenceEdge_comp L f
    rwa [e]
  let M : Set ((Δ[1] : SSet.{u + 1}) ⟶ X) := invertedArrows L ∩ monomorphismArrows X
  -- The composite left exact localization `L₀ ≫ L`.
  have hAdj₁ : IsQuasicategoryLeftAdjoint (L₀ ≫ L) (G ≫ R₀) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj₀ hAdj
  have hR₁ : SimplicialMap.IsFullyFaithful (G ≫ R₀) := SimplicialMap.IsFullyFaithful.comp hG hR₀
  have hL₁ : IsLeftExact (L₀ ≫ L) := IsKappaLeftExact.comp hL₀ hL
  have hcore := invertedArrows_subset_of_nCategory_localization hAn hAdj₁ hR₁ hL₁ hYfin
  -- The arrows of `Pk` which `L₀` sends into the class generated by `M`.
  have hW : LocalEquivalences.IsStronglySaturated.{u + 1, u}
      ((· ≫ L₀) ⁻¹' stronglySaturatedClosure.{u + 1, u} M) :=
    (isStronglySaturated_stronglySaturatedClosure M).preimage L₀ hPkcol hXcol hL₀col
  have hMW : invertedArrows (L₀ ≫ L) ∩ monomorphismArrows Pk ⊆
      (· ≫ L₀) ⁻¹' stronglySaturatedClosure.{u + 1, u} M := by
    rintro g ⟨hg, hgm⟩
    refine subset_stronglySaturatedClosure M ⟨?_, ?_⟩
    · rw [mem_invertedArrows_iff_isEquivalenceEdge_comp] at hg ⊢
      simpa only [Set.mem_preimage, Category.assoc] using hg
    · have h := hL₀.isTruncatedMorphism_map
        (fun K hK p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hPkfin K p) (-1) _ hgm
      have h' := (mem_monomorphismArrows_iff_isMonomorphism _).2 h
      rwa [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Edge.mk'_edge,
        Equiv.symm_apply_apply] at h'
  have hcounit : AreHomotopic (R₀ ≫ L₀) (𝟙 X) := hAdj₀.areHomotopic_counit hR₀
  have hRL : AreHomotopic (R₀ ≫ L₀ ≫ L) L := by
    simpa only [Category.assoc, Category.id_comp] using hcounit.comp_right L
  refine ⟨hLoc, hSsat, ⟨M, Set.inter_subset_left, Set.inter_subset_right, ?_⟩,
    hL.isPullbackStable_invertedArrows hXlim⟩
  refine Set.Subset.antisymm
    ((stronglySaturatedClosure_subset_iff hSsat).2 Set.inter_subset_left) fun f hf ↦ ?_
  have hfe : SSet.yonedaEquiv.symm (edgeOfMap f).edge = f := Equiv.symm_apply_apply _ _
  -- `f ≫ R₀` is inverted by `L₀ ≫ L`.
  have hfR : f ≫ R₀ ∈ invertedArrows (L₀ ≫ L) := by
    have h₁ : IsIso (homMk ((edgeOfMap f).map L)) :=
      (mem_invertedArrows_iff_isIso_map L (edgeOfMap f)).1 (by rw [hfe]; exact hf)
    have h₂ := (mem_invertedArrows_iff_isIso_map (R₀ ≫ L₀ ≫ L) (edgeOfMap f)).2
      ((isIso_homMk_map_iff_of_areHomotopic hRL (edgeOfMap f)).2 h₁)
    rw [hfe] at h₂
    rw [mem_invertedArrows_iff_isEquivalenceEdge_comp] at h₂ ⊢
    simpa only [Category.assoc] using h₂
  have h₁ : (f ≫ R₀) ≫ L₀ ∈ stronglySaturatedClosure.{u + 1, u} M :=
    (stronglySaturatedClosure_subset_iff hW).2 hMW (hcore hfR)
  have h₂ : AreHomotopic ((f ≫ R₀) ≫ L₀) f := by
    simpa only [Category.assoc, Category.comp_id] using hcounit.comp_left f
  exact mem_of_areHomotopic_arrow (isStronglySaturated_stronglySaturatedClosure M) h₂ h₁


end

end HigherToposTheory
