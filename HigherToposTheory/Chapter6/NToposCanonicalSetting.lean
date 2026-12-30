module

public import HigherToposTheory.Chapter6.NToposEssentialImage
public import HigherToposTheory.Chapter6.CompactSubobjectStability
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter6.ColimitStableSubcategoryTopoi
import HigherToposTheory.Chapter2.NCategoryTruncation
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
import HigherToposTheory.Chapter5.PresentableSpaceCotensors
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.AccessiblePresheafLocalizations
import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
import HigherToposTheory.Chapter6.LeftExactPresheafExtensions
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.RelativelyCompactMonomorphisms
import HigherToposTheory.Chapter6.UniversalColimitsClassification

/-!
# The canonical setting of HTT Proposition 6.4.3.6

[HTT Proposition 6.4.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=664) (April 9, 2017,
printed pp. 646–648). Let `X` be presentable (hypothesis (i)) with universal colimits (hypothesis
(ii)). The first half of the printed proof (pp. 646–647) chooses a regular cardinal `κ` with Lemma
6.4.3.5, takes the full subcategory `C ⊆ X` of `κ`-compact objects with the canonical topology,
extends the inclusion to a colimit-preserving `F : P(C) → X` (Theorem 5.1.5.6), and observes that
`F` has a fully faithful right adjoint `G` (the proof of Theorem 5.5.1.1). With hypothesis (iv),
`G` takes values in `Shv≤n−1(C)` (Propositions 6.4.3.4 and 6.2.4.6).

## Main results

* `SiteSheaves.exists_canonicalSetting_of_isPresentable`: from (i) and (ii), a regular cardinal
  `τ` as in Lemma 6.4.3.5, a small ∞-category `C` with pullbacks, and an adjunction `F ⊣ G` with
  `G : X → P(C)` fully faithful, such that `f = F ∘ j` is fully faithful and left exact, generates
  `X` under small colimits, and has essential image exactly the `τ`-compact objects of `X` (which
  are stable under subobjects and finite limits). These are the hypotheses of 6.2.4.6 used by
  `SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct`.
* `SiteSheaves.exists_canonicalSetting_of_isPresentable_of_isTruncatedObject`: the same, with `C` an
  `n`-category with finite limits, when every object of `X` is `(n - 1)`-truncated. The small model
  of the `τ`-compact objects then has `(n - 1)`-truncated mapping spaces, and an `n`-category
  equivalent to it (Proposition 2.3.4.18) replaces it.
* `SiteSheaves.exists_canonicalSetting_of_isEffectiveGroupoid_iff`: adding (iv), every value of `G`
  is an `(n - 1)`-truncated sheaf for the canonical topology, and every `(n - 1)`-truncated
  canonical sheaf lies in the essential image of `G` once the coproduct input `hGcoprod` holds.

## The proof

The proof follows the one of `IsInfinityTopos.of_isFullyFaithful`. A small model `A` of the
`τ`-compact objects is the source of a fully faithful `g` (`small_compactIsoClasses`,
`IsLocallySmallQuasicategory.exists_isFullyFaithful_essentialImageProperty`); its essential image
is stable under finite limits by Lemma 6.4.3.5, so `A` has finite limits and `g` is left exact.
`g` extends to `R : P(A) → X` preserving small colimits (Theorem 5.1.5.6), and
`exists_isFullyFaithful_rightAdjoint_of_presheaves` gives the fully faithful right adjoint.

## Boundary

Minimality of `X` is not needed. The printed claim that `G(∅)` is initial in `Shv≤n−1(C)` is not
stated here; it is not an input of the assembled theorem. Hypothesis (iii) and the input
`hGcoprod` are not discharged here. Both, and the identification `X ≃ Shv≤n−1(C)`, are in
`NToposSheafEquivalence`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace SiteSheaves

/-- Precomposition with an isomorphism does not change the essential image. -/
private theorem essentialImageProperty_comp_iso_iff {B' B Y : SSet.{u + 1}} (e : B' ≅ B)
    (g : B ⟶ Y) (y : Y _⦋0⦌) :
    essentialImageProperty (e.hom ≫ g) (HomotopyCategory.mk y) ↔
      essentialImageProperty g (HomotopyCategory.mk y) := by
  constructor
  · rintro ⟨a, ⟨φ⟩⟩
    obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
    exact ⟨HomotopyCategory.mk (e.hom.app (op ⦋0⦌) a), ⟨φ⟩⟩
  · rintro ⟨b, ⟨φ⟩⟩
    obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
    have h : (e.hom ≫ g).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) b) = g.app (op ⦋0⦌) b :=
      congrArg (fun t : B ⟶ Y ↦ t.app (op ⦋0⦌) b) (e.inv_hom_id_assoc g)
    exact ⟨HomotopyCategory.mk (e.inv.app (op ⦋0⦌) b),
      ⟨eqToIso (congrArg HomotopyCategory.mk h) ≪≫ φ⟩⟩

/-- The construction of `F ⊣ G` from a small model `A` of the `τ`-compact objects: `k` is a fully
faithful functor out of `A` whose essential image is exactly the `τ`-compact objects. -/
private theorem exists_canonicalSetting_of_smallModel {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) {τ : Cardinal.{u}}
    (hYτ : IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ)
    (hfin : ∀ {K : SSet.{u + 1}} [K.Finite] (c : simplicialLeftCone K ⟶ X), IsLimitDiagram c →
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)))
    (A : SSet.{u}) [A.Quasicategory]
    (g : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ X) (hg : SimplicialMap.IsFullyFaithful g)
    (hgx : ∀ y : X _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk y) ↔
      IsKappaCompactObject.{u + 1, u, u} τ y) :
    ∃ (F : presheaves A ⟶ X) (G : X ⟶ presheaves A),
      (∀ x : X _⦋0⦌, essentialImageProperty (printedYonedaEmbedding A ≫ F)
        (HomotopyCategory.mk x) ↔ IsKappaCompactObject.{u + 1, u, u} τ x) ∧
      IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsCartesianFibration (arrowEndpoint A 1) ∧ AdmitsFiniteColimits A.op ∧
      IsLeftExact (printedYonedaEmbedding A ≫ F) ∧
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A ≫ F) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding A ≫ F) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v) ∧
      AdmitsFiniteColimits X.op := by
  have hloc : IsLocallySmallQuasicategory.{u, u + 1} X := hPres.1.1
  have hYc : AdmitsSmallColimits.{u} X := hPres.2
  have hYl : AdmitsFiniteColimits X.op := hPres.admitsFiniteColimits_op
  let LA := (SSet.uliftFunctor.{u + 1, u}).obj A
  let B := LA
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let i : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let e : PresheafAmbient.ambientLift.{u, u + 1}.obj LA ≅ B := i.symm
  have hgfin : IsStableUnderFiniteLimits (essentialImageProperty g) := fun K _ c hc hk ↦
    (hgx _).2 (hfin c hc fun k ↦ (hgx _).1 (hk k))
  obtain ⟨hB, hgl⟩ := admitsFiniteColimits_op_of_isFullyFaithful hYl hg hgfin
  have hgen (y : X _⦋0⦌) : kappaFilteredColimitObjects.{u} g τ (HomotopyCategory.mk y) := by
    obtain ⟨-, B₀, _, _, g₀, -, hg₀, hgen₀⟩ := hYτ
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen₀ y
    refine kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hYc hg hK c hc fun k ↦ ?_)
    rw [hbase]
    exact (hgx _).2 (hg₀ (d.app (op ⦋0⦌) k))
  let j : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, u + 1} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have hij : i.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A = printedYonedaEmbedding A ≫ j.hom := rfl
  have := quasicategory_lifted.{u, u + 1} A
  have : B.op.Quasicategory := quasicategory_op
  have : LA.op.Quasicategory := quasicategory_op
  have : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hLA : AdmitsFiniteColimits LA.op := admitsFiniteColimits_of_categoricalEquivalences
      (SimplicialMap.IsCategoricalEquivalence.of_isIso
        (opFunctor.mapIso (i ≪≫ e).symm).hom).categoricalEquivalences hB
  have hA : AdmitsFiniteColimits A.op :=
    admitsFiniteColimits_of_uliftFunctor.{u, u + 1} (C := A.op) hLA
  -- The extension `R` of `A ⟶ X` to presheaves (Theorem 5.1.5.6).
  obtain ⟨R, hR', hRg⟩ := (isFreeCocompletion_yoneda.{u, u + 1} A).exists_extension
    (D := X) (fun {K} hK d ↦ @hYc K hK d) (g := e.hom ≫ g)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hR : PreservesSmallColimits.{u} R := fun {K} hK ↦ hR' hK
  have hff : SimplicialMap.IsFullyFaithful (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) :=
    isFullyFaithful_of_areHomotopic hRg.symm (isFullyFaithful_comp_iso e hg)
  have hcompact (a) : IsKappaCompactObject.{u + 1, u, u} τ
      ((PresheafAmbient.yoneda.{u, u + 1} A ≫ R).app (op ⦋0⦌) a) := by
    obtain ⟨i⟩ := hRg.nonempty_iso_app a
    exact ((hgx _).1 ⟨HomotopyCategory.mk (e.hom.app (op ⦋0⦌) a), ⟨Iso.refl _⟩⟩).of_iso i.symm
  have hgenR (y : X _⦋0⦌) : kappaFilteredColimitObjects.{u}
      (PresheafAmbient.yoneda.{u, u + 1} A ≫ R) τ (HomotopyCategory.mk y) := by
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨i⟩⟩ := hgen y
    refine kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hYc hff hK c hc fun k ↦ ?_)
    rw [hbase]
    obtain ⟨i'⟩ := hRg.nonempty_iso_app (e.inv.app (op ⦋0⦌) (d.app (op ⦋0⦌) k))
    have h : (e.inv ≫ e.hom ≫ g).app (op ⦋0⦌) (d.app (op ⦋0⦌) k) =
        (d ≫ g).app (op ⦋0⦌) k := by rw [e.inv_hom_id_assoc]; rfl
    exact ⟨HomotopyCategory.mk (e.inv.app (op ⦋0⦌) (d.app (op ⦋0⦌) k)),
      ⟨i' ≪≫ eqToIso (congrArg HomotopyCategory.mk h)⟩⟩
  -- The fully faithful right adjoint (the proof of Theorem 5.5.1.1).
  obtain ⟨G, adj, hG, -⟩ := exists_isFullyFaithful_rightAdjoint_of_presheaves hloc @hR hff
    hcompact hgenR
  -- Transport to the printed presheaves.
  have hj : IsQuasicategoryLeftAdjoint j.hom j.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (j.hom_inv_id ▸ .refl _)
      (j.inv_hom_id ▸ .refl _)
  have hjff : SimplicialMap.IsFullyFaithful j.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso j.inv)).1
  let F : presheaves A ⟶ X := j.hom ≫ R
  let G' : X ⟶ presheaves A := G ≫ j.inv
  have hk : printedYonedaEmbedding A ≫ F = i.hom ≫ PresheafAmbient.yoneda.{u, u + 1} A ≫ R := by
    rw [← Category.assoc, hij]
    rfl
  have hkg : AreHomotopic (i.hom ≫ e.hom ≫ g) (printedYonedaEmbedding A ≫ F) := by
    rw [hk]
    exact hRg.symm.comp_left i.hom
  have hkff : SimplicialMap.IsFullyFaithful (printedYonedaEmbedding A ≫ F) := by
    rw [hk]
    exact isFullyFaithful_comp_iso i hff
  refine ⟨F, G', fun x ↦ ?_,
    isQuasicategoryLeftAdjoint_comp j.hom R j.inv G hj adj, SimplicialMap.IsFullyFaithful.comp hG hjff,
    isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hA, hA,
    isLeftExact_of_areHomotopic_of_finiteLimits hLA hkg (IsKappaLeftExact.comp
      (isLeftExact_of_isCategoricalEquivalence (.of_isIso i.hom))
      (IsKappaLeftExact.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso e.hom)) hgl)),
    hkff, ?_, fun K _ d ↦ ?_, hYl⟩
  · -- The essential image of `f` is the `τ`-compact objects.
    rw [← hgx]
    constructor
    · rintro ⟨a, ⟨φ⟩⟩
      obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
      obtain ⟨ψ⟩ := hkg.nonempty_iso_app a
      exact ⟨HomotopyCategory.mk ((i.hom ≫ e.hom).app (op ⦋0⦌) a), ⟨ψ ≪≫ φ⟩⟩
    · rintro ⟨b, ⟨φ⟩⟩
      obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
      let a := (e.inv ≫ i.inv).app (op ⦋0⦌) b
      obtain ⟨ψ⟩ := hkg.nonempty_iso_app a
      have h' : e.inv ≫ i.inv ≫ i.hom ≫ e.hom ≫ g = g := by simp
      have h : (i.hom ≫ e.hom ≫ g).app (op ⦋0⦌) a = g.app (op ⦋0⦌) b :=
        congrArg (fun t : B ⟶ X ↦ t.app (op ⦋0⦌) b) h'
      exact ⟨HomotopyCategory.mk a, ⟨ψ.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk h) ≪≫ φ⟩⟩
  · -- `f` generates `X` under small colimits.
    intro P hP hstab
    refine fullSubcategory_eq_top_of_forall fun y ↦ ?_
    obtain ⟨K, _, hK, d, c, hbase, hc, ⟨φ⟩⟩ := hgenR y
    have h' : i.inv ≫ printedYonedaEmbedding A ≫ F = PresheafAmbient.yoneda.{u, u + 1} A ≫ R := by
      rw [hk, Iso.inv_hom_id_assoc]
    have hv (k : K _⦋0⦌) : P (HomotopyCategory.mk
        ((d ≫ PresheafAmbient.yoneda.{u, u + 1} A ≫ R).app (op ⦋0⦌) k)) :=
      hP _ ⟨i.inv.app (op ⦋0⦌) (d.app (op ⦋0⦌) k),
        congrArg (fun t ↦ t.app (op ⦋0⦌) (d.app (op ⦋0⦌) k)) h'⟩
    let p : K ⟶ (fullSubcategory X P : SSet.{u + 1}) :=
      Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ hv)
    have hp : simplicialRightConeDiagram.app K ≫ c = p ≫ (fullSubcategory X P).ι := by
      rw [hbase, Subcomplex.lift_ι]
    exact hstab.mem_of_iso φ (hstab.mem_apex p c hp hc)
  · obtain ⟨q, hq, hqc⟩ := hYc d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply])⟩


/-- **The first half of the proof of HTT Proposition 6.4.3.6 (pp. 646–647).** Let `X` be a
presentable ∞-category in which small colimits are universal. Then there are a regular cardinal
`τ` and a small ∞-category `C` with pullbacks, and `F : P(C) → X` left adjoint to a fully faithful
`G`, such that:
* `X` is `τ`-accessible, and the `τ`-compact objects of `X` are stable under subobjects and
  finite limits (Lemma 6.4.3.5);
* `f = F ∘ j` is fully faithful and left exact, its essential image consists of the `τ`-compact
  objects, and it generates `X` under small colimits;
* `X` has small colimits and finite limits. -/
theorem exists_canonicalSetting_of_isPresentable {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) :
    ∃ (τ : Cardinal.{u}) (C : SSet.{u}) (_ : C.Quasicategory) (F : presheaves C ⟶ X)
      (G : X ⟶ presheaves C),
      τ.IsRegular ∧ IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      (∀ {a x : X _⦋0⦌} (m : SSet.Edge a x), IsMonomorphism m →
        IsKappaCompactObject.{u + 1, u, u} τ x → IsKappaCompactObject.{u + 1, u, u} τ a) ∧
      (∀ {K : SSet.{u + 1}} [K.Finite] (c : simplicialLeftCone K ⟶ X), IsLimitDiagram c →
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))) ∧
      (∀ x : X _⦋0⦌, essentialImageProperty (printedYonedaEmbedding C ≫ F)
        (HomotopyCategory.mk x) ↔ IsKappaCompactObject.{u + 1, u, u} τ x) ∧
      IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsCartesianFibration (arrowEndpoint C 1) ∧
      IsLeftExact (printedYonedaEmbedding C ≫ F) ∧
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v) ∧
      AdmitsFiniteColimits X.op := by
  have hloc : IsLocallySmallQuasicategory.{u, u + 1} X := hPres.1.1
  -- Lemma 6.4.3.5.
  obtain ⟨τ, hτ, hYτ, hsub, hfin⟩ :=
    exists_regularCardinal_accessible_stable_subobjects_finiteLimits hPres.atSuccessor hUniv
  -- A fully faithful `g : B ⟶ X` whose essential image is the `τ`-compact objects.
  obtain ⟨I, r, hr, hrep⟩ := small_compactIsoClasses hYτ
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
  -- The small model `A`.
  obtain ⟨A, _, ⟨e⟩⟩ := exists_smallModel_quasicategory.{u, u + 1} B
  let i : (SSet.uliftFunctor.{u + 1, u}).obj A ≅
      PresheafAmbient.ambientLift.{u, u + 1}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  obtain ⟨F, G, hess, adj, hG, hC, -, hfl, hff, hgen, hColim, hX⟩ :=
    exists_canonicalSetting_of_smallModel hPres hYτ hfin A ((i ≪≫ e).hom ≫ g)
      (isFullyFaithful_comp_iso (i ≪≫ e) hg) fun y ↦ by
        rw [← hgx]
        exact essentialImageProperty_comp_iso_iff (i ≪≫ e) g y
  exact ⟨τ, A, inferInstance, F, G, hτ, hYτ, hsub, hfin, hess, adj, hG, hC, hfl, hff, hgen,
    hColim, hX⟩

/-- **The first half of the proof of HTT Proposition 6.4.3.6, with `C` an `n`-category.** If, in
addition, every object of `X` is `(n - 1)`-truncated (that is, `X` is equivalent to an
`n`-category, HTT Proposition 2.3.4.18), then `C` can be chosen to be an `n`-category with finite
limits. The small model of the `τ`-compact objects has `(n - 1)`-truncated mapping spaces, so it is
equivalent to an `n`-category (Proposition 2.3.4.18), which serves as `C`. -/
theorem exists_canonicalSetting_of_isPresentable_of_isTruncatedObject {X : SSet.{u + 1}}
    [X.Quasicategory] (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) {n : ℕ}
    (htr : ∀ x : X _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) x) :
    ∃ (τ : Cardinal.{u}) (C : SSet.{u}) (_ : C.Quasicategory) (F : presheaves C ⟶ X)
      (G : X ⟶ presheaves C),
      IsNCategory (n : ℤ) C ∧ AdmitsFiniteColimits C.op ∧
      τ.IsRegular ∧ IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ ∧
      (∀ {a x : X _⦋0⦌} (m : SSet.Edge a x), IsMonomorphism m →
        IsKappaCompactObject.{u + 1, u, u} τ x → IsKappaCompactObject.{u + 1, u, u} τ a) ∧
      (∀ {K : SSet.{u + 1}} [K.Finite] (c : simplicialLeftCone K ⟶ X), IsLimitDiagram c →
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) →
        IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))) ∧
      (∀ x : X _⦋0⦌, essentialImageProperty (printedYonedaEmbedding C ≫ F)
        (HomotopyCategory.mk x) ↔ IsKappaCompactObject.{u + 1, u, u} τ x) ∧
      IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsCartesianFibration (arrowEndpoint C 1) ∧
      IsLeftExact (printedYonedaEmbedding C ≫ F) ∧
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F) ∧
      (∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v) ∧
      AdmitsFiniteColimits X.op := by
  have hloc : IsLocallySmallQuasicategory.{u, u + 1} X := hPres.1.1
  -- Lemma 6.4.3.5.
  obtain ⟨τ, hτ, hYτ, hsub, hfin⟩ :=
    exists_regularCardinal_accessible_stable_subobjects_finiteLimits hPres.atSuccessor hUniv
  -- A fully faithful `g : B ⟶ X` whose essential image is the `τ`-compact objects.
  obtain ⟨I, r, hr, hrep⟩ := small_compactIsoClasses hYτ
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
  -- The small model `A`, and an `n`-category `D` equivalent to it (Proposition 2.3.4.18).
  obtain ⟨A, _, ⟨e⟩⟩ := exists_smallModel_quasicategory.{u, u + 1} B
  let LA := (SSet.uliftFunctor.{u + 1, u}).obj A
  have : LA.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let i : LA ≅ PresheafAmbient.ambientLift.{u, u + 1}.obj LA :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  let k := (i ≪≫ e).hom ≫ g
  have hk : SimplicialMap.IsFullyFaithful k := isFullyFaithful_comp_iso (i ≪≫ e) hg
  have hA (x y : A _⦋0⦌) : IsHomotopyTruncated ((n : ℤ) - 1) (rightMappingSpace x y) := by
    refine (isTruncatedObject_uliftFunctor_iff.{u, u + 1} (C := A) y).1 (fun x' ↦ ?_) x
    have h := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      k).1 hk x' (ULift.up y)
    have : (rightMappingSpace (C := LA) x' (ULift.up y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have : (rightMappingSpace (k.app (op ⦋0⦌) x') (k.app (op ⦋0⦌) (ULift.up y))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence h _).2 (htr _ _)
  obtain ⟨D, d, hD, hd⟩ :=
    ((tfae_categoricalEquivalence_isNCategory (C := A) (by omega : -1 ≤ (n : ℤ))).out 2 3).2 hA
  have : D.Quasicategory := hD.quasicategory
  have hLd := (SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_uliftFunctor_map.{u, u + 1} hd.categoricalEquivalences))
  let k' : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ X := (SSet.uliftFunctor.{u + 1, u}).map d ≫ k
  have hk' : SimplicialMap.IsFullyFaithful k' := hLd.1.comp hk
  have hkx (y : X _⦋0⦌) : essentialImageProperty k' (HomotopyCategory.mk y) ↔
      IsKappaCompactObject.{u + 1, u, u} τ y := by
    rw [← hgx, ← essentialImageProperty_comp_iso_iff (i ≪≫ e) g y]
    constructor
    · rintro ⟨a, ⟨φ⟩⟩
      obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
      exact ⟨HomotopyCategory.mk (((SSet.uliftFunctor.{u + 1, u}).map d).app (op ⦋0⦌) a), ⟨φ⟩⟩
    · rintro ⟨b, ⟨φ⟩⟩
      have : (mapHomotopyCategory ((SSet.uliftFunctor.{u + 1, u}).map d)).EssSurj := hLd.2
      obtain ⟨a, ⟨ψ⟩⟩ := Functor.EssSurj.mem_essImage
        (F := mapHomotopyCategory ((SSet.uliftFunctor.{u + 1, u}).map d)) b
      exact ⟨a, ⟨(mapHomotopyCategory k).mapIso ψ ≪≫ φ⟩⟩
  obtain ⟨F, G, hess, adj, hG, hC, hDfin, hfl, hff, hgen, hColim, hX⟩ :=
    exists_canonicalSetting_of_smallModel hPres hYτ hfin D k' hk' hkx
  exact ⟨τ, D, inferInstance, F, G, hD, hDfin, hτ, hYτ, hsub, hfin, hess, adj, hG, hC, hfl, hff,
    hgen, hColim, hX⟩

/-- **HTT Proposition 6.4.3.6, the setting from hypotheses (i), (ii) and (iv).** Let `X` be a
presentable ∞-category in which small colimits are universal, and in which the effective groupoid
objects are exactly the `n`-efficient ones. Then there are a small ∞-category `C` with pullbacks
and `F : P(C) → X` left adjoint to a fully faithful `G`, with `f = F ∘ j` fully faithful, left exact
and generating `X` under small colimits, such that:
* `G` factors through `Shv≤n−1(C)` for the canonical topology of `f` (printed p. 647);
* every `(n - 1)`-truncated canonical sheaf lies in the essential image of `G`, provided the
  coproduct input `hGcoprod` of
  `essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct` holds. -/
theorem exists_canonicalSetting_of_isEffectiveGroupoid_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X) {n : ℕ}
    (hiv : ∀ Q : SimplicialObjectIn X, IsEffectiveGroupoid Q ↔ IsNEfficientGroupoid n Q) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory) (F : presheaves C ⟶ X) (G : X ⟶ presheaves C)
      (hC : IsCartesianFibration (arrowEndpoint C 1))
      (hf : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
        IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F))
      (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
        ∃ v, IsInfinityColimit d v),
      IsQuasicategoryLeftAdjoint F G ∧ SimplicialMap.IsFullyFaithful G ∧
      IsLeftExact (printedYonedaEmbedding C ≫ F) ∧
      SimplicialMap.IsFullyFaithful (printedYonedaEmbedding C ≫ F) ∧
      MapGeneratesUnderSmallColimits.{u} (printedYonedaEmbedding C ≫ F) ∧
      AdmitsFiniteColimits X.op ∧
      (∀ x : X _⦋0⦌, G.app (op ⦋0⦌) x ∈ (sheavesOnSite
          (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv hColim)).obj
            (op ⦋0⦌) ∧
        IsTruncatedObject ((n : ℤ) - 1) (G.app (op ⦋0⦌) x)) ∧
      ((∀ {I : Type (u + 1)} [Small.{u} I]
          (q : simplicialJoin (nerve (Discrete I)) (Δ[0] : SSet.{u + 1}) ⟶ X),
          IsCoproductDiagram q →
          ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
          A ∈ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv
            hColim)).obj (op ⦋0⦌) →
          ∀ φ : ∀ i : I, HomotopyCategory.mk (X := presheaves C)
              (G.app (op ⦋0⦌) ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex i))) ⟶
                HomotopyCategory.mk A,
          ∃ χ : HomotopyCategory.mk (X := presheaves C) (G.app (op ⦋0⦌) (colimitConeApex q)) ⟶
              HomotopyCategory.mk A,
            ∀ i, homMk ((colimitConeLeg q (discreteVertex i)).map G) ≫ χ = φ i) →
        ∀ A : (presheaves C) _⦋0⦌, IsTruncatedObject ((n : ℤ) - 1) A →
          A ∈ (sheavesOnSite (smallCanonicalTopology (printedYonedaEmbedding C ≫ F) hC hf hUniv
            hColim)).obj (op ⦋0⦌) →
          essentialImageProperty G (HomotopyCategory.mk A)) := by
  obtain ⟨-, C, _, F, G, -, -, -, -, -, adj, hG, hC, hfl, hff, hgen, hColim, hX⟩ :=
    exists_canonicalSetting_of_isPresentable hPres hUniv
  have hf := hfl.isPullbackSquare_comp
  refine ⟨C, inferInstance, F, G, hC, hf, hColim, adj, hG, hfl, hff, hgen, hX, fun x ↦
    ⟨rightAdjoint_mem_sheavesOnSite adj hC hf hUniv hColim x,
      isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid adj
        (fun Q hQ ↦ (hiv Q).1 hQ) x⟩, fun hGcoprod A hA hAsh ↦ ?_⟩
  exact essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct adj hC
    hf hUniv hColim hff hgen hG hX hiv hGcoprod hA hAsh

end SiteSheaves

end

end HigherToposTheory
