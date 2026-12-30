module

public import HigherToposTheory.Chapter5.PresentableFibrations
public import HigherToposTheory.Chapter5.PresentableSectionLocalization
public import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
public import HigherToposTheory.Chapter5.SmallSetLocalizations
public import HigherToposTheory.Chapter6.AccessibleDiagramCategories
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.ArrowMappingSquareShapes
import HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration

/-!
# Literal `Ind_κ` presentability and accessible localization for HTT Proposition 5.5.3.17

Continuation of `HigherToposTheory.Chapter5.PresentableSectionLocalization` for
[HTT Proposition 5.5.3.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=489)
(April 9, 2017, printed p. 471) using the literal accessibility and small-set localization
infrastructure on `main` (`LiteralAccessibility`, `PresentableFibrations`, `SmallSetLocalizations`,
`SmallSetLocalityTransfer`, `LocalizationAccessibilityCriterion`, `AccessibleDiagramCategories`,
and `SmallLeftKanAdjoint`):

1. **Canonical Definition 5.5.3.2 & literal Definition 5.4.2.1 / 5.5.0.1 bridges**:
   - `isPresentableFibration_iff_canonical` identifies the scoped predicate
     `PresentableSectionLocalization.IsPresentableFibration` with canonical
     `PresentableFibrations.IsPresentableFibration`.
   - `isPresentableFibration_iff_isIndAccessible` characterizes `PresentableFibrations.IsPresentableFibration`
     at `{u, u + 1}` via literal `Ind_κ`-accessibility (`IsIndAccessible`) and `u`-small colimits
     (`PresheafAmbient.AdmitsSmallColimits`) on every strict fiber.
   - `isIndAccessible_and_admitsSmallColimits_cartesianSections_stdSimplex` and
     `isIndAccessible_and_admitsSmallColimits_sectionSpace_point` lift the unconditional simplex
     and point results to canonical presentable fibrations and literal `Ind_κ` presentability.
2. **Accessible localization equivalence (`IsAccessibleLocalization`)**:
   - Defines `IsAccessibleLocalization P` for a full subcategory `fullSubcategory C P ⊆ C`
     (replete, admitting a left adjoint `L` whose localization endofunctor `L ≫ ι` is
     `κ`-continuous for some `u`-small regular cardinal `κ`, matching HTT Proposition 5.5.1.2 and
     Proposition 5.5.3.17(2)).
   - Proves `isAccessibleLocalization_tfae_of_presentable`: in any presentable `C : SSet.{u + 1}`,
     `IsAccessibleLocalization P`, `PresentableSectionLocalization.IsStronglyReflectiveSubcategory P`,
     literal `Ind_κ` strong reflectivity, and small-set locality
     (`∃ S, Small.{u} S ∧ ∀ x, P (mk x) ↔ IsLocal S x`) are unconditionally equivalent, discharging
     the comparison gap noted in `PresentableSectionLocalization`.
   - Deduces unconditional literal Clause (2) over `Δ[0]`
     (`isAccessibleLocalization_cartesianSections_point`) and over `Δ[1]` modulo section-space
     accessibility (`isAccessibleLocalization_cartesianSections_interval_of_isIndAccessible`).
3. **Streamlined full Proposition 5.5.3.17 assembly discharging `h17` and `hInter`**:
   - `isAccessibleLocalization_cartesianSections_of_sectionAccessibility_and_edgeLeftAdjoint` and
     `proposition_5_5_3_17_of_sectionAccessibility_and_edgeLeftAdjoint` eliminate the explicit
     `h17` (5.5.4.17) and `hInter` (5.5.4.18) hypotheses at `{u, u + 1}` via `SmallSetLocality`,
     assembling both printed clauses of HTT Proposition 5.5.3.17 (literal `IsIndAccessible ∧
     AdmitsSmallColimits` and literal `IsAccessibleLocalization`) from only section-space
     accessibility (HTT Corollary 5.4.7.17) and edge-restriction left adjoints (HTT Corollary
     5.5.2.9).
4. **Unconditional Clauses (1) and (2) for product presentable fibrations over finite posets and
   the non-quasicategory inner horn `Λ[2, 1]`**:
   - `sectionSpaceSndIso` identifies `sectionSpace (snd D S) (𝟙 S)` with `(ihom S).obj D`,
     intertwining `sectionSpaceBaseChange (snd D S) i` with `(pre i).app D`.
   - `proposition_5_5_3_17_snd_of_isAccessible_ihom`, `proposition_5_5_3_17_snd_of_finitePoset`,
     and `proposition_5_5_3_17_snd_stdSimplex` prove **both** printed Clauses (1) and (2)
     unconditionally (zero upstream hypotheses) for `snd D S : D ⊗ S ⟶ S` whenever `D : SSet.{u + 1}`
     is presentable and `S ≅ ulift (nerve A)` for a finite partial order `A : Type u` (including
     `S = Δ[n]` and the non-simplex walking-span quasicategory `Λ[2, 0]`).
   - `proposition_5_5_3_17_snd_horn_two_one` (following `@Yonoha`'s route in
     `higher-topos-theory#1951#issuecomment-8045519342`) proves **both** printed Clauses (1) and (2)
     unconditionally over the genuine non-quasicategory inner horn `S = Λ[2, 1]` via
     `rlp_monomorphisms_restrictMappingTriangle`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.PresentableSectionLocalization
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.LiteralPresentableSections

noncomputable section

/-! ### Section 1: Canonical Definition 5.5.3.2 & literal `Ind_κ` bridges -/

/-- The scoped `PresentableSectionLocalization.IsPresentableFibration` coincides with canonical
`PresentableFibrations.IsPresentableFibration` (HTT Definition 5.5.3.2). -/
theorem isPresentableFibration_iff_canonical {X S : SSet.{v}} (p : X ⟶ S) :
    PresentableSectionLocalization.IsPresentableFibration.{u, v} p ↔
      PresentableFibrations.IsPresentableFibration.{u, v} p :=
  ⟨fun hp ↦ ⟨hp.isCartesian, hp.isCocartesian, hp.fiberPresentable⟩,
    fun hp ↦ ⟨hp.isCartesian, hp.isCocartesian, hp.fiberPresentable⟩⟩

/-- Convert canonical `PresentableFibrations.IsPresentableFibration` to the scoped predicate. -/
theorem toScoped {X S : SSet.{v}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, v} p) :
    PresentableSectionLocalization.IsPresentableFibration.{u, v} p :=
  (isPresentableFibration_iff_canonical p).2 hp

/-- **Literal HTT Definition 5.5.3.2 + 5.5.0.1 characterization** at `{u, u + 1}`:
a simplicial map `p : X ⟶ S` is a presentable fibration if and only if it is Cartesian and
coCartesian and every strict fiber `X_s` is `Ind_κ`-accessible (`IsIndAccessible.{u}`) and admits
all `u`-small colimits (`AdmitsSmallColimits.{u, u + 1}`). -/
theorem isPresentableFibration_iff_isIndAccessible {X S : SSet.{u + 1}} (p : X ⟶ S) :
    PresentableFibrations.IsPresentableFibration.{u, u + 1} p ↔
      IsCartesianFibration p ∧ IsCocartesianFibration p ∧
        ∀ s : S _⦋0⦌,
          IsIndAccessible.{u} (PresentableFibrations.strictFiber p s) ∧
            AdmitsSmallColimits.{u, u + 1} (PresentableFibrations.strictFiber p s) := by
  constructor
  · intro hp
    refine ⟨hp.isCartesian, hp.isCocartesian, fun s ↦ ?_⟩
    let : (PresentableFibrations.strictFiber p s).Quasicategory := hp.fiberQuasicategory s
    exact isPresentableQuasicategory_iff_isIndAccessible.1 (hp.fiberPresentable s)
  · rintro ⟨hCart, hCocart, hFib⟩
    refine ⟨hCart, hCocart, fun s ↦ ?_⟩
    let : (PresentableFibrations.strictFiber p s).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration hCart s
    exact isPresentableQuasicategory_iff_isIndAccessible.2 (hFib s)

/-- Unconditional local `u`-smallness of `sectionSpace p (𝟙 S)` for canonical presentable
fibrations over `u`-small bases. -/
theorem isLocallySmallQuasicategory_sectionSpace_of_canonical {X S : SSet.{v}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, v} p) [FunctorToTypes.Small.{u} S] :
    IsLocallySmallQuasicategory.{u, v} (sectionSpace p (𝟙 S)) :=
  (toScoped hp).isLocallySmallQuasicategory_sectionSpace

/-- Unconditional `u`-small cocompleteness of `sectionSpace p (𝟙 S)` for canonical presentable
fibrations. -/
theorem admitsSmallColimits_sectionSpace_of_canonical {X S : SSet.{v}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, v} p) :
    AdmitsSmallColimits.{u, v} (sectionSpace p (𝟙 S)) :=
  (toScoped hp).admitsSmallColimits_sectionSpace

/-- Unconditional literal `Ind_κ` presentability of `cartesianSections p` over any `Δ[n]` for a
canonical presentable fibration `p : X ⟶ Δ[n]`. -/
theorem isIndAccessible_and_admitsSmallColimits_cartesianSections_stdSimplex (n : ℕ)
    {X : SSet.{u + 1}} {p : X ⟶ Δ[n]}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p) :
    IsIndAccessible.{u} (cartesianSections p : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (cartesianSections p : SSet.{u + 1}) := by
  let : (cartesianSections p : SSet.{u + 1}).Quasicategory :=
    (toScoped hp).quasicategory_cartesianSections
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    (isPresentableQuasicategory_cartesianSections_stdSimplex n (toScoped hp))

/-- **Unconditional literal Clause (1) of HTT Proposition 5.5.3.17 over `S = Δ[0]`**:
for any canonical presentable fibration `p : X ⟶ Δ[0]`, `sectionSpace p (𝟙 Δ[0])` is literally
presentable (`IsIndAccessible` and `AdmitsSmallColimits`). -/
theorem isIndAccessible_and_admitsSmallColimits_sectionSpace_point {X : SSet.{u + 1}}
    {p : X ⟶ Δ[0]} (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p) :
    IsIndAccessible.{u} (sectionSpace p (𝟙 Δ[0])) ∧
      AdmitsSmallColimits.{u, u + 1} (sectionSpace p (𝟙 Δ[0])) := by
  let : (sectionSpace p (𝟙 Δ[0])).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  exact isPresentableQuasicategory_iff_isIndAccessible.1
    (isPresentableQuasicategory_sectionSpace_point (toScoped hp))

/-! ### Section 2: Accessible localizations vs. strongly reflective subcategories -/

/-- **Accessible localization of an ∞-category** (HTT Proposition 5.5.1.2 / 5.5.3.17(2)):
a replete full subcategory `fullSubcategory C P ⊆ C` whose inclusion admits a left adjoint `L`
such that the localization endofunctor `L ≫ ι : C ⟶ C` is `κ`-continuous for some `u`-small
regular cardinal `κ`. -/
@[expose]
def IsAccessibleLocalization {C : SSet.{u + 1}}
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  P.IsClosedUnderIsomorphisms ∧
    ∃ L : C ⟶ (fullSubcategory C P : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι ∧
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L ≫ (fullSubcategory C P).ι) κ

private theorem isSmallKappaContinuous_iff_ofSize' {C D : SSet.{u + 1}} {F : C ⟶ D}
    {κ : Cardinal.{u}} :
    IsSmallKappaContinuous.{u + 1, u, u} F κ ↔ IsKappaContinuousOfSize.{u, u + 1} F κ :=
  ⟨fun h ↦ ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular, h.domain.exists_colimit,
      h.preserves_colimit⟩,
    fun h ↦ ⟨⟨h.sourceQuasicategory, h.isRegular, h.exists_colimit⟩, h.targetQuasicategory,
      h.preserves_colimit⟩⟩

private theorem essentialImageProperty_fullSubcategory_ι_iff {C : SSet.{u + 1}}
    (P : ObjectProperty C.HomotopyCategory) [P.IsClosedUnderIsomorphisms] (z : C _⦋0⦌) :
    essentialImageProperty (fullSubcategory C P).ι (HomotopyCategory.mk z) ↔
      P (HomotopyCategory.mk z) := by
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact P.prop_of_iso e ((mem_fullSubcategory_obj_zero P _).1 y.property)
  · intro hz
    exact ⟨HomotopyCategory.mk ⟨z, (mem_fullSubcategory_obj_zero P z).2 hz⟩, ⟨Iso.refl _⟩⟩

private theorem isAccessibleLocalization_of_isLocal {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C)) [Small.{u} S] :
    IsAccessibleLocalization.{u}
      (fun x : C.HomotopyCategory ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x)) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x)
  have hRep : P.IsClosedUnderIsomorphisms := ⟨fun i ha ↦ isLocal_of_iso i ha⟩
  let : P.IsClosedUnderIsomorphisms := hRep
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨L, hAdj⟩ := hC.isReflectiveSubcategory_isLocal.{u + 1, u} S
  have hSub : S ⊆ invertedArrows L := by
    intro f hf
    have hLocEq : LocalEquivalences.IsLocalEquivalence S f :=
      (hC.isLocalEquivalence_iff_mem_stronglySaturatedClosure.{u + 1, u} S f).2
        (subset_stronglySaturatedClosure S hf)
    have hEqEdge : IsEquivalenceEdge (f ≫ L) :=
      (isLocalEquivalence_iff_isEquivalenceEdge_comp_reflector hAdj f).1 hLocEq
    exact (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv (f ≫ L)))).1 hEqEdge
  obtain ⟨κ, hContSize⟩ := (hAdj.exists_isKappaContinuousOfSize_comp_iff
    (isFullyFaithful_fullSubcategory_ι P) hC.1).2
    ⟨S, hSub, inferInstance, fun z ↦ (essentialImageProperty_fullSubcategory_ι_iff P z).symm⟩
  exact ⟨hRep, L, hAdj, κ, isSmallKappaContinuous_iff_ofSize'.2 hContSize⟩

/-- **Unconditional 4-way equivalence** in any presentable `C : SSet.{u + 1}` between:
1. `IsAccessibleLocalization.{u} P` (replete + accessible localization adjunction `L ⊣ ι`),
2. `PresentableSectionLocalization.IsStronglyReflectiveSubcategory.{u, u + 1} P`
   (reflective + replete + `IsPresentableQuasicategory`),
3. Literal `Ind_κ` strong reflectivity (replete + reflective + `IsIndAccessible ∧ AdmitsSmallColimits`),
4. Small-set locality (`∃ S, Small.{u} S ∧ ∀ x, P (mk x) ↔ IsLocal S x`).

Discharges the comparison gap between `IsStronglyReflectiveSubcategory` and accessible localization
noted in `PresentableSectionLocalization` (HTT §5.5.4, printed p. 483). -/
theorem isAccessibleLocalization_tfae_of_presentable {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) (P : ObjectProperty C.HomotopyCategory) :
    List.TFAE
      [ IsAccessibleLocalization.{u} P,
        IsStronglyReflectiveSubcategory.{u, u + 1} P,
        P.IsClosedUnderIsomorphisms ∧ IsReflectiveSubcategory P ∧
          IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) ∧
          AdmitsSmallColimits.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}),
        ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C), Small.{u} S ∧
          ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔ LocalEquivalences.IsLocal S x ] := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  have hCInd : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C :=
    isPresentableQuasicategory_iff_isIndAccessible.1 hC
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨hRefl, hRep, hPres⟩
      exact ⟨hRep, hRefl, isPresentableQuasicategory_iff_isIndAccessible.1 hPres⟩
    · rintro ⟨hRep, hRefl, hInd, hCol⟩
      exact ⟨hRefl, hRep, isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hInd, hCol⟩⟩
  tfae_have 1 → 3 := by
    rintro ⟨hRep, L, hAdj, κ, hCont⟩
    refine ⟨hRep, ⟨L, hAdj⟩, ?_⟩
    exact isIndAccessible_and_admitsSmallColimits_of_isLocalization hAdj
      (isFullyFaithful_fullSubcategory_ι P) hCInd (Or.inr ⟨κ, hCont⟩)
  tfae_have 3 → 1 := by
    rintro ⟨hRep, ⟨L, hAdj⟩, hInd, -⟩
    have hLocEnd : IsLocalizationEndofunctor (L ≫ (fullSubcategory C P).ι) :=
      ⟨(fullSubcategory C P : SSet.{u + 1}), inferInstance, L, (fullSubcategory C P).ι,
        hAdj, isFullyFaithful_fullSubcategory_ι P, NaturallyEquivalent.refl _⟩
    have hTFAE := isIndAccessible_essentialImageSubcategory_tfae hCInd.1
      (L ≫ (fullSubcategory C P).ι) hLocEnd
    have h2 : ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : C ⟶ D) (g : D ⟶ C),
        IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
          IsIndAccessible.{u} D ∧ NaturallyEquivalent (f ≫ g) (L ≫ (fullSubcategory C P).ι) :=
      ⟨(fullSubcategory C P : SSet.{u + 1}), inferInstance, L, (fullSubcategory C P).ι,
        hAdj, isFullyFaithful_fullSubcategory_ι P, hInd, NaturallyEquivalent.refl _⟩
    exact ⟨hRep, L, hAdj, (hTFAE.out 2 3).1 h2⟩
  tfae_have 1 → 4 := by
    rintro ⟨hRep, L, hAdj, κ, hCont⟩
    let : P.IsClosedUnderIsomorphisms := hRep
    obtain ⟨S₀, -, hSmall, hLoc⟩ := (hAdj.exists_isKappaContinuousOfSize_comp_iff
      (isFullyFaithful_fullSubcategory_ι P) hC.1).1 ⟨κ, isSmallKappaContinuous_iff_ofSize'.1 hCont⟩
    refine ⟨S₀, hSmall, fun x ↦ ?_⟩
    exact ((essentialImageProperty_fullSubcategory_ι_iff P x).symm.trans (hLoc x).symm)
  tfae_have 4 → 1 := by
    rintro ⟨S, hSmall, hPS⟩
    let : Small.{u} S := hSmall
    have hPeq : P = fun x : C.HomotopyCategory ↦
        LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x) := by
      funext x
      obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
      have hmk : HomotopyCategory.objEquiv.symm v = HomotopyCategory.mk v :=
        HomotopyCategory.objEquiv.injective (by simp)
      rw [hmk]
      exact propext (hPS v)
    rw [hPeq]
    exact isAccessibleLocalization_of_isLocal hC S
  tfae_finish

/-- In any presentable `C : SSet.{u + 1}`, `IsAccessibleLocalization P` is equivalent to
`PresentableSectionLocalization.IsStronglyReflectiveSubcategory P`. -/
theorem isAccessibleLocalization_iff_isStronglyReflectiveSubcategory {C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (P : ObjectProperty C.HomotopyCategory) :
    IsAccessibleLocalization.{u} P ↔ IsStronglyReflectiveSubcategory.{u, u + 1} P :=
  (isAccessibleLocalization_tfae_of_presentable hC P).out 1 2

/-- In any presentable `C : SSet.{u + 1}`, `IsAccessibleLocalization P` is equivalent to being the
class of `S`-local objects for a `u`-small set `S` of edges. -/
theorem isAccessibleLocalization_iff_exists_small_isLocal {C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (P : ObjectProperty C.HomotopyCategory) :
    IsAccessibleLocalization.{u} P ↔
      ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C), Small.{u} S ∧
        ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔ LocalEquivalences.IsLocal S x :=
  (isAccessibleLocalization_tfae_of_presentable hC P).out 1 4

/-- `IsAccessibleLocalization P` agrees with the Chapter 6 `IsKappaContinuousOfSize` accessibility
convention. -/
theorem isAccessibleLocalization_iff_exists_isKappaContinuousOfSize {C : SSet.{u + 1}}
    (P : ObjectProperty C.HomotopyCategory) :
    IsAccessibleLocalization.{u} P ↔
      P.IsClosedUnderIsomorphisms ∧
        ∃ L : C ⟶ (fullSubcategory C P : SSet.{u + 1}),
          IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι ∧
          ∃ κ : Cardinal.{u}, IsKappaContinuousOfSize.{u, u + 1} (L ≫ (fullSubcategory C P).ι) κ := by
  simp only [IsAccessibleLocalization, isSmallKappaContinuous_iff_ofSize']

/-- **Unconditional literal Clause (2) of HTT Proposition 5.5.3.17 over `S = Δ[0]`**:
for any canonical presentable fibration `p : X ⟶ Δ[0]`, `cartesianSectionsProperty p` is an
accessible localization of `sectionSpace p (𝟙 Δ[0])`. -/
theorem isAccessibleLocalization_cartesianSections_point {X : SSet.{u + 1}} {p : X ⟶ Δ[0]}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p) :
    IsAccessibleLocalization.{u} (cartesianSectionsProperty p) := by
  let : (sectionSpace p (𝟙 Δ[0])).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  exact (isAccessibleLocalization_iff_isStronglyReflectiveSubcategory
    (isPresentableQuasicategory_sectionSpace_point (toScoped hp)) _).2
    (isStronglyReflectiveSubcategory_cartesianSections_point (toScoped hp))

/-- **Literal Clause (2) of HTT Proposition 5.5.3.17 over `S = Δ[1]`** given accessibility of
`sectionSpace p (𝟙 Δ[1])`: `cartesianSectionsProperty p` is an accessible localization (and
small-set local). -/
theorem isAccessibleLocalization_cartesianSections_interval_of_isIndAccessible
    {M : SSet.{u + 1}} {p : M ⟶ Δ[1]}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    (hAcc : IsIndAccessible.{u} (sectionSpace p (𝟙 Δ[1]))) :
    IsAccessibleLocalization.{u} (cartesianSectionsProperty p) := by
  let : (sectionSpace p (𝟙 Δ[1])).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  have hPres : IsPresentableQuasicategory.{u, u + 1} (sectionSpace p (𝟙 Δ[1])) :=
    isPresentableQuasicategory_iff_isIndAccessible.2
      ⟨hAcc, admitsSmallColimits_sectionSpace_of_canonical hp⟩
  exact (isAccessibleLocalization_iff_isStronglyReflectiveSubcategory hPres _).2
    (isStronglyReflectiveSubcategory_cartesianSections_interval (toScoped hp))

/-! ### Section 3: Streamlined Proposition 5.5.3.17 assembly discharging `h17` and `hInter` -/

/-- **HTT Proposition 5.5.3.17(2) assembly discharging `h17` and `hInter`**:
given a canonical presentable fibration `p : X ⟶ S` over a `u`-small simplicial set `S`,
assuming only section-space accessibility (`hAcc` and `hAccEdge`, HTT Corollary 5.4.7.17) and
existence of a left adjoint to each edge restriction `θ_e = edgeRestriction p e` (`hLeft`, HTT
Corollary 5.5.2.9), `cartesianSectionsProperty p` is an accessible localization of
`sectionSpace p (𝟙 S)` (and hence also strongly reflective and small-set local). -/
theorem isAccessibleLocalization_cartesianSections_of_sectionAccessibility_and_edgeLeftAdjoint
    {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S]
    (hAcc : IsIndAccessible.{u} (sectionSpace p (𝟙 S)))
    (hAccEdge : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      IsIndAccessible.{u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])))
    (hLeft : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e)) :
    IsAccessibleLocalization.{u} (cartesianSectionsProperty p) := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  have hPresC : IsPresentableQuasicategory.{u, u + 1} (sectionSpace p (𝟙 S)) :=
    isPresentableQuasicategory_iff_isIndAccessible.2
      ⟨hAcc, admitsSmallColimits_sectionSpace_of_canonical hp⟩
  have hSmallEdges : Small.{u} ((Δ[1] : SSet.{u + 1}) ⟶ S) := small_edges_of_small
  have hEdgeLocal (e : (Δ[1] : SSet.{u + 1}) ⟶ S) :
      ∃ W : Set ((Δ[1] : SSet.{u + 1}) ⟶ sectionSpace p (𝟙 S)), Small.{u} W ∧
        edgeCartesianProperty p e =
          fun x ↦ LocalEquivalences.IsLocal W (HomotopyCategory.objEquiv x) := by
    have hpe : PresentableFibrations.IsPresentableFibration.{u, u + 1} (pullback.snd p e) :=
      hp.pullback e
    let : (sectionSpace (pullback.snd p e) (𝟙 Δ[1])).Quasicategory :=
      (toScoped hpe).quasicategory_sectionSpace
    have hPresEdge : IsPresentableQuasicategory.{u, u + 1}
        (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) :=
      isPresentableQuasicategory_iff_isIndAccessible.2
        ⟨hAccEdge e, admitsSmallColimits_sectionSpace_of_canonical hpe⟩
    obtain ⟨Se, hSmallSe, hSe⟩ := (isAccessibleLocalization_iff_exists_small_isLocal hPresEdge
      (cartesianSectionsProperty (pullback.snd p e))).1
      (isAccessibleLocalization_cartesianSections_interval_of_isIndAccessible hpe (hAccEdge e))
    let : Small.{u} Se := hSmallSe
    obtain ⟨L, hL⟩ := hLeft e
    refine ⟨(· ≫ L) '' Se, SmallSetLocality.small_postcomp_image L Se, ?_⟩
    funext x
    obtain ⟨v, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    have hmk : HomotopyCategory.objEquiv.symm v = HomotopyCategory.mk v :=
      HomotopyCategory.objEquiv.injective (by simp)
    rw [hmk]
    apply propext
    rw [edgeCartesianProperty_iff_cartesianSectionsProperty_edgeRestriction p hp.isCartesian e]
    change cartesianSectionsProperty (pullback.snd p e)
      (HomotopyCategory.mk ((edgeRestriction p e).app (op ⦋0⦌) v)) ↔ _
    rw [hSe ((edgeRestriction p e).app (op ⦋0⦌) v)]
    exact SmallSetLocality.isLocal_rightAdjoint_iff hL Se v
  obtain ⟨Sall, hSmallAll, hAll⟩ :=
    SmallSetLocality.exists_small_local_set_iInf (edgeCartesianProperty p) hEdgeLocal
  refine (isAccessibleLocalization_iff_exists_small_isLocal hPresC _).2 ⟨Sall, hSmallAll, fun x ↦ ?_⟩
  have hx := congrFun hAll (HomotopyCategory.mk x)
  exact (cartesianSectionsProperty_iff_forall_edge p (HomotopyCategory.mk x)).trans (iff_of_eq hx)

/-- **HTT Proposition 5.5.3.17 (literal two-clause assembly modulo Corollary 5.4.7.17 and
Corollary 5.5.2.9)**:
eliminates `h17` (5.5.4.17), `hInter` (5.5.4.18), compact-generation accessibility, and the
strong-reflectivity vs. accessible-localization comparison gap. -/
theorem proposition_5_5_3_17_of_sectionAccessibility_and_edgeLeftAdjoint
    {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S]
    (hAcc : IsIndAccessible.{u} (sectionSpace p (𝟙 S)))
    (hAccEdge : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      IsIndAccessible.{u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])))
    (hLeft : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ S,
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e)) :
    (IsIndAccessible.{u} (sectionSpace p (𝟙 S)) ∧
        AdmitsSmallColimits.{u, u + 1} (sectionSpace p (𝟙 S))) ∧
      IsAccessibleLocalization.{u} (cartesianSectionsProperty p) ∧
      IsStronglyReflectiveSubcategory.{u, u + 1} (cartesianSectionsProperty p) := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  have hCol : AdmitsSmallColimits.{u, u + 1} (sectionSpace p (𝟙 S)) :=
    admitsSmallColimits_sectionSpace_of_canonical hp
  have hPres : IsPresentableQuasicategory.{u, u + 1} (sectionSpace p (𝟙 S)) :=
    isPresentableQuasicategory_iff_isIndAccessible.2 ⟨hAcc, hCol⟩
  have hLoc := isAccessibleLocalization_cartesianSections_of_sectionAccessibility_and_edgeLeftAdjoint
    (S := S) hp hAcc hAccEdge hLeft
  exact ⟨⟨hAcc, hCol⟩, hLoc,
    (isAccessibleLocalization_iff_isStronglyReflectiveSubcategory hPres _).1 hLoc⟩

/-! ### Section 4: Unconditional Proposition 5.5.3.17 for product fibrations over finite posets -/

/-- Canonical simplicial isomorphism `sectionSpace (snd D S) (𝟙 S) ≅ (ihom S).obj D` for the
product fibration `snd D S : D ⊗ S ⟶ S`. -/
@[expose]
def sectionSpaceSndIso (D S : SSet.{v}) :
    sectionSpace (snd D S) (𝟙 S) ≅ (ihom S).obj D where
  hom := curry ((sectionSpaceHomEquiv (snd D S) (𝟙 S) _ (𝟙 _)).val ≫ fst D S)
  inv := (sectionSpaceHomEquiv (snd D S) (𝟙 S) ((ihom S).obj D)).symm
    ⟨lift (uncurry (𝟙 ((ihom S).obj D))) (fst S ((ihom S).obj D)), by
      rw [lift_snd, Category.comp_id]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv (snd D S) (𝟙 S) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← uncurry_natural_left, Category.comp_id, uncurry_curry]
    · rw [Category.assoc, lift_snd, whiskerLeft_fst,
        (sectionSpaceHomEquiv (snd D S) (𝟙 S) _ (𝟙 _)).property, Category.comp_id]
  inv_hom_id := by
    apply uncurry_injective
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc,
      ← sectionSpaceHomEquiv_comp_parameter]
    simp only [Category.comp_id, Equiv.apply_symm_apply, lift_fst]

/-- Canonical simplicial isomorphism `sectionSpace (snd D S) i ≅ (ihom S').obj D` for any
simplicial map `i : S' ⟶ S`. -/
@[expose]
def sectionSpaceSndMapIso (D : SSet.{v}) {S S' : SSet.{v}} (i : S' ⟶ S) :
    sectionSpace (snd D S) i ≅ (ihom S').obj D where
  hom := curry ((sectionSpaceHomEquiv (snd D S) i _ (𝟙 _)).val ≫ fst D S)
  inv := (sectionSpaceHomEquiv (snd D S) i ((ihom S').obj D)).symm
    ⟨lift (uncurry (𝟙 ((ihom S').obj D))) (fst S' ((ihom S').obj D) ≫ i), by
      rw [lift_snd]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv (snd D S) i _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← uncurry_natural_left, Category.comp_id, uncurry_curry]
    · rw [Category.assoc, lift_snd, whiskerLeft_fst_assoc,
        (sectionSpaceHomEquiv (snd D S) i _ (𝟙 _)).property]
  inv_hom_id := by
    apply uncurry_injective
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc,
      ← sectionSpaceHomEquiv_comp_parameter]
    simp only [Category.comp_id, Equiv.apply_symm_apply, lift_fst]

/-- Canonical simplicial isomorphism identifying sections of the pulled-back product fibration
`pullback.snd (snd D S) i` with `(ihom S').obj D`. -/
@[expose]
def sectionSpacePullbackSndIso (D : SSet.{v}) {S S' : SSet.{v}} (i : S' ⟶ S) :
    sectionSpace (pullback.snd (snd D S) i) (𝟙 S') ≅ (ihom S').obj D :=
  sectionSpacePullbackIso (snd D S) i ≪≫ sectionSpaceSndMapIso D i

/-- Under `sectionSpaceSndIso D S` and `sectionSpacePullbackSndIso D i`, the base-change functor
`sectionSpaceBaseChange (snd D S) i` strictly corresponds to precomposition `(pre i).app D`. -/
theorem sectionSpaceBaseChange_snd_comp_iso (D : SSet.{v}) {S S' : SSet.{v}} (i : S' ⟶ S) :
    sectionSpaceBaseChange (snd D S) i ≫ (sectionSpacePullbackSndIso D i).hom =
      (sectionSpaceSndIso D S).hom ≫ (pre i).app D := by
  apply uncurry_injective
  rw [sectionSpacePullbackSndIso, Iso.trans_hom, ← Category.assoc,
    sectionSpaceBaseChange_comp_pullbackIso, Category.assoc]
  have hL : uncurry ((sectionSpaceRestriction i (snd D S) (𝟙 S) ≫
      eqToHom (congrArg (sectionSpace (snd D S)) (Category.comp_id i))) ≫
      (sectionSpaceSndMapIso D i).hom) =
      (i ▷ sectionSpace (snd D S) (𝟙 S)) ≫
        (sectionSpaceHomEquiv (snd D S) (𝟙 S) _ (𝟙 _)).val ≫ fst D S := by
    dsimp only [sectionSpaceSndMapIso]
    rw [← curry_natural_left, uncurry_curry, ← Category.assoc,
      ← sectionSpaceHomEquiv_comp_parameter]
    simp only [Category.comp_id]
    have hcast : ∀ {b₁ b₂ : S' ⟶ S} (hb : b₁ = b₂)
        (f : sectionSpace (snd D S) (𝟙 S) ⟶ sectionSpace (snd D S) b₁),
        (sectionSpaceHomEquiv (snd D S) b₂ _ (f ≫ eqToHom (congrArg (sectionSpace (snd D S)) hb))).val =
          (sectionSpaceHomEquiv (snd D S) b₁ _ f).val := by
      intro _ _ hb _; subst hb; simp
    rw [hcast (Category.comp_id i), ← Category.id_comp (sectionSpaceRestriction i (snd D S) (𝟙 S)),
      sectionSpaceHomEquiv_comp_restriction, Category.assoc]
  have hR : uncurry ((sectionSpaceSndIso D S).hom ≫ (pre i).app D) =
      (i ▷ sectionSpace (snd D S) (𝟙 S)) ≫
        (sectionSpaceHomEquiv (snd D S) (𝟙 S) _ (𝟙 _)).val ≫ fst D S := by
    rw [uncurry_natural_left, uncurry_pre, ← Category.assoc, whisker_exchange,
      Category.assoc]
    change (i ▷ sectionSpace (snd D S) (𝟙 S)) ≫ uncurry (sectionSpaceSndIso D S).hom = _
    dsimp only [sectionSpaceSndIso]
    rw [uncurry_curry]
  exact hL.trans hR.symm

private theorem small_stdSimplex_ulift (n : ℕ) :
    FunctorToTypes.Small.{u} (Δ[n] : SSet.{u + 1}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u + 1}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem small_of_iso_ulift_nerve {A : Type u} [PartialOrder A] [Finite A]
    {S : SSet.{u + 1}} (eS : S ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A)) :
    FunctorToTypes.Small.{u} S := fun d ↦ by
  let : Small.{u} (((SSet.uliftFunctor.{u + 1, u}).obj (nerve A)).obj d) := small_ulift _
  exact small_of_injective (f := eS.hom.app d) (CategoryTheory.ConcreteCategory.bijective_of_isIso _).1

/-- **Unconditional HTT Proposition 5.5.3.17 (both Clauses (1) and (2)) for product presentable
fibrations `snd D S`** whenever `S` is `u`-small (not necessarily a quasicategory) and
`(ihom S).obj D` is accessible. -/
theorem proposition_5_5_3_17_snd_of_isAccessible_ihom {D S : SSet.{u + 1}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} S] (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (hAccIhom : IsAccessibleQuasicategory.{u, u + 1} ((ihom S).obj D)) :
    PresentableFibrations.IsPresentableFibration.{u, u + 1} (snd D S) ∧
      (IsIndAccessible.{u} (sectionSpace (snd D S) (𝟙 S)) ∧
        AdmitsSmallColimits.{u, u + 1} (sectionSpace (snd D S) (𝟙 S))) ∧
      IsAccessibleLocalization.{u} (cartesianSectionsProperty (snd D S)) ∧
      IsStronglyReflectiveSubcategory.{u, u + 1} (cartesianSectionsProperty (snd D S)) := by
  have hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} (snd D S) :=
    PresentableFibrations.isPresentableFibration_snd_of_presentable D S hD
  let : (sectionSpace (snd D S) (𝟙 S)).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  let : ((ihom S).obj D).Quasicategory := functorSimplicialSet_quasicategory S D
  have hAccS : IsIndAccessible.{u} (sectionSpace (snd D S) (𝟙 S)) :=
    isIndAccessible_iff.2
      (hAccIhom.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso (sectionSpaceSndIso D S).inv))
  have hAccEdge (e : (Δ[1] : SSet.{u + 1}) ⟶ S) :
      IsIndAccessible.{u} (sectionSpace (pullback.snd (snd D S) e) (𝟙 Δ[1])) := by
    have hpe := hp.pullback e
    let : (sectionSpace (pullback.snd (snd D S) e) (𝟙 Δ[1])).Quasicategory :=
      (toScoped hpe).quasicategory_sectionSpace
    let : ((ihom (Δ[1] : SSet.{u + 1})).obj D).Quasicategory :=
      functorSimplicialSet_quasicategory _ D
    have hPres1 : IsPresentableQuasicategory.{u, u + 1} ((ihom (Δ[1] : SSet.{u + 1})).obj D) :=
      hD.finitePosetDiagrams (ULift.{u} (Fin 2)) (stdSimplexIsoULiftNerve 1)
    exact isIndAccessible_iff.2
      (hPres1.1.of_categoricalEquivalences
        (categoricalEquivalences.of_isIso (sectionSpacePullbackSndIso D e).inv))
  have hLeft (e : (Δ[1] : SSet.{u + 1}) ⟶ S) :
      ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction (snd D S) e) := by
    have hpe := hp.pullback e
    let : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := small_stdSimplex_ulift 1
    let : (sectionSpace (pullback.snd (snd D S) e) (𝟙 Δ[1])).Quasicategory :=
      (toScoped hpe).quasicategory_sectionSpace
    let : ((ihom (Δ[1] : SSet.{u + 1})).obj D).Quasicategory :=
      functorSimplicialSet_quasicategory _ D
    obtain ⟨L₀, hL₀, -⟩ :=
      SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint e hD.2
    let L := (sectionSpacePullbackSndIso D e).hom ≫ L₀ ≫ (sectionSpaceSndIso D S).inv
    refine ⟨L, hL₀.of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (sectionSpacePullbackSndIso D e).hom)
      (categoricalEquivalences.of_isIso (sectionSpaceSndIso D S).hom) ?_ ?_⟩
    · have hLcomm : L ≫ (sectionSpaceSndIso D S).hom =
          (sectionSpacePullbackSndIso D e).hom ≫ L₀ := by
        simp [L]
      rw [hLcomm]
      exact AreHomotopic.refl _
    · have hRcomm : edgeRestriction (snd D S) e ≫ (sectionSpacePullbackSndIso D e).hom =
          (sectionSpaceSndIso D S).hom ≫ (pre e).app D :=
        sectionSpaceBaseChange_snd_comp_iso D e
      rw [hRcomm]
      exact AreHomotopic.refl _
  exact ⟨hp,
    proposition_5_5_3_17_of_sectionAccessibility_and_edgeLeftAdjoint hp hAccS hAccEdge hLeft⟩

/-- **Unconditional HTT Proposition 5.5.3.17 (both Clauses (1) and (2)) for product presentable
fibrations over any finite poset**:
for any presentable `D : SSet.{u + 1}` and any finite partial order `A : Type u` with
`eS : S ≅ ulift (nerve A)`, `snd D S : D ⊗ S ⟶ S` is a canonical presentable fibration whose
section space `sectionSpace (snd D S) (𝟙 S)` is literally presentable (`IsIndAccessible ∧
AdmitsSmallColimits`) and whose Cartesian sections form an accessible localization
(`IsAccessibleLocalization`) and strongly reflective subcategory — with **zero** upstream
hypotheses. -/
theorem proposition_5_5_3_17_snd_of_finitePoset {D S : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (A : Type u) [PartialOrder A] [Finite A]
    (eS : S ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve A)) :
    PresentableFibrations.IsPresentableFibration.{u, u + 1} (snd D S) ∧
      (IsIndAccessible.{u} (sectionSpace (snd D S) (𝟙 S)) ∧
        AdmitsSmallColimits.{u, u + 1} (sectionSpace (snd D S) (𝟙 S))) ∧
      IsAccessibleLocalization.{u} (cartesianSectionsProperty (snd D S)) ∧
      IsStronglyReflectiveSubcategory.{u, u + 1} (cartesianSectionsProperty (snd D S)) := by
  let : FunctorToTypes.Small.{u} S := small_of_iso_ulift_nerve eS
  exact proposition_5_5_3_17_snd_of_isAccessible_ihom hD (hD.finitePosetDiagrams A eS).1

/-- **Unconditional HTT Proposition 5.5.3.17 (both Clauses (1) and (2)) over the genuine
non-quasicategory inner horn `Λ[2, 1]`** (following `@Yonoha`'s route in
`higher-topos-theory#1951#issuecomment-8045519342`): transfers presentability from
`(ihom Δ[2]).obj D` across the trivial fibration `(pre (horn 2 1).ι).app D`
(`rlp_monomorphisms_restrictMappingTriangle`). -/
theorem proposition_5_5_3_17_snd_horn_two_one {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    PresentableFibrations.IsPresentableFibration.{u, u + 1} (snd D (Λ[2, 1] : SSet.{u + 1})) ∧
      (IsIndAccessible.{u}
          (sectionSpace (snd D (Λ[2, 1] : SSet.{u + 1})) (𝟙 (Λ[2, 1] : SSet.{u + 1}))) ∧
        AdmitsSmallColimits.{u, u + 1}
          (sectionSpace (snd D (Λ[2, 1] : SSet.{u + 1})) (𝟙 (Λ[2, 1] : SSet.{u + 1})))) ∧
      IsAccessibleLocalization.{u} (cartesianSectionsProperty (snd D (Λ[2, 1] : SSet.{u + 1}))) ∧
      IsStronglyReflectiveSubcategory.{u, u + 1}
        (cartesianSectionsProperty (snd D (Λ[2, 1] : SSet.{u + 1}))) := by
  let : FunctorToTypes.Small.{u} (Λ[2, 1] : SSet.{u + 1}) := fun d ↦ by
    let : Small.{u} ((Δ[2] : SSet.{u + 1}).obj d) := small_stdSimplex_ulift 2 d
    exact small_of_injective (f := Subtype.val) Subtype.val_injective
  let : ((ihom (Δ[2] : SSet.{u + 1})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  let : ((ihom (Λ[2, 1] : SSet.{u + 1})).obj D).Quasicategory :=
    functorSimplicialSet_quasicategory _ D
  have hPres2 : IsPresentableQuasicategory.{u, u + 1} ((ihom (Δ[2] : SSet.{u + 1})).obj D) :=
    hD.finitePosetDiagrams (ULift.{u} (Fin 3)) (stdSimplexIsoULiftNerve 2)
  have hEq : categoricalEquivalences ((pre (horn.{u + 1} 2 1).ι).app D) :=
    categoricalEquivalence_of_rlp_monomorphisms (rlp_monomorphisms_restrictMappingTriangle D)
  have hAcc : IsAccessibleQuasicategory.{u, u + 1} ((ihom (Λ[2, 1] : SSet.{u + 1})).obj D) :=
    hPres2.1.of_categoricalEquivalences hEq
  exact proposition_5_5_3_17_snd_of_isAccessible_ihom hD hAcc

/-- **Unconditional HTT Proposition 5.5.3.17 (both Clauses (1) and (2)) for product presentable
fibrations over every standard simplex `Δ[n]`**. -/
theorem proposition_5_5_3_17_snd_stdSimplex (n : ℕ) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    PresentableFibrations.IsPresentableFibration.{u, u + 1} (snd D (Δ[n] : SSet.{u + 1})) ∧
      (IsIndAccessible.{u} (sectionSpace (snd D (Δ[n] : SSet.{u + 1})) (𝟙 Δ[n])) ∧
        AdmitsSmallColimits.{u, u + 1} (sectionSpace (snd D (Δ[n] : SSet.{u + 1})) (𝟙 Δ[n]))) ∧
      IsAccessibleLocalization.{u} (cartesianSectionsProperty (snd D (Δ[n] : SSet.{u + 1}))) ∧
      IsStronglyReflectiveSubcategory.{u, u + 1}
        (cartesianSectionsProperty (snd D (Δ[n] : SSet.{u + 1}))) :=
  proposition_5_5_3_17_snd_of_finitePoset hD (ULift.{u} (Fin (n + 1))) (stdSimplexIsoULiftNerve n)

end

end HigherToposTheory.LiteralPresentableSections
