module

public import HigherToposTheory.Chapter5.AccKappaSubcategory
public import HigherToposTheory.Chapter5.AccessibleLocalization
public import HigherToposTheory.Chapter5.IndCanonicalRepresentative

import all HigherToposTheory.Chapter3.CatInfinity
import all HigherToposTheory.Chapter5.AccessibleLocalization
import HigherToposTheory.Chapter6.LiteralAccessibility
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Contractible choice and canonical representative for `Ind_κ : Cat_∞ ⟶ Acc_κ`

Completes [HTT Remark 5.4.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=446)
(April 9, 2017, printed p. 428) by instantiating `IndCanonicalRepresentative.LeftAdjointSpace`
directly to the global localization functor `Ind_κ : Cat_∞ ⟶ Acc_κ` of HTT Proposition 5.4.2.17
(`AccessibleLocalization`) and linking `AccessibleLocalization.accKappa κ` into the global
subcategory `HigherToposTheory.accKappa κ ⊆ largeCatInfinity` of HTT Definition 5.4.2.14
(`AccKappaSubcategory`).

## Main results

* `indKappaChoiceSpace` / `indKappaEssSmallChoiceSpace`: the space of choices of the localization
  functor `Ind_κ : Cat_∞ ⟶ Acc_κ` (left adjoints to the compact-objects embedding `θ`) in both
  the literal `catInfinity.{u}` model and the `essSmallCat.{u}` model.
* `trivialKanFibrations_indKappaChoiceSpace`, `kanComplex_indKappaChoiceSpace`,
  `isWeaklyContractible_indKappaChoiceSpace`: `Ind_κ : Cat_∞ ⟶ Acc_κ` is well-defined up to a
  contractible Kan complex of choices.
* `areHomotopic_indKappa_choices`, `nonempty_iso_indKappa_choices_obj`,
  `exists_categoricalEquivalence_indKappa_choices_obj`: any two choices of `Ind_κ` are homotopic,
  so the image of any small `∞`-category `C` is well-defined up to equivalence in `Acc_κ` and
  categorical equivalence of underlying quasicategories.
* `nonempty_iso_indKappa_choice_obj_indObjects`,
  `exists_categoricalEquivalence_indKappa_choice_obj_indObjects`: for *every* choice of `Ind_κ`,
  its value on `C` is equivalent in `Acc_κ` (and categorically equivalent) to the canonical
  HTT Definition 5.3.5.1 representative `indObjects C κ`.
* `indKappa_finiteColimits_canonicalRepresentative`: specialization to small `∞`-categories
  admitting finite colimits (`IsKappaClosed C Cardinal.aleph0`), matching the printed text of
  HTT Remark 5.4.2.18.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.AccessibleLocalization
open HigherToposTheory.IndCanonicalRepresentative
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.IndKappaCanonicalChoice

noncomputable section

/-! ### Section 1: Inclusion of `AccessibleLocalization.accKappa κ` into `largeCatInfinity` and `Acc_κ` -/

set_option backward.isDefEq.respectTransparency false in
/-- Enriched subcategory inclusion of `AccessibleLocalization.accKappaSimplicial κ` into
`catInfinitySimplicial.{u + 1}`. -/
def accKappaToLargeCatSimplicial (κ : Cardinal.{u}) :
    accKappaSimplicial κ ⟶ catInfinitySimplicial.{u + 1} :=
  letI := accKappaEnrichedCategory κ
  { obj := fun C ↦ C.1
    map := fun C D ↦ (accKappaHom κ C D).ι
    map_id := fun _ ↦ rfl
    map_comp := fun _ _ _ ↦ rfl }

/-- Coherent nerve inclusion `AccessibleLocalization.accKappa κ ⟶ largeCatInfinity.{u}`. -/
def accKappaToLargeCat (κ : Cardinal.{u}) :
    AccessibleLocalization.accKappa κ ⟶ largeCatInfinity.{u} :=
  simplicialNerveFunctor.map (accKappaToLargeCatSimplicial κ)

@[simp]
theorem accKappaToLargeCat_vertex (κ : Cardinal.{u}) (v : (AccessibleLocalization.accKappa κ) _⦋0⦌) :
    catInfinity.vertexEquiv ((accKappaToLargeCat κ).app (op ⦋0⦌) v) =
      (coherentNerveVertexEquiv (accKappaSimplicial κ) v).1 := by
  let := accKappaEnrichedCategory κ
  exact coherentNerveVertexEquiv_naturality (accKappaToLargeCatSimplicial κ) v

/-- An isomorphism in `h(AccessibleLocalization.accKappa κ)` induces a categorical equivalence
between the underlying quasicategories. -/
theorem exists_categoricalEquivalence_of_accKappa_iso {κ : Cardinal.{u}}
    {x y : (AccessibleLocalization.accKappa κ) _⦋0⦌}
    (iso : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ e : (coherentNerveVertexEquiv (accKappaSimplicial κ) x).1.1 ⟶
        (coherentNerveVertexEquiv (accKappaSimplicial κ) y).1.1,
      categoricalEquivalences e := by
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  let isoLarge := (SSet.mapHomotopyCategory (accKappaToLargeCat κ)).mapIso iso
  obtain ⟨eEdge, heEdge⟩ := exists_edge_of_homotopyCategory_hom isoLarge.hom
  have hIso : IsIso (HomotopyCategory.homMk eEdge) := by
    rw [heEdge]
    exact isoLarge.isIso_hom
  have hCat := (catInfinity.isIso_homMk_iff_categoricalEquivalences eEdge).1 hIso
  have hx := accKappaToLargeCat_vertex κ x
  have hy := accKappaToLargeCat_vertex κ y
  exact ⟨eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1) hx).symm ≫
      catInfinity.edgeFunctor eEdge ≫
      eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1) hy),
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hCat (categoricalEquivalences.of_isIso _))⟩

/-! ### Section 2: Contractible space of choices for `Ind_κ : Cat_∞ ⟶ Acc_κ` (literal `catInfinity.{u}`) -/

theorem exists_leftAdjoint_indKappaFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    ∃ f, IsQuasicategoryLeftAdjoint f (accKappaCompactToUliftCatInfinity κ) :=
  ⟨indKappaFunctor κ hκ, isQuasicategoryLeftAdjoint_indKappaFunctor κ hκ⟩

/-- **HTT Remark 5.4.2.18** (literal `catInfinity.{u}` model): the space of choices of the
localization functor `Ind_κ : ulift(catInfinity.{u}) ⟶ Acc_κ` (left adjoints to the compact-objects
embedding `accKappaCompactToUliftCatInfinity κ` equipped with coherent unit data). -/
abbrev indKappaChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) : SSet.{u + 2} :=
  letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  LeftAdjointSpace (accKappaCompactToUliftCatInfinity κ) (exists_leftAdjoint_indKappaFunctor κ hκ)

/-- The space of choices of `Ind_κ : Cat_∞ ⟶ Acc_κ` admits a trivial Kan fibration to `Δ[0]`. -/
theorem trivialKanFibrations_indKappaChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (indKappaChoiceSpace κ hκ)) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact trivialKanFibrations_leftAdjointSpace (exists_leftAdjoint_indKappaFunctor κ hκ)

/-- The space of choices of `Ind_κ : Cat_∞ ⟶ Acc_κ` is a Kan complex. -/
theorem kanComplex_indKappaChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (indKappaChoiceSpace κ hκ).KanComplex := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact kanComplex_leftAdjointSpace (exists_leftAdjoint_indKappaFunctor κ hκ)

/-- **HTT Remark 5.4.2.18**: `Ind_κ : Cat_∞ ⟶ Acc_κ` is well-defined up to a contractible space
of choices (`indKappaChoiceSpace κ hκ` is a weakly contractible Kan complex). -/
theorem isWeaklyContractible_indKappaChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsWeaklyContractible (indKappaChoiceSpace κ hκ) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact isWeaklyContractible_leftAdjointSpace (exists_leftAdjoint_indKappaFunctor κ hκ)

/-- The vertices of `indKappaChoiceSpace κ hκ` realize precisely the left adjoints to
`accKappaCompactToUliftCatInfinity κ`. -/
theorem indKappaChoiceSpace_exists_functor_eq_iff (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (F : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ AccessibleLocalization.accKappa κ) :
    (∃ v : (indKappaChoiceSpace κ hκ) _⦋0⦌,
      letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
        (quasicategory_ulift_iff _).2 inferInstance
      LeftAdjointSpace.functor v = F) ↔
      IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact LeftAdjointSpace.exists_functor_eq_iff (exists_leftAdjoint_indKappaFunctor κ hκ) F

/-- Every vertex of `indKappaChoiceSpace κ hκ` carries a localization functor `Cat_∞ ⟶ Acc_κ`. -/
theorem indKappaChoiceSpace_isLocalizationFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (v : (indKappaChoiceSpace κ hκ) _⦋0⦌) :
    letI : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    IsLocalizationFunctor (LeftAdjointSpace.functor v) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact LeftAdjointSpace.isLocalizationFunctor_functor
    (isFullyFaithful_accKappaCompactToUliftCatInfinity κ) v

/-- Any two choices of `Ind_κ : Cat_∞ ⟶ Acc_κ` (left adjoints to
`accKappaCompactToUliftCatInfinity κ`) are homotopic. -/
theorem areHomotopic_indKappa_choices {κ : Cardinal.{u}}
    {F F' : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ))
    (hF' : IsQuasicategoryLeftAdjoint F' (accKappaCompactToUliftCatInfinity κ)) :
    AreHomotopic F F' := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact areHomotopic_leftAdjoint hF hF'

/-- For any two choices `F, F'` of `Ind_κ : Cat_∞ ⟶ Acc_κ` and any small `∞`-category `C₀`,
their values on `C₀` are isomorphic in `h(Acc_κ)`. -/
theorem nonempty_iso_indKappa_choices_obj {κ : Cardinal.{u}}
    {F F' : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ))
    (hF' : IsQuasicategoryLeftAdjoint F' (accKappaCompactToUliftCatInfinity κ))
    (C₀ : SmallQuasicategory.{u}) :
    Nonempty
      (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀))) ≅
        HomotopyCategory.mk (F'.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))) := by
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u}).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact nonempty_iso_leftAdjoint_obj hF hF' (ULift.up (catInfinity.vertexEquiv.symm C₀))

/-- For any two choices `F, F'` of `Ind_κ : Cat_∞ ⟶ Acc_κ` and any small `∞`-category `C₀`,
the underlying quasicategories of `F(C₀)` and `F'(C₀)` are categorically equivalent. -/
theorem exists_categoricalEquivalence_indKappa_choices_obj {κ : Cardinal.{u}}
    {F F' : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ))
    (hF' : IsQuasicategoryLeftAdjoint F' (accKappaCompactToUliftCatInfinity κ))
    (C₀ : SmallQuasicategory.{u}) :
    ∃ e : (coherentNerveVertexEquiv (accKappaSimplicial κ)
        (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))).1.1 ⟶
      (coherentNerveVertexEquiv (accKappaSimplicial κ)
        (F'.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))).1.1,
      categoricalEquivalences e := by
  obtain ⟨iso⟩ := nonempty_iso_indKappa_choices_obj hF hF' C₀
  exact exists_categoricalEquivalence_of_accKappa_iso iso

/-- **HTT Remark 5.4.2.18** (canonical representative for *every* choice of `Ind_κ`):
for every left adjoint `F : ulift(catInfinity.{u}) ⟶ Acc_κ` to `accKappaCompactToUliftCatInfinity κ`
and every small `∞`-category `C₀`, the value `F(C₀)` is equivalent in `Acc_κ` (isomorphic in
`h(Acc_κ)`) to the canonical HTT Definition 5.3.5.1 representative `indObjectsAccKappa C₀.1 hκ`. -/
theorem nonempty_iso_indKappa_choice_obj_indObjects {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {F : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ))
    (C₀ : SmallQuasicategory.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    Nonempty
      (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀))) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa C₀.1 hκ))) := by
  let : C₀.1.Quasicategory := C₀.2
  obtain ⟨e₁⟩ := nonempty_iso_indKappa_choices_obj hF
    (isQuasicategoryLeftAdjoint_indKappaFunctor κ hκ) C₀
  obtain ⟨e₂⟩ := indKappaFunctor_obj_iso_indObjects hκ C₀
  exact ⟨e₁.trans e₂⟩

/-- **HTT Remark 5.4.2.18** (underlying categorical equivalence with Definition 5.3.5.1):
for every choice `F` of `Ind_κ : Cat_∞ ⟶ Acc_κ` and every small `∞`-category `C₀`, the underlying
quasicategory of `F(C₀)` is categorically equivalent to `indObjects C₀.1 κ`. -/
theorem exists_categoricalEquivalence_indKappa_choice_obj_indObjects {κ : Cardinal.{u}}
    (hκ : κ.IsRegular)
    {F : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ))
    (C₀ : SmallQuasicategory.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    ∃ e : (coherentNerveVertexEquiv (accKappaSimplicial κ)
        (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))).1.1 ⟶
      (indObjects C₀.1 κ : SSet.{u + 1}),
      categoricalEquivalences e := by
  let : C₀.1.Quasicategory := C₀.2
  obtain ⟨iso⟩ := nonempty_iso_indKappa_choice_obj_indObjects hκ hF C₀
  obtain ⟨e, he⟩ := exists_categoricalEquivalence_of_accKappa_iso iso
  have hTarget :
      (coherentNerveVertexEquiv (accKappaSimplicial κ)
        ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa C₀.1 hκ))).1.1 = (indObjects C₀.1 κ : SSet.{u + 1}) :=
    congrArg (fun X : AccKappaObject.{u} κ ↦ X.1.1)
      ((coherentNerveVertexEquiv (accKappaSimplicial κ)).apply_symm_apply
        (indObjectsAccKappa C₀.1 hκ))
  exact ⟨e ≫ (eqToIso hTarget).hom,
    categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)⟩

/-- **HTT Remark 5.4.2.18** (summary for a small `∞`-category admitting finite colimits):
the functor `Ind_κ : Cat_∞ ⟶ Acc_κ` is well-defined up to a contractible Kan complex of choices;
if `C₀` is a small `∞`-category admitting finite colimits (`IsKappaClosed C₀.1 ℵ₀`), then its image
under any choice of `Ind_κ` is well-defined up to equivalence in `Acc_κ` (and categorical
equivalence of underlying quasicategories), and HTT Definition 5.3.5.1 produces the canonical
representative `indObjects C₀.1 κ` for this image (preserving all finite colimits when `κ = ℵ₀`). -/
theorem indKappa_finiteColimits_canonicalRepresentative (κ : Cardinal.{u}) (hκ : κ.IsRegular)
    (C₀ : SmallQuasicategory.{u})
    (hC₀ : letI : C₀.1.Quasicategory := C₀.2; IsKappaClosed C₀.1 Cardinal.aleph0.{u}) :
    letI : C₀.1.Quasicategory := C₀.2
    ((indKappaChoiceSpace κ hκ).KanComplex ∧
      IsWeaklyContractible (indKappaChoiceSpace κ hκ)) ∧
    (∀ {F : (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
        AccessibleLocalization.accKappa κ},
      IsQuasicategoryLeftAdjoint F (accKappaCompactToUliftCatInfinity κ) →
      Nonempty
        (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀))) ≅
          HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
            (indObjectsAccKappa C₀.1 hκ))) ∧
      ∃ e : (coherentNerveVertexEquiv (accKappaSimplicial κ)
          (F.app (op ⦋0⦌) (ULift.up (catInfinity.vertexEquiv.symm C₀)))).1.1 ⟶
        (indObjects C₀.1 κ : SSet.{u + 1}),
        categoricalEquivalences e) ∧
    IsFreeKappaFilteredCocompletion.{u, u, u + 1} κ (indYonedaEmbedding C₀.1 κ hκ) ∧
    (∀ {K : SSet.{u}} [K.Finite] (p : K ⟶ C₀.1),
      ∃ c : simplicialRightCone K ⟶ C₀.1,
        simplicialRightConeDiagram.app K ≫ c = p ∧
          IsColimitDiagram c ∧
          IsColimitDiagram ((uliftJoinStdIso.{u, u + 1} K ⦋0⦌).inv ≫
            (SSet.uliftFunctor.{u + 1, u}).map c ≫
              indYonedaEmbedding C₀.1 Cardinal.aleph0.{u} Cardinal.isRegular_aleph0)) := by
  let : C₀.1.Quasicategory := C₀.2
  refine ⟨⟨kanComplex_indKappaChoiceSpace κ hκ, isWeaklyContractible_indKappaChoiceSpace κ hκ⟩,
    fun hF ↦ ⟨nonempty_iso_indKappa_choice_obj_indObjects hκ hF C₀,
      exists_categoricalEquivalence_indKappa_choice_obj_indObjects hκ hF C₀⟩,
    isFreeCocompletion_indYonedaEmbedding C₀.1 κ hκ,
    (canonicalRepresentative_finiteColimits C₀.1 hC₀).2⟩

/-! ### Section 3: Contractible space of choices on the `essSmallCat.{u}` model -/

theorem exists_leftAdjoint_indKappaEssSmallFunctor (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    ∃ f, IsQuasicategoryLeftAdjoint f (accKappaCompactFunctor κ) :=
  ⟨indKappaEssSmallFunctor κ hκ, isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor κ hκ⟩

/-- **HTT Remark 5.4.2.18** (`essSmallCat.{u}` model): the space of choices of
`Ind_κ : essSmallCat.{u} ⟶ Acc_κ` (left adjoints to `accKappaCompactFunctor κ`). -/
abbrev indKappaEssSmallChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) : SSet.{u + 2} :=
  letI : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  LeftAdjointSpace (accKappaCompactFunctor κ)
    (exists_leftAdjoint_indKappaEssSmallFunctor κ hκ)

theorem trivialKanFibrations_indKappaEssSmallChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from (indKappaEssSmallChoiceSpace κ hκ)) := by
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact trivialKanFibrations_leftAdjointSpace (exists_leftAdjoint_indKappaEssSmallFunctor κ hκ)

theorem kanComplex_indKappaEssSmallChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    (indKappaEssSmallChoiceSpace κ hκ).KanComplex := by
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact kanComplex_leftAdjointSpace (exists_leftAdjoint_indKappaEssSmallFunctor κ hκ)

theorem isWeaklyContractible_indKappaEssSmallChoiceSpace (κ : Cardinal.{u}) (hκ : κ.IsRegular) :
    IsWeaklyContractible (indKappaEssSmallChoiceSpace κ hκ) := by
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact isWeaklyContractible_leftAdjointSpace (exists_leftAdjoint_indKappaEssSmallFunctor κ hκ)

theorem areHomotopic_indKappaEssSmall_choices {κ : Cardinal.{u}}
    {F F' : essSmallCat.{u} ⟶ AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactFunctor κ))
    (hF' : IsQuasicategoryLeftAdjoint F' (accKappaCompactFunctor κ)) :
    AreHomotopic F F' := by
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  exact areHomotopic_leftAdjoint hF hF'

/-- For every choice `F : essSmallCat.{u} ⟶ Acc_κ` of `Ind_κ` and every essentially `u`-small
`∞`-category `C` with small model `C₀ ≃ C`, `F(C)` is equivalent in `Acc_κ` to
`indObjectsAccKappa C₀ hκ`. -/
theorem nonempty_iso_indKappaEssSmall_choice_obj_indObjects {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {F : essSmallCat.{u} ⟶ AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactFunctor κ))
    (C : EssSmallCatObject.{u}) {C₀ : SSet.{u}} [C₀.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ C.1.1) (he : categoricalEquivalences e) :
    Nonempty
      (HomotopyCategory.mk (F.app (op ⦋0⦌)
          ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C)) ≅
        HomotopyCategory.mk ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa C₀ hκ))) := by
  let : essSmallCat.{u}.Quasicategory := essSmallCat_quasicategory.{u}
  let : (AccessibleLocalization.accKappa κ).Quasicategory := accKappa_quasicategory κ
  obtain ⟨e₁⟩ := nonempty_iso_leftAdjoint_obj hF
    (isQuasicategoryLeftAdjoint_indKappaEssSmallFunctor κ hκ)
    ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C)
  obtain ⟨e₂⟩ := indKappaEssSmallFunctor_obj_iso_indObjects hκ C e he
  exact ⟨e₁.trans e₂⟩

/-- Underlying categorical equivalence between `F(C)` and `indObjects C₀ κ` for every choice
`F : essSmallCat.{u} ⟶ Acc_κ`. -/
theorem exists_categoricalEquivalence_indKappaEssSmall_choice_obj_indObjects {κ : Cardinal.{u}}
    (hκ : κ.IsRegular)
    {F : essSmallCat.{u} ⟶ AccessibleLocalization.accKappa κ}
    (hF : IsQuasicategoryLeftAdjoint F (accKappaCompactFunctor κ))
    (C : EssSmallCatObject.{u}) {C₀ : SSet.{u}} [C₀.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 1, u}).obj C₀ ⟶ C.1.1) (he : categoricalEquivalences e) :
    ∃ eqv : (coherentNerveVertexEquiv (accKappaSimplicial κ)
        (F.app (op ⦋0⦌) ((coherentNerveVertexEquiv essSmallCatSimplicial.{u}).symm C))).1.1 ⟶
      (indObjects C₀ κ : SSet.{u + 1}),
      categoricalEquivalences eqv := by
  obtain ⟨iso⟩ := nonempty_iso_indKappaEssSmall_choice_obj_indObjects hκ hF C e he
  obtain ⟨eqv, heqv⟩ := exists_categoricalEquivalence_of_accKappa_iso iso
  have hTarget :
      (coherentNerveVertexEquiv (accKappaSimplicial κ)
        ((coherentNerveVertexEquiv (accKappaSimplicial κ)).symm
          (indObjectsAccKappa C₀ hκ))).1.1 = (indObjects C₀ κ : SSet.{u + 1}) :=
    congrArg (fun X : AccKappaObject.{u} κ ↦ X.1.1)
      ((coherentNerveVertexEquiv (accKappaSimplicial κ)).apply_symm_apply
        (indObjectsAccKappa C₀ hκ))
  exact ⟨eqv ≫ (eqToIso hTarget).hom,
    categoricalEquivalences.comp_mem _ _ heqv (categoricalEquivalences.of_isIso _)⟩

end

end HigherToposTheory.IndKappaCanonicalChoice
