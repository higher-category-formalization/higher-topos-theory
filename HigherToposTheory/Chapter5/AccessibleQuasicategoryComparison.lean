module

public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter5.AccessibleFunctorIndExtension
import all HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import all HigherToposTheory.Chapter5.IndDegreewiseSmallMappingSpaces
import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
import HigherToposTheory.Chapter5.CompactPresheaves

/-!
# Accessibility through a compact generator and through an Ind-presentation

[HTT Definition 5.4.2.1 and Proposition 5.4.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441).
The Book defines a `κ`-accessible quasicategory through a small fully faithful
generator of `κ`-compact objects (`IsKappaAccessibleQuasicategory`), and
accessibility and presentability (HTT Definition 5.5.0.1) on top of it
(`IsAccessibleQuasicategory`, `IsPresentableQuasicategory`). The Ind-presentation
form `IsKappaAccessibleQuasicategoryInAmbient` asks for a categorical equivalence
from the literal Ind-category `Ind_κ(A)` of a small quasicategory `A`.

Here the two forms are compared for every quasicategory in a universe that contains
the original Ind-categories (`SSet.{max (u + 1) w}`), at every regular rank:

- `isKappaAccessibleQuasicategory_iff_inAmbient`;
- `isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory`;
- `isPresentableQuasicategory_iff_isIndPresentableQuasicategory`.

Only the equivalence (1) ⇔ (3) of HTT Proposition 5.4.2.2 is proved here; clause (2),
about the full subcategory of all `κ`-compact objects, is not stated.

As an application, HTT Proposition 5.4.4.3 is stated for the Book's accessibility
predicate (`isAccessibleQuasicategory_ihom`).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

open IndAmbient (ambientInd ambientSource ambientYoneda lift small_lift)

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.4.2.2, (3) ⇒ (1). A small fully faithful generator of
`κ`-compact objects, through which every object is a small `κ`-filtered colimit,
gives a categorical equivalence from the literal Ind-category of a small
quasicategory. -/
theorem IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{v}}
    (h : IsKappaAccessibleQuasicategory.{max (u + 1) w, v, u} C κ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ := by
  obtain ⟨hCol, B, hB, hBs, f, hff, hc, hpres⟩ := h
  have hκ := hCol.isRegular
  let P : ObjectProperty C.HomotopyCategory := fun z ↦
    ∃ b : B _⦋0⦌, Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) b) ≅ z)
  have hP (b : B _⦋0⦌) : P (HomotopyCategory.mk (f.app (op ⦋0⦌) b)) := ⟨b, ⟨Iso.refl _⟩⟩
  let Q := fullSubcategory C P
  let m : B ⟶ (Q : SSet.{max (u + 1) w}) :=
    Subcomplex.lift f (range_le_fullSubcategory_of_vertices P f hP)
  have hm : m ≫ Q.ι = f := Subcomplex.lift_ι _ _
  have hmeq : categoricalEquivalences m := by
    apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    apply (SimplicialMap.isGeometricEquivalence_iff m).2
    constructor
    · apply (fullyFaithful_iff_geometric m).2
      intro x y
      have h := (fullyFaithful_iff_geometric f).1 hff x y
      rw [← hm, rightMappingSpaceMap_comp_book] at h
      let : simplicialGeometricWeakEquivalences.{max (u + 1) w}.HasTwoOutOfThreeProperty := by
        rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
        infer_instance
      exact simplicialGeometricWeakEquivalences.of_postcomp _ _
        ((fullyFaithful_iff_geometric Q.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _) h
    · refine ⟨fun z ↦ ?_⟩
      let y := HomotopyCategory.objEquiv z
      obtain ⟨b, ⟨i⟩⟩ := (mem_fullSubcategory_obj_zero P y.val).1 y.property
      have hb : (m.app (op ⦋0⦌) b).val = f.app (op ⦋0⦌) b := rfl
      obtain ⟨hQ⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
      exact ⟨HomotopyCategory.mk b,
        ⟨hQ.preimageIso (eqToIso (congrArg HomotopyCategory.mk hb) ≪≫ i)⟩⟩
  have h31 := (isKappaAccessibleQuasicategory_tfae_in_ambient.{u, v, w} C hκ).out 3 1
  refine h31.1
    ⟨(CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).1 hCol, P,
      ⟨B, hBs, hB, m, hmeq⟩, ?_, ?_⟩
  · intro x
    obtain ⟨b, ⟨i⟩⟩ := (mem_fullSubcategory_obj_zero P x.val).1 x.property
    have hb : IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const (f.app (op ⦋0⦌) b)) κ :=
      (isSmallKappaCompact_iff_isKappaCompactObject hCol _).2
        (by rw [SSet.yonedaEquiv_const]; exact hc b)
    exact @isSmallKappaCompact_of_retract.{max (u + 1) w, v, u} _ _ _ _ _ i.symm.retract hb
  · intro R hrep hclosed hbase y
    obtain ⟨K, hK, hKf, d, c, hcd, hcol, ⟨i⟩⟩ := hpres y
    have happex : colimitConeApex c = c.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
      SSet.yonedaEquiv_comp _ _
    refine hrep ⟨eqToIso (congrArg HomotopyCategory.mk happex) ≪≫ i⟩ ?_
    have := hK
    refine hclosed hKf c hcol fun k ↦ ?_
    rw [hcd]
    exact hbase ⟨f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k),
      (mem_fullSubcategory_obj_zero P _).2 (hP _)⟩

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.4.2.2, (1) ⇒ (3). A categorical equivalence from the
literal Ind-category of a small quasicategory exhibits the Book's compact-generator
form of `κ`-accessibility: the Yoneda vertices form a small fully faithful
generator of `κ`-compact objects, and every object is the apex of a small
`κ`-filtered colimit of Yoneda vertices. -/
theorem IsKappaAccessibleQuasicategoryInAmbient.isKappaAccessibleQuasicategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, v, u} C κ := by
  have h12 := (isKappaAccessibleQuasicategory_tfae_in_ambient.{u, v, w} C hκ).out 1 2
  have hC' : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u}
      C κ := (h12.1 h).2.1
  have hC := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hC'
  obtain ⟨A, _, e, he⟩ := h
  let : (ambientSource.{u, w} A).Quasicategory := (quasicategory_ulift_iff _).2
    ((quasicategory_ulift_iff A).2 inferInstance)
  let : (ambientInd.{u, v, w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hcont : PreservesSmallKappaFilteredColimits.{max (u + 1) w, v, u} e κ :=
    fun _ c hc ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc
  have he' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he
  obtain ⟨hff, hcompact, -⟩ :=
    (IndAmbient.printedInd_equivalenceCriterion_in_ambient hκ e hC' hcont).2.1 he'
  have hsmall : FunctorToTypes.Small.{u} (ambientSource.{u, w} A) := by
    let : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj A) := fun d ↦
      inferInstanceAs (Small.{u} (ULift.{u + 1} (A.obj d)))
    exact small_lift _
  refine ⟨hC, ambientSource.{u, w} A, inferInstance, hsmall, ambientYoneda hκ ≫ e, hff,
    fun a ↦ ?_, fun x ↦ ?_⟩
  · have hx : IsSmallKappaCompact.{max (u + 1) w, v, u}
        (SSet.const ((ambientYoneda hκ ≫ e).app (op ⦋0⦌) a)) κ :=
      (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).2 (hcompact a)
    have := (isSmallKappaCompact_iff_isKappaCompactObject hC _).1 hx
    rwa [SSet.yonedaEquiv_const] at this
  · let hEss := ((SimplicialMap.isGeometricEquivalence_iff e).1 he').2
    obtain ⟨z, ⟨i⟩⟩ := (essImage_vertex e x).1 (hEss.mem_essImage (HomotopyCategory.mk x))
    obtain ⟨I, hI, hIf, d, c, hd, hc, hz⟩ :=
      IndAmbient.ambientInd_hasSmallKappaFilteredPresentation hκ z
    have happex : (c ≫ e).app (op ⦋0⦌) (simplicialRightConeVertex I) =
        e.app (op ⦋0⦌) z := by
      rw [← hz]
      exact (congrArg (e.app (op ⦋0⦌)) (SSet.yonedaEquiv_comp _ _)).symm
    refine ⟨I, hI, hIf, d, c ≫ e, ?_,
      (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc,
      ⟨eqToIso (congrArg HomotopyCategory.mk happex) ≪≫ i⟩⟩
    rw [← Category.assoc, hd, Category.assoc]

/-- HTT Proposition 5.4.2.2, (1) ⇔ (3), at a fixed regular rank: the Book's
compact-generator form of `κ`-accessibility agrees with the Ind-presentation form.
Clause (2) of 5.4.2.2, about the full subcategory of all `κ`-compact objects, is not
stated here. -/
theorem isKappaAccessibleQuasicategory_iff_inAmbient
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{max (u + 1) w, v, u} C κ ↔
      IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ :=
  ⟨IsKappaAccessibleQuasicategory.isKappaAccessibleQuasicategoryInAmbient,
    IsKappaAccessibleQuasicategoryInAmbient.isKappaAccessibleQuasicategory hκ⟩

/-- HTT Definition 5.4.2.1: the Book's accessibility predicate agrees with
accessibility through a literal Ind-presentation at a small regular rank. -/
theorem isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory
    (C : SSet.{max (u + 1) w}) [C.Quasicategory] :
    IsAccessibleQuasicategory.{u, max (u + 1) w} C ↔ IsIndAccessibleQuasicategory.{u, w} C := by
  constructor
  · rintro ⟨-, κ, hκ⟩
    exact ⟨κ, hκ.1.isRegular, hκ.isKappaAccessibleQuasicategoryInAmbient⟩
  · rintro ⟨κ, hκ, h⟩
    exact ⟨fun x y ↦ h.locallySmall x y, κ, h.isKappaAccessibleQuasicategory hκ⟩

/-- HTT Definition 5.5.0.1: the Book's presentability predicate agrees with
presentability through a literal Ind-presentation. -/
theorem isPresentableQuasicategory_iff_isIndPresentableQuasicategory
    (C : SSet.{max (u + 1) w}) [C.Quasicategory] :
    IsPresentableQuasicategory.{u, max (u + 1) w} C ↔ IsIndPresentableQuasicategory.{u, w} C :=
  (isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory C).and Iff.rfl

/-- **HTT Proposition 5.4.4.3** for the Book's accessibility predicate: the
function quasicategory from a small simplicial set to an accessible quasicategory
is accessible. -/
theorem isAccessibleQuasicategory_ihom
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (h : IsAccessibleQuasicategory.{u, max (u + 1) w} C) :
    IsAccessibleQuasicategory.{u, max (u + 1) w} ((ihom K).obj C) := by
  obtain ⟨κ, hκ, A, hA, e, he⟩ := (isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory C).1 h
  obtain ⟨τ, hτ, B, hB, F, hF⟩ :=
    FunctorAccessibility.isAccessibleQuasicategory_functor_of_liftedIndPresentation (K := K) hκ e he
  exact (isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory _).2 ⟨τ, hτ, B, hB, F, hF⟩

end

end HigherToposTheory
