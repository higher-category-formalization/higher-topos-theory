module

public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
public import HigherToposTheory.Chapter5.ProjectiveGenerators
public import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter5.GeneratedLocalSmallness
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import all HigherToposTheory.Chapter5.FreeCocompletionProperty

/-!
# Product-preserving presheaves are compactly generated

[HTT Proposition 5.5.8.10 (6)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=526) and the
last sentence of [HTT Proposition 5.5.8.25
(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=532), April 9, 2017, printed pp. 508 and
514. By HTT Definition 5.5.7.1 an ∞-category is `κ`-compactly generated if it is presentable and
`κ`-accessible, and compactly generated if this holds for `κ = ℵ₀`.

## Main results

* `isKappaCompactlyGeneratedQuasicategory_iff_isIndKappaAccessible`: `C` is `κ`-compactly generated
  if and only if it has small colimits and is equivalent to `Ind_κ(C₀)` for a small ∞-category `C₀`.
  So the definition in `Chapter5/CompactlyGeneratedCategories` agrees with the printed one, where
  accessibility is that of HTT Definition 5.4.2.1.
* `isCompactlyGeneratedQuasicategory_productPreservingPresheaves`: if `A` is a small ∞-category with
  finite coproducts, then `P_Σ(A)` is compactly generated. It is `κ`-compactly generated for every
  small regular cardinal `κ`, and `isIndKappaAccessible_productPreservingPresheaves` gives the
  equivalence with some `Ind_κ(A₀)`.
* `IsSetOfCompactProjectiveGenerators.isCompactlyGeneratedQuasicategory`: an ∞-category with small
  colimits and a set of compact projective generators is compactly generated.

## Proof

The reflector `P(A) ⟶ P_Σ(A)` preserves filtered colimits, also as an endofunctor of `P(A)`. So it
carries compact objects to compact objects, and a presentation of the presheaves as filtered
colimits of compact ones to such a presentation in `P_Σ(A)`. An ∞-category with a set of compact
projective generators is equivalent to `P_Σ(D)` for a small ∞-category `D`.

## Small mapping spaces

By HTT Definition 5.5.8.18 an object `x` of `C` is projective if the functor `C ⟶ S` corepresented
by `x` preserves geometric realizations. Here `S` is the ∞-category of small spaces. For compact
objects (HTT Definition 5.3.4.5) and in Proposition 5.5.8.25 (2) HTT prints the ∞-category of large
spaces instead. So the mapping spaces out of a projective object are essentially small by
definition. The predicate `IsProjectiveObject` does not contain this condition, and
`isProjectiveObject_and_isEssentiallySmallSpace_iff` in `Chapter5/SmallProjectiveObjects` shows that
the two conditions together are the printed definition.

In the theorems on compact projective generators the condition is the hypothesis `hsmall`, for the
generators only. It implies that `C` is locally small, so a small model `D` of the finite coproducts
of generators exists. By `isCompactlyGeneratedQuasicategory_iff` compact generation is equivalent to
the hypothesis.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u + 1}} {κ : Cardinal.{u}}

/-! ### Definition 5.5.7.1 in terms of `Ind_κ` -/

/-- **HTT Definition 5.5.7.1** with accessibility in the sense of Definition 5.4.2.1: `C` is
`κ`-compactly generated if and only if it has small colimits and there are a small ∞-category `C₀`
and an equivalence `Ind_κ(C₀) ⟶ C`. -/
theorem isKappaCompactlyGeneratedQuasicategory_iff_isIndKappaAccessible [C.Quasicategory] :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ ↔
      AdmitsSmallColimits.{u, u + 1} C ∧ IsIndKappaAccessible.{u} C κ :=
  ⟨fun h ↦ ⟨h.1.2, isIndKappaAccessible_iff.2 h.2⟩, fun h ↦
    have h' := isIndKappaAccessible_iff.1 h.2
    ⟨isPresentableQuasicategory_iff_isIndAccessible.2 ⟨⟨κ, h.2⟩, h.1⟩, h'⟩⟩

/-- Being `κ`-compactly generated is invariant under equivalences of ∞-categories. -/
theorem IsKappaCompactlyGeneratedQuasicategory.of_categoricalEquivalences [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e)
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} C κ) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} D κ :=
  ⟨hC.1.of_categoricalEquivalences he,
    isKappaAccessibleQuasicategory_of_categoricalEquivalences he hC.2⟩

/-! ### Presheaves -/

/-- The ∞-category of presheaves on a small simplicial set is `κ`-compactly generated, for every
small regular cardinal `κ`. -/
theorem isKappaCompactlyGeneratedQuasicategory_printedPresheaves (A : SSet.{u})
    (hκ : κ.IsRegular) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1} (printedPresheaves A) κ :=
  ⟨isPresentableQuasicategory_printedPresheaves A,
    isKappaAccessibleQuasicategory_printedPresheaves A hκ⟩

section Small

variable {A : SSet.{u}} [A.Quasicategory]

/-- Let `A` be a small ∞-category with finite coproducts. Then `P_Σ(A)` is `κ`-compactly generated
for every small regular cardinal `κ`. -/
theorem isKappaCompactlyGeneratedQuasicategory_productPreservingPresheaves
    (hA : AdmitsKappaSmallCoproducts A Cardinal.aleph0.{u}) (hκ : κ.IsRegular) :
    IsKappaCompactlyGeneratedQuasicategory.{u, u + 1}
      (productPreservingPresheaves A : SSet.{u + 1}) κ := by
  have : (productPreservingPresheaves A : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hP := isPresentableQuasicategory_printedPresheaves A
  obtain ⟨L, hL, hLc⟩ := exists_accessibleLocalization_productPreservingPresheaves hA
  have hι : SimplicialMap.IsFullyFaithful (productPreservingPresheaves A).ι :=
    isFullyFaithful_fullSubcategory_ι _
  have hacc := hL.isKappaAccessibleQuasicategory hι hP.1.1 hP.2
    (isKappaAccessibleQuasicategory_printedPresheaves A hκ)
    ⟨hLc.1, hLc.2, hκ, fun _ d ↦ hP.2 d, fun hK _ hq ↦
      isColimitDiagram_comp_productPreservingReflector hL hK.isSifted hq⟩
  exact ⟨⟨⟨locallySmall_of_isKappaAccessible hacc, κ, hacc⟩, fun {_} _ d ↦
    admitsSmallColimits_productPreservingPresheaves hA ‹_› d⟩, hacc⟩

/-- **HTT Proposition 5.5.8.10 (6).** Let `A` be a small ∞-category with finite coproducts. Then
`P_Σ(A)` is compactly generated. -/
theorem isCompactlyGeneratedQuasicategory_productPreservingPresheaves
    (hA : AdmitsKappaSmallCoproducts A Cardinal.aleph0.{u}) :
    IsCompactlyGeneratedQuasicategory.{u, u + 1} (productPreservingPresheaves A : SSet.{u + 1}) :=
  isKappaCompactlyGeneratedQuasicategory_productPreservingPresheaves hA Cardinal.isRegular_aleph0

/-- **HTT Proposition 5.5.8.10 (6)**, with accessibility in the sense of Definition 5.4.2.1: for a
small ∞-category `A` with finite coproducts, `P_Σ(A)` is equivalent to `Ind_κ(A₀)` for a small
∞-category `A₀`. This holds for every small regular cardinal `κ`; compact generation is the case
`κ = ℵ₀`. -/
theorem isIndKappaAccessible_productPreservingPresheaves
    (hA : AdmitsKappaSmallCoproducts A Cardinal.aleph0.{u}) (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (productPreservingPresheaves A : SSet.{u + 1}) κ := by
  have : (productPreservingPresheaves A : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact isIndKappaAccessible_iff.2
    (isKappaCompactlyGeneratedQuasicategory_productPreservingPresheaves hA hκ).2

end Small

/-! ### Compact projective generators -/

namespace IsSetOfCompactProjectiveGenerators

variable [C.Quasicategory] {S : ObjectProperty C.HomotopyCategory}

/-- If the mapping spaces out of the compact projective generators are essentially small, then `C`
is locally small. -/
theorem isLocallySmallQuasicategory (hS : IsSetOfCompactProjectiveGenerators S)
    (hsmall : ∀ x y : C _⦋0⦌, S (HomotopyCategory.mk x) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    IsLocallySmallQuasicategory.{u, u + 1} C :=
  IsGeneratedUnderColimits.isLocallySmallQuasicategory (j := (fullSubcategory C S).ι) hS.generates
    fun s y ↦ hsmall _ y ((mem_fullSubcategory_obj_zero S _).1 s.2)

/-- **HTT Proposition 5.5.8.25 (1), existence of the small model.** Let `C` have small colimits, and
let `S` be a set of compact projective generators with essentially small mapping spaces out of its
objects. Then the full subcategory `C⁰` on the finite coproducts of objects of `S` has a small model
`D`, and the left derived functor `F : P_Σ(D) ⟶ C` of the inclusion is an equivalence.
By `isEquivalence_of_isSmallModel` the last statement holds for every small model `D` of `C⁰`. -/
theorem exists_equivalence_of_isEssentiallySmallSpace (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (hsmall : ∀ x y : C _⦋0⦌, S (HomotopyCategory.mk x) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (F : (productPreservingPresheaves D : SSet.{u + 1}) ⟶ C),
      AdmitsKappaSmallCoproducts D Cardinal.aleph0.{u} ∧
      IsSmallModel (finiteCoproductsOf S) (productPreservingYoneda D ≫ F) ∧
      PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} F ∧
      categoricalEquivalences F :=
  hS.exists_equivalence hC (hS.isLocallySmallQuasicategory hsmall)

/-- **HTT Proposition 5.5.8.25 (1), last sentence.** Let `C` be an ∞-category with small colimits
and with a set `S` of compact projective generators, where the mapping spaces out of the objects of
`S` are essentially small. Then `C` is a compactly generated presentable ∞-category. -/
theorem isCompactlyGeneratedQuasicategory (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (hsmall : ∀ x y : C _⦋0⦌, S (HomotopyCategory.mk x) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    IsCompactlyGeneratedQuasicategory.{u, u + 1} C := by
  obtain ⟨D, _, F, hD, -, -, hF⟩ := hS.exists_equivalence_of_isEssentiallySmallSpace hC hsmall
  have : (productPreservingPresheaves D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact IsKappaCompactlyGeneratedQuasicategory.of_categoricalEquivalences hF
    (isCompactlyGeneratedQuasicategory_productPreservingPresheaves hD)

/-- **HTT Proposition 5.5.8.25 (1), last sentence**, with accessibility in the sense of Definition
5.4.2.1: `C` has small colimits and is equivalent to `Ind(C₀)` for a small ∞-category `C₀`. -/
theorem isIndKappaAccessible_aleph0 (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (hsmall : ∀ x y : C _⦋0⦌, S (HomotopyCategory.mk x) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    IsIndKappaAccessible.{u} C Cardinal.aleph0.{u} :=
  isIndKappaAccessible_iff.2 (hS.isCompactlyGeneratedQuasicategory hC hsmall).2

/-- An ∞-category with small colimits and a set `S` of compact projective generators is compactly
generated if and only if the mapping spaces out of the objects of `S` are essentially small. -/
theorem isCompactlyGeneratedQuasicategory_iff (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) :
    IsCompactlyGeneratedQuasicategory.{u, u + 1} C ↔ ∀ x y : C _⦋0⦌, S (HomotopyCategory.mk x) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y) :=
  ⟨fun h x y _ ↦ h.1.1.1 x y, hS.isCompactlyGeneratedQuasicategory hC⟩

/-- **HTT Proposition 5.5.8.25 (2).** Let `C` and `S` be as in part (1). For an object `x` of `C`
the following are equivalent:

1. `x` is compact and projective;
2. the functor from `C` to the large spaces corepresented by `x` preserves small sifted colimits;
3. `x` is a retract of a finite coproduct of objects of `S`, in the homotopy category.

All mapping spaces of `C` are essentially small, so (1) does not depend on the reading of HTT
Definition 5.5.8.18. -/
theorem tfae_of_isEssentiallySmallSpace (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (hsmall : ∀ x y : C _⦋0⦌, S (HomotopyCategory.mk x) →
      IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) (x : C _⦋0⦌) :
    [IsCompactObject.{u + 1, u} x ∧ IsProjectiveObject x,
      CorepresentedPreservesColimits smallSiftedShapes.{u} x,
      ∃ y, finiteCoproductsOf S y ∧ Nonempty (Retract (HomotopyCategory.mk x) y)].TFAE :=
  hS.tfae hC (hS.isLocallySmallQuasicategory hsmall) x

end IsSetOfCompactProjectiveGenerators

end

end HigherToposTheory
