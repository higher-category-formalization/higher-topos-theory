module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.LocalizationUnitCriterion
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
public import HigherToposTheory.Chapter6.CompactOvercategoryCofinality
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.UndercategoryAccessibility

/-!
# Accessibility in the sense of HTT Definition 5.4.2.1

By [HTT Definition 5.4.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)
(April 9, 2017), an ∞-category `C` is `κ`-accessible if there are a small ∞-category `C₀` and an
equivalence `Ind_κ(C₀) ⟶ C`. This is `IsIndKappaAccessible C κ`, and `IsIndAccessible C` says that
`C` is `κ`-accessible for some small regular cardinal `κ`. Most of the Book instead uses condition
(3) of HTT Proposition 5.4.2.2: `C` has small `κ`-filtered colimits, and a small full subcategory
of `κ`-compact objects generates `C` under them (`IsKappaAccessibleQuasicategory`,
`IsAccessibleQuasicategory`).

Here the two forms are shown to be equivalent for a quasicategory `C : SSet.{u + 1}`, where small
means `u`-small. Both implications are proved elsewhere: (1) ⇒ (3) in
`Chapter5/AccessibleCoproducts` and (3) ⇒ (1) in `Chapter6/AccessibleDiagramCategories`. Condition
(2) of HTT Proposition 5.4.2.2 is not treated here.

## Main statements

* `isIndKappaAccessible_iff`, `isIndAccessible_iff`: the two forms agree.
* `isPresentableQuasicategory_iff_isIndAccessible`: `IsPresentableQuasicategory C` holds if and only
  if `C` is accessible in the sense of Definition 5.4.2.1 and has small colimits. This is
  HTT Definition 5.5.0.1.
* `AccessibleFunctorsDefinition.isKappaAccessible_iff_isIndKappaAccessible`,
  `AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible`: the comparison with the
  predicates that `Chapter5/AccessibleFunctorsDefinition` uses for Definition 5.4.2.1.

The other theorems state results of the Book with Definition 5.4.2.1 in the hypotheses and in the
conclusion:

* `isIndAccessible_printedPresheaves`, `isIndAccessible_spaces`: HTT Example 5.4.2.7.
* `IsIndKappaAccessible.simplicialUndercategory`, `IsIndAccessible.simplicialUndercategory`: HTT
  Proposition 5.4.5.15 and Corollary 5.4.5.16.
* `IsIndKappaAccessible.isKappaCofinal_compactOvercategoryMap`: HTT Lemma 5.4.6.1.
* `isIndAccessible_essentialImageSubcategory_tfae`,
  `isIndAccessible_and_admitsSmallColimits_of_isLocalization`: HTT Proposition 5.5.1.2 and
  Remark 5.5.1.6.
* `isIndAccessible_and_admitsSmallColimits_spaces`: HTT Example 5.5.1.8.
* `isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB`: HTT Remark 5.5.2.5.
* `IsLocalizationEndofunctor.isIndAccessible_tfae`: HTT Proposition 5.5.4.2 (3).
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}

/-! ### The two forms of accessibility -/

/-- **HTT Proposition 5.4.2.2, (1) ⇔ (3).** `C` is equivalent to `Ind_κ(C₀)` for a small
∞-category `C₀` if and only if it has small `κ`-filtered colimits and is generated under them by a
small full subcategory of `κ`-compact objects. -/
theorem isIndKappaAccessible_iff :
    IsIndKappaAccessible.{u} C κ ↔ IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
  ⟨fun h ↦ h.isKappaAccessibleQuasicategory,
    fun h ↦ ⟨h.1.isRegular, h.exists_categoricalEquivalence_indObjects⟩⟩

/-- Accessibility in the sense of HTT Definition 5.4.2.1 agrees with `IsAccessibleQuasicategory`.
The local smallness in the latter follows from the former. -/
theorem isIndAccessible_iff :
    IsIndAccessible.{u} C ↔ IsAccessibleQuasicategory.{u, u + 1} C :=
  ⟨fun h ↦ h.isAccessibleQuasicategory,
    fun h ↦ h.2.imp fun _ hκ ↦ isIndKappaAccessible_iff.2 hκ⟩

/-- **HTT Definition 5.5.0.1.** `IsPresentableQuasicategory C` holds if and only if `C` is
accessible in the sense of HTT Definition 5.4.2.1 and admits small colimits. -/
theorem isPresentableQuasicategory_iff_isIndAccessible :
    IsPresentableQuasicategory.{u, u + 1} C ↔
      IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C :=
  and_congr_left' isIndAccessible_iff.symm

omit [C.Quasicategory] in
/-- `AccessibleFunctorsDefinition.IsKappaAccessible` is `IsIndKappaAccessible` together with the
condition that `C` is a quasicategory. -/
theorem AccessibleFunctorsDefinition.isKappaAccessible_iff_isIndKappaAccessible :
    IsKappaAccessible.{u, u} C κ ↔ C.Quasicategory ∧ IsIndKappaAccessible.{u} C κ := by
  simp only [IsKappaAccessible, IsIndKappaAccessible, exists_prop]

/-- For a quasicategory, `AccessibleFunctorsDefinition.IsAccessible` is `IsIndAccessible`. -/
theorem AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible :
    IsAccessible.{u} C ↔ IsIndAccessible.{u} C :=
  exists_congr fun _ ↦ isKappaAccessible_iff_isIndKappaAccessible.trans (and_iff_right ‹_›)

/-! ### Presheaves and spaces -/

/-- The ∞-category of presheaves on a small simplicial set is `κ`-accessible for every small regular
cardinal `κ`. -/
theorem isIndKappaAccessible_printedPresheaves (A : SSet.{u}) (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} (printedPresheaves A) κ :=
  isIndKappaAccessible_iff.2 (isKappaAccessibleQuasicategory_printedPresheaves A hκ)

/-- **HTT Example 5.4.2.7.** The ∞-category of presheaves on a small ∞-category is accessible. The
index can be any small simplicial set. -/
theorem isIndAccessible_printedPresheaves (A : SSet.{u}) :
    IsIndAccessible.{u} (printedPresheaves A) :=
  isIndAccessible_iff.2 (isAccessibleQuasicategory_printedPresheaves A)

/-- The ∞-category of spaces is `κ`-accessible for every small regular cardinal `κ`. -/
theorem isIndKappaAccessible_spaces (hκ : κ.IsRegular) :
    IsIndKappaAccessible.{u} spaces.{u} κ :=
  isIndKappaAccessible_iff.2 (isKappaAccessibleQuasicategory_spaces hκ)

/-- **HTT Example 5.4.2.7.** The ∞-category of spaces is accessible. -/
theorem isIndAccessible_spaces : IsIndAccessible.{u} spaces.{u} :=
  isIndAccessible_iff.2 isAccessibleQuasicategory_spaces

/-- **HTT Example 5.5.1.8.** The ∞-category of spaces is presentable: it is accessible and has small
colimits. -/
theorem isIndAccessible_and_admitsSmallColimits_spaces :
    IsIndAccessible.{u} spaces.{u} ∧ AdmitsSmallColimits.{u, u + 1} spaces.{u} :=
  isPresentableQuasicategory_iff_isIndAccessible.1 isPresentableQuasicategory_spaces

/-! ### Undercategories -/

/-- **HTT Proposition 5.4.5.15.** Let `C` be `τ`-accessible, let `K` be `κ`-small with `κ ≪ τ`, and
let `p : K ⟶ C` be a diagram of `τ`-compact objects. Then `C_{p/}` is `τ`-accessible, and an object
of `C_{p/}` is `τ`-compact if and only if its image in `C` is `τ`-compact. -/
theorem IsIndKappaAccessible.simplicialUndercategory (hκτ : HasSharpCardinalBound κ τ)
    (hC : IsIndKappaAccessible.{u} C τ) {K : SSet.{u + 1}} (hK : HasCardinalLT K.N κ) (p : K ⟶ C)
    (hp : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ (p.app (op ⦋0⦌) k)) :
    IsIndKappaAccessible.{u} (HigherToposTheory.simplicialUndercategory p) τ ∧
      ∀ x : (HigherToposTheory.simplicialUndercategory p) _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} τ x ↔ IsKappaCompactObject.{u + 1, u, u} τ
          ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x) := by
  let := quasicategory_simplicialUndercategory p
  exact (isIndKappaAccessible_iff.1 hC).simplicialUndercategory_of_hasSharpCardinalBound hκτ hK p hp
    |>.imp_left isIndKappaAccessible_iff.2

/-- **HTT Corollary 5.4.5.16.** If `C` is accessible and `p : K ⟶ C` is a small diagram, then
`C_{p/}` is accessible. -/
theorem IsIndAccessible.simplicialUndercategory (hC : IsIndAccessible.{u} C) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (p : K ⟶ C) :
    IsIndAccessible.{u} (HigherToposTheory.simplicialUndercategory p) := by
  let := quasicategory_simplicialUndercategory p
  exact isIndAccessible_iff.2 ((isIndAccessible_iff.1 hC).simplicialUndercategory p)

/-! ### Overcategories of compact objects -/

/-- **HTT Lemma 5.4.6.1.** Let `κ ≪ τ`, let `C` and `D` be `τ`-accessible, and let `f : C ⟶ D` be a
`τ`-continuous functor that preserves `τ`-compact objects. For every object `x` of `C`, the functor
`C^τ_{/x} ⟶ D^τ_{/f(x)}` induced by `f` is `κ`-cofinal. Both sides are `τ`-filtered. -/
theorem IsIndKappaAccessible.isKappaCofinal_compactOvercategoryMap {D : SSet.{u + 1}}
    [D.Quasicategory] (hκτ : HasSharpCardinalBound κ τ) (hC : IsIndKappaAccessible.{u} C τ)
    (hD : IsIndKappaAccessible.{u} D τ) {f : C ⟶ D} (hf : IsSmallKappaContinuous.{u + 1, u, u} f τ)
    (hfc : ∀ c : C _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ c →
      IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) c)) (x : C _⦋0⦌) :
    IsKappaFiltered (compactOvercategory.{u + 1, u, u} τ
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C) : SSet.{u + 1}) τ ∧
      IsKappaFiltered (compactOvercategory.{u + 1, u, u} τ
        (SSet.const (f.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u + 1}) ⟶ D) : SSet.{u + 1}) τ ∧
      IsKappaCofinal (compactOvercategoryMap.{u + 1, u, u} f hfc
        (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ C) (SSet.const_comp x f)) κ :=
  isKappaCofinal_compactOvercategoryMap_of_accessible hκτ (isIndKappaAccessible_iff.1 hC)
    (isIndKappaAccessible_iff.1 hD) hf hfc x

/-! ### Accessible localizations -/

/-- **HTT Proposition 5.5.1.2.** Let `C` be accessible and let `L : C ⟶ C` be a localization
functor, that is, a functor with the equivalent properties of HTT Proposition 5.2.7.4. The following
are equivalent: the essential image of `L` is accessible; `L` is equivalent to `f ≫ g` for a
localization `f : C ⟶ D` with right adjoint `g`, where `D` is accessible; `L` is accessible. -/
theorem isIndAccessible_essentialImageSubcategory_tfae (hC : IsIndAccessible.{u} C) (L : C ⟶ C)
    (hL : IsLocalizationEndofunctor L) :
    List.TFAE
      [IsIndAccessible.{u} (essentialImageSubcategory L : SSet.{u + 1}),
        ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : C ⟶ D) (g : D ⟶ C),
          IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
            IsIndAccessible.{u} D ∧ NaturallyEquivalent (f ≫ g) L,
        ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} L κ] := by
  have h := accessibleLocalization_tfae (isIndAccessible_iff.1 hC) L hL
  let : (essentialImageSubcategory L : SSet.{u + 1}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  tfae_have 1 ↔ 3 := isIndAccessible_iff.trans (h.out 1 3)
  tfae_have 2 ↔ 3 := by
    refine Iff.trans (exists_congr fun D ↦ exists_congr fun (_ : D.Quasicategory) ↦ ?_) (h.out 2 3)
    simp only [isIndAccessible_iff]
  tfae_finish

/-- **HTT Remark 5.5.1.6.** Let `C` be presentable, and let `f : C ⟶ D` be a localization with right
adjoint `g`. If `D` is accessible, or if the functor `f ≫ g : C ⟶ C` is accessible, then `D` is
presentable. -/
theorem isIndAccessible_and_admitsSmallColimits_of_isLocalization {D : SSet.{u + 1}}
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} (hfg : IsQuasicategoryLeftAdjoint f g)
    (hg : SimplicialMap.IsFullyFaithful g)
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (h : IsIndAccessible.{u} D ∨
      ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (f ≫ g) κ) :
    IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D := by
  rw [← isPresentableQuasicategory_iff_isIndAccessible] at hC ⊢
  obtain h | ⟨κ, h⟩ := h
  · exact .of_isLocalizationFunctor hfg hg hC (isIndAccessible_iff.1 h)
  · exact .of_isLocalizationFunctor_isSmallKappaContinuous hfg hg hC h

omit [C.Quasicategory] in
/-- `κ`-continuity in the form of `Chapter5/AdjointCompactObjects` agrees with the form of
`Chapter6/GeometricMorphismComposition`. -/
private theorem isSmallKappaContinuous_iff_ofSize_self {L : C ⟶ C} :
    IsSmallKappaContinuous.{u + 1, u, u} L κ ↔ IsKappaContinuousOfSize.{u, u + 1} L κ :=
  ⟨fun h ↦ ⟨h.domain.quasicategory, h.codomain, h.domain.isRegular, h.domain.exists_colimit,
      h.preserves_colimit⟩,
    fun h ↦ ⟨⟨h.sourceQuasicategory, h.isRegular, h.exists_colimit⟩, h.targetQuasicategory,
      h.preserves_colimit⟩⟩

/-- **HTT Proposition 5.5.4.2 (3).** Let `C` be accessible, let `L : C ⟶ C` be a localization
functor, and let `S` be the collection of arrows of `C` that `L` inverts. The following are
equivalent: the essential image of `L` is accessible; `L` is accessible; there is a small subset
`S₀ ⊆ S` such that every `S₀`-local object is `S`-local. -/
theorem IsLocalizationEndofunctor.isIndAccessible_tfae {L : C ⟶ C}
    (hL : IsLocalizationEndofunctor L) (hC : IsIndAccessible.{u} C) :
    List.TFAE
      [IsIndAccessible.{u} (essentialImageSubcategory L : SSet.{u + 1}),
        ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} L κ,
        ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ C), S₀ ⊆ invertedArrows L ∧ Small.{u} S₀ ∧
          ∀ z, IsLocal S₀ z → IsLocal (invertedArrows L) z] := by
  tfae_have 1 ↔ 2 := (isIndAccessible_essentialImageSubcategory_tfae hC L hL).out 1 3
  tfae_have 2 ↔ 3 := by
    simp only [isSmallKappaContinuous_iff_ofSize_self]
    exact hL.exists_isKappaContinuousOfSize_iff (isIndAccessible_iff.1 hC)
  tfae_finish

/-! ### Partially ordered sets -/

/-- **HTT Remark 5.5.2.5.** The nerve of a small partially ordered set `A` is presentable, that is,
accessible with small colimits, if and only if every subset of `A` has a least upper bound. The
nerve is taken in `SSet.{u + 1}`, where HTT Definition 5.4.2.1 is formulated. -/
theorem isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB (A : Type u) [PartialOrder A] :
    IsIndAccessible.{u} (nerve (ULift.{u + 1} A)) ∧
        AdmitsSmallColimits.{u, u + 1} (nerve (ULift.{u + 1} A)) ↔
      ∀ s : Set A, ∃ a, IsLUB s a :=
  isPresentableQuasicategory_iff_isIndAccessible.symm.trans
    isPresentableQuasicategory_nerve_ulift_iff_isLUB

end HigherToposTheory
