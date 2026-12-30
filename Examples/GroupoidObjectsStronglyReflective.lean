module

import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter6.GroupoidObjectsStronglyReflective
import Examples.GroupoidObjectsLocality

/-!
# Examples for strong reflectivity of groupoid objects (HTT Proposition 6.1.2.9)

* HTT Proposition 6.1.2.9 applies with no further hypothesis to every presentable quasicategory,
  e.g. to `𝒮` and to the presheaf quasicategory `printedPresheaves A` of any small `A`.
* For the presheaf quasicategory `printedPresheaves A`, the 5.5.4.15 interface
  `HasAccessibleSmallSetLocalizations` holds unconditionally.
* Moving witnesses in `spaces.{0}`: the non-constant Čech nerve `U_good` of `Bool ⟶ PUnit` lies in
  the strongly reflective subcategory and is `W`-local, while the non-constant nerve `U_bad` of the
  monoid `(Bool, &&)` lies outside it and is not `W`-local; its unit edge `U_bad ⟶ L U_bad` lies in
  the strongly saturated closure of `W`.
* By the converse direction of HTT §5.5.4, the groupoid objects of `𝒮` are the local objects of a
  small set of edges obtained from strong reflectivity alone.
* After lifting spaces to ambient universe `2`, the same moving monoid nerve has a reflector
  unit in the strongly saturated closure of a set small in universe `0`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

namespace GroupoidObjectsStronglyReflectiveExamples

universe u

noncomputable section

/-- HTT Proposition 6.1.2.9 for `C = 𝒮`, with no hypothesis. -/
example : IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidObjectProperty spaces.{u}) :=
  isStronglyReflectiveSubcategory_groupoidObjectProperty isPresentableQuasicategory_spaces

/-- HTT Proposition 6.1.2.9 for the presheaf quasicategory `P(A) = Fun(Aᵒᵖ, 𝒮)` of any small
simplicial set `A`, with no hypothesis. -/
example (A : SSet.{u}) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidObjectProperty (printedPresheaves A)) :=
  isStronglyReflectiveSubcategory_groupoidObjectProperty
    (isPresentableQuasicategory_printedPresheaves A)

/-- `Fun(N(Δ)ᵒᵖ, P(A))` is presentable for every small simplicial set `A` (HTT Proposition
5.5.3.6). -/
example (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 1} (simplicialObjectCategory (printedPresheaves A)) :=
  isPresentableQuasicategory_simplicialObjectCategory
    (isPresentableQuasicategory_printedPresheaves A)

/-- The 5.5.4.15 interface holds on every presheaf quasicategory. -/
example (A : SSet.{u}) :
    letI : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
    HasAccessibleSmallSetLocalizations.{u + 1, u} (printedPresheaves A) :=
  letI : (printedPresheaves A).Quasicategory := quasicategory_ihom _ _
  hasAccessibleSmallSetLocalizations_of_isPresentable.{u, u + 1}
    (isPresentableQuasicategory_printedPresheaves A)

/-- The groupoid objects of `𝒮` are the local objects of a small set of edges of
`Fun(N(Δ)ᵒᵖ, 𝒮)`, read off from strong reflectivity by the converse of HTT §5.5.4. -/
example : ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ simplicialObjectCategory spaces.{u}),
    Small.{u} S ∧ groupoidObjectProperty spaces.{u} = localObjects S :=
  letI : (simplicialObjectCategory spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces.exists_small_isLocal
    isPresentableQuasicategory_simplicialObjectCategory_spaces

private theorem groupoidObjectProperty_mk_symm {C : SSet.{u}} (U : SimplicialObjectIn C) :
    groupoidObjectProperty C (HomotopyCategory.mk ((simplicialObjectVertexEquiv C).symm U)) ↔
      IsGroupoidObject U := by
  change IsGroupoidObject
    (simplicialObjectVertexEquiv C ((simplicialObjectVertexEquiv C).symm U)) ↔ _
  rw [Equiv.apply_symm_apply]

/-- **Moving witnesses for HTT Proposition 6.1.2.9 in `spaces.{0}`.** The groupoid objects form a
strongly reflective subcategory of `Fun(N(Δ)ᵒᵖ, 𝒮)` with reflector `L`, local for a small set `W`.
A non-constant groupoid object `U_good` is in it and is `W`-local; a non-constant simplicial space
`U_bad` is not in it and is not `W`-local, and its unit edge `U_bad ⟶ L U_bad` lies in the
strongly saturated closure of `W`. -/
example :
    letI : (simplicialObjectCategory spaces.{0}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    IsStronglyReflectiveSubcategory.{0, 1} (groupoidObjectProperty spaces.{0}) ∧
    ∃ (U_good U_bad : SimplicialObjectIn spaces.{0})
      (W : Set ((Δ[1] : SSet.{1}) ⟶ simplicialObjectCategory spaces.{0}))
      (L : simplicialObjectCategory spaces.{0} ⟶ (groupoidObjects spaces.{0} : SSet.{1})),
      Small.{0} W ∧ IsQuasicategoryLeftAdjoint L (groupoidObjects spaces.{0}).ι ∧
      (¬ Nonempty (HomotopyCategory.mk (yonedaEquiv (U_good.degree 0)) ≅
        HomotopyCategory.mk (yonedaEquiv (U_good.degree 1)))) ∧
      groupoidObjectProperty spaces.{0}
        (HomotopyCategory.mk ((simplicialObjectVertexEquiv spaces.{0}).symm U_good)) ∧
      IsLocal W ((simplicialObjectVertexEquiv spaces.{0}).symm U_good) ∧
      (¬ Nonempty (HomotopyCategory.mk (yonedaEquiv (U_bad.degree 0)) ≅
        HomotopyCategory.mk (yonedaEquiv (U_bad.degree 1)))) ∧
      ¬ groupoidObjectProperty spaces.{0}
        (HomotopyCategory.mk ((simplicialObjectVertexEquiv spaces.{0}).symm U_bad)) ∧
      ¬ IsLocal W ((simplicialObjectVertexEquiv spaces.{0}).symm U_bad) ∧
      ∃ η : AdjunctionUnitTransformation L (groupoidObjects spaces.{0}).ι,
        η.IsUnit ∧ yonedaEquiv.symm (η.component
          ((simplicialObjectVertexEquiv spaces.{0}).symm U_bad)).edge ∈
            stronglySaturatedClosure.{1, 0} W := by
  let : (simplicialObjectCategory spaces.{0}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨-, -, -, W, hW, hProp, L, hL, ⟨η, hη, hηW⟩, -, -⟩ :=
    groupoidObjects_stronglyReflective_of_isPresentable.{0} isPresentableQuasicategory_spaces
  obtain ⟨U_good, U_bad, hGoodNc, hGood, hBadNc, hBad⟩ :=
    GroupoidObjectsLocalityExamples.exists_nonconstant_groupoid_and_nonGroupoid_spaces
  have hLocIff (U : SimplicialObjectIn spaces.{0}) :
      IsLocal W ((simplicialObjectVertexEquiv spaces.{0}).symm U) ↔ IsGroupoidObject U := by
    rw [← groupoidObjectProperty_mk_symm, hProp]
    exact Iff.rfl
  exact ⟨isStronglyReflectiveSubcategory_groupoidObjectProperty_spaces, U_good, U_bad, W, L, hW,
    hL, hGoodNc, (groupoidObjectProperty_mk_symm U_good).2 hGood, (hLocIff U_good).2 hGood,
    hBadNc, fun h ↦ hBad ((groupoidObjectProperty_mk_symm U_bad).1 h),
    fun h ↦ hBad ((hLocIff U_bad).1 h), η, hη, hηW _⟩

private abbrev wideSpaces := (SSet.uliftFunctor.{2, 1}).obj spaces.{0}

private local instance : wideSpaces.Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff spaces.{0}).2 inferInstance

private def liftSimplicialSpace (U : SimplicialObjectIn spaces.{0}) :
    SimplicialObjectIn wideSpaces :=
  (SSet.opFunctor.mapIso simplexCategoryNerveULiftIso.{1}).inv ≫
    (SSet.uliftFunctor.{2, 1}).map U

private theorem liftSimplicialSpace_degree (U : SimplicialObjectIn spaces.{0}) (n : ℕ) :
    SSet.yonedaEquiv ((liftSimplicialSpace U).degree n) = ULift.up (SSet.yonedaEquiv (U.degree n)) := by
  rw [SimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- At smallness universe `0` in ambient universe `2`, reflect the moving monoid nerve in the
original simplicial-object category of lifted spaces. Its unit belongs to the specified small
localization. -/
example :
    letI : (simplicialObjectCategory wideSpaces).Quasicategory := functorSimplicialSet_quasicategory _ _
    IsStronglyReflectiveSubcategory.{0, 2} (groupoidObjectProperty wideSpaces) ∧
    ∃ (U : SimplicialObjectIn wideSpaces)
      (W : Set ((Δ[1] : SSet.{2}) ⟶ simplicialObjectCategory wideSpaces))
      (L : simplicialObjectCategory wideSpaces ⟶ (groupoidObjects wideSpaces : SSet.{2})),
      (¬ Nonempty (HomotopyCategory.mk (yonedaEquiv (U.degree 0)) ≅
        HomotopyCategory.mk (yonedaEquiv (U.degree 1)))) ∧
      Small.{0} W ∧ IsQuasicategoryLeftAdjoint L (groupoidObjects wideSpaces).ι ∧
      ∃ η : AdjunctionUnitTransformation L (groupoidObjects wideSpaces).ι,
        η.IsUnit ∧ yonedaEquiv.symm (η.component
          ((simplicialObjectVertexEquiv wideSpaces).symm U)).edge ∈
            stronglySaturatedClosure.{2, 0} W := by
  have hC : IsPresentableQuasicategory.{0, 2} wideSpaces :=
    (IsPresentableQuasicategory.ulift_iff.{0, 1} spaces.{0}).2 isPresentableQuasicategory_spaces
  obtain ⟨-, -, -, W, hW, -, L, hL, ⟨η, hη, hηW⟩, -, -⟩ :=
    groupoidObjects_stronglyReflective_of_isPresentableInAmbient.{0, 2} hC
  obtain ⟨-, U, -, -, hMove, -⟩ :=
    GroupoidObjectsLocalityExamples.exists_nonconstant_groupoid_and_nonGroupoid_spaces
  refine ⟨isStronglyReflectiveSubcategory_groupoidObjectPropertyInAmbient.{0, 2} hC,
    liftSimplicialSpace U, W, L, ?_, hW, hL, η, hη, hηW _⟩
  rw [liftSimplicialSpace_degree, liftSimplicialSpace_degree]
  rintro ⟨e⟩
  exact hMove ⟨(homotopyCategoryULiftDown.{2} spaces.{0}).mapIso e⟩

end

end GroupoidObjectsStronglyReflectiveExamples
