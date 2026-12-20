module

public import HigherToposTheory.Chapter5.FilteredSimplicialSets
public import HigherToposTheory.Chapter5.FilteredStageUnion
public import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered
public import Mathlib.Data.List.TFAE
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter5.FilteredColimitQuasicategoryReplacement
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection
import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
import LeanFormalizations.Quasicategories.SmallFinalSubcomplexes
import Mathlib.Tactic.TFAE

/-!
# Filtered simplicial sets as colimits and unions

[HTT Proposition 5.3.1.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=405),
printed pp. 387–388 (April 2017). The codiscrete labels may be taken to be `κ.out` in
`Type u` for `κ : Cardinal.{u}`. Apply the filtered-colimit-preserving inner-horn
replacement to the actual union of small strongly final subcomplexes. Its monic stage
maps identify the replaced stages with their images in the replaced union.
-/

public section

open CategoryTheory Limits Opposite SSet CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem isCardinalFiltered_of_filteredPosetNerve {I : Type u} [PartialOrder I]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] (hI : IsKappaFiltered (nerve I) κ) :
    IsCardinalFiltered I κ where
  nonempty_cocone F hF := by
    have hSize : HasCardinalLT (Set.range F.obj) κ :=
      (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
        (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨i, hi⟩ := (isKappaFiltered_nerve_iff Fact.out).1 hI _ hSize
    exact ⟨{ pt := i, ι.app j := homOfLE (hi _ (Set.mem_range_self j)) }⟩

private theorem isKappaFilteredSimplicialSet_of_colimit {S : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] {J : Type u} [SmallCategory J] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, IsKappaFilteredSimplicialSet (F.obj j) κ) {f : S ⟶ c.pt}
    (hf : SimplicialMap.IsCategoricalEquivalence f) : IsKappaFilteredSimplicialSet S κ := by
  let R := filteredColimitQuasicategoryReplacement.{u}
  let η := filteredColimitQuasicategoryReplacementUnit.{u}
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let : PreservesColimitsOfShape J R := preservesColimitsOfShape_filteredColimitQuasicategoryReplacement
  have hc' : IsColimit (R.mapCocone c) := isColimitOfPreserves R hc
  refine (isKappaFilteredSimplicialSet_iff_shared S κ).2
    (LeanFormalizations.Quasicategories.isKappaFilteredSimplicialSet_of_cardinalFiltered_isColimit
      hc' (fun j ↦ ?_) (f := f ≫ η.app c.pt)
      (hf.comp (isCategoricalEquivalence_filteredColimitQuasicategoryReplacementUnit c.pt)).categoricalEquivalences)
  exact (isKappaFiltered_iff_shared (R.obj (F.obj j)) κ).1
    ((isKappaFilteredSimplicialSet_iff_of_isCategoricalEquivalence
      (isCategoricalEquivalence_filteredColimitQuasicategoryReplacementUnit (F.obj j))).1 (hF j))

private theorem exists_finalStageUnion {S : SSet.{u}} {κ : Cardinal.{u}}
    (hS : IsKappaFilteredSimplicialSet S κ) :
    ∃ (C : SSet.{u}) (I : Type u) (_ : PartialOrder I) (A : I → C.Subcomplex),
      IsKappaFiltered (nerve I) κ ∧ Monotone A ∧ (⨆ i, A i) = ⊤ ∧
      (∀ i, (A i : SSet.{u}).Quasicategory ∧
        ∃ y : (A i : SSet.{u}) _⦋0⦌, SimplicialMap.IsHFinal y) ∧
      ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨B, f, hf, hB⟩ := hS
  let D := κ.out
  have hD : κ ≤ Cardinal.mk D := (Cardinal.mk_out κ).ge
  let : Nonempty D := Cardinal.nonempty_out hB.2.1.ne_zero
  let X := B ⊗ nerve (Codiscrete D)
  let I := LeanFormalizations.Quasicategories.SmallFinalSubcomplex X κ
  let A : I → X.Subcomplex := Subtype.val
  have hA : Monotone A := fun _ _ h ↦ h
  have hB' := (isKappaFiltered_iff_shared B κ).1 hB
  have hI : IsKappaFiltered (nerve I) κ :=
    (isKappaFiltered_iff_shared _ _).2 (hB'.nerve_smallFinalSubcomplex hD)
  let : CategoryTheory.IsFiltered I := isFiltered_poset_of_isKappaFiltered_nerve hI

  let R := filteredColimitQuasicategoryReplacement.{u}
  let η := filteredColimitQuasicategoryReplacementUnit.{u}
  let : PreservesColimitsOfShape I R := preservesColimitsOfShape_filteredColimitQuasicategoryReplacement
  let c := R.mapCocone (subcomplexUnionCocone hA)
  have hc : IsColimit c := isColimitOfPreserves R
    (isColimit_subcomplexUnionCocone hA (hB'.iSup_smallFinalSubcomplex hD))
  let C := R.obj X
  let U (i : I) : C.Subcomplex := Subcomplex.range (c.ι.app i)
  refine ⟨C, I, inferInstance, U, hI, ?_, ?_, ?_, ?_⟩
  · intro i j hij d x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨((subcomplexUnionDiagram hA ⋙ R).map (homOfLE hij)).app d y, ?_⟩
    exact ConcreteCategory.congr_hom (congr_app (c.w (homOfLE hij)) d) y
  · apply top_unique
    intro d x _
    obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) hc) x
    exact le_iSup U i d ⟨y, hy⟩
  · intro i
    let e := asIso (Subcomplex.toRange (R.map (A i).ι))
    let : InnerFibration e.inv := (innerFibration_iff e.inv).2 (innerFibrations.of_isIso _)
    have hQ := quasicategory_of_innerFibration e.inv
    refine ⟨hQ, ?_⟩
    obtain ⟨y, hy⟩ := i.property.2
    let y' := (η.app (A i : SSet.{u})).app (op ⦋0⦌) y
    have hy' : SimplicialMap.IsHFinal y' :=
      (SimplicialMap.isHFinal_iff_of_innerAnodyneExtensions
        (innerAnodyneExtensions_filteredColimitQuasicategoryReplacementUnit _) y).2
        (SimplicialMap.isHFinal_of_isFinal hy)
    exact ⟨e.hom.app (op ⦋0⦌) y', (SimplicialMap.isHFinal_iff_of_iso e y').2 hy'⟩
  · let p : X ⟶ B := fst B (nerve (Codiscrete D))
    have hp : SSet.categoricalEquivalences p := by
      apply categoricalEquivalence_of_rlp_monomorphisms
      rw [rlp_monomorphisms]
      exact trivialKanFibration_fst_nerveCodiscrete B D
    let s : B ⟶ X := lift (𝟙 B) (SSet.const (nerveEquiv.symm
      (Codiscrete.mk (Classical.choice ‹Nonempty D›))))
    have hs : s ≫ p = 𝟙 B := lift_fst _ _
    have hs' : SimplicialMap.IsCategoricalEquivalence s :=
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences p hp).of_postcomp
        (hs.symm ▸ SimplicialMap.IsCategoricalEquivalence.id B)
    exact ⟨f ≫ s ≫ η.app X,
      hf.comp (hs'.comp (isCategoricalEquivalence_filteredColimitQuasicategoryReplacementUnit X))⟩

/-- **HTT Proposition 5.3.1.19.** A simplicial set is `κ`-filtered exactly when it is
categorically equivalent to the colimit of a `κ`-filtered diagram of `κ`-filtered
simplicial sets, and exactly when it is categorically equivalent to a `κ`-filtered
union of simplicial subcomplexes that are quasicategories with final objects.
Here the simplicial sets, cardinal, and indexing categories are all small in the
same universe `u`, with `κ` regular. -/
theorem isKappaFilteredSimplicialSet_tfae (S : SSet.{u}) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    List.TFAE [
      IsKappaFilteredSimplicialSet S κ,
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCardinalFiltered J κ) (F : J ⥤ SSet.{u})
        (c : Cocone F) (_ : IsColimit c) (f : S ⟶ c.pt),
        (∀ j, IsKappaFilteredSimplicialSet (F.obj j) κ) ∧ SimplicialMap.IsCategoricalEquivalence f,
      ∃ (C : SSet.{u}) (I : Type u) (_ : PartialOrder I) (A : I → C.Subcomplex),
        IsKappaFiltered (nerve I) κ ∧ Monotone A ∧ (⨆ i, A i) = ⊤ ∧
        (∀ i, (A i : SSet.{u}).Quasicategory ∧
          ∃ y : (A i : SSet.{u}) _⦋0⦌, SimplicialMap.IsHFinal y) ∧
        ∃ f : S ⟶ C, SimplicialMap.IsCategoricalEquivalence f] := by
  tfae_have 1 → 3 := exists_finalStageUnion
  tfae_have 3 → 2 := by
    rintro ⟨C, I, _, A, hI, hA, hUnion, hStages, f, hf⟩
    obtain ⟨⟨hc⟩, _, hFiltered, _⟩ := filteredStageUnion_presentation hA hUnion hI hStages f hf
    refine ⟨I, inferInstance, isCardinalFiltered_of_filteredPosetNerve hI,
      subcomplexUnionDiagram hA, subcomplexUnionCocone hA, hc, f, ?_, hf⟩
    intro i
    exact ⟨_, 𝟙 _, SimplicialMap.IsCategoricalEquivalence.id _, hFiltered i⟩
  tfae_have 2 → 1 := by
    rintro ⟨J, _, _, F, c, hc, f, hF, hf⟩
    exact isKappaFilteredSimplicialSet_of_colimit hc hF hf
  tfae_finish

end HigherToposTheory
