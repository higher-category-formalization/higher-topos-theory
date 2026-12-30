module

import all HigherToposTheory.Chapter4.FatOvercategory
import all HigherToposTheory.Chapter4.FatJoinSimplices
import all LeanFormalizations.Quasicategories.SimplicialJoin
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import LeanFormalizations.Quasicategories.SimplicialJoinAugmentedStandards
import LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
The thin-to-fat classifier comparison is a monomorphism. This permits
prescribed maps out of the thin classifier to extend to the fat classifier.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AugmentedSimplexCategory

private theorem epi_fatJoinComparison_augmentedStandards (a b : AugmentedSimplexCategory) :
    Epi (fatJoinComparison (stdSimplexWithEmpty.{u}.obj a) (stdSimplexWithEmpty.{u}.obj b)) := by
  cases a with
  | star =>
    let : IsIso (simplicialJoinInr (⊥_ SSet.{u}) (stdSimplexWithEmpty.{u}.obj b)) :=
      isIso_simplicialJoinInr_initial _
    apply epi_of_epi_fac (fatJoinInr_comparison (⊥_ SSet.{u}) (stdSimplexWithEmpty.{u}.obj b))
  | of a =>
    cases b with
    | star =>
      let : IsIso (simplicialJoinInl (SSet.stdSimplex.obj a) (⊥_ SSet.{u})) :=
        isIso_simplicialJoinInl_initial _
      apply epi_of_epi_fac (fatJoinInl_comparison (SSet.stdSimplex.obj a) (⊥_ SSet.{u}))
    | of b =>
      rcases a with ⟨m⟩
      rcases b with ⟨n⟩
      apply epi_of_epi_fac (fatJoinStdSection_comp.{u} m n)

private theorem augmentedSimplex_generator (X : SSet.{u}) (d : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj X).obj d) :
    ∃ (a : AugmentedSimplexCategory) (f : stdSimplexWithEmpty.{u}.obj a ⟶ X),
      z ∈ Set.range ((terminalAugmentation.map f).app d) := by
  rcases d with ⟨d⟩
  cases d with
  | star =>
    refine ⟨.star, initial.to X, ?_⟩
    let : Subsingleton ((terminalAugmentation.obj X).obj (op WithInitial.star)) := by
      rw [terminalAugmentation_empty]
      infer_instance
    refine ⟨cast (terminalAugmentation_empty _).symm PUnit.unit, ?_⟩
    exact Subsingleton.elim _ _
  | of d =>
    let w := cast (terminalAugmentation_obj_of X d) z
    let f : SSet.stdSimplex.obj d ⟶ X := SSet.yonedaEquiv.symm w
    refine ⟨.of d, f, ?_⟩
    apply (terminalAugmentation_mem_range_of f d z).2
    refine ⟨SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d)), ?_⟩
    change f.app _ (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj d))) = w
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- Every thin simplex has a fat lift. For a mixed simplex use the section
for the two standard simplices classifying its pieces. -/
theorem epi_fatJoinComparison (X Y : SSet.{u}) : Epi (fatJoinComparison X Y) := by
  refine (NatTrans.epi_iff_epi_app _).2 fun d ↦ (epi_iff_surjective _).2 ?_
  intro z
  obtain ⟨⟨k, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  obtain ⟨a, f, hf⟩ := augmentedSimplex_generator X _ p.1
  obtain ⟨b, g, hg⟩ := augmentedSimplex_generator Y _ p.2
  have hgen :
      simplicialJoinDegreeEquiv X Y d ⟨k, p⟩ ∈
        Set.range ((simplicialJoinBifunctor.map (f ×ₘ g)).app d) :=
    (simplicialJoin_map_mem_range_iff _ _ _ _ _).2 ⟨hf, hg⟩
  obtain ⟨w, hw⟩ := hgen
  let : Epi (fatJoinComparison (stdSimplexWithEmpty.{u}.obj a) (stdSimplexWithEmpty.{u}.obj b)) :=
    epi_fatJoinComparison_augmentedStandards a b
  obtain ⟨v, hv⟩ := (epi_iff_surjective _).1
    ((NatTrans.epi_iff_epi_app _).1
      (epi_fatJoinComparison_augmentedStandards.{u} a b) d) w
  refine ⟨(fatJoin.map f g).app d v, ?_⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fatJoinComparison_naturality f g) d) v
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, hv, hw] using h

/-- The thin join extensions embed in the fat join extensions on all
simplicial probes. -/
theorem mono_fatOvercategoryComparison {K C : SSet.{u}} (p : K ⟶ C) :
    Mono (fatOvercategoryComparison p) := by
  refine ⟨fun {T} f g h ↦ ?_⟩
  apply (simplicialOvercategoryHomEquiv p T).injective
  apply Subtype.ext
  let : Epi (fatJoinComparison T K) := epi_fatJoinComparison T K
  apply (cancel_epi (fatJoinComparison T K)).1
  rw [← fatOvercategoryHomEquiv_comparison, ← fatOvercategoryHomEquiv_comparison, h]

private theorem terminalAugmentation_surjective {A B : SSet.{u}} (f : A ⟶ B) [Epi f]
    (d : AugmentedSimplexCategoryᵒᵖ) :
    Function.Surjective ((terminalAugmentation.map f).app d) := by
  rintro z
  rcases d with ⟨d⟩
  cases d with
  | star =>
    let : Subsingleton ((terminalAugmentation.obj B).obj (op WithInitial.star)) := by
      rw [terminalAugmentation_empty]
      infer_instance
    exact ⟨cast (terminalAugmentation_empty A).symm PUnit.unit, Subsingleton.elim _ _⟩
  | of d =>
    exact (terminalAugmentation_mem_range_of f d z).2
      ((epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app f).1 inferInstance _) _)

theorem epi_simplicialJoin_map {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B')
    [Epi f] [Epi g] : Epi (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  refine (NatTrans.epi_iff_epi_app _).2 fun d ↦ (epi_iff_surjective _).2 ?_
  intro z
  obtain ⟨⟨k, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv A' B' d).surjective z
  exact (simplicialJoin_map_mem_range_iff _ _ _ _ _).2
    ⟨terminalAugmentation_surjective f _ p.1, terminalAugmentation_surjective g _ p.2⟩

theorem mono_simplicialOvercategoryRestrict_of_epi {A K C : SSet.{u}}
    {p : K ⟶ C} {q : A ⟶ C} (j : A ⟶ K) [Epi j] (hj : j ≫ p = q) :
    Mono (simplicialOvercategoryRestrict j hj) := by
  refine ⟨fun {T} a b h ↦ ?_⟩
  apply (simplicialOvercategoryHomEquiv p T).injective
  apply Subtype.ext
  let : Epi (simplicialJoinBifunctor.map (𝟙 T ×ₘ j)) := epi_simplicialJoin_map _ _
  apply (cancel_epi (simplicialJoinBifunctor.map (𝟙 T ×ₘ j))).1
  rw [← simplicialOvercategoryHomEquiv_restrict j hj a,
    ← simplicialOvercategoryHomEquiv_restrict j hj b, h]

end

end HigherToposTheory
