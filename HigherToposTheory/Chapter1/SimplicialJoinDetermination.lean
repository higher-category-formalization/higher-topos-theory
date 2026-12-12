module

public import HigherToposTheory.Chapter1.SimplicialJoinComparison
public import HigherToposTheory.Chapter1.SimplicialJoinStructure
public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import Mathlib.CategoryTheory.Functor.Currying
import LeanFormalizations.Quasicategories.SimplicialJoinDetermination

/-!
# Determination of the simplicial join

HTT Remark 1.2.8.2 (IAS April 9, 2017, printed p. 40). Together with
`simplicialJoinUnderLeft_preservesColimitsOfShape` and
`simplicialJoinUnderRight_preservesColimitsOfShape`, the first theorem
characterizes the Book join by its behavior on the augmented standards
and on colimits under a fixed factor. The second theorem applies this
characterization to the original Kan extension in `LegacyJoin`.
-/

public section

open CategoryTheory Limits CategoryTheory.Functor
open LeanFormalizations.Quasicategories (stdSimplexWithEmpty)

universe u

namespace HigherToposTheory

noncomputable section

/-- HTT Remark 1.2.8.2. Suppose both fixed-factor functors of `M` lift
to functors preserving small colimits under that factor. On all pairs
of augmented standards, specify a natural comparison `φ` with ordinal
sum. There is exactly one isomorphism to the join inducing `φ`. -/
theorem simplicialJoin_unique_of_under_colimits (M : SSet.{u} × SSet.{u} ⥤ SSet.{u})
    (hl : ∀ K : SSet.{u}, ∃ L : SSet.{u} ⥤ Under K, PreservesColimitsOfSize.{u, u} L ∧
      Nonempty (L ⋙ Under.forget K ≅ (curry.obj M).obj K))
    (hr : ∀ K : SSet.{u}, ∃ R : SSet.{u} ⥤ Under K, PreservesColimitsOfSize.{u, u} R ∧
      Nonempty (R ⋙ Under.forget K ≅ (curry.obj M).flip.obj K))
    (φ : stdSimplexWithEmpty.prod stdSimplexWithEmpty ⋙ M ≅
      MonoidalCategory.tensor AugmentedSimplexCategory ⋙ stdSimplexWithEmpty) :
    ∃! e : M ≅ simplicialJoinBifunctor,
      isoWhiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) e =
        φ ≪≫ simplicialJoinAugmentedStdNatIso.symm := by
  apply LeanFormalizations.Quasicategories.simplicialJoin_unique_of_under_colimits M _ _ φ
  · intro K
    obtain ⟨L, hL, e⟩ := hl K
    exact ⟨L, preservesColimitsOfSize_shrink L, e⟩
  · intro K
    obtain ⟨R, hR, e⟩ := hr K
    exact ⟨R, preservesColimitsOfSize_shrink R, e⟩

/-- The comparison from the original Kan extension is uniquely determined
by its restriction to pairs of augmented standard simplices. -/
theorem simplicialJoinBifunctorComparison_unique
    (e' : LegacyJoin.simplicialJoinBifunctor.{u} ≅ simplicialJoinBifunctor)
    (he' : isoWhiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) e' =
      isoWhiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) simplicialJoinBifunctorComparison) :
    e' = simplicialJoinBifunctorComparison := by
  let P := stdSimplexWithEmpty.{u}.prod stdSimplexWithEmpty
  let e : LegacyJoin.simplicialJoinBifunctor.{u} ≅ simplicialJoinBifunctor :=
    simplicialJoinBifunctorComparison
  let φ := isoWhiskerLeft P e ≪≫ simplicialJoinAugmentedStdNatIso.{u}
  have h := simplicialJoin_unique_of_under_colimits LegacyJoin.simplicialJoinBifunctor.{u}
    (fun K ↦ ⟨simplicialJoinUnderLeft K,
      ⟨fun {J} _ ↦ simplicialJoinUnderLeft_preservesColimitsOfShape J K⟩,
      ⟨isoWhiskerLeft (((CategoryTheory.Functor.const SSet.{u}).obj K).prod' (𝟭 SSet.{u})) e.symm⟩⟩)
    (fun K ↦ ⟨simplicialJoinUnderRight K,
      ⟨fun {J} _ ↦ simplicialJoinUnderRight_preservesColimitsOfShape J K⟩,
      ⟨isoWhiskerLeft ((𝟭 SSet.{u}).prod' ((CategoryTheory.Functor.const SSet.{u}).obj K)) e.symm⟩⟩) φ
  have he : isoWhiskerLeft P e = φ ≪≫ simplicialJoinAugmentedStdNatIso.symm := by
    simp [φ]
  exact h.unique (he'.trans he) he

end

end HigherToposTheory
