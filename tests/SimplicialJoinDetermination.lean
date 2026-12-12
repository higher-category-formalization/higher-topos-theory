import HigherToposTheory

/-! Public-root regressions for HTT Remark 1.2.8.2. -/

open CategoryTheory Limits CategoryTheory.Functor HigherToposTheory
open LeanFormalizations.Quasicategories (stdSimplexWithEmpty)

universe u

noncomputable section

-- Empty and disconnected shapes are preserved in the undercategory.
example (K : SSet.{u}) :
    PreservesColimitsOfShape (Discrete PEmpty.{u + 1}) (simplicialJoinUnderLeft K) :=
  simplicialJoinUnderLeft_preservesColimitsOfShape _ _

example (K : SSet.{u}) :
    PreservesColimitsOfShape (Discrete (ULift.{u} Bool)) (simplicialJoinUnderRight K) :=
  simplicialJoinUnderRight_preservesColimitsOfShape _ _

-- Both actual Book lifts witness the hypotheses, including at an empty factor.
example :
    ∃! e : simplicialJoinBifunctor.{u} ≅ simplicialJoinBifunctor,
      isoWhiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) e = Iso.refl _ := by
  have h := simplicialJoin_unique_of_under_colimits simplicialJoinBifunctor.{u}
    (fun K ↦ ⟨simplicialJoinUnderLeft K,
      ⟨fun {J} _ ↦ simplicialJoinUnderLeft_preservesColimitsOfShape J K⟩, ⟨Iso.refl _⟩⟩)
    (fun K ↦ ⟨simplicialJoinUnderRight K,
      ⟨fun {J} _ ↦ simplicialJoinUnderRight_preservesColimitsOfShape J K⟩, ⟨Iso.refl _⟩⟩)
    simplicialJoinAugmentedStdNatIso
  simpa using h

-- Pointwise agreement on augmented standards suffices for the original comparison.
example (e : LegacyJoin.simplicialJoinBifunctor.{u} ≅ simplicialJoinBifunctor)
    (h : ∀ a b : AugmentedSimplexCategory,
      e.hom.app (stdSimplexWithEmpty.obj a, stdSimplexWithEmpty.obj b) =
        simplicialJoinBifunctorComparison.hom.app (stdSimplexWithEmpty.obj a, stdSimplexWithEmpty.obj b)) :
    e = simplicialJoinBifunctorComparison := by
  apply simplicialJoinBifunctorComparison_unique
  apply Iso.ext
  apply NatTrans.ext
  funext ⟨a, b⟩
  exact h a b

end
