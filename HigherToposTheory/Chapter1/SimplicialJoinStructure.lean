module

public import HigherToposTheory.Chapter1.Quasicategories
public import HigherToposTheory.Chapter1.SimplicialJoin
public import LeanFormalizations.Quasicategories.SimplicialJoinAugmentedStandards
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The monoidal join and joins of quasicategories

HTT Definition 1.2.8.1 and Proposition 1.2.8.3 (IAS April 9, 2017,
printed pp. 40–41). The Book's join uses the shared bifunctor. Its
monoidal structure is available with
`open scoped LeanFormalizations.Quasicategories.SimplicialJoinMonoidal`.
The usual cartesian tensor remains available outside this scope.

The comparison on all augmented ordinals has the existing standard
simplex comparisons as its positive components. At an empty input the
Book's unit isomorphism points from the surviving factor into the join,
so it agrees with the inverse component.
-/

public section

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.Quasicategories (stdSimplexWithEmpty)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

section

open scoped LeanFormalizations.Quasicategories.SimplicialJoinMonoidal

/-- The tensor of the shared join monoidal structure is the Book bifunctor
on both objects and maps. -/
theorem simplicialJoin_tensor :
    tensor SSet.{u} = simplicialJoinBifunctor := rfl

/-- The inverse left unitor is the Book's canonical inclusion on the right. -/
theorem simplicialJoin_leftUnitor (X : SSet.{u}) :
    (λ_ X).symm = simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial X :=
  Iso.ext (simplicialJoinLeftUnitIso_hom (E := ⊥_ SSet.{u}) initialIsInitial X).symm

/-- The inverse right unitor is the Book's canonical inclusion on the left. -/
theorem simplicialJoin_rightUnitor (X : SSet.{u}) :
    (ρ_ X).symm = simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial X :=
  Iso.ext (simplicialJoinRightUnitIso_hom (E := ⊥_ SSet.{u}) initialIsInitial X).symm

end

/-- The natural comparison of HTT Definition 1.2.8.1 for all pairs of
finite ordinals, including maps that insert a formerly empty block. -/
@[expose] def simplicialJoinAugmentedStdNatIso :
    stdSimplexWithEmpty.{u}.prod stdSimplexWithEmpty ⋙ simplicialJoinBifunctor ≅
      tensor AugmentedSimplexCategory ⋙ stdSimplexWithEmpty :=
  LeanFormalizations.Quasicategories.simplicialJoinAugmentedStdNatIso

/-- On nonempty ordinals the comparison is the original Book isomorphism. -/
theorem simplicialJoinAugmentedStdNatIso_of_of (p q : ℕ) :
    simplicialJoinAugmentedStdNatIso.{u}.app (.of ⦋p⦌, .of ⦋q⦌) =
      simplicialJoinStdIso p q := by
  apply Iso.ext
  apply LeanFormalizations.Quasicategories.simplicialJoinStd_hom_ext
  · exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl p q).trans
      (simplicialJoinStdIso_inl p q).symm
  · exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr p q).trans
      (simplicialJoinStdIso_inr p q).symm

/-- At an empty left block the inverse is the inclusion of the right simplex. -/
theorem simplicialJoinAugmentedStdNatIso_empty_left (q : ℕ) :
    (simplicialJoinAugmentedStdNatIso.{u}.app (.star, .of ⦋q⦌)).symm =
      simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[q] :=
  simplicialJoin_leftUnitor Δ[q]

/-- At an empty right block the inverse is the inclusion of the left simplex. -/
theorem simplicialJoinAugmentedStdNatIso_empty_right (p : ℕ) :
    (simplicialJoinAugmentedStdNatIso.{u}.app (.of ⦋p⦌, .star)).symm =
      simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial Δ[p] :=
  simplicialJoin_rightUnitor Δ[p]

/-- At two empty inputs both Book unit isomorphisms give the same inverse. -/
theorem simplicialJoinAugmentedStdNatIso_empty_empty :
    (simplicialJoinAugmentedStdNatIso.{u}.app (.star, .star)).symm =
      simplicialJoinLeftUnitIso (E := ⊥_ SSet.{u}) initialIsInitial (⊥_ SSet.{u}) ∧
    (simplicialJoinAugmentedStdNatIso.{u}.app (.star, .star)).symm =
      simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial (⊥_ SSet.{u}) :=
  ⟨Iso.ext (initialIsInitial.hom_ext _ _), Iso.ext (initialIsInitial.hom_ext _ _)⟩

/-- HTT Proposition 1.2.8.3 (Joyal). The join of two quasicategories
is a quasicategory. -/
theorem quasicategory_simplicialJoin (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (simplicialJoin X Y).Quasicategory :=
  LeanFormalizations.Quasicategories.quasicategory_simplicialJoin X Y

end

end HigherToposTheory
