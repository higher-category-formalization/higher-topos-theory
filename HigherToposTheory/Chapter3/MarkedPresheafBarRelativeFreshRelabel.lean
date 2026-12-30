module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityDiagonalPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCoreNerve
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityFunctor
import all HigherToposTheory.Chapter3.OrdinaryFreshIdentityDiagonalPresentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonal

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- The strict original relabel of the actual vertically simplicial
diagram of relative factorization categories. -/
def relativeCategoryRowsRelabel : relativeCategoryRows (j ≫ i) F x ⟶ relativeCategoryRows i F x where
  app d := (markedBarRelativeRelabel i F x j d).toCatHom
  naturality _ _ k := Cat.ext (markedBarRelativeRelabel_vertical i F x j k).symm

private def relativeCategoryRowsPairedRelabel :
    pairedRows (j ≫ i) F x ⟶ pairedRows i F x :=
  Arrow.homMk (relativeCategoryRowsRelabel i j (markedCoreDiagram F) x) (relativeCategoryRowsRelabel i j F x) (by
    apply NatTrans.ext
    funext d
    exact Cat.ext (markedBarRelativeCoreInclude_relabel i F x j d).symm)

private def relativeFreshRowsPairedRelabel :
    Arrow.mk (FreshIdentity.freshNerves.map (relativeCategoryRowsInclude (j ≫ i) F x)) ⟶
      Arrow.mk (FreshIdentity.freshNerves.map (relativeCategoryRowsInclude i F x)) := by
  let T := FreshIdentity.freshNerves.{u}
  let r := relativeCategoryRowsPairedRelabel i j F x
  refine Arrow.homMk (T.map r.left) (T.map r.right) ?_
  change T.map r.left ≫ T.map (relativeCategoryRowsInclude i F x) =
    T.map (relativeCategoryRowsInclude (j ≫ i) F x) ≫ T.map r.right
  rw [← T.map_comp, ← T.map_comp]
  exact congrArg T.map r.w

/-- The actual relabeling of the marked fresh diagonal, using the same
strict relabeling of the full and core native relative nerves. -/
def relativeFreshMixedMarkedNerveRelabel :
    relativeFreshMixedMarkedNerve (j ≫ i) F x ⟶ relativeFreshMixedMarkedNerve i F x :=
  mixedDiagonalMarkingFunctor.map (relativeFreshRowsPairedRelabel i j F x)

private theorem relativeFreshMixedMarkedNerveRelabel_chartValue
    {m n : ℕ} (s : ⦋m⦌ ⟶ ⦋n⦌)
    (a : ComposableArrows (MarkedBarRelativeCategory (j ≫ i) F x (op ⦋m⦌)) n) :
    (relativeFreshMixedMarkedNerveRelabel i j F x).hom.app _
        (FreshIdentity.diagonalChart (relativeCategoryRows (j ≫ i) F x) s a) =
      FreshIdentity.diagonalChart (relativeCategoryRows i F x) s
        (a ⋙ markedBarRelativeRelabel i F x j (op ⦋m⦌)) := by
  let k := markedBarRelativeRelabel i F x j (op ⦋m⦌)
  let v := (SimplexCategory.toCat.map s).toFunctor
  change (v ⋙ FreshIdentity.oldChain a) ⋙ FreshIdentity.mapFunctor k =
    v ⋙ FreshIdentity.oldChain (a ⋙ k)
  rw [FreshIdentity.oldChain_comp]
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
