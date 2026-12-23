module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)
  (F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
  (F' G' : MarkedSimplicialPresheafDiagram (coherentRealization.obj T))

private abbrev realizedRestriction := restrict (coherentRealization.map p)

private def refinedSharpEndRestriction
    (c : F' ⟶ (realizedRestriction p).obj F) (d : (realizedRestriction p).obj G ⟶ G') :
    markedSharpDiagramEnd F G ⟶ markedSharpDiagramEnd F' G' :=
  markedSharpDiagramEndRestriction (coherentRealization.map p) F G ≫
    markedSharpEndPrecomp c ((realizedRestriction p).obj G) ≫ markedSharpEndPostcomp F' d

private def refinedSharpSliceRestriction
    (c : F' ⟶ (realizedRestriction p).obj F) (d : (realizedRestriction p).obj G ⟶ G') :
    (sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G) : SSet.{u}) ⟶
      (sharpMapOver (unstraightenedGlobal F') (unstraightenedGlobal G') : SSet.{u}) :=
  sharpMapOverRestriction (isPullback_originalUnstraighteningProjection p F)
      (isPullback_originalUnstraighteningProjection p G) ≫
    sharpMapOverPrecomp ((markedUn (S := T)).map c) (unstraightenedLocal p G) ≫
      sharpMapOverPostcomp (unstraightenedGlobal F') ((markedUn (S := T)).map d)

/-- The comparison on actual refined sharp ends uses the original slice
restriction and unstraightens the two original refinement maps. -/
private theorem originalSharpEnd_refinedRestriction
    (c : F' ⟶ (realizedRestriction p).obj F) (d : (realizedRestriction p).obj G ⟶ G') :
    refinedSharpEndRestriction p F G F' G' c d ≫ coherentMarkedUnstraighteningOriginalSharpEnd F' G' =
    coherentMarkedUnstraighteningOriginalSharpEnd F G ≫ refinedSharpSliceRestriction p F G F' G' c d := by
  let R := realizedRestriction p
  let U := markedUn (S := T)
  let r := markedSharpDiagramEndRestriction (coherentRealization.map p) F G
  let m := markedSharpEndPrecomp c (R.obj G)
  let n := markedSharpEndPostcomp F' d
  let s : (sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G) : SSet.{u}) ⟶
      (sharpMapOver (unstraightenedLocal p F) (unstraightenedLocal p G) : SSet.{u}) :=
    sharpMapOverRestriction (isPullback_originalUnstraighteningProjection p F)
      (isPullback_originalUnstraighteningProjection p G)
  let a := sharpMapOverPrecomp (U.map c) (unstraightenedLocal p G)
  let b := sharpMapOverPostcomp (unstraightenedGlobal F') (U.map d)
  let f := coherentMarkedUnstraighteningOriginalSharpEnd F G
  let g := coherentMarkedUnstraighteningOriginalSharpEnd F' G'
  let h := coherentMarkedUnstraighteningOriginalSharpEnd F' (R.obj G)
  let k := coherentMarkedUnstraighteningOriginalSharpEnd (R.obj F) (R.obj G)
  have hn : n ≫ g = h ≫ b := originalSharpEnd_postcomp d
  have hm : m ≫ h = k ≫ a := originalSharpEnd_precomp c
  have hr : r ≫ k = f ≫ s := (originalSharpEnd_restriction p F G).symm
  change (r ≫ m ≫ n) ≫ g = f ≫ s ≫ a ≫ b
  calc
    _ = r ≫ m ≫ h ≫ b := by rw [Category.assoc, Category.assoc, hn]
    _ = r ≫ k ≫ a ≫ b := by rw [← Category.assoc m, hm, Category.assoc k]
    _ = _ := (Category.assoc r k (a ≫ b)).symm.trans
      ((congrArg (· ≫ a ≫ b) hr).trans (Category.assoc f s (a ≫ b)))

end
end HigherToposTheory
