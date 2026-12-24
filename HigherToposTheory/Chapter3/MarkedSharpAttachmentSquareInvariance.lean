module

public import HigherToposTheory.Chapter2.HomotopyCartesianSquares
public import HigherToposTheory.Chapter1.GeometricKanComparison
import all HigherToposTheory.Chapter2.HomotopyCartesianSquares

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P A B Z P' A' B' Z' : SSet.{u}}
  [P.KanComplex] [A.KanComplex] [B.KanComplex] [Z.KanComplex]
  [P'.KanComplex] [A'.KanComplex] [B'.KanComplex] [Z'.KanComplex]
  {l : P ⟶ A} {r : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
  {l' : P' ⟶ A'} {r' : P' ⟶ B'} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}

/-- Homotopy-Cartesian sharp squares are preserved by levelwise
geometric weak equivalences of the actual Kan complexes. -/
theorem isHomotopyCartesian_iff_of_geometricSquare
    (s : CommSq l r f g) (s' : CommSq l' r' f' g')
    (e : P ⟶ P') (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (hl : l ≫ a = e ≫ l') (hr : r ≫ b = e ≫ r')
    (hf : a ≫ f' = f ≫ z) (hg : b ≫ g' = g ≫ z)
    (hA : simplicialGeometricWeakEquivalences a) (hB : simplicialGeometricWeakEquivalences b)
    (hZ : simplicialGeometricWeakEquivalences z) (hP : simplicialGeometricWeakEquivalences e) :
    IsHomotopyCartesian l r f g ↔ IsHomotopyCartesian l' r' f' g' := by
  let T := Classical.choice (KanFibrationReplacement.nonempty f')
  let : T.obj.KanComplex := T.kanComplex_obj
  let t := a ≫ T.i
  have ht : t ≫ T.p = f ≫ z :=
    (Category.assoc a _ _).trans ((congrArg (a ≫ ·) T.fac).trans hf)
  have hA' : HasSimplicialHomotopyInverse a := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hA)
  have hB' : HasSimplicialHomotopyInverse b := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hB)
  have hZ' : HasSimplicialHomotopyInverse z := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hZ)
  have ht' : HasSimplicialHomotopyInverse t :=
    (hasSimplicialHomotopyInverse_comp_iff_right a T.i hA').2 T.hasSimplicialHomotopyInverse
  let gap := T.gap s'
  have hcomm : (l ≫ t) ≫ T.p = (r ≫ b) ≫ g' := by
    calc
      _ = l ≫ f ≫ z := (Category.assoc l t T.p).trans (congrArg (l ≫ ·) ht)
      _ = r ≫ g ≫ z := (Category.assoc l f z).symm.trans
        ((congrArg (· ≫ z) s.w).trans (Category.assoc r g z))
      _ = _ := ((Category.assoc r b g').trans (congrArg (r ≫ ·) hg)).symm
  let u := pullback.lift (f := T.p) (g := g') (l ≫ t) (r ≫ b) hcomm
  have hu : u = e ≫ gap := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, T.gap_fst]
      exact (Category.assoc l a T.i).symm.trans ((congrArg (· ≫ T.i) hl).trans (Category.assoc e l' T.i))
    · rw [pullback.lift_snd, Category.assoc, T.gap_snd]
      exact hr
  have hTest : IsHomotopyCartesian l r f g ↔ HasSimplicialHomotopyInverse u :=
    isHomotopyCartesian_iff_of_kanCospan s t b z ht hg ht' hB' hZ'
  let : (pullback T.p g').KanComplex := kanComplex_pullback_of_fibration T.p g'
  have he : HasSimplicialHomotopyInverse e := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hP)
  have hGap : HasSimplicialHomotopyInverse u ↔ HasSimplicialHomotopyInverse gap := by
    rw [hu]
    exact hasSimplicialHomotopyInverse_comp_iff_right e gap he
  have hT : HasSimplicialHomotopyInverse gap ↔ IsHomotopyCartesian l' r' f' g' := by
    refine ⟨fun h ↦ (isHomotopyCartesian_iff_exists s').2 ⟨T, h⟩, fun h ↦ ?_⟩
    exact (isHomotopyCartesian_iff_forall s').1 h T
  exact hTest.trans (hGap.trans hT)

end
end HigherToposTheory
