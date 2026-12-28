module
public import HigherToposTheory.Chapter7.WielandComposeBinary
public import HigherToposTheory.Chapter7.WielandComposeGenerators

/-! Degree-zero nested cuts are composites of ordinary chain maps. -/
public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

private noncomputable def diagonal (m : SimplexCategory) (x : ZMod 2) : K.obj m ⟶ B m :=
  ChainComplex.ofHom (innerFamily 0 x m) (innerFamily_d_zero x m)

private theorem factor (m : SimplexCategory) (z x y : ZMod 2) (i : ℕ) :
    fourFamily 0 0 0 (n := 0) rfl z x y m i =
      (diagonal m z ≫ (diagonal m x ⊗ₘ diagonal m y)).f i ≫
        ((T m).XIsoOfEq (Nat.zero_add i).symm).hom := by
  rw [HomologicalComplex.comp_f, Category.assoc]
  symm
  refine comp_fourFamily 0 0 0 rfl z x y _ (innerFamily_leaf 0 z)
    (innerFamily 0 x m) (innerFamily 0 y m) _
    (fun _ => innerFamily_leaf 0 x) (fun _ => innerFamily_leaf 0 y) ?_
  intro p q h u v
  have pairDegree {d : ℕ} (hd : i = d) :
      ((T m).XIsoOfEq hd).hom
          ((diagonal m x ⊗ₘ diagonal m y).f i (joinCut (X := K.obj m) h u v)) =
        joinCut (X := B m) (h.trans hd) (innerFamily 0 x m p u) (innerFamily 0 y m q v) := by
    change p + q = i at h
    subst d i
    exact eq_of_heq (Sigma.mk.inj (Permutation.mapPair (diagonal m x) (diagonal m y)
      ⟨p, u⟩ ⟨q, v⟩)).2
  exact pairDegree (Nat.zero_add i).symm

/-- The three binary diagonals may be oriented independently. -/
theorem four_closed (z x y : ZMod 2) :
    Closed (fourFamily 0 0 0 (n := 0) rfl z x y) := by
  intro _ m i
  rw [factor, factor]
  simpa only [Category.assoc, HomologicalComplex.d_comp_XIsoOfEq_hom,
    HomologicalComplex.XIsoOfEq_hom_comp_d] using
    congrArg (· ≫ ((T m).XIsoOfEq (Nat.zero_add i).symm).hom)
      ((diagonal m z ≫ (diagonal m x ⊗ₘ diagonal m y)).comm (i+1) i)

end HigherToposTheory.WielandTower.FourOp.Specialize
