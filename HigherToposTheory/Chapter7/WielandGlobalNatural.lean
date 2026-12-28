module

public import HigherToposTheory.Chapter7.WielandReaderPair
import HigherToposTheory.Chapter7.WielandFourCutLeaf

/-!
# Pullback of fourfold cochain evaluation

The operation in `OnCuts.fixedPrism` is natural before evaluation. Pulling back
all four copies of the cochain preserves this naturality through the change
of degree, so evaluation on a simplex reduces to evaluation on its identity.
-/

public section

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis CategoryTheory CategoryTheory.Limits SSet
open MonoidalCategory
open scoped Simplicial

variable {m l : SimplexCategory} {d : ℕ}

/-- Graded evaluation on a tensor square commutes with simultaneous pullback. -/
private theorem twice_natural {X Y : Target} (f : X ⟶ Y) (u : Reader Y) (v : Reader X)
    (h : ∀ i, f.f i ≫ u i = v i) (n : ℕ) :
    (f ⊗ₘ f).f n ≫ twice u n = twice v n := by
  apply pairExt (X := X) (Y := X)
  intro i j e x y
  subst n
  change readElem (twice u) (push (f ⊗ₘ f) (Permutation.pair ⟨i, x⟩ ⟨j, y⟩)) =
    readElem (twice v) (Permutation.pair ⟨i, x⟩ ⟨j, y⟩)
  rw [Permutation.mapPair, twice_pair, twice_pair]
  exact congrArg₂ (· * ·) (ConcreteCategory.congr_hom (h i) x)
    (ConcreteCategory.congr_hom (h j) y)

/-- Pull the cochain back along any simplex map, including a degeneracy. -/
theorem fourth_natural (f : m ⟶ l) (u : (K.obj l).X d ⟶ Exchange.R) (i : ℕ) :
    (Tmap f).f i ≫ fourth u i = fourth ((K.map f).f d ≫ u) i := by
  unfold fourth
  apply twice_natural (K.map f ⊗ₘ K.map f)
  apply twice_natural (K.map f)
  intro j
  by_cases e : j = d
  · subst j
    rw [inDegree_self, inDegree_self]
  · simp only [inDegree, dite_eq_right e, comp_zero]

/-- Transport the evaluated operation, including the degree cast in `OnCuts.fixedPrism`. -/
theorem fourth_val_natural {k i j : ℕ} (z : Obj k) (e : k+i = j)
    (f : m ⟶ l) (u : (K.obj l).X d ⟶ Exchange.R) :
    (K.map f).f i ≫ z.val l i ≫ ((T l).XIsoOfEq e).hom ≫ fourth u j =
      z.val m i ≫ ((T m).XIsoOfEq e).hom ≫ fourth ((K.map f).f d ≫ u) j := by
  rw [← Category.assoc, z.property.1 f i, Category.assoc,
    ← Category.assoc ((Tmap f).f (k+i)),
    HomologicalComplex.XIsoOfEq_hom_naturality, Category.assoc, fourth_natural]

/-- Compute the shifted primitive on any simplex from its value on the identity. -/
theorem fourth_val_leaf {k i j : ℕ} (z : Obj k) (e : k+i = j)
    (β : ⦋i⦌ ⟶ l) (u : (K.obj l).X d ⟶ Exchange.R) :
    fourth u j (((T l).XIsoOfEq e).hom (z.val l i (leaf β))) =
      fourth ((K.map β).f d ≫ u) j
        (((T ⦋i⦌).XIsoOfEq e).hom (z.val ⦋i⦌ i (leaf (𝟙 ⦋i⦌)))) := by
  have h := ConcreteCategory.congr_hom (fourth_val_natural z e β u) (leaf (𝟙 ⦋i⦌))
  rw [← Category.id_comp β, ← leaf_map]
  exact h

end HigherToposTheory.WielandTower.FourOp.Specialize
