module

public import HigherToposTheory.Chapter7.WielandEMAdd
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Primitives for mixed cup products

In the binomial comparison for HTT Warning 7.2.2.31, two inner squares
can have different degrees. The two orders of their cup-$k$ product
cancel up to the coboundary of their cup-$(k + 1)$ product.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {p q k N : ℕ}

/-- The normalized cup-$(k + 1)$ cochain on two mod-two cocycles. -/
noncomputable def mixPrimitive (h : p + q = N + 1 + k) (a : X ⟶ EM p) (b : X ⟶ EM q) :
    X ⟶ cochains (ZMod 2) N where
  app m := TypeCat.ofHom fun x ↦
    ⟨cupKFun (k := k + 1) (N := N) (by omega) (a.app m x).1.1 (b.app m x).1.1,
      by exact isNormalized_cupKFun _ (a.app m x).1.2 (b.app m x).1.2⟩
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext β
    change cupKFun (k := k + 1) (N := N) (by omega)
      (a.app l (X.map θ x)).1.1 (b.app l (X.map θ x)).1.1 β = _
    rw [a.naturality_apply, b.naturality_apply]
    exact cupKFun_comp _ (a.app m x).1.1 (b.app m x).1.1 θ.unop β

/-- Both orders of the cup-$k$ product occur in the boundary. -/
theorem mixPrimitive_cobdry (h : p + q = N + 1 + k) (a : X ⟶ EM p) (b : X ⟶ EM q)
    {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    cobdry ((mixPrimitive h a b).app m x).1 =
      cupKFun (N := N + 1) (k := k) h (a.app m x).1.1 (b.app m x).1.1 +
      cupKFun (N := N + 1) (k := k) (by omega) (b.app m x).1.1 (a.app m x).1.1 := by
  change cobdry (cupKFun (N := N) (k := k + 1) (by omega)
    (a.app m x).1.1 (b.app m x).1.1) = _
  rw [cobdry_cupKFun_succ, (a.app m x).2, (b.app m x).2, cupKFun_zero_left,
    cupKFun_zero_right, zero_add, zero_add]

/-- Apply the mixed boundary formula to two squares of the same cocycle. -/
theorem mixPrimitive_squares {n i j : ℕ} (f : X ⟶ EM n)
    (h : n + i + (n + j) = N + 1 + k) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    cobdry ((mixPrimitive h (f ≫ steenrodSq i n) (f ≫ steenrodSq j n)).app m x).1 =
      cupKFun (N := N + 1) (k := k) h (steenrodSqFun i n (f.app m x).1.1)
        (steenrodSqFun j n (f.app m x).1.1) +
      cupKFun (N := N + 1) (k := k) (by omega) (steenrodSqFun j n (f.app m x).1.1)
        (steenrodSqFun i n (f.app m x).1.1) :=
  mixPrimitive_cobdry h (f ≫ steenrodSq i n) (f ≫ steenrodSq j n) x

end HigherToposTheory.WielandTower
