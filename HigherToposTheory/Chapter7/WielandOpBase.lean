module

public import HigherToposTheory.Chapter7.WielandExchangeBase
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Operations on the normalized chains of simplices

The two pairs of outputs correspond to the two inner cup products.
We work over the field of two elements, where the two terms of the
differential have the same sign.
-/

@[expose] public section
open CategoryTheory SSet MonoidalCategory
namespace HigherToposTheory.WielandTower.FourOp
open Exchange
noncomputable section

abbrev Target := ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ
abbrev K : SimplexCategory ⥤ Target :=
  SSet.stdSimplex.{0} ⋙ normalizedChainComplexFunctorObj R
abbrev T (m : SimplexCategory) : Target :=
  (K.obj m ⊗ K.obj m) ⊗ (K.obj m ⊗ K.obj m)
abbrev Tmap {m l : SimplexCategory} (f : m ⟶ l) : T m ⟶ T l :=
  (K.map f ⊗ₘ K.map f) ⊗ₘ (K.map f ⊗ₘ K.map f)

/-- Families raising degree by `k`, before imposing naturality. -/
abbrev Raw (k : ℕ) :=
  (m : SimplexCategory) → (i : ℕ) → ((K.obj m).X i ⟶ (T m).X (k+i))

variable {k : ℕ}

def Natural (z : Raw k) : Prop :=
  ∀ {m l : SimplexCategory} (f : m ⟶ l) (i : ℕ),
    (K.map f).f i ≫ z l i = z m i ≫ (Tmap f).f (k+i)

/-- Only degree zero has an extra condition. -/
def Closed (z : Raw k) : Prop :=
  k = 0 → ∀ (m : SimplexCategory) (i : ℕ),
    z m (i+1) ≫ (T m).d (k+(i+1)) (k+i) = (K.obj m).d (i+1) i ≫ z m i

/-- Precompose by the source differential, with no contribution on vertices. -/
def lower (h : Raw (k+1)) (m : SimplexCategory) (i : ℕ) :
    (K.obj m).X i ⟶ (T m).X (k+i) :=
  match i with
  | 0 => 0
  | i+1 => (K.obj m).d (i+1) i ≫ h m i ≫
      ((T m).XIsoOfEq (show k+1+i = k+(i+1) by omega)).hom

/-- The differential on families of positive degree. -/
def bd (h : Raw (k+1)) : Raw k := fun m i =>
  h m i ≫ (T m).d (k+1+i) (k+i) + lower h m i

end
end HigherToposTheory.WielandTower.FourOp
