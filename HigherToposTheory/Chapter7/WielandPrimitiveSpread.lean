module

public import HigherToposTheory.Chapter7.WielandOpComplex
public import HigherToposTheory.Chapter7.WielandModelFill

/-!
# Extending a value on the universal simplex

A primitive chosen on the universal `i`-simplex determines values on all
`i`-simplices by transport. We extend first on ordinary chains, where even
degenerate simplices are free generators.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

noncomputable section

/-- The standard simplex associated to an object of the simplex category. -/
abbrev Δm := SSet.stdSimplex.{0}.obj

/-- Extend `y` linearly by transporting it along each simplex `[i] ⟶ m`. -/
def spread {i b : ℕ} (y : R ⟶ (T ⦋i⦌).X b) (m : SimplexCategory) :
    ((Δm m).chainComplex R).X i ⟶ (T m).X b :=
  Cofan.IsColimit.desc ((Δm m).isColimitChainComplexXCofan R i)
    (fun x => y ≫ (Tmap (stdSimplex.objEquiv x)).f b)

/-- On the generator indexed by `x`, the extension is the image of `y` under `x`. -/
theorem leg {i b : ℕ} (y : R ⟶ (T ⦋i⦌).X b) (m : SimplexCategory)
    (x : (Δm m) _⦋i⦌) :
    (Δm m).ιChainComplex x ≫ spread y m = y ≫ (Tmap (stdSimplex.objEquiv x)).f b :=
  Cofan.IsColimit.fac ((Δm m).isColimitChainComplexXCofan R i)
    (fun u => y ≫ (Tmap (stdSimplex.objEquiv u)).f b) x

/-- Postcomposition of simplices acts on the extension through all four output factors. -/
theorem spreadNat {i b : ℕ} (y : R ⟶ (T ⦋i⦌).X b) {m l : SimplexCategory}
    (f : m ⟶ l) :
    (chainComplexMap (stdSimplex.map f) R).f i ≫ spread y l =
      spread y m ≫ (Tmap f).f b := by
  apply chainComplex_hom_ext
  intro x
  rw [ι_chainComplexMap_f_assoc, leg, ← Category.assoc, leg, Category.assoc,
    ← HomologicalComplex.comp_f, ← Tmap_comp]
  rfl

end

end HigherToposTheory.WielandTower.FourOp.Primitive
