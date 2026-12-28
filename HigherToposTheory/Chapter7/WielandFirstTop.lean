module

public import HigherToposTheory.Chapter7.WielandAWTop
public import HigherToposTheory.Chapter7.WielandFirstAdem
public import HigherToposTheory.Chapter7.WielandTopAdemTest
import HigherToposTheory.Chapter7.WielandAWCast
import HigherToposTheory.Chapter7.WielandAWCommute
import HigherToposTheory.Chapter7.WielandFirstCartan

/-!
# The first square on a top square

The two Cartan terms differ by swapping the factors. The cup-one primitive
contracts their sum and retains the prescribed restriction at zero.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

variable {X : SSet.{0}}

/-- The first square is a derivation on simplicial cocycle representatives. -/
theorem sqOne_cup {p q : ℕ} (a : X ⟶ EM p) (b : X ⟶ EM q) :
    cupKCocycles a b ≫ steenrodSq 1 (p+q) =
      emAdd (cupKCocycles (a ≫ steenrodSq 1 p) b ≫
        eqToHom (congrArg EM (show p+1+q = p+q+1 by omega)))
        (cupKCocycles (p := p) (q := q + 1) a (b ≫ steenrodSq 1 q)) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  rw [emAdd_app_val, cupCast_eval]
  exact sqOne_cupZero (a.app m x).1.1 (b.app m x).1.1 (a.app m x).2 (b.app m x).2

/-- The first square of the top square vanishes relative to the input's zero locus. -/
theorem sqOne_top_relative {n : ℕ} (A : X.Subcomplex) (f : X ⟶ EM n)
    (hf : A.ι ≫ f = emZero n) :
    RelCylinder A (f ≫ steenrodSq n n ≫ steenrodSq 1 (n+n)) (emZero (n+n+1)) := by
  rw [← Category.assoc, steenrodSq_top_cup, sqOne_cup, relCylinder_iff_emZero_emAdd,
    emAdd_emZero, relCylinder_emZero_succ_iff]
  refine ⟨cupOnePath f (f ≫ steenrodSq 1 n), cupOnePath_zero A _ _ hf, ?_⟩
  rw [cupOnePath_coboundary]
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  rw [emAdd_app_val, emAdd_app_val]
  exact add_comm _ _

/-- Every universal test with left index one and right index the degree holds. -/
theorem universalAdem_one_top (n : ℕ) : UniversalAdem 1 n n := by
  apply (topAdem_iff n).2
  apply Quotient.sound
  change Nonempty (SSet.Homotopy ((𝟙 (EM n) ≫ steenrodSq n n) ≫ steenrodSq 1 (n+n))
    (emZero (n+n+1)))
  rw [Category.assoc]
  exact (RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
    (RelativeMorphism.botEquiv.symm _)).mp
      (sqOne_top_relative ⊥ (𝟙 (EM n)) (Subsingleton.elim _ _))

end HigherToposTheory.WielandTower
