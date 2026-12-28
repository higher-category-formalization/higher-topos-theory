module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Homology.BifunctorFlip
public import HigherToposTheory.Chapter7.WielandOpComplex
public import HigherToposTheory.Chapter7.WielandOpTensor

/-!
# Interchanging two chain factors over the field of two elements

The symmetry of the total complex includes a sign on each summand.
It acts trivially here, so each component uses ordinary module symmetry.
-/

@[expose] public section
open CategoryTheory MonoidalCategory SSet
namespace HigherToposTheory.WielandTower.FourOp.Swap
open HomologicalComplex BraidedCategory
noncomputable section
abbrev V := ModuleCat.{0} (ZMod 2)
abbrev c := ComplexShape.down ℕ
abbrev F := curriedTensor V

/-- Swap the modules in each bidegree before totalization. -/
def braid₂ (A B : Target) :
    ((F.mapBifunctorHomologicalComplex c c).obj A).obj B ⟶
    ((F.flip.mapBifunctorHomologicalComplex c c).obj A).obj B :=
  HomologicalComplex₂.homMk (fun ij => (β_ (A.X ij.1) (B.X ij.2)).hom)
    (fun i j k _ => (braiding_naturality_left (A.d i j) (B.X k)).symm)
    (fun i j k _ => (braiding_naturality_right (A.X i) (B.d j k)).symm)

local instance koszul : TotalComplexShapeSymmetry c c c where
  symm i j := Nat.add_comm j i
  σ i j := (-1 : ℤˣ) ^ (i*j)
  σ_ε₁ := by
    rintro _ i rfl j
    change (-1 : ℤˣ)^((i+1)*j) * 1 = (-1)^j * (-1)^(i*j)
    rw [Nat.succ_mul, pow_add, mul_one, mul_comm]
  σ_ε₂ := by
    rintro i _ j rfl
    change (-1 : ℤˣ)^(i*(j+1)) * (-1)^i = 1 * (-1)^(i*j)
    rw [Nat.mul_succ, pow_add, mul_assoc, Int.units_mul_self, mul_one, one_mul]

/-- Exchange factors of the tensor complex. -/
def braid (A B : Target) : A ⊗ B ⟶ B ⊗ A :=
  HomologicalComplex₂.total.map (braid₂ A B) c ≫ (mapBifunctorFlipIso B A F c).hom

private lemma signs {X Y : V} (s : ℤˣ) (f : X ⟶ Y) : s • f = f := by
  rcases Int.units_eq_one_or s with e | e
  · rw [e, one_smul]
  · rw [e, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, ZModModule.neg_eq_self]

/-- The component formula on a tensor summand. -/
theorem onPair (A B : Target) (i j n : ℕ) (h : i+j=n) :
    ιTensorObj A B i j n h ≫ (braid A B).f n =
    (β_ (A.X i) (B.X j)).hom ≫ ιTensorObj B A j i n ((Nat.add_comm j i).trans h) := by
  have e := HomologicalComplex₂.ιTotal_map _ _ (braid₂ A B) c i j n h
  have d := ι_mapBifunctorFlipIso_hom B A F c j i n h
  rw [signs] at d
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (mapBifunctorFlipIso B A F c).hom.f n) e).trans
    ((Category.assoc _ _ _).trans (congrArg ((β_ (A.X i) (B.X j)).hom ≫ ·) d)))

end
end HigherToposTheory.WielandTower.FourOp.Swap
