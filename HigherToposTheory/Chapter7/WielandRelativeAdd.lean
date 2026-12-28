module

public import HigherToposTheory.Chapter7.WielandEMTranslate
import HigherToposTheory.Chapter7.WielandEMPositive
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Relative additivity of simplicial Steenrod squares

For the tower in the Sullivan argument for HTT Warning 7.2.2.31, the cross
term witnessing additivity must vanish on the prescribed subcomplex.
Bilinearity gives this even when just one input vanishes there.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {i n : ℕ}

private noncomputable def crossPrimitive (hi : i + 1 ≤ n) (a b : X ⟶ EM n) :
    X ⟶ cochains (ZMod 2) (n + i) where
  app m := TypeCat.ofHom fun x ↦
    ⟨cupKFun (k := n - (i + 1) + 1) (N := n + i) (by omega)
      (a.app m x).1.1 (b.app m x).1.1,
      isNormalized_cupKFun _ (a.app m x).1.2 (b.app m x).1.2⟩
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    funext β
    change cupKFun (k := n - (i + 1) + 1) (N := n + i) (by omega)
      (a.app l (X.map θ x)).1.1 (b.app l (X.map θ x)).1.1 β = _
    rw [a.naturality_apply, b.naturality_apply]
    exact cupKFun_comp _ (a.app m x).1.1 (b.app m x).1.1 θ.unop β

private lemma crossPrimitive_boundary (hi : i + 1 ≤ n) (a b : X ⟶ EM n) :
    crossPrimitive hi a b ≫ coboundaryToCocycles (ZMod 2) (n + i) =
      emAdd (emAdd a b ≫ steenrodSq (i + 1) n)
        (emAdd (a ≫ steenrodSq (i + 1) n) (b ≫ steenrodSq (i + 1) n)) := by
  ext m x
  apply Subtype.ext
  apply Subtype.ext
  change cobdry (cupKFun (k := n - (i + 1) + 1) (N := n + i) (by omega)
    (a.app m x).1.1 (b.app m x).1.1) = _
  rw [cobdry_cupKFun_succ, (a.app m x).2, (b.app m x).2, cupKFun_zero_left,
    cupKFun_zero_right, zero_add, zero_add]
  change _ = steenrodSqFun (i + 1) n ((a.app m x).1.1 + (b.app m x).1.1) +
    (steenrodSqFun (i + 1) n (a.app m x).1.1 + steenrodSqFun (i + 1) n (b.app m x).1.1)
  simp only [steenrodSqFun, hi, ↓reduceDIte]
  rw [cupKFun_add_left, cupKFun_add_right, cupKFun_add_right]
  funext β
  simp only [Pi.add_apply]
  have cancel (u v w t : ZMod 2) : v + w = (u + v + (w + t)) + (u + t) := by
    calc
      _ = v + w + ((u + t) + (u + t)) := by rw [zmod2_add_self, add_zero]
      _ = _ := by ac_rfl
  exact cancel _ _ _ _

/-- Additivity of every simplicial square relative to a common zero subcomplex.
It suffices that either input restrict to zero. -/
theorem steenrodSq_add_relCylinder (A : X.Subcomplex) (i n : ℕ) (a b : X ⟶ EM n)
    (h : A.ι ≫ a = emZero n ∨ A.ι ≫ b = emZero n) :
    RelCylinder A (emAdd a b ≫ steenrodSq i n)
      (emAdd (a ≫ steenrodSq i n) (b ≫ steenrodSq i n)) := by
  cases i with
  | zero =>
    simp only [steenrodSq_zero, Category.comp_id]
    exact .refl _ _
  | succ i =>
    by_cases hi : i + 1 ≤ n
    · apply relCylinder_iff_emZero_emAdd.mpr
      apply (relCylinder_emZero_succ_iff A _).mpr
      refine ⟨crossPrimitive hi a b, ?_, crossPrimitive_boundary hi a b⟩
      change crossPrimitive hi (A.ι ≫ a) (A.ι ≫ b) = _
      rcases h with ha | hb
      · rw [ha]
        ext m x
        apply Subtype.ext
        exact cupKFun_zero_left (p := n) (q := n) (by omega) _
      · rw [hb]
        ext m x
        apply Subtype.ext
        exact cupKFun_zero_right (p := n) (q := n) (by omega) _
    · have hz : steenrodSq (i + 1) n = emZero _ := steenrodSq_of_gt (not_le.mp hi)
      rw [hz, comp_emZero, comp_emZero, comp_emZero, emAdd_self]
      exact .refl _ _

end HigherToposTheory.WielandTower
