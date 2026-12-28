module

public import HigherToposTheory.Chapter7.WielandBinaryTests
import all HigherToposTheory.Chapter7.WielandSwapBase
public import HigherToposTheory.Chapter7.WielandFourCutBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Input and output differentials on homogeneous tensor tests
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod SimplicialEilenbergMacLane
noncomputable section
variable {m : SimplexCategory} {p q N s d e : ℕ}

theorem leafLeg (l : ⦋p⦌ ⟶ m) :
    Primitive.gen p ≫ (K.map l).f p =
      (stdSimplex.obj m).ιNormalizedChainComplex (R := R) (stdSimplex.objEquiv.symm l) := by
  unfold Primitive.gen
  change _ ≫ (normalizedChainComplexMap (stdSimplex.map l) R).f p = _
  rw [ι_normalizedChainComplexMap_f]
  congr 1
  apply stdSimplex.objEquiv.injective
  change 𝟙 _ ≫ l = l
  rw [Category.id_comp]

theorem readD (u : Form m p) :
    readLeaf ((K.obj m).d (p+1) p ≫ u) = cobdry (readLeaf u) := by
  funext l
  rw [cobdry_zmod2_apply]
  have e : Primitive.gen (p+1) ≫ (K.map l).f (p+1) ≫ (K.obj m).d (p+1) p =
      ∑ i : Fin (p+2), Primitive.gen p ≫ (K.map (SimplexCategory.δ i ≫ l)).f p := by
    rw [← Category.assoc, leafLeg]
    change _ ≫ ((stdSimplex.obj m).normalizedChainComplex R).d (p+1) p = _
    rw [ιNormalizedChainComplex_d]
    apply Finset.sum_congr rfl
    intro i _
    rw [leafLeg]
    rcases neg_one_pow_eq_or ℤ i.val with h | h <;> simp only [h, neg_smul, one_smul]
    · rfl
    · exact ZModModule.neg_eq_self _
  rw [← Category.assoc] at e
  have E := congrArg (fun f => ModuleCat.Hom.hom f (1 : ZMod 2)) e
  rw [ModuleCat.hom_sum, LinearMap.sum_apply] at E
  change u ((Primitive.gen (p+1) ≫ (K.map l).f (p+1) ≫ (K.obj m).d (p+1) p).hom (1 : ZMod 2)) = _
  rw [← Category.assoc, E, map_sum]
  rfl

open Swap
abbrev leftD (m : SimplexCategory) (e d : ℕ) : (B m).X e ⟶ (B m).X d :=
  mapBifunctor.D₁ (K.obj m) (K.obj m) F c e d
abbrev rightD (m : SimplexCategory) (e d : ℕ) : (B m).X e ⟶ (B m).X d :=
  mapBifunctor.D₂ (K.obj m) (K.obj m) F c e d

theorem leftJoin {i j : ℕ} (a : i+1+j=e) (b : i+j=d)
    (x : (K.obj m).X (i+1)) (y : (K.obj m).X j) :
    leftD m e d (joinCut (X := K.obj m) a x y) =
      joinCut (X := K.obj m) b ((K.obj m).d (i+1) i x) y := by
  have h := mapBifunctor.ι_D₁ (K.obj m) (K.obj m) F c e d (i+1) j a
  rw [mapBifunctor.d₁_eq _ _ _ _ (show c.Rel (i+1) i from rfl) _ _ b, Swap.signs] at h
  exact ConcreteCategory.congr_hom h (x ⊗ₜ[ZMod 2] y)

theorem rightJoin {i j : ℕ} (a : i+(j+1)=e) (b : i+j=d)
    (x : (K.obj m).X i) (y : (K.obj m).X (j+1)) :
    rightD m e d (joinCut (X := K.obj m) a x y) =
      joinCut (X := K.obj m) b x ((K.obj m).d (j+1) j y) := by
  have h := mapBifunctor.ι_D₂ (K.obj m) (K.obj m) F c e d i (j+1) a
  rw [mapBifunctor.d₂_eq _ _ _ _ _ (show c.Rel (j+1) j from rfl) _ b, Swap.signs] at h
  exact ConcreteCategory.congr_hom h (x ⊗ₜ[ZMod 2] y)

variable {w : (B m).X d ⟶ R} {u : Form m p} {v : Form m q}
theorem Tests.left (hw : Tests w u v) (hd : p+q=d) (he : d+1=e) :
    Tests (leftD m e d ≫ w) ((K.obj m).d (p+1) p ≫ u) v := by
  constructor
  · intro a x y
    change w (leftD m e d _) = _
    rw [leftJoin a hd]
    exact hw.hit _ _ _
  · intro i j a hi x y
    change w (leftD m e d _) = _
    cases i with
    | succ i =>
      rw [leftJoin a (show i+j=d by omega)]
      exact hw.miss _ (by omega) _ _
    | zero =>
      have h := mapBifunctor.ι_D₁ (K.obj m) (K.obj m) F c e d 0 j a
      rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)] at h
      have z : leftD m e d (joinCut (X := K.obj m) a x y) = 0 :=
        ConcreteCategory.congr_hom h (x ⊗ₜ[ZMod 2] y)
      rw [z, map_zero]

theorem Tests.right (hw : Tests w u v) (hd : p+q=d) (he : d+1=e) :
    Tests (rightD m e d ≫ w) u ((K.obj m).d (q+1) q ≫ v) := by
  constructor
  · intro a x y
    change w (rightD m e d _) = _
    rw [rightJoin a hd]
    exact hw.hit _ _ _
  · intro i j a hi x y
    change w (rightD m e d _) = _
    cases j with
    | succ j =>
      rw [rightJoin a (show i+j=d by omega)]
      exact hw.miss _ hi _ _
    | zero =>
      have h := mapBifunctor.ι_D₂ (K.obj m) (K.obj m) F c e d i 0 a
      rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)] at h
      have z : rightD m e d (joinCut (X := K.obj m) a x y) = 0 :=
        ConcreteCategory.congr_hom h (x ⊗ₜ[ZMod 2] y)
      rw [z, map_zero]

end

end HigherToposTheory.WielandTower.FourOp.Specialize
