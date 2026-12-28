module

public import HigherToposTheory.Chapter7.WielandBinarySeparation
public import HigherToposTheory.Chapter7.WielandBinaryDifferential
import all HigherToposTheory.Chapter7.WielandSwapBase
public import HigherToposTheory.Chapter7.WielandFourCutBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Recovering the chain identity from the scalar cup differential
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod SimplicialEilenbergMacLane
noncomputable section
variable {m : SimplexCategory} {p q N s d e : ℕ}
open Swap
variable {w : (B m).X d ⟶ R} {u : Form m p} {v : Form m q}

theorem tests_ext {z z' : (B m).X d}
    (h : ∀ p q, p+q=d → ∀ (u : Form m p) (v : Form m q) (w : (B m).X d ⟶ R),
      Tests w u v → w z = w z') : z = z' := by
  apply bidegree_ext (K.obj m) (K.obj m)
  intro i j a f g
  refine h i j a (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (ModuleCat.ofHom (bidegreeEval (K.obj m) (K.obj m) a f g)) ?_
  constructor
  · intro b x y
    exact eval_incl _ _ a f g x y
  · intro k l b ne x y
    exact eval_other _ _ a f g b ne x y

theorem readFaces (hw : Tests w u v) (h : p+q=d) (a : N+s=d)
    (β : ⦋N+1⦌ ⟶ m) :
    w (((B m).XIsoOfEq a).hom
      (∑ i : Fin (N+2), innerCut s 0 (SimplexCategory.δ i ≫ β))) =
      cobdry (cupKFun (N := N) (k := s) (h.trans a.symm) (readLeaf u) (readLeaf v)) β := by
  subst a
  rw [cobdry_zmod2_apply]
  change w (∑ i : Fin (N+2), innerCut s 0 (SimplexCategory.δ i ≫ β)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => readZero hw h _

theorem readBoundary (hw : Tests w u v) (h : p+q=d) (a : N+s=d)
    (β : ⦋N+1⦌ ⟶ m) :
    w ((B m).d (N+1+s) d (innerCut s 0 β)) =
    cupKFun (N := N+1) (k := s) (p := p+1) (q := q) (by omega)
      (cobdry (readLeaf u)) (readLeaf v) β +
    cupKFun (N := N+1) (k := s) (p := p) (q := q+1) (by omega)
      (readLeaf u) (cobdry (readLeaf v)) β := by
  have he : d+1=N+1+s := by omega
  have L := readZero (hw.left h he) (by omega) β
  have J := readZero (hw.right h he) (by omega) β
  rw [readD] at L J
  rw [← L, ← J]
  change w (leftD m (N+1+s) d (innerCut s 0 β) + rightD m (N+1+s) d (innerCut s 0 β)) = _
  exact map_add _ _ _

theorem innerPositive (β : ⦋N+1⦌ ⟶ m) (s : ℕ) :
    ((B m).XIsoOfEq (show N+(s+1)=N+1+s by omega)).hom
      (∑ i : Fin (N+2), innerCut (s+1) 0 (SimplexCategory.δ i ≫ β)) =
    (B m).d (N+1+(s+1)) (N+1+s) (innerCut (s+1) 0 β) +
      innerCut s 0 β + innerCut s 1 β := by
  apply tests_ext
  intro i j h u v w hw
  rw [readFaces hw h, map_add, map_add, readBoundary hw h (show N+(s+1)=N+1+s by omega),
    readZero hw h, readOne hw h]
  exact congrFun (cobdry_cupKFun_succ (N := N) (k := s) (by omega) (readLeaf u) (readLeaf v)) β

theorem innerBase (β : ⦋N+1⦌ ⟶ m) :
    (∑ i : Fin (N+2), innerCut 0 0 (SimplexCategory.δ i ≫ β)) =
    (B m).d (N+1+0) (N+0) (innerCut 0 0 β) := by
  apply tests_ext
  intro i j h u v w hw
  change i+j=N at h
  subst N
  rw [readBoundary hw rfl (show i+j+0=i+j+0 from rfl), map_sum]
  simp only [readZero hw rfl]
  have z := congrFun (cobdry_cupKFun_zero (readLeaf u) (readLeaf v)) β
  rw [cobdry_zmod2_apply] at z
  exact z

end

end HigherToposTheory.WielandTower.FourOp.Specialize
