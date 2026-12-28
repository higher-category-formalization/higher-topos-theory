module

public import HigherToposTheory.Chapter7.WielandBinaryDifferential
public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandFourCutLeaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialEilenbergMacLane SimplicialSteenrod

variable {m : SimplexCategory} {n : ℕ}

/-- Extend a normalized cocycle linearly from the nondegenerate simplices. -/
noncomputable def emForm (x : (EM n).obj (Opposite.op m)) : Form m n :=
  Cofan.IsColimit.desc ((Δm m).isColimitCofanNormalizedChainComplex R n)
    fun a => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2)
      (x.1.1 (stdSimplex.objEquiv a.val)))

/-- Evaluation recovers the cocycle on every simplex, including degenerate ones. -/
theorem emForm_leaf (x : (EM n).obj (Opposite.op m)) (l : ⦋n⦌ ⟶ m) :
    emForm x (leaf l) = x.1.1 l := by
  by_cases h : Mono l
  · rw [leaf, leafLeg]
    have ha := (stdSimplex.mem_nonDegenerate_iff_mono (stdSimplex.objEquiv.symm l)).mpr
      (by rwa [Equiv.apply_symm_apply])
    have e := Cofan.IsColimit.fac ((Δm m).isColimitCofanNormalizedChainComplex R n)
      (fun a => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) (ZMod 2)
        (x.1.1 (stdSimplex.objEquiv a.val)))) ⟨_, ha⟩
    refine (ConcreteCategory.congr_hom e (1 : ZMod 2)).trans ?_
    exact (one_smul _ _).trans (congrArg x.1.1 (Equiv.apply_symm_apply _ l))
  · rw [leaf_zero l h, map_zero, x.1.2 l h]

end HigherToposTheory.WielandTower.FourOp.Specialize
