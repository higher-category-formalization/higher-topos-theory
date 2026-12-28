module

public import HigherToposTheory.Chapter7.WielandOperationBasis
public import Mathlib.Algebra.Module.Submodule.LinearMap
import HigherToposTheory.Chapter7.CyclicNervePolynomial
import HigherToposTheory.Chapter7.WielandPostSquare

/-!
# The unstable module on one generator

For the projective resolutions used in the Sullivan argument for HTT Warning
7.2.2.31, realize the module on a degree `n` generator inside the tuple action.
Under `testOpEquiv`, applying a square to symmetric coefficients amounts to
postcomposing the corresponding operation with that square.
-/

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

private theorem sq_mem_symmetricTests (n k d : ℕ) (f : Level n d → ZMod 2)
    (hf : f ∈ symmetricTests n d) :
    (tupleAction n).sq k d f ∈ symmetricTests n (d + k) := by
  obtain ⟨T, hT⟩ := (testOpEquiv n d).surjective ⟨f, hf⟩
  have he : testOp n d T = f := congrArg Subtype.val hT
  rw [← he, ← testOp_postSq]
  exact testOp_symmetric _

/-- The symmetric part of the tuple action on `n` labelled variables. -/
@[expose] public noncomputable def freeOne (n : ℕ) : UnstableModule :=
  let A : SquareAction := {
    grade d := symmetricTests n d
    sq k d := ((tupleAction n).sq k d).restrict (by exact sq_mem_symmetricTests n k d)
    sq_zero d x := Subtype.ext ((tupleAction n).sq_zero d x.val)
    unstable h x := Subtype.ext ((tupleAction n).unstable h x.val) }
  let incl : A.Hom (tupleAction n) := {
    map d := (symmetricTests n d).subtype
    comm_sq _ _ _ := rfl }
  ⟨A, by
    exact reflectAdem (N := ⟨tupleAction n, tuple_adem n⟩) incl
      (fun d => (symmetricTests n d).subtype_injective)⟩

/-- The product of the degree-one variables, including the empty product for `n = 0`. -/
@[expose] public noncomputable def generator (n : ℕ) : (freeOne n).grade n :=
  ⟨fun _ => 1, fun _ _ _ => rfl⟩

end HigherToposTheory.WielandUnstableSquares.TensorResolution
