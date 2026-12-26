module

public import HigherToposTheory.Chapter5.ReducedProjectiveClassGroup
public import HigherToposTheory.Chapter5.WallRelativeConeTerms

import all HigherToposTheory.Chapter5.ReducedProjectiveClassGroup

/-!
# The reduced Euler class of the relative chain cone

The reduced Wall Euler class of the mapping cone is the target class minus the source
class. This is the algebraic cone calculation for the relative step in
[Wall 1965, §3, pp. 64–65](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=10),
cited in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HigherToposTheory

/-- The reduced Euler class of the actual mapping cone is the target class minus the
source class. The cutoffs are exclusive, so the shifted source contributes up to the
cutoff `N_C + 1`. -/
theorem wallEulerChar_homotopyCofiber
    {R : Type u} [Ring R] {C P : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : C ⟶ P) (N_C N_P : ℕ)
    [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    [∀ n, Module.Finite R (P.X n)] [∀ n, Module.Projective R (P.X n)]
    [∀ n, Module.Finite R ((homotopyCofiber f).X n)]
    [∀ n, Module.Projective R ((homotopyCofiber f).X n)]
    (hC : ∀ n ≥ N_C, Subsingleton (C.X n)) (hP : ∀ n ≥ N_P, Subsingleton (P.X n)) :
    wallEulerChar (homotopyCofiber f) (max (N_C + 1) N_P) =
      wallEulerChar P N_P - wallEulerChar C N_C := by
  let N := max N_C N_P
  have hcone := (homotopyCofiber_finiteProjectiveTerms f N_C N_P
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hC
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hP).2.2
  rw [wallEulerChar_eq_of_ge (homotopyCofiber f)
      (show max (N_C + 1) N_P ≤ N + 1 by dsimp [N]; omega) hcone,
    wallEulerChar_eq_of_ge C (le_max_left N_C N_P) hC,
    wallEulerChar_eq_of_ge P (show N_P ≤ N + 1 from (le_max_right N_C N_P).trans
      (Nat.le_succ N)) hP]
  conv_lhs => unfold wallEulerChar
  refine alternatingSum_eq_wallEulerChar_sub C P N
    (fun n ↦ ReducedK0.ofModule R ((homotopyCofiber f).X n)) ?_ ?_
  · exact ReducedK0.ofModule_congr (homotopyCofiber.XIso f 0 (by decide)).toLinearEquiv
  · intro n
    let e : (homotopyCofiber f).X (n + 1) ≅ ModuleCat.of R (C.X n × P.X (n + 1)) :=
      homotopyCofiber.XIsoBiprod f (n + 1) n rfl ≪≫
        ModuleCat.biprodIsoProd (C.X n) (P.X (n + 1))
    exact (ReducedK0.ofModule_congr e.toLinearEquiv).trans
      (ReducedK0.ofModule_prod (C.X n) (P.X (n + 1)))

end HigherToposTheory
