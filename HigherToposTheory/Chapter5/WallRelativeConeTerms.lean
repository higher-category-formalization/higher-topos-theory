module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite projective terms of the relative chain cone

This is an algebraic input to the relative step in Wall's finiteness argument
([Wall 1965, Theorem A, §1, p. 60](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/findom1.pdf#page=6)),
cited in [HTT Remark 5.4.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=440).
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HigherToposTheory

/-- The mapping cone of a chain map between bounded complexes of finitely generated
projective modules again has finitely generated projective terms. Here `N_C` and
`N_P` are the respective degrees from which the source and target are zero. The
cone vanishes from degree `max (N_C + 1) N_P`. -/
theorem homotopyCofiber_finiteProjectiveTerms
    {R : Type u} [Ring R] {C P : ChainComplex (ModuleCat.{v} R) ℕ}
    (f : C ⟶ P) (N_C N_P : ℕ)
    (hCFin : ∀ n, Module.Finite R (C.X n))
    (hCProj : ∀ n, Module.Projective R (C.X n))
    (hCBound : ∀ n ≥ N_C, Subsingleton (C.X n))
    (hPFin : ∀ n, Module.Finite R (P.X n))
    (hPProj : ∀ n, Module.Projective R (P.X n))
    (hPBound : ∀ n ≥ N_P, Subsingleton (P.X n)) :
    (∀ n, Module.Finite R ((homotopyCofiber f).X n)) ∧
      (∀ n, Module.Projective R ((homotopyCofiber f).X n)) ∧
      (∀ n ≥ max (N_C + 1) N_P, Subsingleton ((homotopyCofiber f).X n)) := by
  have hTerms (n : ℕ) :
      Module.Finite R ((homotopyCofiber f).X n) ∧
        Module.Projective R ((homotopyCofiber f).X n) := by
    cases n with
    | zero =>
        let e : (homotopyCofiber f).X 0 ≅ P.X 0 :=
          homotopyCofiber.XIso f 0 (by simp [ComplexShape.down, ComplexShape.down'])
        let := hPFin 0
        let := hPProj 0
        exact ⟨Module.Finite.equiv e.toLinearEquiv.symm,
          Module.Projective.of_equiv' e.toLinearEquiv.symm⟩
    | succ n =>
        let e : (homotopyCofiber f).X (n + 1) ≅ ModuleCat.of R (C.X n × P.X (n + 1)) :=
          homotopyCofiber.XIsoBiprod f (n + 1) n rfl ≪≫
            ModuleCat.biprodIsoProd (C.X n) (P.X (n + 1))
        let := hCFin n
        let := hCProj n
        let := hPFin (n + 1)
        let := hPProj (n + 1)
        exact ⟨Module.Finite.equiv e.toLinearEquiv.symm,
          Module.Projective.of_equiv' e.toLinearEquiv.symm⟩
  refine ⟨fun n ↦ (hTerms n).1, fun n ↦ (hTerms n).2, fun n hn ↦ ?_⟩
  let := hPBound n (le_trans (le_max_right _ _) hn)
  refine ModuleCat.subsingleton_of_isZero
    (homotopyCofiber.isZero_X f n (ModuleCat.isZero_of_subsingleton (P.X n)) ?_)
  intro j hj
  change j + 1 = n at hj
  have hshift : N_C + 1 ≤ n := le_trans (le_max_left _ _) hn
  let := hCBound j (by omega)
  exact ModuleCat.isZero_of_subsingleton (C.X j)

end HigherToposTheory
