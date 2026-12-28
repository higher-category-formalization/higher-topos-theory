module

public import HigherToposTheory.Chapter7.WielandLiftBase

public section

open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

variable {A : Target} {P : Data A}

/-- Compatible equivariant levels assemble into a chain map realizing every
prescribed shuffle value. -/
theorem assemble (v : (n : ℕ) → Level P n) (h : ∀ n, Links (v n) (v (n+1))) :
    ∃ F : C ⟶ A, (∀ g, N (L g) ≫ F = F ≫ P.ρ g) ∧
      ∀ n p, image n p ≫ F.f n = P.D n p := by
  refine ⟨ChainComplex.ofHom (fun n => (v n).f) h, ?_, fun n => (v n).value⟩
  exact fun g => HomologicalComplex.hom_ext _ _ fun n => (v n).equiv g

end HigherToposTheory.WielandTower.ShuffleLift
