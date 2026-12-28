module

public import HigherToposTheory.Chapter7.WielandEMDiscrete
public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Degree-zero coordinates of Wieland loops

The vertical edge equation gives equality of the endpoint maps. Every
vertex of the cylinder lies at one of these ends, so evaluation determines
the entire degree-zero cocycle.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A cylinder in a degree-zero factor starting at zero is identically zero. -/
theorem cylinder_em_zero {X : SSet.{0}} (H : X ⊗ Δ[1] ⟶ EM 0)
    (h₀ : ι₀ ≫ H = emZero 0) : H = emZero 0 := by
  have h₁ : emZero 0 = ι₁ ≫ H :=
    (relCylinder_em_zero_iff (⊥ : X.Subcomplex) _ _).mp
      ⟨H, h₀, rfl, by ext n x; exact False.elim x.1.2⟩
  apply emEval_ext
  rintro ⟨x, t⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact congrArg (fun f => emEval f x) h₀
  · exact congrArg (fun f => emEval f x) h₁.symm

end HigherToposTheory.WielandTower
