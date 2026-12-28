module

import HigherToposTheory.Chapter7.WielandEMDiscrete
import HigherToposTheory.Chapter7.WielandComparisonStrict

/-!
# Testing the next comparison in degree zero

Keep the identity comparison on the two-point complex fixed and vary the attachment.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open SimplicialEilenbergMacLane WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- For the zero attachment the lift is a pointed section and pulls back onto
every pointed cohomology group, including degree zero. -/
theorem zero_attachment_section :
    let z := zeroVertex (ZMod 2) 0
    let f : EM 0 ⟶ EM 0 := emZero 0
    ∃ b : PMap z (fiberPoint f z z rfl),
      b.map ≫ fiberProj f z (pathStart _) (pathEnd _) = 𝟙 (EM 0) ∧
      ∀ n, Function.Surjective (pointPullLinear b n) := by
  intro z f
  let j : PMap z z := RelativeMorphism.ofSimplex₀ (𝟙 (EM 0)) z z rfl
  obtain ⟨b, hb, onto⟩ := lift_target f z z rfl z j (by
    change RelCylinder _ (𝟙 (EM 0) ≫ f) _
    rw [Category.id_comp]
    exact .refl _ _)
  refine ⟨b, hb, fun n => onto n ?_⟩
  intro a
  obtain ⟨g, rfl⟩ := a.eq_homotopyClass
  exact ⟨g.homotopyClass, congrArg RelativeMorphism.homotopyClass
    (RelativeMorphism.ext (Category.id_comp g.map))⟩

/-- The identity attachment admits no pointed lift of the identity comparison. -/
theorem identity_no_section :
    let z := zeroVertex (ZMod 2) 0
    let f := 𝟙 (EM 0)
    ¬ ∃ b : PMap z (fiberPoint f z z rfl),
      b.map ≫ fiberProj f z (pathStart _) (pathEnd _) = f := by
  intro z f
  rintro ⟨b, hb⟩
  obtain ⟨H, h₀, h₁, -⟩ := (rel_iff_exists_fiberLift f z z rfl f z rfl).mpr
    ⟨b.map, by simpa using b.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z), hb⟩
  have he := (relCylinder_em_zero_iff ⊥ (f ≫ f) (emZero 0)).mp
    ⟨H, h₀, h₁, by ext n x; exact False.elim x.1.2⟩
  -- Use the value-one cocycle from Examples/WielandPointCutoffControl.
  let x : (EM 0) _⦋0⦌ :=
    ⟨⟨fun _ => 1, by
      intro α hn
      refine (hn ?_).elim
      rw [SimplexCategory.mono_iff_injective]
      exact fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩, by
      change cobdry (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => (1 : ZMod 2)) = 0
      funext β
      simp [cobdry]
      decide⟩
  exact one_ne_zero (α := ZMod 2)
    (congrArg (fun g : EM 0 ⟶ EM 0 => (g.app _ x).1.1 (𝟙 ⦋0⦌)) he)

end HigherToposTheory.WielandTower.NextComparison
