module

import HigherToposTheory.Chapter7.WielandTargetStepLink

/-!
# A pointed section over the original mapping fiber

Take the identity comparison on the fiber of a compatible stage. The kernel
condition is automatic. Transporting the next fiber projection along the
stage link makes the lift a strict pointed section.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TargetStep

open WielandUnstableSquares WielandUnstableSquares.TensorResolution LiftedStage

variable {M : UnstableModule} {t s : ℕ} (A : GeometricStage M t s)

local notation "v" => fiberPoint A.f A.x _ A.point
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj A.f (gemPoint _) (pathStart _) (pathEnd _)) v A.x
  (fiberProj_fiberPoint A.f A.x _ A.point)

example (ha : StageCompatible M s t A.x A.f A.point)
    (hsur : ∀ n, Function.Surjective (pointPullLinear π n)) :
    ∃ B : GeometricStage M t (s + 1), ∃ L : StageLink A B,
      StageCompatible M (s + 1) t B.x B.f B.point ∧
      ∃ b : PMap v (fiberPoint B.f B.x _ B.point),
        b.comp (RelativeMorphism.ofSimplex₀
          (fiberProj B.f (gemPoint _) (pathStart _) (pathEnd _) ≫ L.e.iso.hom)
          _ v (by rw [NatTrans.comp_app, ConcreteCategory.comp_apply, fiberProj_fiberPoint,
            L.e.point])) (by simp) = RelativeMorphism.ofSimplex₀ (𝟙 _) v v rfl ∧
        ∀ n, Function.Surjective (pointPullLinear b n) := by
  let j : PMap v v := RelativeMorphism.ofSimplex₀ (𝟙 _) v v rfl
  have hj : j.comp π (by simp) = π := RelativeMorphism.ext (Category.id_comp _)
  obtain ⟨B, L, hB, b, hb, hs, _⟩ :=
    exists_link A ha v j (by rwa [hj]) (by intro n; rw [hj])
  exact ⟨B, L, hB, b, RelativeMorphism.ext hb, hs⟩

end HigherToposTheory.WielandTower.TargetStep
