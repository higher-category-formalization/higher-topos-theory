module

public import HigherToposTheory.Chapter7.WielandSeedKernelData
import HigherToposTheory.Chapter7.WielandInitialKernel
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Generation of the first projection image

For HTT Warning 7.2.2.31, the comparison for an evaluated seed detects
the kernel of the first projection exactly when the evaluated free classes
generate its image. The strict lift splits restriction even before generation
is known.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedKernel

open WielandUnstableSquares WielandUnstableSquares.TensorResolution StartTower JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)

/-- The evaluated seed satisfies the kernel condition exactly under generation. -/
theorem Evaluated.kernel_iff : E.R.Kernel ↔ E.Generated :=
  (initial_kernel z (input z 0) 0 (pointedSquares_adem z) (pointedSquares_adem _)
    ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩ E.R.q E.R.hq (pointedSquares_adem _)
    E.R.j E.R.b (fun _ => Function.bijective_id) E.R.reads E.R.over
    E.A E.reads E.coordinates).2.2

/-- Restriction along the strict lift has a degreewise injective section
whose values on the free cover are the projected evaluations. -/
theorem Evaluated.exists_injective_section :
    ∃ S : (input z 0).Hom (input (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) 0),
      (∀ k a, S.map k ((coverMap (input z 0)).map k a) =
        (shiftedPullback (projection E.R.stage) 0 (pointedSquares_adem _)
          (pointedSquares_adem _)).map k (E.A.map k a)) ∧
      (∀ k u, (shiftedPullback E.R.b 0 (pointedSquares_adem _)
        (pointedSquares_adem _)).map k (S.map k u) = u) ∧
      ∀ k, Function.Injective (S.map k) := by
  obtain ⟨S, hs, hr⟩ :=
    (initial_kernel z (input z 0) 0 (pointedSquares_adem z) (pointedSquares_adem _)
      ⟨fun _ => LinearMap.id, fun _ _ _ => rfl⟩ E.R.q E.R.hq (pointedSquares_adem _)
      E.R.j E.R.b (fun _ => Function.bijective_id) E.R.reads E.R.over
      E.A E.reads E.coordinates).2.1
  refine ⟨S, hs, hr, fun k => ?_⟩
  exact Function.LeftInverse.injective (f := S.map k)
    (g := (shiftedPullback E.R.b 0 (pointedSquares_adem _) (pointedSquares_adem _)).map k)
    (hr k)

end HigherToposTheory.WielandTower.SeedKernel
