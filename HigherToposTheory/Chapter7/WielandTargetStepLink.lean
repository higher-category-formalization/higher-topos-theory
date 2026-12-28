module

public import HigherToposTheory.Chapter7.WielandTargetStepCanonical
import HigherToposTheory.Chapter7.WielandComparisonComposite

/-!
# Carrying a pointed comparison across a Wieland link

The canonical successor identifies its underlying space with the original
mapping fiber by the identity. The projected lift therefore induces the
same pullback on pointed classes as the given comparison.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TargetStep

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open LiftedStage ActualRange NextComparison

variable {M : UnstableModule} {t s : ℕ} (A : GeometricStage M t s)

local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj A.f (gemPoint _) (pathStart _) (pathEnd _))
  (fiberPoint A.f A.x _ A.point) A.x (fiberProj_fiberPoint A.f A.x _ A.point)

/-- A compatible stage admits a compatible successor with a strict lift of
the comparison. Both the lift and its projection induce surjections. -/
theorem exists_link (ha : StageCompatible M s t A.x A.f A.point)
    {Z : SSet.{0}} (z : Z _⦋0⦌) (j : PMap z (fiberPoint A.f A.x _ A.point))
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n))
    (hker : ∀ n, LinearMap.ker (pointPullLinear (j.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n)) :
    ∃ B : GeometricStage M t (s + 1), ∃ L : StageLink A B,
      StageCompatible M (s + 1) t B.x B.f B.point ∧
      ∃ b : PMap z (fiberPoint B.f B.x _ B.point),
        b.map ≫ fiberProj B.f (gemPoint _) (pathStart _) (pathEnd _) ≫ L.e.iso.hom = j.map ∧
        (∀ n, Function.Surjective (pointPullLinear b n)) ∧
        (∀ n, Function.Surjective (pointPullLinear (b.comp
          (RelativeMorphism.ofSimplex₀ (fiberProj B.f (gemPoint _) (pathStart _) (pathEnd _))
            (fiberPoint B.f B.x _ B.point) B.x (fiberProj_fiberPoint B.f B.x _ B.point))
          (by simp)) n)) := by
  let v := fiberPoint A.f A.x _ A.point
  let e := canonicalFiberStep A.f A.x _ A.point
  obtain ⟨q, hq, reads, r, hr, cmp, b, hb, sur⟩ := exists_canonical A ha z j hsur hker
  have he : b.comp (RelativeMorphism.ofSimplex₀
      (fiberProj q (gemPoint _) (pathStart _) (pathEnd _))
      (fiberPoint q v _ hq) v (fiberProj_fiberPoint q v _ hq)) (by simp [v]) = j :=
    RelativeMorphism.ext hb
  refine ⟨⟨_, v, q, hq⟩, ⟨_, e, r, hr, cmp⟩, Reads.stage M s t v q hq reads, b, ?_, sur, ?_⟩
  · change b.map ≫ fiberProj q (gemPoint _) (pathStart _) (pathEnd _) ≫ 𝟙 _ = j.map
    rw [Category.comp_id, hb]
  · rw [he]
    exact pointPullLinear_surjective_of_comp π j hsur

end HigherToposTheory.WielandTower.TargetStep
