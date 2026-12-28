module

public import HigherToposTheory.Chapter7.WielandGeometricStage
public import HigherToposTheory.Chapter7.WielandPointNatural
public import HigherToposTheory.Chapter7.WielandStageCoordinates

/-!
# Comparisons with a fixed source in the Wieland tower

For HTT Warning 7.2.2.31, keep a pointed comparison to the mapping fiber at
each stage. Its composite with the projection is the map to the stage itself.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Project the pointed mapping fiber of the attachment to its stage. -/
def projection (A : GeometricStage M t s) :
    PMap (fiberPoint A.f A.x _ A.point) A.x :=
  RelativeMorphism.ofSimplex₀ (fiberProj A.f _ (pathStart _) (pathEnd _))
    _ A.x (fiberProj_fiberPoint A.f A.x _ A.point)

/-- The map to the stage induces a surjection on pointed classes whose kernel
is already detected by the mapping fiber. -/
structure Compared (M : UnstableModule) (t : ℕ) {Z : SSet.{0}} (z : Z _⦋0⦌) (s : ℕ) where
  A : GeometricStage M t s
  compatible : StageCompatible M s t A.x A.f A.point
  j : PMap z (fiberPoint A.f A.x _ A.point)
  surj : ∀ n, Function.Surjective (pointPullLinear (j.comp (projection A) (by simp)) n)
  ker : ∀ n, LinearMap.ker (pointPullLinear (j.comp (projection A) (by simp)) n) =
    LinearMap.ker (pointPullLinear (projection A) n)

/-- The comparison viewed as a pointed map to the stage. -/
def Compared.base (U : Compared M t z s) : PMap z U.A.x :=
  U.j.comp (projection U.A) (by simp)

/-- The link identifies the next base map with the current fiber comparison. -/
def Follows (U : Compared M t z s) (V : Compared M t z (s + 1)) (L : StageLink U.A V.A) :
    Prop :=
  V.base.map ≫ L.e.iso.hom = U.j.map

/-- Successive base maps commute with the tower transition. -/
theorem Follows.over {U : Compared M t z s} {V : Compared M t z (s + 1)}
    {L : StageLink U.A V.A} (h : Follows U V L) :
    V.base.map ≫ L.p = U.base.map := by
  unfold Follows at h
  rw [← L.e.over, ← Category.assoc, h]
  rfl

end HigherToposTheory.WielandTower.JointTower
