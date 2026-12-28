module

public import HigherToposTheory.Chapter7.WielandGeometricExact
public import HigherToposTheory.Chapter7.WielandNullImage

/-!
# Pointed vanishing on the projection kernel

For HTT Warning 7.2.2.31, vanishing on the shifted product suffices for
families whose projection to the preceding stage is pointed null. This
includes the entire loop fiber and leaves vanishing on the full stage open.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

variable {M : UnstableModule} {s t : ℕ}
    {A : GeometricStage M t s} {B : GeometricStage M t (s + 1)}
    {W Z : SSet.{0}} {w : W _⦋0⦌}
    (L : StageLink A B) [A.X.KanComplex] [W.KanComplex]
    (f : B.X ⟶ W) (hf : f.app _ B.x = w)
    (h : RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t L.e ≫ f)
      (SSet.const w))

include hf h

/-- Geometric exactness puts every pointed family with null projection in
the image on which the given contraction applies. -/
theorem StageLink.kernel_null (z : Z _⦋0⦌) (a : Z ⟶ B.X) (ha : a.app _ z = B.x)
    (hp : RelCylinder (.ofSimplex z) (a ≫ L.p) (SSet.const A.x)) :
    RelCylinder (.ofSimplex z) (a ≫ f) (SSet.const w) := by
  refine relCylinder_of_push_image z _ (geometricConnecting_point M s t L.e) f hf a ha h
    ((L.geometric_exact z _).mp ?_)
  let u := RelativeMorphism.ofSimplex₀ (a ≫ L.p) z A.x ((congrArg (L.p.app _) ha).trans L.point)
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy u .const).mp hp
  exact H.eq

/-- The restriction of `f` to the whole loop fiber is pointed null since its inclusion
projects to the constant map. -/
theorem StageLink.connectMap_null :
    RelCylinder (.ofSimplex (loopPoint _)) (L.e.connectMap ≫ f) (SSet.const w) := by
  refine L.kernel_null f hf h _ L.e.connectMap L.e.connectMap_point ?_
  rw [FiberStep.connectMap, Category.assoc, (L.e.iso.inv_comp_eq).mpr L.e.over.symm,
    loopInclusion_proj]
  exact RelCylinder.refl _ _

end HigherToposTheory.WielandTower
