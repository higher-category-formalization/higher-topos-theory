module

public import HigherToposTheory.Chapter7.WielandFirstAttachment
public import HigherToposTheory.Chapter7.WielandGeometricConnecting
import HigherToposTheory.Chapter7.WielandClassCongruence
import HigherToposTheory.Chapter7.WielandCompositeLift

/-!
# One geometric comparison for both cyclic tower tests

For HTT Warning 7.2.2.31, compare the map on each shifted product with a
realization of the next differential. The comparison is pointed, so it also
identifies the actions on based loops. Existence of a tower with these maps
and identification of its limit with the intended target remain separate.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable {F : ℕᵒᵖ ⥤ SSet.{0}} (c : Cone F) (y : c.pt _⦋0⦌)
    (M : UnstableModule) (t : ℕ)
    (e₀ : F.obj (op 0) ≅ gem (generatorDegree M 0 (0 + t)))
    (p₀ : e₀.hom.app _ (stagePoint c y 0) = gemPoint _)
    (f : ∀ s, F.obj (op s) ⟶ gem (generatorDegree M (s + 1) (s + t)))
    (e : ∀ s, FiberStep (F.map (homOfLE (Nat.le_succ s)).op) (f s)
      (stagePoint c y s) (stagePoint c y (s + 1)) (gemPoint _))


include p₀ in
/-- The cyclic nerve criterion under a pointed comparison of the connecting
composite with a realization of the resolution differential at every stage. -/
theorem nullhomotopy_of_geometric_composites (hc : IsLimit c)
    (hfin : ∀ k, Finite (M.grade k)) {D : ℕ} (hM : ∀ k, D < k → Subsingleton (M.grade k))
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (hf : e₀.hom ≫ q = f 0)
    (hgeom : ∀ s, ∃ r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
        gem (generatorDegree M (s + 1 + 1) (s + 1 + t)),
      MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 1 + 1)) (s + 1 + t)
        (kernelVectors M (s + 1)) r ∧
      RelCylinder (.ofSimplex (gemPoint _))
        (geometricConnecting M s t (e s) ≫ f (s + 1)) r)
    (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const) := by
  refine nullhomotopy_of_first_attachment c y M t e₀ p₀ f e hc hfin hM q hq hf ?_ ?_ g hg
  · rintro (_ | s) hs a i hi
    · exact False.elim (lt_irrefl _ hs)
    obtain ⟨r, hr, he⟩ := hgeom s
    have heq := pushClass_of_relCylinder
      (f := geometricConnecting M s t (e s) ≫ f (s + 1)) (g := r) (x := gemPoint _)
      ((congrArg ((f (s + 1)).app _) (geometricConnecting_point M s t (e s))).trans
        (e (s + 1)).pointed) hr.point he ((cyclicDetection M (s + 1) (s + 1 + t)).symm a)
    rw [← pushClass_comp _ (geometricConnecting_point M s t (e s)) _ (e (s + 1)).pointed,
      push_geometricConnecting] at heq
    rw [cyclicStage, heq]
    exact differential_coeff M (s + 1) t hr a i hi
  · rintro (_ | s) hs b a ha
    · exact False.elim (lt_irrefl _ hs)
    obtain ⟨r, hr, he⟩ := hgeom s
    exact loopLift_of_composite _ (geometricConnecting_point M s t (e s))
      _ (e (s + 1)).pointed r hr.point he _ (differential_loop M (s + 1) t hr b a ha)

end HigherToposTheory.WielandTower
