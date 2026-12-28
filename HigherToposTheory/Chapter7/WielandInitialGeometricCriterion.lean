module

public import HigherToposTheory.Chapter7.WielandGeometricAttachment
public import HigherToposTheory.Chapter7.WielandGeometricCriterion
import HigherToposTheory.Chapter7.WielandGEMKan
import HigherToposTheory.Chapter7.WielandRelativeComposition
import HigherToposTheory.Chapter7.WielandCylinderRestriction

/-!
# The first geometric comparison in the strict-limit criterion

The initial pointed Adem hypothesis gives a choice of first differential.
For any tower with this initial differential, choose the next attachment on
its specified fiber. Agreement with this choice up to pointed homotopy is
enough. Only the later connecting composites still require comparisons.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- Choose the initial map independently of the tower, and then construct
the suggested attachment and its geometric comparison on the first fiber. -/
theorem exists_initial_geometric_criterion (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem) :
    ∃ q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)),
      MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q ∧
      ∀ {F : ℕᵒᵖ ⥤ SSet.{0}} (c : Cone F) (y : c.pt _⦋0⦌)
        (e₀ : F.obj (op 0) ≅ gem (generatorDegree M 0 (0 + t)))
        (_ : e₀.hom.app _ (stagePoint c y 0) = gemPoint _)
        (f : ∀ s, F.obj (op s) ⟶ gem (generatorDegree M (s + 1) (s + t)))
        (e : ∀ s, FiberStep (F.map (homOfLE (Nat.le_succ s)).op) (f s)
          (stagePoint c y s) (stagePoint c y (s + 1)) (gemPoint _))
        (_ : e₀.hom ≫ q = f 0),
      ∃ a : F.obj (op 1) ⟶ gem (generatorDegree M 2 (1 + t)),
        a.app _ (stagePoint c y 1) = gemPoint _ ∧
        (∃ r : gem (generatorDegree M 1 (1 + t)) ⟶ gem (generatorDegree M 2 (1 + t)),
          MatrixAction (coverDegrees M 1) (coverDegrees M 2) (1 + t) (kernelVectors M 1) r ∧
          RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M 0 t (e 0) ≫ a) r) ∧
        (RelCylinder (.ofSimplex (stagePoint c y 1)) (f 1) a →
          (∀ s, 0 < s → ∃ r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
              gem (generatorDegree M (s + 2) (s + 1 + t)),
            MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
              (kernelVectors M (s + 1)) r ∧
            RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t (e s) ≫ f (s + 1)) r) →
          IsLimit c → (∀ k, Finite (M.grade k)) →
          ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
          ∀ (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y),
            Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const)) := by
  obtain ⟨q, hq, hfirst⟩ := exists_geometric_attachment M 0 t h
  refine ⟨q, hq, ?_⟩
  intro F c y e₀ p₀ f e hf
  obtain ⟨a, ha, r, hr, he⟩ := hfirst e₀.hom p₀ (f 0) hf (e 0)
  refine ⟨a, ha, ⟨r, hr, he⟩, ?_⟩
  intro hagree hlater hc hfin D hM g hg
  refine nullhomotopy_of_geometric_composites c y M t e₀ p₀ f e hc hfin hM q hq hf ?_ g hg
  rintro (_ | s)
  · let _ := gem_kanComplex (generatorDegree M 2 (1 + t))
    refine ⟨r, hr, ?_⟩
    exact (hagree.precomp_pointed _ (geometricConnecting M 0 t (e 0))
      (by rw [Subcomplex.ofSimplex_ι, const_comp, geometricConnecting_point])).trans_kan he
  · exact hlater _ (Nat.succ_pos s)

end HigherToposTheory.WielandTower
