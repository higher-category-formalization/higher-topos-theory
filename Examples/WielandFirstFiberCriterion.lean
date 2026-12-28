module

import HigherToposTheory.Chapter7.WielandFirstFiberLoops
import HigherToposTheory.Chapter7.WielandSecondCriterion

/-!
# Applying the first two attachments to the cyclic nerve criterion

The first map is chosen before the tower. After the first fiber is fixed,
choose its attaching map before the remaining generator tests. Agreement
of the tower with these choices still has to be supplied.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

example (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem)
    (hfin : ∀ k, Finite (M.grade k)) {D : ℕ} (hM : ∀ k, D < k → Subsingleton (M.grade k)) :
    ∃ q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)),
      ∀ {F : ℕᵒᵖ ⥤ SSet.{0}} (c : Cone F) (y : c.pt _⦋0⦌)
    (e₀ : F.obj (op 0) ≅ gem (generatorDegree M 0 (0 + t)))
    (p₀ : e₀.hom.app _ (stagePoint c y 0) = gemPoint _)
    (f : ∀ s, F.obj (op s) ⟶ gem (generatorDegree M (s + 1) (s + t)))
    (e : ∀ s, FiberStep (F.map (homOfLE (Nat.le_succ s)).op) (f s)
      (stagePoint c y s) (stagePoint c y (s + 1)) (gemPoint _))
    (_ : IsLimit c) (_ : e₀.hom ≫ q = f 0),
    ∃ r : F.obj (op 1) ⟶ gem (generatorDegree M 2 (1 + t)),
    r.app _ (stagePoint c y 1) = gemPoint _ ∧ (r = f 1 →
    ∀ (_ : ∀ s, 1 < s → ∀ (a : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t)))) (i : Σ k, (syzygy M (s + 1)).grade k),
      s + t < i.1 → a.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
      (cyclicDetection M (s + 1) (s + t)
        (pushClass (f s) (e s).pointed (cyclicStage c y M t e₀ p₀ f e s a))).map i.1
          (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i))
    (_ : ∀ s, 1 < s → ∀ (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
      (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ i : Σ k, (syzygy M (s + 1)).grade k,
        s + 1 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
          a.map i.1 (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i)) →
      ∃ l : PClass b2 (loopPoint (stagePoint c y s)),
        pushClass (loopMap (f s) _ _ (e s).pointed) (loopMap_point (f s) _ _ (e s).pointed) l =
          loopCochain M s t a)
    (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y),
    Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const)) := by
  obtain ⟨q, hq, nextMap⟩ := exists_first_fiber_loops M t h
  refine ⟨q, ?_⟩
  intro F c y e₀ p₀ f e hc hf
  obtain ⟨r, hr, hc1, hd1⟩ := nextMap e₀.hom p₀ (f 0) hf (e 0)
  refine ⟨r, hr, ?_⟩
  intro he
  subst r
  exact nullhomotopy_of_second_attachment c y M t e₀ p₀ f e hc hfin hM q hq hf hc1 hd1

end HigherToposTheory.WielandTower
