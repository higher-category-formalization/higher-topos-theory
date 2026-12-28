module

public import HigherToposTheory.Chapter7.WielandFirstAttachment

/-!
# The second attaching map for the cyclic nerve criterion

For HTT Warning 7.2.2.31, the connecting action on the first fiber gives
the generator comparison at stage one. Together with lifting loops there,
this leaves both generator tests only at stages above one.
-/

@[expose] public section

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

/-- Apply the first-fiber coefficient and loop comparisons to the chosen tower. -/
theorem nullhomotopy_of_second_attachment (hc : IsLimit c)
    (hfin : ∀ k, Finite (M.grade k)) {D : ℕ} (hM : ∀ k, D < k → Subsingleton (M.grade k))
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (hf : e₀.hom ≫ q = f 0)
    (hc1 : ∀ b, cyclicDetection M 2 (1 + t)
      (pushClass (f 1) (e 1).pointed ((e 0).connect b2 (loopCochain M 0 t b))) =
        BrownGitler.precomp ((projectiveResolution M).d 1) b)
    (hd1 : ∀ (b : ((projectiveResolution M).P 1).Hom (positivePolynomialTensor (single (2 + t))))
      (a : ((projectiveResolution M).P 2).Hom (positivePolynomialTensor (single (2 + t)))),
      (∀ i : Σ k, (syzygy M 2).grade k,
        2 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M 1))).map i.1 i.2) =
          a.map i.1 (freeGen (fun p : Σ k, (syzygy M 2).grade k => p.1) i)) →
      ∃ l : PClass b2 (loopPoint (stagePoint c y 1)),
        pushClass (loopMap (f 1) _ _ (e 1).pointed) (loopMap_point (f 1) _ _ (e 1).pointed) l =
          loopCochain M 1 t a)
    (hcomp : ∀ s, 1 < s →
      ∀ (a : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t))))
        (i : Σ k, (syzygy M (s + 1)).grade k),
      s + t < i.1 → a.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
      (cyclicDetection M (s + 1) (s + t)
        (pushClass (f s) (e s).pointed (cyclicStage c y M t e₀ p₀ f e s a))).map i.1
          (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i))
    (hd : ∀ s, 1 < s →
      ∀ (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
      (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ i : Σ k, (syzygy M (s + 1)).grade k,
        s + 1 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
          a.map i.1 (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i)) →
      ∃ l : PClass b2 (loopPoint (stagePoint c y s)),
        pushClass (loopMap (f s) _ _ (e s).pointed) (loopMap_point (f s) _ _ (e s).pointed) l =
          loopCochain M s t a)
    (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const) := by
  refine nullhomotopy_of_first_attachment c y M t e₀ p₀ f e hc hfin hM q hq hf ?_ ?_ g hg
  · intro s hs
    rcases Nat.eq_or_lt_of_le hs with rfl | h
    · intro b i _
      rw [cyclicStage, hc1]
      exact congrArg (b.map i.1) (projectiveResolution_d_gen M 1 i).symm
    · exact hcomp s h
  · intro s hs
    rcases Nat.eq_or_lt_of_le hs with rfl | h
    · exact hd1
    · exact hd s h

end HigherToposTheory.WielandTower
