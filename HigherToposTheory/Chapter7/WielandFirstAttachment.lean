module

public import HigherToposTheory.Chapter7.WielandRealizeFree
public import HigherToposTheory.Chapter7.WielandMatrixDifferential
public import HigherToposTheory.Chapter7.WielandPointedLoopIso

/-!
# The first attaching map for the cyclic nerve criterion

The kernel vectors determine a pointed map on products. Its coefficient and
loop formulas discharge both initial comparisons. Only positive stages
remain in the generator test.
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


/-- Realize the resolution differential between the shifted products. -/
theorem exists_differential_map (s : ℕ) :
    ∃ q : gem (generatorDegree M s (s + t)) ⟶ gem (generatorDegree M (s + 1) (s + t)),
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) (s + t) (kernelVectors M s) q :=
  realizes_matrix _ _ _ _ (generatorDegree_eq M s (s + t)) (generatorDegree_eq M (s + 1) (s + t))

/-- With this first attaching map, both generator tests start at the next stage. -/
theorem nullhomotopy_of_first_attachment (hc : IsLimit c)
    (hfin : ∀ k, Finite (M.grade k)) {D : ℕ} (hM : ∀ k, D < k → Subsingleton (M.grade k))
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (hf : e₀.hom ≫ q = f 0)
    (hcomp : ∀ s, 0 < s → ∀ (a : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t)))) (i : Σ k, (syzygy M (s + 1)).grade k),
      s + t < i.1 → a.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
      (cyclicDetection M (s + 1) (s + t)
        (pushClass (f s) (e s).pointed (cyclicStage c y M t e₀ p₀ f e s a))).map i.1
          (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i))
    (hd : ∀ s, 0 < s → ∀ (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
      (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ i : Σ k, (syzygy M (s + 1)).grade k,
        s + 1 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
          a.map i.1 (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i)) →
      ∃ l : PClass b2 (loopPoint (stagePoint c y s)),
        pushClass (loopMap (f s) _ _ (e s).pointed) (loopMap_point (f s) _ _ (e s).pointed) l =
          loopCochain M s t a)
    (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const) := by
  refine nullhomotopy_of_cyclic_generators c y M t e₀ p₀ f e hc hfin hM ?_ ?_ g hg
  · rintro (_ | s) a i hi
    · have he := pointedEquiv_proj b2 e₀ p₀ q hq.point (f 0) (e 0).pointed hf
        (cyclicStage c y M t e₀ p₀ f e 0 a)
      rw [← he, cyclicStage, Equiv.apply_symm_apply]
      exact differential_coeff M 0 t hq a i hi
    · exact hcomp _ (Nat.succ_pos s) a i hi
  · rintro (_ | s) b a ha
    · obtain ⟨l, hl⟩ := pushLoop_iso_surjective b2 e₀ p₀
        (cyclicLoopClass _ (sourceLoopTuple M 0 t b))
      refine ⟨l, ?_⟩
      have he := pushLoop_comp e₀.hom p₀ q hq.point l
      rw [hl] at he
      have hpush := differential_loop M 0 t hq b a ha
      rw [he] at hpush
      have transport (u v : F.obj (op 0) ⟶ gem (generatorDegree M 1 (0 + t)))
          (hu : u.app _ (stagePoint c y 0) = gemPoint _)
          (hv : v.app _ (stagePoint c y 0) = gemPoint _) (huv : u = v) :
          pushClass (loopMap u _ _ hu) (loopMap_point u _ _ hu) l =
          pushClass (loopMap v _ _ hv) (loopMap_point v _ _ hv) l := by
        subst v
        rfl
      exact (transport _ _ ((congrArg (q.app _) p₀).trans hq.point) (e 0).pointed hf).symm.trans hpush
    · exact hd _ (Nat.succ_pos s) b a ha

end HigherToposTheory.WielandTower
