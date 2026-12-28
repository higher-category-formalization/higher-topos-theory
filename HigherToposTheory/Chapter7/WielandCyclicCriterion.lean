module

public import HigherToposTheory.Chapter7.WielandCyclicDetection
public import HigherToposTheory.Chapter7.WielandGeneratorDifferential
public import HigherToposTheory.Chapter7.WielandLoopCochain

/-!
# A generator test for the cyclic nerve tower

The zeroth stage is identified with the product for the first free cover.
At later stages one tests the attaching class only on the free generators.
The loop comparison is formulated on the same generators of the next cover.
Neither test asks for a nullhomotopy in the tower.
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


/-- Realize a cochain at the initial stage or by the connecting map. -/
noncomputable def cyclicStage :
    ∀ s, ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t))) →
      Stage c b2 y s
  | 0, a => (pointedEquiv b2 e₀ p₀).symm ((cyclicDetection M 0 (0 + t)).symm a)
  | s + 1, a => (e s).connect b2 (loopCochain M s t a)

/-- For the cyclic nerve, the two remaining diagram comparisons can be
tested on generators strictly above the shift, using the actual kernel inclusions. -/
theorem nullhomotopy_of_cyclic_generators (hc : IsLimit c)
    (hfin : ∀ k, Finite (M.grade k)) {D : ℕ} (hM : ∀ k, D < k → Subsingleton (M.grade k))
    (hcomp : ∀ s (a : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + t)))) (i : Σ k, (syzygy M (s + 1)).grade k),
      s + t < i.1 → a.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
      (cyclicDetection M (s + 1) (s + t)
        (pushClass (f s) (e s).pointed (cyclicStage c y M t e₀ p₀ f e s a))).map i.1
          (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i))
    (hd : ∀ s (b : ((projectiveResolution M).P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
      (a : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ i : Σ k, (syzygy M (s + 1)).grade k,
        s + 1 + t < i.1 → b.map i.1 ((kerIn (coverMap (syzygy M s))).map i.1 i.2) =
          a.map i.1 (freeGen (fun p : Σ k, (syzygy M (s + 1)).grade k => p.1) i)) →
      ∃ l : PClass b2 (loopPoint (stagePoint c y s)),
        pushClass (loopMap (f s) _ _ (e s).pointed) (loopMap_point (f s) _ _ (e s).pointed) l =
          loopCochain M s t a)
    (g : B2 ⟶ c.pt) (hg : g.app _ b2 = y) :
    Nonempty ((RelativeMorphism.ofSimplex₀ g b2 y hg).Homotopy RelativeMorphism.const) := by
  have h₀ (k : SimplexCategoryᵒᵖ) : Finite ((F.obj (op 0)).obj k) := by
    have hd₀ : LocallyFinite (generatorDegree M 0 (0 + t)) := by
      rw [generatorDegree_eq]
      exact (syzygy_locallyFinite hfin 0).shift _
    have := finite_gem hd₀ k
    exact Finite.of_injective (e₀.hom.app k) fun x y hxy => by
      simpa using congrArg (e₀.inv.app k) hxy
  have hK : (F.obj (op 0)).KanComplex := by
    have := gem_kanComplex (generatorDegree M 0 (0 + t))
    exact isFibrant_of_fibration e₀.hom
  refine nullhomotopy_of_resolution_tower c b2 y hc h₀ hK M hfin hM t f e
    (cyclicStage c y M t e₀ p₀ f e) (fun s => loopCochain M s t)
    (fun s => cyclicDetection M (s + 1) (s + t)) ?_ (fun s => loopCochain_surjective M s t) (fun _ _ => rfl)
    (fun s => cyclicDetection_const M (s + 1) (s + t)) ?_ ?_ ?_ g hg
  · exact (pointedEquiv b2 e₀ p₀).symm.surjective.comp
      (cyclicDetection M 0 (0 + t)).symm.surjective
  · intro s a k v
    symm
    refine (projectiveResolution_d_eq_iff_gen M s a _).mpr ?_ k v
    intro i
    by_cases hi : s + t < i.1
    · exact hcomp s a i hi
    · exact (shiftedPolynomial_trivial (s + t) i.1 (Nat.le_of_not_lt hi)).elim _ _
  · intro a ha
    change (pointedEquiv b2 e₀ p₀).symm ((cyclicDetection M 0 (0 + t)).symm a) = _
    apply (Equiv.symm_apply_eq _).mpr
    rw [pointedEquiv_apply, pushClass_const]
    apply cyclicDetection_eq_const
    rw [Equiv.apply_symm_apply]
    exact ha
  · intro s b a ha
    exact hd s b a (fun i _ => (projectiveResolution_d_eq_iff_gen M s b a).mp ha i)

end HigherToposTheory.WielandTower
