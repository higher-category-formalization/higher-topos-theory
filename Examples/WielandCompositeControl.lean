module

public import HigherToposTheory.Chapter7.WielandMatrixDifferential
public import HigherToposTheory.Chapter7.WielandNullComposite

/-!
# Nontrivial factors in the Wieland tower

At a fixed shift, this test applies separately to both maps of a consecutive
pair. The generator labelled by zero maps to zero under the free cover, so
it indexes a coordinate of the next stage. A cyclic class detects it there.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- Every realization of a resolution differential has nonconstant image on
cyclic classes, even when the module being resolved is zero. -/
theorem MatrixAction.exists_pushClass_ne_const {M : UnstableModule} {s t : ℕ}
    {q : gem (generatorDegree M s t) ⟶ gem (generatorDegree M (s + 1) t)}
    (h : MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) t (kernelVectors M s) q) :
    ∃ a : PClass b2 (gemPoint (generatorDegree M s t)),
      pushClass q h.point a ≠ RelativeMorphism.const.homotopyClass := by
  let i : Σ k, (syzygy M s).grade k := ⟨t + 1, 0⟩
  have hi : t < i.1 := Nat.lt_succ_self t
  have hk : freeGen (coverDegrees M s) i ∈
      LinearMap.ker ((coverMap (syzygy M s)).map i.1) :=
    LinearMap.mem_ker.mpr (freeLift_gen (coverDegrees M s) (syzygy M s) (fun p => p.2) i)
  let j : Σ k, (syzygy M (s + 1)).grade k := ⟨i.1, ⟨freeGen (coverDegrees M s) i, hk⟩⟩
  let d := generatorDegree M s t
  let u : PositiveTuple d := fun p => ⟨if d p = 0 then 0 else 1, fun h => ite_eq_left h⟩
  let a := (cyclicClassEquiv d).symm u
  refine ⟨a, fun ha => ?_⟩
  have hr := reads_cyclicDetection M s t a
  have he := (hr i hi).symm.trans (h.coeff a _ hr j hi)
  rw [ha, cyclicClassEquiv_const] at he
  have hu : (cyclicClassEquiv d a i).val = 1 := by
    dsimp only [a]
    rw [Equiv.apply_symm_apply]
    exact ite_eq_right (fun h0 => hi.not_ge ((generatorDegree_zero_iff M s t i).mp h0))
  exact one_ne_zero (hu.symm.trans he)


/-- Neither factor of the null composite is constant on cyclic classes. -/
example (M : UnstableModule) (s t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M s t))).Adem) :
    ∃ (f : gem (generatorDegree M s t) ⟶ gem (generatorDegree M (s + 1) t))
      (g : gem (generatorDegree M (s + 1) t) ⟶ gem (generatorDegree M (s + 2) t))
      (hf : MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) t (kernelVectors M s) f)
      (hg : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) t (kernelVectors M (s + 1)) g)
      (a : PClass b2 (gemPoint (generatorDegree M s t)))
      (b : PClass b2 (gemPoint (generatorDegree M (s + 1) t))),
      pushClass f hf.point a ≠ RelativeMorphism.const.homotopyClass ∧
      pushClass g hg.point b ≠ RelativeMorphism.const.homotopyClass ∧
      RelCylinder (.ofSimplex (gemPoint _)) (f ≫ g) (SSet.const (gemPoint _)) := by
  obtain ⟨f, g, hf, hg, hz⟩ := exists_consecutive_maps M s t h
  obtain ⟨a, ha⟩ := hf.exists_pushClass_ne_const
  obtain ⟨b, hb⟩ := hg.exists_pushClass_ne_const
  exact ⟨f, g, hf, hg, a, b, ha, hb, hz⟩

end HigherToposTheory.WielandTower
