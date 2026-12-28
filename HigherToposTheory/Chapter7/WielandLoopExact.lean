module

public import HigherToposTheory.Chapter7.WielandClassCalculus
public import HigherToposTheory.Chapter7.WielandFiberFibration
public import HigherToposTheory.Chapter7.WielandLoopInclusion
public import HigherToposTheory.Chapter7.WielandRelativeLift

/-!
# Exactness at the mapping path fiber

For the Sullivan tower in HTT Warning 7.2.2.31, lift a pointed nullhomotopy
of the projection. Its endpoint lies strictly over the basepoint, so its path
coordinate is a loop. The lifted cylinder preserves the original pointed class.
-/

public section

open CategoryTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

/-- A pointed class in the mapping path fiber projects to the constant class
exactly when it comes from the based loops of the target. -/
theorem exact_at_fiber {X Y Z : SSet.{0}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (z : Z _⦋0⦌) (a : PClass z (fiberPoint f x y hf)) :
    pushClass (fiberProj f y (pathStart Y) (pathEnd Y)) (show _ = x from rfl) a =
      RelativeMorphism.const.homotopyClass ↔
    ∃ b : PClass z (loopPoint y),
      pushClass (loopInclusion f x y hf) (loopInclusion_point f x y hf) b = a := by
  constructor
  · obtain ⟨g, rfl⟩ := a.eq_homotopyClass
    rw [pushClass_mk, null_class_iff_rel]
    intro h
    have := fiberProj_fibration f y
    obtain ⟨b, hb, H⟩ := exists_rel_lift (fiberProj f y (pathStart Y) (pathEnd Y))
      (.ofSimplex z) g.map (SSet.const x) h
    have hbz : b.app _ z = fiberPoint f x y hf := by
      obtain ⟨K, h₀, _, hA⟩ := H
      have he : (Subcomplex.ofSimplex z).ι ≫ g.map = (Subcomplex.ofSimplex z).ι ≫ b := by
        simpa only [ι₀_comp_assoc, h₀, ι₀_fst_assoc] using congrArg (ι₀ ≫ ·) hA
      rw [g.comm] at he
      simpa using ConcreteCategory.congr_hom (NatTrans.congr_app he.symm _)
        ⟨z, Subcomplex.mem_ofSimplex_obj z⟩
    obtain ⟨c, hc, rfl⟩ := exists_loop_factor f x y hf z b hbz hb
    refine ⟨(RelativeMorphism.ofSimplex₀ c z (loopPoint y) hc).homotopyClass, ?_⟩
    rw [pushClass_mk]
    exact (class_eq_of_rel g _ H).symm
  · rintro ⟨b, rfl⟩
    obtain ⟨g, rfl⟩ := b.eq_homotopyClass
    rw [pushClass_comp, pushClass_mk]
    apply congrArg RelativeMorphism.homotopyClass
    apply RelativeMorphism.ext
    change g.map ≫ loopInclusion f x y hf ≫ fiberProj f y (pathStart Y) (pathEnd Y) =
      SSet.const x
    rw [loopInclusion_proj, SSet.comp_const]

end HigherToposTheory.WielandTower
