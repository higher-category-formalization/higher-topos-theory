module

public import HigherToposTheory.Chapter7.WielandClassCalculus
public import HigherToposTheory.Chapter7.WielandFiberKernel

/-!
# Exactness at the base of the Wieland mapping path fiber

For the tower argument in HTT Warning 7.2.2.31, the Kan condition on the target
turns a null class into a single pointed nullhomotopy. This gives a strict lift
of any representative. In the converse direction we choose a representative
of the fiber class itself, so no Kan condition on the fiber is needed.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- A pointed class maps to the constant class exactly when it comes from
the mapping path fiber over the target basepoint. -/
theorem exact_at_base {X Y Z : SSet.{0}} [Y.KanComplex] (f : X ⟶ Y)
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y) (z : Z _⦋0⦌) (a : PClass z x) :
    pushClass f hf a = RelativeMorphism.const.homotopyClass ↔
      ∃ b : PClass z (fiberPoint f x y hf),
        pushClass (fiberProj f y (pathStart Y) (pathEnd Y)) (by rfl) b = a := by
  constructor
  · obtain ⟨g, rfl⟩ := a.eq_homotopyClass
    have hg : g.map.app _ z = x := by
      simpa using g.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z)
    rw [pushClass_mk, null_class_iff_rel]
    intro h
    obtain ⟨b, hb, he⟩ := (rel_iff_exists_fiberLift f x y hf g.map z hg).mp h
    refine ⟨(RelativeMorphism.ofSimplex₀ b z _ hb).homotopyClass, ?_⟩
    apply congrArg RelativeMorphism.homotopyClass
    exact RelativeMorphism.ext he
  · rintro ⟨b, rfl⟩
    obtain ⟨g, rfl⟩ := b.eq_homotopyClass
    have hg : g.map.app _ z = fiberPoint f x y hf := by
      simpa using g.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z)
    rw [pushClass_mk, pushClass_mk, null_class_iff_rel]
    let p := fiberProj f y (pathStart Y) (pathEnd Y)
    exact (rel_iff_exists_fiberLift f x y hf (g.map ≫ p) z
      (congrArg (p.app _) hg)).mpr ⟨g.map, hg, rfl⟩

end HigherToposTheory.WielandTower
