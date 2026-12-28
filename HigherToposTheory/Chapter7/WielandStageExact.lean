module

public import HigherToposTheory.Chapter7.WielandFiberImage
public import HigherToposTheory.Chapter7.WielandLoopExact
public import HigherToposTheory.Chapter7.WielandPointedIso
public import HigherToposTheory.Chapter7.WielandLoopMap

/-!
# Pointed exactness at a specified tower step

A stage identification must respect both the vertex and the projection.
This lets us apply the two mapping fiber calculations directly to the
transition on pointed classes, without replacing the given tower.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {U V Y Z : SSet.{0}} {u : U _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌}
    {p : V ⟶ U} {f : U ⟶ Y}

/-- An identification over the preceding stage, preserving the specified points. -/
structure FiberStep (p : V ⟶ U) (f : U ⟶ Y)
    (u : U _⦋0⦌) (v : V _⦋0⦌) (y : Y _⦋0⦌) where
  pointed : f.app _ u = y
  iso : V ≅ fiberOf f y (pathStart Y) (pathEnd Y)
  point : iso.hom.app _ v = fiberPoint f u y pointed
  over : iso.hom ≫ fiberProj f y (pathStart Y) (pathEnd Y) = p

namespace FiberStep

variable (e : FiberStep p f u v y) (z : Z _⦋0⦌)

/-- The loop action at the basepoint transported to the specified stage. -/
noncomputable def connect (a : PClass z (loopPoint y)) : PClass z v :=
  (pointedEquiv z e.iso e.point).symm
    (pushClass (loopInclusion f u y e.pointed) (loopInclusion_point f u y e.pointed) a)

/-- Every pointed class lifting through the projection is killed by the attaching map. -/
theorem obstruction [Y.KanComplex] (hp : p.app _ v = u) (a : PClass z v) :
    pushClass f e.pointed (pushClass p hp a) = RelativeMorphism.const.homotopyClass :=
  (exact_at_base f u y e.pointed z _).mpr
    ⟨pointedEquiv z e.iso e.point a,
      pointedEquiv_proj z e.iso e.point _ (fiberProj_fiberPoint f u y e.pointed)
        p hp e.over a⟩

/-- Exactness at the specified stage with respect to its actual projection. -/
theorem exact_iff [U.KanComplex] [Y.KanComplex] (hp : p.app _ v = u) (a : PClass z v) :
    pushClass p hp a = RelativeMorphism.const.homotopyClass ↔
      ∃ b, e.connect z b = a := by
  rw [← pointedEquiv_proj z e.iso e.point _ (fiberProj_fiberPoint f u y e.pointed)
    p hp e.over a, exact_at_fiber f u y e.pointed z]
  exact exists_congr fun b => (Equiv.symm_apply_eq (pointedEquiv z e.iso e.point)).symm

private theorem push_null {z : Z _⦋0⦌} (f : U ⟶ V) (hf : f.app _ u = v)
    (h : Rel (.ofSimplex u) f (SSet.const v)) (a : PClass z u) :
    pushClass f hf a = RelativeMorphism.const.homotopyClass := by
  obtain ⟨b, rfl⟩ := a.eq_homotopyClass
  have e := class_eq_of_rel (RelativeMorphism.ofSimplex₀ f u v hf) RelativeMorphism.const h
  have he := congrArg (fun c : PClass u v =>
    c.precomp b (φψ := SSet.const ⟨v, Subcomplex.mem_ofSimplex_obj v⟩) (by simp)) e
  refine he.trans ?_
  apply congrArg RelativeMorphism.homotopyClass
  apply RelativeMorphism.ext
  change b.map ≫ SSet.const v = SSet.const v
  simp

/-- The connecting map kills loops coming from the preceding stage. -/
theorem connect_loop (a : PClass z (loopPoint u)) :
    e.connect z (pushClass (loopMap f u y e.pointed) (loopMap_point f u y e.pointed) a) =
      RelativeMorphism.const.homotopyClass := by
  unfold connect
  apply (Equiv.symm_apply_eq _).mpr
  rw [pointedEquiv_apply, pushClass_const, pushClass_comp]
  exact push_null _ _ (loopMap_loopInclusion_rel f u y e.pointed) a

end FiberStep

end HigherToposTheory.WielandTower
