module

public import HigherToposTheory.Chapter5.OrdinarySiftedCategories
public import HigherToposTheory.Chapter7.WielandFiberKernel
public import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# A moving point of a mapping path fiber

Take the edge from false to true in the nerve of the pair groupoid, pointed
at its target. The edge itself supplies a path over the other vertex.
Thus even the composite of the fiber projection with the edge moves vertices,
although it admits a homotopy to the constant map fixing the fiber basepoint.
-/

@[expose] public section

open CategoryTheory Simplicial SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.FiberControl

abbrev Y := nerve (Codiscrete Bool)

theorem kan : Y.KanComplex := by
  have : IsGroupoid (Codiscrete Bool) := ⟨fun {x y} _ ↦ (Codiscrete.iso x y).isIso_hom⟩
  exact kanComplex_nerve_of_isGroupoid _

/-- The unique arrow from false to true, pointed at vertex one. -/
def f : Δ[1] ⟶ Y := SSet.yonedaEquiv.symm (nerve.edgeMk
  (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)).hom).edge

abbrev vertex (i : Fin 2) : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

theorem moving : f.app _ (vertex 0) ≠ f.app _ (vertex 1) := by
  intro h
  exact Bool.false_ne_true (congrArg (fun v : Y _⦋0⦌ => (nerveEquiv v).as) h)

noncomputable section

abbrev y := f.app _ (vertex 1)
abbrev F := fiberOf f y (pathStart Y) (pathEnd Y)
abbrev π := fiberProj f y (pathStart Y) (pathEnd Y)
abbrev base := fiberPoint f (vertex 1) y rfl

/-- Over zero we use the entire edge as the path to the basepoint. -/
def other : F _⦋0⦌ :=
  SSet.yonedaEquiv (fiberLift f y (pathStart Y) (pathEnd Y) (SSet.const (vertex 0))
    (curry ((β_ _ _).hom ≫ snd _ _ ≫ f))
    (by rw [curry_pathStart, ← Category.assoc, ι₀_snd])
    (by rw [curry_pathEnd, ← Category.assoc, ι₁_snd, SSet.const_comp]))

theorem over_zero : π.app _ other = vertex 0 := by
  unfold other π
  rw [← SSet.yonedaEquiv_comp, fiberLift_proj, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

theorem projection_moves : π.app _ other ≠ π.app _ base := by
  rw [over_zero]
  exact fun h => moving (congrArg (f.app _) h)

theorem composite_moves : (π ≫ f).app _ other ≠ (π ≫ f).app _ base := by
  change f.app _ (π.app _ other) ≠ f.app _ (vertex 1)
  rw [over_zero]
  exact moving

/-- The path coordinate has distinct endpoints. -/
theorem path_moves :
    let p := (fiberPath f y (pathStart Y) (pathEnd Y)).app _ other
    (pathStart Y).app _ p ≠ (pathEnd Y).app _ p := by
  change (pathStart Y).app _ other.val.2 ≠ (pathEnd Y).app _ other.val.2
  rw [other.property.1, other.property.2]
  simp
  exact composite_moves

/-- The identity lift gives a nullhomotopy stationary at the constant path over one. -/
theorem pointed_nullhomotopy :
    Nonempty ((RelativeMorphism.ofSimplex₀ (π ≫ f) base y rfl).Homotopy
      RelativeMorphism.const) := by
  apply (rel_iff _ _).mp
  exact (rel_iff_exists_fiberLift f (vertex 1) y rfl π base rfl).mpr
    ⟨𝟙 F, rfl, Category.id_comp _⟩

end

end HigherToposTheory.WielandTower.FiberControl
