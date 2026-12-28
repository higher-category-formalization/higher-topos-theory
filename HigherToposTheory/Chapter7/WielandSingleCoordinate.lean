module

public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import HigherToposTheory.Chapter7.WielandGEM
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Pullback from a single Eilenberg–MacLane factor

When the supported family has a unique index, its projection retains the
image of every pointed cohomology class, including in degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Projecting a singleton product to its unique coordinate preserves the pullback image. -/
theorem single_coordinate_image {ι : Type} (d : ι → ℕ) (i : ι) (h : ∀ a, a = i)
    {X : SSet.{0}} {x : X _⦋0⦌} (g : PMap x (gemPoint d)) :
    ∀ n, LinearMap.range (pointPullLinear g n) =
      LinearMap.range (pointPullLinear (g.comp
        (RelativeMorphism.ofSimplex₀ (gemProjection d i) (gemPoint d) _ rfl) (by simp)) n) := by
  let F := fun a ↦ (cocycles (ZMod 2) (d a) : SSet.{0})
  let q (a : ι) : F i ⟶ F a := eqToHom (congrArg F (h a).symm)
  let p : PMap (gemPoint d) (zeroVertex (ZMod 2) (d i)) :=
    RelativeMorphism.ofSimplex₀ (gemProjection d i) _ _ rfl
  let s : PMap (zeroVertex (ZMod 2) (d i)) (gemPoint d) :=
    RelativeMorphism.ofSimplex₀ (gemLift d q) _ _ (by
      funext a
      have ha := h a
      subst a
      rfl)
  let gp : PMap x (zeroVertex (ZMod 2) (d i)) := g.comp p (by simp)
  have hg : (gp.comp s (by simp) : PMap x (gemPoint d)) = g := by
    apply RelativeMorphism.ext
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro u
    funext a
    have ha := h a
    subst a
    rfl
  intro n
  change _ = LinearMap.range (pointPullLinear gp n)
  apply le_antisymm
  · conv_lhs => rw [← hg, pointPullLinear_comp s]
    exact LinearMap.range_comp_le_range _ _
  · rw [show pointPullLinear gp n = _ from pointPullLinear_comp p g n]
    exact LinearMap.range_comp_le_range _ _

end HigherToposTheory.WielandTower
