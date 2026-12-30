module

import all Examples.VerdierRelativeLifting
import HigherToposTheory.Chapter7.LocalHornLifting
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# A moving horn over a nontrivial cover

On the two-object site, the lower object covers the upper one. The coefficient map at the
upper object selects the first vertex of the coherent interval. On the covering object the map
is the identity, so the moving edge has a strict lift there.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.LocalHornLiftingExample

open LocalModelStructure StrictLocalLifting
open VerdierRelativeLifting.MovingExample (point interval walk firstVertex forward chosenVertex)
open LeanFormalizations.Quasicategories (initialVertexHornIso_hom_ι)

noncomputable section

abbrev Site := Fin 2

/-- A sieve covers if it contains the arrow from the lower object. -/
def topology : GrothendieckTopology Site where
  sieves T := {S | S (homOfLE (Fin.zero_le T))}
  top_mem' _ := trivial
  pullback_stable' {T V S} g h := by
    change S (homOfLE (Fin.zero_le T)) at h
    change S (homOfLE (Fin.zero_le V) ≫ g)
    rw [Subsingleton.elim (homOfLE (Fin.zero_le V) ≫ g) (homOfLE (Fin.zero_le T))]
    exact h
  transitive' {T S} hS R hR := by
    have h := hR hS
    change R (homOfLE (Fin.zero_le (0 : Site)) ≫ homOfLE (Fin.zero_le T)) at h
    change R (homOfLE (Fin.zero_le T))
    simpa only [Subsingleton.elim (homOfLE (Fin.zero_le (0 : Site))) (𝟙 0),
      Category.id_comp] using h

private def reverse : Siteᵒᵖ ⥤ Fin 2 where
  obj T := T.unop.rev
  map g := homOfLE (Fin.rev_le_rev.mpr (leOfHom g.unop))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev coefficientDiagram := ComposableArrows.mk₁ (chosenVertex : point ⟶ walk)

abbrev F : Siteᵒᵖ ⥤ SSet.{0} := reverse ⋙ coefficientDiagram

abbrev G : Siteᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj walk

abbrev f : F ⟶ G :=
  Functor.whiskerLeft reverse
    (ComposableArrows.homMk₁ (G := (Functor.const (Fin 2)).obj walk) chosenVertex (𝟙 walk)
      (by change chosenVertex ≫ 𝟙 walk = chosenVertex ≫ 𝟙 walk; rfl))

theorem localHorns : LocalHornLifts topology f := by
  intro n k
  rw [locallyLift_iff]
  intro T a b w
  let g : (0 : Site) ⟶ T := homOfLE (Fin.zero_le T)
  have hg : f.app (op (0 : Site)) = 𝟙 walk := rfl
  change (generalStrictLiftSieve f _ a b) g
  refine ⟨b ≫ G.map g.op, ?_, ?_⟩
  · calc
      _ = (a ≫ f.app (op T)) ≫ G.map g.op :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun t ↦ t ≫ G.map g.op) w)
      _ = a ≫ F.map g.op ≫ f.app (op (0 : Site)) :=
        (Category.assoc _ _ _).trans (congrArg (a ≫ ·) (f.naturality g.op).symm)
      _ = _ := by
        erw [hg, Category.comp_id]
        rfl
  · erw [hg, Category.comp_id]

theorem firstVertex_anodyne : anodyneExtensions firstVertex.{0} := by
  change anodyneExtensions (stdSimplex.δ.{0} (1 : Fin 2))
  rw [← initialVertexHornIso_hom_ι]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) (anodyneExtensions.horn_ι 0)

theorem edgeSquare :
    (𝟙 point) ≫ f.app (op (1 : Site)) = firstVertex ≫ forward := by
  change (𝟙 point) ≫ chosenVertex = firstVertex ≫ forward
  simp only [Category.id_comp, firstVertex, forward, stdSimplex.δ_comp_yonedaEquiv_symm,
    coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]

/-- The upper-stage coefficient map cannot hit the terminal vertex of the moving edge. -/
theorem noLiftAbove : ¬ ∃ l : interval ⟶ F.obj (op (1 : Site)),
    l ≫ f.app (op (1 : Site)) = forward := by
  rintro ⟨l, h⟩
  let z : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have eq := congrArg (fun m : interval ⟶ walk ↦ m.app (op ⦋0⦌) z) h
  change coherentIso.x₀ = forward.app (op ⦋0⦌) z at eq
  have hEnd : stdSimplex.δ (0 : Fin 2) ≫ forward = SSet.const coherentIso.x₁ := by
    simp only [forward, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hz : forward.app (op ⦋0⦌) z = coherentIso.x₁ :=
    congrArg (fun m : point ⟶ walk ↦ m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEnd
  exact coherentIso_x₀_ne_x₁ (eq.trans hz)

/-- The supplied moving edge lifts locally with its prescribed start. -/
theorem movingEdgeLifts :
    (generalStrictLiftSieve (c := (1 : Site)) f firstVertex (𝟙 point) forward) ∈
      topology (1 : Site) :=
  (locallyLift_iff topology firstVertex f).1
    (localLift_finite_anodyne topology localHorns firstVertex firstVertex_anodyne)
    1 (𝟙 point) forward edgeSquare.symm

end

end HigherToposTheory.LocalHornLiftingExample
