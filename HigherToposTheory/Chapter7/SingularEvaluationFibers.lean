module

public import HigherToposTheory.Chapter7.FilteredEvaluationFibers
public import HigherToposTheory.Chapter1.SingularKanComplex
public import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Filtered evaluation on singular complexes

For HTT Warning 7.2.2.31 (April 2017, printed p. 737), this lets the
evaluation fibers be specified as topological pullbacks. We test every
vertex of the singular complex, using the identification with the actual
points of the base space.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.FilteredEvaluation

variable {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
  {X : TopCat.{u}} {F : J ⥤ TopCat.{u}}

private theorem singular_pullback {A P : TopCat.{u}} (i : P ⟶ A) (q : A ⟶ X)
    (y : (TopCat.toSSet.obj X) _⦋0⦌)
    (pb : IsPullback i (TopCat.isTerminalPUnit.from P) q (TopCat.const (TopCat.toSSetObj₀Equiv y))) :
    IsPullback (TopCat.toSSet.map i) (stdSimplex.isTerminalObj₀.from _)
      (TopCat.toSSet.map q) (SSet.const y : (Δ[0] : SSet.{u}) ⟶ _) := by
  let E := (TopCat.isTerminalPUnit.{u}.isTerminalObj TopCat.toSSet).uniqueUpToIso
    stdSimplex.isTerminalObj₀
  refine (pb.map TopCat.toSSet).of_iso (Iso.refl _) (Iso.refl _) E (Iso.refl _)
    (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) ?_
  rw [Iso.refl_hom, Category.comp_id]
  obtain ⟨x, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective y
  rw [Equiv.apply_symm_apply]
  rfl

/-- Detect the singular section on strict filtered colimits via topological
pullback fibers. The fibration hypothesis refers only to the stage evaluations
after applying the singular functor. -/
theorem singular_section_weak_iff
    (p : F ⟶ (Functor.const J).obj X) (s : (Functor.const J).obj X ⟶ F)
    (hs : s ≫ p = 𝟙 _) (hp : ∀ i, Fibration (TopCat.toSSet.map (p.app i)))
    (P : X → J ⥤ TopCat.{u}) (a : ∀ x, P x ⟶ F)
    (pb : ∀ x i, IsPullback ((a x).app i) (TopCat.isTerminalPUnit.from _) (p.app i)
      (TopCat.const x)) :
    simplicialGeometricWeakEquivalences (colimMap (Functor.whiskerRight s TopCat.toSSet)) ↔
      ∀ x, IsWeaklyContractible (colimit (P x ⋙ TopCat.toSSet)) := by
  let : (TopCat.toSSet.obj X).KanComplex := singularSet_kanComplex X
  let q : F ⋙ TopCat.toSSet ⟶ (Functor.const J).obj (TopCat.toSSet.obj X) :=
    Functor.whiskerRight p TopCat.toSSet
  let t : (Functor.const J).obj (TopCat.toSSet.obj X) ⟶ F ⋙ TopCat.toSSet :=
    Functor.whiskerRight s TopCat.toSSet
  have ht : t ≫ q = 𝟙 _ := by
    ext i : 2
    change TopCat.toSSet.map (s.app i) ≫ TopCat.toSSet.map (p.app i) = 𝟙 _
    rw [← Functor.map_comp, ← NatTrans.comp_app, hs, NatTrans.id_app, TopCat.toSSet.map_id]
  have hh := section_weak_iff q t ht hp
    (fun y ↦ P (TopCat.toSSetObj₀Equiv y) ⋙ TopCat.toSSet)
    (fun y ↦ Functor.whiskerRight (a (TopCat.toSSetObj₀Equiv y)) TopCat.toSSet)
    (fun y i ↦ singular_pullback _ _ y (pb _ i))
  refine hh.trans ⟨fun h x ↦ ?_, fun h y ↦ h _⟩
  simpa only [Equiv.apply_symm_apply] using h (TopCat.toSSetObj₀Equiv.symm x)

end HigherToposTheory.FilteredEvaluation
