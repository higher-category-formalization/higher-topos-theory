module

import HigherToposTheory.Chapter7.SingularEvaluationFibers
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# A filtered section which misses a component at every stage

At stage `n` the evaluation has two points over the unique base point.
Every strict transition sends both points to the value of the section.
Thus the section becomes invertible on colimits.
-/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory
open scoped SSet.modelCategoryQuillen

namespace EvaluationFiberExamples

private abbrev pt := TopCat.of PUnit.{1}

private def two : ℕ ⥤ TopCat.{0} where
  obj _ := TopCat.of Bool
  map {n m} _ := TopCat.ofHom ⟨fun x : Bool ↦ if n = m then x else false,
    continuous_of_discreteTopology⟩
  map_id n := by
    apply TopCat.ext
    intro x
    exact ite_eq_left rfl
  map_comp {n m k} f g := by
    apply TopCat.ext
    intro x
    change (if n = k then x else false) = if m = k then (if n = m then x else false) else false
    have hn := leOfHom f
    have hm := leOfHom g
    split_ifs <;> first | rfl | omega

private def forget : two ⟶ (Functor.const ℕ).obj pt where
  app _ := TopCat.isTerminalPUnit.from _
  naturality _ _ _ := TopCat.isTerminalPUnit.hom_ext _ _

private def choose : (Functor.const ℕ).obj pt ⟶ two where
  app _ := TopCat.const (Y := TopCat.of Bool) false
  naturality {n m} f := by
    apply TopCat.ext
    intro x
    change false = if n = m then false else false
    simp

private theorem choose_forget : choose ≫ forget = 𝟙 _ := by
  ext n : 2
  exact TopCat.isTerminalPUnit.hom_ext _ _

example (n : ℕ) :
    ¬ simplicialGeometricWeakEquivalences (TopCat.toSSet.map (choose.app n)) := by
  rw [singular_map_weakEquivalence_iff]
  intro h
  obtain ⟨x, hx⟩ := h.1.2 (ZerothHomotopy.mk (true : Bool))
  induction x with
  | mk x =>
    obtain ⟨γ⟩ : Joined false true := Quotient.exact hx
    exact Bool.false_ne_true ((isPreconnected_range γ.continuous).subsingleton
      ⟨0, γ.source⟩ ⟨1, γ.target⟩)

private theorem section_iso : IsIso (colimMap (Functor.whiskerRight choose TopCat.toSSet)) := by
  let q := Functor.whiskerRight forget TopCat.toSSet
  let s := Functor.whiskerRight choose TopCat.toSSet
  change IsIso (colim.map s)
  refine ⟨colim.map q, ?_, ?_⟩
  · have hs : s ≫ q = 𝟙 _ := by
      ext n : 2
      change TopCat.toSSet.map (choose.app n) ≫ TopCat.toSSet.map (forget.app n) = 𝟙 _
      rw [← TopCat.toSSet.map_comp, ← NatTrans.comp_app, choose_forget, NatTrans.id_app,
        TopCat.toSSet.map_id]
    rw [← colim.map_comp, hs, colim.map_id]
  · apply colimit.hom_ext
    intro n
    let e := homOfLE (Nat.le_succ n)
    have h : two.map e = forget.app n ≫ choose.app (n + 1) := by
      apply TopCat.ext
      intro x
      exact ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self n))
    change _ = colimit.ι (two ⋙ TopCat.toSSet) n ≫ 𝟙 (colimit (two ⋙ TopCat.toSSet))
    rw [colimit.ι_map_assoc, colimit.ι_map, Category.comp_id]
    have w := colimit.w (two ⋙ TopCat.toSSet) e
    rw [Functor.comp_map, h, TopCat.toSSet.map_comp, Category.assoc] at w
    change TopCat.toSSet.map (forget.app n) ≫ s.app n ≫ colimit.ι (two ⋙ TopCat.toSSet) n = _
    rw [← colimit.ι_map s n, ← colimit.w ((Functor.const ℕ).obj pt ⋙ TopCat.toSSet) e,
      Category.assoc, colimit.ι_map]
    simpa [s] using w

-- The given fiber over the unique point is the original two-point tower.
example : IsWeaklyContractible (colimit (two ⋙ TopCat.toSSet)) := by
  have hf (n : ℕ) : Fibration (TopCat.toSSet.map (forget.app n)) := by
    have : (TopCat.toSSet.obj (two.obj n)).KanComplex := singularSet_kanComplex _
    exact (isFibrant_iff_of_isTerminal _ (TopCat.isTerminalPUnit.isTerminalObj
      TopCat.toSSet)).1 inferInstance
  have pb (x : pt) (n : ℕ) : IsPullback ((𝟙 two : two ⟶ two).app n)
      (TopCat.isTerminalPUnit.from _) (forget.app n) (TopCat.const x) := by
    have h : (TopCat.const x : pt ⟶ pt) = 𝟙 pt := TopCat.isTerminalPUnit.hom_ext _ _
    rw [h, NatTrans.id_app]
    exact IsPullback.of_horiz_isIso ⟨TopCat.isTerminalPUnit.hom_ext _ _⟩
  have := section_iso
  have : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact (FilteredEvaluation.singular_section_weak_iff forget choose choose_forget hf
    (fun _ ↦ two) (fun _ ↦ 𝟙 two) pb).mp
      (simplicialGeometricWeakEquivalences.of_isIso _) PUnit.unit

end EvaluationFiberExamples
