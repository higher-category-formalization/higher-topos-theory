module

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerLatching
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

/-!
# A moving cosimplicial resolution

The standard simplex resolves the point. In degree one its two vertices
are still distinct in the latching object but coincide after augmentation.
We check both the relative latching condition and the boundary test for
the actual Yoneda extension, using geometric weak equivalences.
-/

open CategoryTheory Limits HomotopicalAlgebra SSet SimplexCategory
open HigherToposTheory ReedyCategory WeakExponentialLimit.Dugger
open scoped Simplicial SSet.modelCategoryQuillen

namespace DuggerLatchingExample

noncomputable section

private local instance geometric : CategoryWithWeakEquivalences SSet.{0} :=
  ⟨simplicialGeometricWeakEquivalences⟩

private local instance geometricTwo : (weakEquivalences SSet.{0}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    change IsWeakHomotopyEquivalence (toTop.map (f ≫ g)).hom
    rw [Functor.map_comp]
    exact IsWeakHomotopyEquivalence.comp hg hf
  of_postcomp f g hg h := by
    change IsWeakHomotopyEquivalence (toTop.map (f ≫ g)).hom at h
    rw [Functor.map_comp] at h
    exact (IsWeakHomotopyEquivalence.comp_left_iff hg (toTop.map f).hom).1 h
  of_precomp f g hf h := by
    change IsWeakHomotopyEquivalence (toTop.map (f ≫ g)).hom at h
    rw [Functor.map_comp] at h
    exact (IsWeakHomotopyEquivalence.comp_right_iff hf (toTop.map g).hom).1 h

private def augmentation : stdSimplex.{0} ⟶ (Functor.const _).obj Δ[0] where
  app k := stdSimplex.map (isTerminalZero.from k)
  naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem resolution :
    (∀ n : ℕ, cofibrations SSet.{0} (relativeLatchingMap
      (initial.to stdSimplex) simplexReedyCategory ⦋n⦌)) ∧
    (∀ n : ℕ, WeakEquivalence (augmentation.app ⦋n⦌)) := by
  apply (frameTests_iff_resolution (𝟭 SSet.{0}) stdSimplex.rightUnitor.symm
    (initial.to stdSimplex)
    (fun k ↦ IsInitial.isInitialObj ((evaluation _ _).obj k) _ initialIsInitial)
    augmentation ((weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _))).1
  constructor
  · rintro _ _ _ ⟨n⟩
    exact show Mono (boundary.{0} n).ι from inferInstance
  · exact fun n ↦ (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex _)

private def vertex (j : Fin 2) : (simplexReedyCategory.latchingObjects ⦋1⦌).FullSubcategory :=
  ⟨Over.mk (Y := ⟨⦋0⦌⟩) ⟨δ j, show Mono (δ j) by infer_instance⟩,
    show ⦋0⦌ ≠ ⦋1⦌ from fun h ↦ Nat.zero_ne_one (congrArg SimplexCategory.len h)⟩

private theorem moving :
    let D := rightSieveDiagram stdSimplex.{0} (simplexReedyCategory.latchingObjects ⦋1⦌)
    colimit.ι D (vertex 0) ≠ colimit.ι D (vertex 1) ∧ ¬ Mono (augmentation.app ⦋1⦌) := by
  have h : stdSimplex.{0}.map (δ (0 : Fin 2)) ≠ stdSimplex.map (δ (1 : Fin 2)) :=
    fun eq ↦ zero_ne_one (δ_injective (stdSimplex.map_injective eq))
  constructor
  · intro eq
    apply h
    exact (latchingMap_ι stdSimplex simplexReedyCategory ⦋1⦌ (vertex 0)).symm.trans
      ((congrArg (fun f ↦ f ≫ latchingMap stdSimplex simplexReedyCategory ⦋1⦌) eq).trans
        (latchingMap_ι stdSimplex simplexReedyCategory ⦋1⦌ (vertex 1)))
  · intro hm
    exact h ((cancel_mono (augmentation.app ⦋1⦌)).1 (stdSimplex.isTerminalObj₀.hom_ext _ _))

private theorem realizationTest :
    (∀ ⦃K H : SSet.{0}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
      cofibrations SSet ((uliftYoneda.{0}.leftKanExtension stdSimplex).map i)) ∧
    (∀ n : ℕ, WeakEquivalence (stdSimplex.{0}.map (isTerminalZero.from ⦋n⦌))) := by
  let C := Discrete PUnit.{1}
  let F := CategoryTheory.Prod.snd C SimplexCategory ⋙ stdSimplex.{0}
  have t := frameTests_of_resolutions F (Y := fun _ ↦ Δ[0]) (fun _ ↦ augmentation)
    (fun _ ↦ resolution.2) (fun _ ↦ resolution.1)
  exact ⟨t.1 ⟨PUnit.unit⟩, t.2 ⟨PUnit.unit⟩⟩

end

end DuggerLatchingExample
