module

import HigherToposTheory.Chapter5.ProductPreservingDiagramNerve
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.QuillenTheoremA
import all Examples.ProductPreservingDiagramEquivalence

/-! Functors from the nerve of the category of finite sets to spaces. The product of a finite set
with a contractible Kan complex on two vertices is not a strictly product-preserving diagram, but
its functor to spaces is the value of a fibrant and cofibrant strict diagram. The unordered pairs
are not equivalent to such a value. So evaluation is an equivalence only after restriction to the
functors that preserve finite products. -/

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet MonoidalCategory
open CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.ProductPreservingDiagramModel
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private local instance : HasFiniteLimits FiniteShape where
  out _J _ _ := Adjunction.hasLimitsOfShape_of_equivalence FintypeCat.Skeleton.incl

/-- The product of a finite set with the nerve of the free isomorphism. -/
private def doubled : FiniteShape ⥤ SSet.{0} := points ⋙ tensorRight coherentIso

private theorem doubled_kanComplex (S : FiniteShape) : (doubled.obj S).KanComplex := by
  have hJ : IsFibrant (coherentIso : SSet.{0}) := coherentIso_kanComplex
  have hS : IsFibrant (points.obj S) := kanComplex_const _
  have h : Fibration (terminalIsTerminal.from (points.obj S)) :=
    (isFibrant_iff_of_isTerminal _ terminalIsTerminal).1 hS
  have : Fibration (snd (points.obj S) (coherentIso : SSet.{0})) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (SSet.modelCategoryQuillen.J.{0}.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) terminalIsTerminal)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 h))
  have h' : IsFibrant (points.obj S ⊗ (coherentIso : SSet.{0})) :=
    isFibrant_of_fibration (snd (points.obj S) (coherentIso : SSet.{0}))
  exact h'

private def collapseDoubled : doubled ⟶ points where
  app S := fst (points.obj S) coherentIso

private theorem collapseDoubled_weakEquivalence (S : FiniteShape) :
    simplicialGeometricWeakEquivalences (collapseDoubled.app S) := by
  have h : simplicialGeometricWeakEquivalences (toUnit (coherentIso : SSet.{0})) :=
    simplicialGeometricWeakEquivalences_of_isWeaklyContractible _
      coherentIso_isWeaklyContractible
      ((isWeaklyContractible_iff_of_iso
        (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀)).2
          (isWeaklyContractible_stdSimplex _))
  have h' := simplicialGeometricWeakEquivalences_tensor (𝟙 (points.obj S)) _
    (simplicialGeometricWeakEquivalences.id_mem _) h
  have e : collapseDoubled.app S =
      (𝟙 (points.obj S) ⊗ₘ toUnit (coherentIso : SSet.{0})) ≫ (ρ_ (points.obj S)).hom := rfl
  rw [e]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ h'
    (EnrichedProductReflection.Diagram.weakEquivalence_of_isIso _)

/-- The value at the terminal set has two vertices. -/
example : ¬ PreservesFiniteProducts doubled := by
  intro _
  have h := oneIsTerminal.isTerminalObj doubled
  let i : one ⟶ one := 𝟙 one
  let a : (doubled.obj one).obj (op ⦋0⦌) := (i, coherentIso.x₀)
  let b : (doubled.obj one).obj (op ⦋0⦌) := (i, coherentIso.x₁)
  have e : a = b := SSet.yonedaEquiv.symm.injective (h.hom_ext _ _)
  exact coherentIso_x₀_ne_x₁ (congrArg Prod.snd e)

/-- The doubled finite sets are the evaluation of a vertex of the nerve of `A°`. -/
example : ∃ x : (SimplicialNerve (BifibrantDiagram FiniteShape)).obj (op ⦋0⦌),
    AreHomotopic (strictKanDiagramNerve doubled doubled_kanComplex)
      (functorSimplicialSetVertexEquiv _ _
        ((bifibrantEvaluation FiniteShape).app (op ⦋0⦌) x)) := by
  obtain ⟨D, hD⟩ := exists_bifibrantDiagram doubled doubled_kanComplex
    ((weaklyPreservesFiniteProducts_iff_of_weakEquivalence collapseDoubled
      collapseDoubled_weakEquivalence).2 (weaklyPreservesFiniteProducts_of_preserves points))
  refine ⟨(simplicialNerveVertexEquiv _).symm D, ?_⟩
  rw [bifibrantEvaluation_vertex, Equiv.apply_symm_apply]
  exact hD

private theorem unorderedPairs_kanComplex (S : FiniteShape) : (unorderedPairs.obj S).KanComplex :=
  kanComplex_const _

/-- Evaluation is not essentially surjective onto all functors to spaces. The unordered pairs are
missing. -/
example : ¬ categoricalEquivalences (bifibrantEvaluation FiniteShape) := by
  intro h
  have hs := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h)).2
  let U := strictKanDiagramNerve unorderedPairs unorderedPairs_kanComplex
  obtain ⟨x, ⟨i⟩⟩ := hs.mem_essImage
    (HomotopyCategory.mk ((functorSimplicialSetVertexEquiv _ _).symm U))
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨D, rfl⟩ := (simplicialNerveVertexEquiv (BifibrantDiagram FiniteShape)).symm.surjective x
  have e : AreHomotopic (strictKanDiagramNerve D.obj.obj D.kanComplex) U := by
    refine ⟨eqToIso ?_ ≪≫ i⟩
    exact congrArg HomotopyCategory.mk (bifibrantEvaluation_vertex D).symm
  have hD : IsFiniteProductPreserving (strictKanDiagramNerve D.obj.obj D.kanComplex) := by
    have := D.obj.property
    exact (isFiniteProductPreserving_strictKanDiagramNerve_iff _ _).2
      (weaklyPreservesFiniteProducts_of_preserves D.obj.obj)
  exact unorderedPairs_not_weaklyPreserves
    ((isFiniteProductPreserving_strictKanDiagramNerve_iff _ _).1
      ((isFiniteProductPreserving_iff_of_areHomotopic e).1 hD))
