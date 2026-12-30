module

import HigherToposTheory.Chapter2.NerveSimplices
import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonEquivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Restrict the moving diagrams `0 ⟶ 1 ⟶ 2` and `1 ⟶ 2 ⟶ 3` in `N(Fin 4)`
to the two-edge spine of `Δ[2]`. Even on the first bead both diagrams move,
and the induced map between the right mapping spaces is a weak equivalence.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.NerveSimplices HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev Z : (Δ[2] : SSet.{0}) ⟶ nerve (Fin 4) :=
  triangle (homOfLE (show (0 : Fin 4) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 4) ≤ 2 by decide))

private abbrev E : (Δ[2] : SSet.{0}) ⟶ nerve (Fin 4) :=
  triangle (homOfLE (show (1 : Fin 4) ≤ 2 by decide))
    (homOfLE (show (2 : Fin 4) ≤ 3 by decide))

private abbrev spineIn : (necklaceSubcomplex.{0} [1, 1] : SSet.{0}) ⟶ Δ[2] :=
  (necklaceSubcomplex [1, 1]).ι

example :
    let head := necklaceHead.{0} 1 [1] ≫ spineIn
    (yonedaEquiv (head ≫ Z)).obj 0 = 0 ∧ (yonedaEquiv (head ≫ Z)).obj 1 = 1 ∧
      (yonedaEquiv (head ≫ E)).obj 0 = 1 ∧ (yonedaEquiv (head ≫ E)).obj 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

example : simplicialGeometricWeakEquivalences
    (rightMappingSpaceMapTo ((pre spineIn).app (nerve (Fin 4)))
      (diagramVertex Z) (diagramVertex E)
      (functionSpaceVertexEquiv_pre spineIn Z) (functionSpaceVertexEquiv_pre spineIn E)) :=
  simplicialGeometricWeakEquivalences_rightTransformationPrecomp_spine 2 Z E

-- The weak equivalence is the restriction map in the comparison square itself.
example : rightTransformationsRestrict spineIn Z E ≫
      rightTransformationsToEnd (spineIn ≫ Z) (spineIn ≫ E) =
    rightTransformationsToEnd Z E ≫ comparisonEndRestrict spineIn Z E :=
  rightTransformationsRestrict_comp_rightTransformationsToEnd spineIn Z E

example : simplicialGeometricWeakEquivalences (rightTransformationsRestrict spineIn Z E) :=
  simplicialGeometricWeakEquivalences_rightTransformationsRestrict_spine 2 Z E

-- Addition on the prism gives a concrete transformation between the moving diagrams.
private def prism : (Δ[2] : SSet.{0}) ⊗ Δ[1] ⟶ nerve (Fin 4) where
  app d := ↾fun z ↦
    let x := (stdSimplex.objEquiv z.1).toOrderHom
    let y := (stdSimplex.objEquiv z.2).toOrderHom
    let f : Fin (d.unop.len + 1) →o Fin 4 :=
      ⟨fun i ↦ ⟨(x i).val + (y i).val, by
        have hx : (x i).val < 3 := (x i).isLt
        have hy : (y i).val < 2 := (y i).isLt
        omega⟩,
        fun _ _ h ↦ Nat.add_le_add (x.monotone h) (y.monotone h)⟩
    f.monotone.functor
  naturality _ _ _ := rfl

private theorem prism_face (i : Fin 2) :
    stdSimplex.δ i ≫ curry prism = functionSpaceDiagramPoint (if i = 1 then Z else E) := by
  have ht := uncurry_functionSpaceDiagramPoint (if i = 1 then Z else E) (Δ[0] : SSet.{0})
  have hi : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hi, Category.id_comp] at ht
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ht]
  let j := lift (𝟙 (Δ[2] : SSet.{0})) (stdSimplex.isTerminalObj₀.from Δ[2])
  have : Epi j := epi_of_epi_fac (show fst _ _ ≫ j = 𝟙 _ by
    apply CartesianMonoidalCategory.hom_ext
    · simp [j]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply (cancel_epi j).1
  apply yonedaEquiv.injective
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro k
  fin_cases i <;> fin_cases k <;> rfl

private def moving : ((ihom Δ[2]).obj (nerve (Fin 4))).Edge (diagramVertex Z) (diagramVertex E) where
  edge := yonedaEquiv (curry prism)
  src_eq := by
    change ((ihom Δ[2]).obj (nerve (Fin 4))).δ 1 (yonedaEquiv (curry prism)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, prism_face]
    exact Equiv.apply_symm_apply _ _
  tgt_eq := by
    change ((ihom Δ[2]).obj (nerve (Fin 4))).δ 0 (yonedaEquiv (curry prism)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, prism_face]
    exact Equiv.apply_symm_apply _ _

-- A strict simultaneous extension of all spine sections, including the one
-- obtained by restricting the transformation on the prism.
example : ∃ extend : comparisonEnd (spineIn ≫ Z) (spineIn ≫ E) ⟶ comparisonEnd Z E,
    extend ≫ comparisonEndRestrict spineIn Z E = 𝟙 _ ∧
    (diagramEdgeRightTransformation moving ≫ rightTransformationsRestrict spineIn Z E ≫
      rightTransformationsToEnd (spineIn ≫ Z) (spineIn ≫ E)) ≫ extend ≫
        comparisonEndRestrict spineIn Z E =
      diagramEdgeRightTransformation moving ≫ rightTransformationsToEnd Z E ≫
        comparisonEndRestrict spineIn Z E := by
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (rlp_monomorphisms_comparisonEndRestrict_spine 2 Z E)
  change comparisonEnd (spineIn ≫ Z) (spineIn ≫ E) ⟶ comparisonEnd Z E at s
  change s ≫ comparisonEndRestrict spineIn Z E = 𝟙 _ at hs
  refine ⟨s, hs, ?_⟩
  rw [hs, Category.comp_id, rightTransformationsRestrict_comp_rightTransformationsToEnd]

example : HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) ↔
    HasSimplicialHomotopyInverse (rightTransformationsToEnd (spineIn ≫ Z) (spineIn ≫ E)) :=
  hasSimplicialHomotopyInverse_rightTransformationsToEnd_iff_spine 2 Z E

-- The full triangle and its non-quasicategorical spine both admit the
-- canonical comparison. The former remembers the long edge as well.
private theorem triangleComparison : HasSimplicialHomotopyInverse (rightTransformationsToEnd Z E) :=
  hasSimplicialHomotopyInverse_rightTransformationsToEnd Z E

private theorem spineComparison :
    HasSimplicialHomotopyInverse (rightTransformationsToEnd (spineIn ≫ Z) (spineIn ≫ E)) :=
  hasSimplicialHomotopyInverse_rightTransformationsToEnd _ _

private theorem triangleFinal :
    IsFinal (endOverDiagrams E) (SSet.yonedaEquiv (endOverDiagramsIdentity E)) :=
  endOverDiagrams_isFinal E

private theorem triangleEdge (s : (Δ[0] : SSet.{0}) ⟶ comparisonEnd Z E) :
    ∃ e : ((ihom Δ[2]).obj (nerve (Fin 4))).Edge (diagramVertex Z) (diagramVertex E),
      ClassifiedEndSectionMatchesEdge s e :=
  exists_classifiedEndSectionMatchesEdge s

end
