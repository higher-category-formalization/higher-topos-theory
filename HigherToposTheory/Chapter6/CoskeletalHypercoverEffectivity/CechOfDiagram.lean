module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Successor
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Retraction
public import HigherToposTheory.Chapter3.CartesianExponentials

import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechInduction
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Successor
import all HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Index
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence

/-!
# The Čech family of a map of simplicial diagrams

Uncurrying the augmented diagram in the simplicial functor category gives
the original bisimplicial indexing category. The row and column formulas are
equalities of diagrams, including the augmentation arrow in every column.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open SemiSimplexCoskeletal

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def transposeIndex :
    CechNerveIndex.{u} ≅ (SimplexIndex.{u} ⊗ augmentedSimplicialObjectIndex.{u}) :=
  (asIso (nerveMap pairCech.{u})).symm ≪≫ (asIso (nerveProdComparison AugOp.{u} SimplexOp.{u})).symm ≪≫
    β_ _ _

/-- Uncurry the augmented simplicial diagram in the original category of
simplicial diagrams. -/
def cechOfDiagram {X : SSet.{u}}
    (Q : AugmentedSimplicialObjectIn ((ihom SimplexIndex.{u}).obj X)) : CechNerveIndex.{u} ⟶ X :=
  transposeIndex.hom ≫ uncurry Q

private abbrev rowIndex (a : AugmentedSimplexCategory) : AugOp.{u} :=
  op (AsSmall.up.obj a)

private abbrev columnVertex (m : SimplexCategory) : (SimplexIndex.{u}) _⦋0⦌ :=
  nerveVertex (op (AsSmall.up.obj m))

private theorem transposeIndex_column (m : SimplexCategory) :
    nerveMap (liftedOp.{u} (columnIndex m)) ≫ transposeIndex.hom =
      lift (SSet.const (columnVertex.{u} m)) (𝟙 augmentedSimplicialObjectIndex.{u}) := by
  apply (cancel_mono transposeIndex.inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [transposeIndex, Iso.trans_inv, Iso.symm_inv, asIso_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, nerveMap_app]
  change x ⋙ liftedOp.{u} (columnIndex m) =
    ((nerveProdComparison AugOp.{u} SimplexOp.{u}).app (op ⦋d⦌)
      (x, (CategoryTheory.Functor.const _).obj (op (AsSmall.up.obj m)))) ⋙ pairCech.{u}
  rw [nerveProdComparison_app]
  rfl

/-- A column of the uncurried family is evaluation at the original second
degree of the diagram-valued Čech nerve. -/
theorem cechColumn_cechOfDiagram {X : SSet.{u}}
    (Q : AugmentedSimplicialObjectIn ((ihom SimplexIndex.{u}).obj X)) (m : SimplexCategory) :
    cechColumn (cechOfDiagram Q) m =
      Q ≫ evalAtVertex (nerveVertex (op (AsSmall.up.obj m))) X := by
  rw [cechColumn, cechOfDiagram, ← Category.assoc, transposeIndex_column, comp_evalAtVertex]

private abbrev rowFunctor (a : AugmentedSimplexCategory) : SimplexCategory ⥤ CechIndex :=
  ((CategoryTheory.Functor.const _).obj a).prod' (𝟭 _)

private theorem transposeIndex_row (a : AugmentedSimplexCategory) :
    nerveMap (liftedOp.{u} (rowFunctor a)) ≫ transposeIndex.hom =
      lift (𝟙 SimplexIndex.{u}) (SSet.const (nerveVertex (rowIndex.{u} a))) := by
  apply (cancel_mono transposeIndex.inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [transposeIndex, Iso.trans_inv, Iso.symm_inv, asIso_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply, nerveMap_app]
  change x ⋙ liftedOp.{u} (rowFunctor a) =
    ((nerveProdComparison AugOp.{u} SimplexOp.{u}).app (op ⦋d⦌)
      ((CategoryTheory.Functor.const _).obj (rowIndex.{u} a), x)) ⋙ pairCech.{u}
  rw [nerveProdComparison_app]
  rfl

set_option maxHeartbeats 400000 in
private theorem cechOfDiagram_row {X : SSet.{u}}
    (Q : AugmentedSimplicialObjectIn ((ihom SimplexIndex.{u}).obj X)) (a : AugmentedSimplexCategory) :
    nerveMap (liftedOp.{u} (rowFunctor a)) ≫ cechOfDiagram Q =
      (functionSpaceVertexEquiv SimplexIndex.{u} X).symm
        (Q.app (op ⦋0⦌) (nerveVertex (rowIndex.{u} a))) := by
  rw [cechOfDiagram, ← Category.assoc, transposeIndex_row]
  let q := Q.app (op ⦋0⦌) (nerveVertex (rowIndex.{u} a))
  have hq : SSet.yonedaEquiv.symm q = SSet.const (nerveVertex (rowIndex.{u} a)) ≫ Q := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv_symm_comp _ _ |>.symm
  change lift (𝟙 SimplexIndex.{u}) (SSet.const (nerveVertex (rowIndex.{u} a))) ≫ uncurry Q =
    (functionSpaceVertexEquiv SimplexIndex.{u} X).symm q
  let U := (functionSpaceVertexEquiv SimplexIndex.{u} X).symm q
  have hUncurry := uncurry_functionSpaceVertex U
  change uncurry (SSet.yonedaEquiv.symm ((functionSpaceVertexEquiv _ _) U)) = _ at hUncurry
  rw [Equiv.apply_symm_apply, hq, uncurry_natural_left] at hUncurry
  have ht := congrArg (lift (𝟙 SimplexIndex.{u})
    (stdSimplex.isTerminalObj₀.from SimplexIndex.{u}) ≫ ·) hUncurry
  rw [lift_fst_assoc, Category.id_comp, ← Category.assoc] at ht
  let v : augmentedSimplicialObjectIndex.{u} _⦋0⦌ := nerveVertex (rowIndex.{u} a)
  let j : (Δ[0] : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} := SSet.const v
  have hMap : lift (𝟙 SimplexIndex.{u}) (stdSimplex.isTerminalObj₀.from SimplexIndex.{u}) ≫
      SimplexIndex.{u} ◁ j =
      lift (𝟙 SimplexIndex.{u}) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · simp only [j, Category.assoc, whiskerLeft_snd, SSet.comp_const, lift_snd]
  rw [hMap] at ht
  exact ht

/-- The augmentation row of the uncurried family is the actual augmented
degree `[-1]` of the diagram-valued Čech nerve. -/
theorem emptyRow_cechOfDiagram {X : SSet.{u}}
    (Q : AugmentedSimplicialObjectIn ((ihom SimplexIndex.{u}).obj X)) :
    emptyRowInclusion.{u} ≫ cechOfDiagram Q =
      (functionSpaceVertexEquiv SimplexIndex.{u} X).symm (Q.app (op ⦋0⦌) augmentedEmptyVertex) :=
  cechOfDiagram_row Q WithInitial.star

/-- The zero row of the uncurried family is the actual augmented degree
`[0]` of the diagram-valued Čech nerve. -/
theorem zeroRow_cechOfDiagram {X : SSet.{u}}
    (Q : AugmentedSimplicialObjectIn ((ihom SimplexIndex.{u}).obj X)) :
    cechZeroRow (cechOfDiagram Q) =
      (functionSpaceVertexEquiv SimplexIndex.{u} X).symm (Q.app (op ⦋0⦌) (augmentedSimplexVertex 0)) :=
  cechOfDiagram_row Q (WithInitial.of ⦋0⦌)

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
