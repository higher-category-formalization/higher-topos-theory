module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalRecognition

/-! The coherent comparison for the identity of the walking arrow retains the moving
edge of the Cartesian mapping simplex with point-valued fibres. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]
private abbrev D : (Fin 2)ᵒᵖ ⥤ SSet.{0} := (Functor.const _).obj P
private abbrev q : cartesianMappingSimplex D ⟶ I := cartesianMappingSimplexProjection D

private theorem hq : IsCartesianMappingSimplexQuasiEquivalence D (𝟙 I) q := by
  refine ⟨(isCartesianFibration_iff_shared _).1 (isCartesianFibration_of_isIso _),
    Category.comp_id _, ?_, ?_⟩
  · exact fun e _ ↦ isCartesianEdge_of_isIso (𝟙 I) (e ≫ q)
  · intro i
    let v : P ⟶ I := cartesianMappingSimplexVertexMap i
    let f := cartesianMappingSimplexFiberComparison D (𝟙 I) q (Category.comp_id _) i
    let _ : IsIso (pullback.snd (𝟙 I) v) := (IsPullback.of_hasPullback (𝟙 I) v).isIso_snd_of_isIso
    apply categoricalEquivalences.of_postcomp f (pullback.snd (𝟙 I) v)
      (categoricalEquivalences.of_isIso _)
    rw [show f ≫ pullback.snd (𝟙 I) v = 𝟙 P from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact categoricalEquivalences.id_mem _

set_option backward.isDefEq.respectTransparency false in
example :
    let hp := isCartesianFibration_of_isIso (𝟙 I)
    let f := diagonal.map (cartesianMappingSimplexRowsComparison D hp hq) ≫
      (diagonalTransposeIso (relativeDiagramCoreSimplicialDiagram hp)).hom ≫
        relativeDiagramCoreDiagonalEvaluation hp
    let e : (diagonal.obj (cartesianMappingSimplexRows D)) _⦋1⦌ :=
      ⟨𝟙 ⦋1⦌, (stdSimplex.isTerminalObj₀.from I).app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))⟩
    categoricalEquivalences (relativeDiagramCoreDiagonalEvaluation hp) ∧
      f.app (op ⦋1⦌) e = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  intro hp f e
  refine ⟨categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation hp, ?_⟩
  have h : f = (cartesianMappingSimplexRowsDiagonalIso D).hom ≫ q :=
    cartesianMappingSimplexRowsComparison_evaluation D hp hq
  rw [h, NatTrans.comp_app, cartesianMappingSimplexRowsDiagonalIso_hom_app]
  rfl
