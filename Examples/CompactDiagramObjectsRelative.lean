module

import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverse

/-! The original arrow on the bottom of the square and the varying horizontal-arrow
diagram give a small filtered cone with nonconstant source and target data.
A terminal target supplies concrete relative existence and compactness instances. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint quasicategory_tensorSquare
  functionSpaceDiagramPoint uliftStdIso)
open scoped Simplicial CategoryTheory.Prod

namespace CompactDiagramObjectsRelativeExamples

noncomputable section

private abbrev Edge : SSet.{1} := Δ[1]
private abbrev Square : SSet.{1} := Edge ⊗ Edge
private abbrev firstArrow : Edge ⟶ Square := mappingSquareRow 0
private abbrev varyingArrows : Edge ⟶ (ihom Edge).obj Square := curry (𝟙 Square)
private abbrev fixedArrow : Edge ⟶ (ihom Edge).obj Square :=
  SSet.const (SSet.yonedaEquiv (diagramPoint firstArrow))

-- The source arrow has different initial and final vertices.
example : diagramPoint firstArrow ≫ arrowEndpoint Square 0 ≠
    diagramPoint firstArrow ≫ arrowEndpoint Square 1 := by
  intro h
  rw [diagramPoint_arrowEndpoint, diagramPoint_arrowEndpoint] at h
  have h' := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ CartesianMonoidalCategory.fst Edge Edge)) h
  have h'' := congrArg SSet.stdSimplex.obj₀Equiv h'
  exact (by decide : (0 : Fin 2) ≠ 1) h''

-- Each original endpoint of the target arrow traverses the parameter edge.
example (i : Fin 2) : varyingArrows ≫ arrowEndpoint Square i = mappingSquareColumn i := by
  calc
    _ = LeanFormalizations.Quasicategories.leftCylinderEndpoint i Edge ≫ 𝟙 Square :=
      curry_arrowEndpoint i (𝟙 Square)
    _ = LeanFormalizations.Quasicategories.leftCylinderEndpoint i Edge := Category.comp_id _
    _ = _ := rfl

example (i : Fin 2) :
    varyingArrows ≫ arrowEndpoint Square i ≫ CartesianMonoidalCategory.snd Edge Edge = 𝟙 Edge := by
  rw [← Category.assoc]
  exact (congrArg (· ≫ CartesianMonoidalCategory.snd Edge Edge)
    ((curry_arrowEndpoint i (𝟙 Square)).trans (Category.comp_id _))).trans
    (CartesianMonoidalCategory.lift_snd _ _)

-- Both triangles restrict to the same diagonal over the varying base.
example :
    IsPullback (mappingSquareToUpperOver fixedArrow varyingArrows)
      (mappingSquareToLowerOver fixedArrow varyingArrows)
      (mappingSquareUpperToLong fixedArrow varyingArrows)
      (mappingSquareLowerToLong fixedArrow varyingArrows) :=
  isPullback_mappingSquareToTrianglesOver _ _

example : categoricalFibrations (mappingSquareUpperToLong fixedArrow varyingArrows).left := by
  let : Edge.Quasicategory := inferInstanceAs ((Δ[1] : SSet.{1}).Quasicategory)
  let : Square.Quasicategory := quasicategory_tensorSquare Edge
  exact categoricalFibrations_mappingSquareUpperToLong _ _

-- Extend the varying target over the original filtered walking arrow by
-- sending the added cone vertex to the terminal vertex of the base.
private def repeatedTarget : simplicialRightCone Edge ⟶ Edge :=
  (simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))

private theorem edgeFiltered : HigherToposTheory.IsKappaFiltered Edge Cardinal.aleph0.{2} :=
  (isKappaFiltered_iff_shared _ _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne Cardinal.isRegular_aleph0)

example : simplicialRightConeDiagram.app Edge ≫ (repeatedTarget ≫ varyingArrows) =
    varyingArrows := by
  rw [← Category.assoc]
  suffices h : simplicialRightConeDiagram.app Edge ≫ repeatedTarget = 𝟙 Edge by
    exact (congrArg (· ≫ varyingArrows) h).trans (Category.id_comp varyingArrows)
  change HigherToposTheory.simplicialJoinInl (Δ[1] : SSet.{1}) Δ[0] ≫
    ((simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) = _
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← SSet.stdSimplex.map_comp,
    ← SSet.stdSimplex.map_id]
  congr 1
  ext i
  fin_cases i <;> decide

example : simplicialRightConePoint.app Edge ≫ (repeatedTarget ≫ varyingArrows) =
    diagramPoint (mappingSquareRow 1 : Edge ⟶ Square) := by
  rw [← Category.assoc]
  have h : simplicialRightConePoint.app Edge ≫ repeatedTarget =
      stdSimplex.δ (0 : Fin 2) := by
    change simplicialJoinInr Edge (Δ[0] : SSet.{1}) ≫
      ((simplicialJoinStdIso 1 0).hom ≫ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2))) = _
    rw [← Category.assoc, simplicialJoinStdIso_inr, ← SSet.stdSimplex.map_comp]
    congr 1
    ext i
    fin_cases i
    rfl
  rw [h]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_curry]
  rw [Category.comp_id, stdSimplex.δ_zero_eq_const]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.comp_id]
    rfl
  · simp only [CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc,
      CartesianMonoidalCategory.lift_snd, SSet.comp_const]

private theorem edgeSmall : FunctorToTypes.Small.{0} Edge := by
  intro n
  exact small_of_injective (stdSimplex.objEquiv (n := ⦋1⦌) (m := n)).injective

private theorem repeatedTarget_colimit : IsColimitDiagram repeatedTarget := by
  apply (isColimitDiagram_restrict_iff isCofinal_terminalEndpoint repeatedTarget).2
  let top : Edge _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have h : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫
      SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by
    ext i
    fin_cases i <;> decide
  rw [← stdSimplex.map_id]
  change IsColimitDiagram
    (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ
      stdSimplex.map (𝟙 ⦋0⦌)) ≫
        ((simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2))))
  rw [← Category.assoc, simplicialJoinStdIso_naturality, Category.assoc, ← stdSimplex.map_comp,
    h, stdSimplex.map_comp]
  have he : stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = SSet.const top :=
    stdSimplex.δ_zero_eq_const
  simpa only [he, SSet.comp_const] using
    (isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex.{1} ⦋0⦌) top)

-- The public relative result applies to the literal nonconstant arrow and
-- the original cone with the second horizontal arrow as its apex.
example (hSquare : HasSmallKappaFilteredColimits.{1, 2, 0} Square Cardinal.aleph0)
    (hVertex : ∀ x : Edge _⦋0⦌,
      IsKappaCompactObject.{1, 2, 0} Cardinal.aleph0 (firstArrow.app (op ⦋0⦌) x)) :
    IsColimitDiagram ((liftCorepresentingCone (repeatedTarget ≫ varyingArrows)) ≫
      corepresentingSpaces (diagramPoint firstArrow)) := by
  let : Square.Quasicategory := quasicategory_tensorSquare Edge
  let : ((ihom Edge).obj Square).Quasicategory := quasicategory_ihom _ _
  let : FunctorToTypes.Small.{0} Edge := edgeSmall
  have hK : LeanFormalizations.Quasicategories.IsKappaSmall Edge Cardinal.aleph0.{2} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance
  have hc := isColimitDiagram_postcomp_stdSimplex varyingArrows 1 repeatedTarget repeatedTarget_colimit
  have h := isSmallKappaCompact_diagramPoint_of_vertexwise hSquare hK firstArrow hVertex
  rw [diagramPoint_eq_functionSpaceDiagramPoint]
  exact (isKappaCompactObject_iff_corepresentingSpaces (hSquare.diagramCategory Edge) _).1
    h edgeFiltered _ hc

private abbrev Point : SSet.{1} := Δ[0]

private theorem pointSmallColimits : HasSmallKappaFilteredColimits.{1, 2, 0} Point Cardinal.aleph0 := by
  refine ⟨inferInstance, Cardinal.isRegular_aleph0, ?_⟩
  intro K _ hK f
  let x : Point _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact ⟨SSet.const x, stdSimplex.isTerminalObj₀.hom_ext _ _,
    isColimitDiagram_const_of_isWeaklyContractible hK.isWeaklyContractible x⟩

private theorem pointSmallCompact (x : (Δ[0] : SSet.{1}) ⟶ Point) :
    IsKappaCompactObject.{1, 2, 0} Cardinal.aleph0 (SSet.yonedaEquiv x) := by
  apply (isKappaCompactObject_iff_corepresentingSpaces pointSmallColimits x).2
  intro K _ hK c _
  let F := SSet.uliftFunctor.{2, 1}
  let hT : IsTerminal (F.obj Point) := SSet.stdSimplex.isTerminalObj₀.ofIso (uliftStdIso.{1, 2} ⦋0⦌).symm
  let y : (F.obj Point) _⦋0⦌ :=
    SSet.yonedaEquiv ((uliftStdIso.{1, 2} ⦋0⦌).inv ≫ F.map x)
  let L := F.obj K
  have h : liftCorepresentingCone c = (SSet.const y : simplicialJoin L (Δ[0] : SSet.{2}) ⟶ F.obj Point) :=
    hT.hom_ext _ _
  change IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x :
    simplicialJoin L (Δ[0] : SSet.{2}) ⟶ spaces.{1})
  rw [h, SSet.const_comp]
  exact isColimitDiagram_const_of_isWeaklyContractible
    ((isWeaklyContractible_ulift_iff K).2 hK.isWeaklyContractible) _

-- Here the relative existence and vertex hypotheses are proved at the
-- concrete bounds: ambient simplicial universe 1, cardinal universe 2,
-- and shape universe 0.
example :
    IsKappaCompactObject.{1, 2, 0} Cardinal.aleph0
      (SSet.yonedaEquiv (functionSpaceDiagramPoint
        (stdSimplex.isTerminalObj₀.from Edge : Edge ⟶ Point))) :=
  isSmallKappaCompact_diagramPoint_of_vertexwise pointSmallColimits
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance)
    (stdSimplex.isTerminalObj₀.from Edge) (fun x ↦ by
      simpa only [Equiv.apply_symm_apply] using
        pointSmallCompact (SSet.yonedaEquiv.symm
          ((stdSimplex.isTerminalObj₀.from Edge).app (op ⦋0⦌) x)))

end

end CompactDiagramObjectsRelativeExamples
