module

public import HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
public import HigherToposTheory.Chapter5.DiagonalCofinal
public import HigherToposTheory.Chapter5.SiftedColimitProducts
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.FinalObjects

/-!
# The constant-product family of internal left fibrations

Pulling the constant diagrams back from the constant terminal diagram along the given diagram
retains the two projections in one coherent family.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.InternalLeftFibration

noncomputable section

variable {K C : SSet.{u}}

local notation "Interval" => (Δ[1] : SSet)
local notation "Square" => (Interval ⊗ Interval)

private theorem constantDiagram_vertex (x : C _⦋0⦌) :
    (functorDiagonal K C).app (op ⦋0⦌) x = constFunctorVertex K x := by
  rw [← (functorSimplicialSetVertexEquiv K C).symm_apply_apply
    ((functorDiagonal K C).app (op ⦋0⦌) x), functorSimplicialSetVertexEquiv_functorDiagonal]
  rfl

/-- A constant-product family in the actual slice. The coherent family of squares displays the
two projections as pullbacks over a constant terminal diagram. -/
structure ConstantProductFamily (I : ((ihom K).obj C) _⦋0⦌) where
  /-- The family of objects over the given diagram. -/
  toSlice : C ⟶ DiagramSlice I
  /-- The pullback squares, uncurried in the slice-arrow direction. -/
  squares : C ⊗ Interval ⟶ (ihom Interval).obj ((ihom K).obj C)
  /-- Their left side is the actual slice structure map. -/
  left : SSet.ι₀ ≫ squares = toSlice ≫ overcategoryArrow (SSet.const I)
  /-- Their top right corner is the constant diagram on the parameter. -/
  topRight : SSet.ι₁ ≫ squares ≫ arrowEndpoint ((ihom K).obj C) 0 = functorDiagonal K C
  /-- The common final value in the coefficient category. -/
  terminal : C _⦋0⦌
  /-- The common value is final. -/
  isFinal : IsFinal C terminal
  /-- The right face is a family of constant arrows in the diagram direction. -/
  right : ∃ a : C ⟶ (ihom Interval).obj C,
    SSet.ι₁ ≫ squares = a ≫ (ihom Interval).map (functorDiagonal K C)
  /-- The bottom face is fixed in the parameter. -/
  bottom : ∃ a : Interval ⟶ (ihom K).obj C,
    squares ≫ arrowEndpoint ((ihom K).obj C) 1 = snd C Interval ≫ a ∧
      a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = constFunctorVertex K terminal
  /-- Each square is a pullback in the diagram category. -/
  isPullback (x : C _⦋0⦌) :
    IsPullbackSquare (uncurry (IntervalCorrespondence.intervalEdge x ≫ squares))

/-- A family is obtained by reindexing the constant diagrams, equipped with their actual
arrows to a fixed final value, along the map from the given diagram to the constant final diagram. -/
theorem nonempty_constantProductFamily [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom K).obj C) _⦋0⦌) : Nonempty (ConstantProductFamily I) := by
  let F := (ihom K).obj C
  let d := functorDiagonal K C
  let : F.Quasicategory := functorSimplicialSet_quasicategory K C
  obtain ⟨t, ht⟩ := exists_isFinal_of_admitsFiniteColimits_op hC
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht)
  let T := d.app (op ⦋0⦌) t
  have hT : IsFinal F T := by
    change IsFinal _ ((functorDiagonal K C).app (op ⦋0⦌) t)
    rw [constantDiagram_vertex]
    exact isFinal_constFunctor K ht
  obtain ⟨hTf⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hT).isTerminal_homotopyCategory
  obtain ⟨a, -⟩ := exists_edge_of_homotopyCategory_hom (hTf.from (HomotopyCategory.mk I))
  change Edge I T at a
  have hF : IsCartesianFibration (arrowEndpoint F 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun j ↦
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
        (FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom K C hC)) _ j
  obtain ⟨P⟩ := nonempty_slicePullback hF a
  let s' := s ≫ pointSliceMap d t
  let Q := (s' ▷ Interval) ≫ P.square
  have hRight : SSet.ι₁ ≫ Q = s' ≫ overcategoryArrow (SSet.const T) := by
    dsimp only [Q]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, P.square_one]
  refine ⟨⟨s' ≫ P.functor, Q, ?_, ?_, t, ht, ?_, ?_, ?_⟩⟩
  · dsimp only [Q]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, P.square_zero]
    simp only [Category.assoc]
    rfl
  · rw [← Category.assoc, hRight, Category.assoc, overcategoryArrow_source,
      Category.assoc, pointSliceMap_projection, ← Category.assoc s, hs, Category.id_comp]
  · refine ⟨s ≫ overcategoryArrow (SSet.const t), ?_⟩
    have h := overcategoryArrow_comp_ihom_map d t (w := T) rfl
    rw [sliceMapOfEq_rfl] at h
    rw [hRight, Category.assoc, ← h, ← Category.assoc]
  · refine ⟨SSet.yonedaEquiv.symm a.edge, ?_, ?_⟩
    · dsimp only [Q]
      rw [Category.assoc, P.square_target, whiskerRight_snd_assoc]
    · have h := a.δ_zero_yonedaEquiv_symm
      have h' := congrArg (SSet.yonedaEquiv : ((Δ[0] : SSet.{u}) ⟶ F) ≃ F _⦋0⦌) h
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm a.edge) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm T) at h'
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply] at h'
      exact h'.trans (constantDiagram_vertex t)
  · intro x
    have h : IntervalCorrespondence.intervalEdge x ≫ (s' ▷ Interval) =
        IntervalCorrespondence.intervalEdge (s'.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    dsimp only [Q]
    rw [← Category.assoc, h, ← isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact P.isCartesianEdge_square _

end

end HigherToposTheory.InternalLeftFibration
