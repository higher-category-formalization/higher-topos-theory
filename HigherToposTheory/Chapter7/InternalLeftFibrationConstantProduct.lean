module

public import HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
public import HigherToposTheory.Chapter5.DiagonalCofinal
public import HigherToposTheory.Chapter7.ToposSpaceTensoring
import all HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
import HigherToposTheory.Chapter7.ProductLeftExactInverse
import HigherToposTheory.Chapter6.NToposGiraudAxioms
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.StandardSimplexVertexRestriction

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

namespace ConstantProductFamily

variable {I : ((ihom K).obj C) _⦋0⦌} (P : ConstantProductFamily I)

private abbrev square (x : C _⦋0⦌) : Square ⟶ (ihom K).obj C :=
  uncurry (IntervalCorrespondence.intervalEdge x ≫ P.squares)

private theorem arrowFace {Y : SSet.{u}} (a : Interval ⟶ (ihom Interval).obj Y) (j : Fin 2) :
    lift (𝟙 Interval) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ uncurry a =
      arrowVertexEquiv Y (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
  have h := NToposGiraud.arrowVertexEquiv_comp_curry
    (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Interval) (uncurry a)
  rw [curry_uncurry, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.comp_const] at h
  exact h.symm

private theorem intervalEdge_vertex (x : C _⦋0⦌) (j : Fin 2) :
    (IntervalCorrespondence.intervalEdge x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      (x, stdSimplex.obj₀Equiv.symm j) := by
  change (C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x, stdSimplex.obj₀Equiv.symm j) = _
  rw [SimplexCategory.const_eq_id, op_id, C.map_id]
  rfl

private theorem square_left (x : C _⦋0⦌) :
    SSet.ι₀ ≫ P.square x =
      arrowVertexEquiv ((ihom K).obj C) ((overcategoryArrow (SSet.const I)).app (op ⦋0⦌)
        (P.toSlice.app (op ⦋0⦌) x)) := by
  change lift (𝟙 Interval) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ P.square x = _
  rw [square, arrowFace]
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) x) P.left
  change P.squares.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 0) =
    (overcategoryArrow (SSet.const I)).app (op ⦋0⦌) (P.toSlice.app (op ⦋0⦌) x) at h
  rw [NatTrans.comp_app_apply, intervalEdge_vertex, h]

private theorem square_right (x : C _⦋0⦌) :
    ∃ r : Interval ⟶ C, SSet.ι₁ ≫ P.square x = r ≫ functorDiagonal K C := by
  obtain ⟨a, ha⟩ := P.right
  refine ⟨arrowVertexEquiv C (a.app (op ⦋0⦌) x), ?_⟩
  change lift (𝟙 Interval) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ P.square x = _
  rw [square, arrowFace]
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) x) ha
  change P.squares.app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 1) =
    ((ihom Interval).map (functorDiagonal K C)).app (op ⦋0⦌) (a.app (op ⦋0⦌) x) at h
  rw [NatTrans.comp_app_apply, intervalEdge_vertex, h, LocalMorphismClasses.arrowVertexEquiv_postcomp]

private def comparisonCube (x : C _⦋0⦌) (e : Interval ⟶ K) : Square ⊗ Interval ⟶ C :=
  lift (snd _ _ ≫ e) (fst _ _) ≫ uncurry (P.square x)

private theorem comparisonCube_at (x : C _⦋0⦌) (e : Interval ⟶ K) (j : Fin 2) :
    lift (𝟙 Square) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ P.comparisonCube x e =
      P.square x ≫ evalAtVertex (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) C := by
  rw [comparisonCube, comp_evalAtVertex, ← Category.assoc]
  congr 1
  simp only [comp_lift, lift_fst, lift_snd_assoc, SSet.const_comp]

private theorem comparisonCube_side (x : C _⦋0⦌) (e : Interval ⟶ K) (j : Interval ⟶ Square) :
    (j ⊗ₘ 𝟙 Interval) ≫ P.comparisonCube x e =
      (β_ Interval Interval).hom ≫ (e ▷ Interval) ≫ uncurry (j ≫ P.square x) := by
  rw [comparisonCube, uncurry_natural_left]
  simp only [← Category.assoc]
  congr 1

private theorem isPullbackSquare_eval [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (x : C _⦋0⦌) (k : K _⦋0⦌) :
    IsPullbackSquare (P.square x ≫ evalAtVertex k C) := by
  let q := horn22LeftConeIsoSquare.hom ≫ P.square x
  change IsLimitDiagram (horn22LeftConeIsoSquare.hom ≫ P.square x ≫ evalAtVertex k C)
  rw [← Category.assoc]
  exact (isLimitDiagram_functor_iff q (fun a ↦ by
    obtain ⟨v, hv⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC)
      (Λ[2, 2] : SSet.{u}) ((simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex a C)
    exact ⟨_, (simplicialOvercategoryVertexEquiv _ v).property,
      (isInfinityLimit_iff_isLimitDiagram _ _).1 hv⟩)).1 (P.isPullback x) k

/-- Every comparison square of the actual slice family is a pullback. -/
theorem isPullbackSquare_comparison [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (x : C _⦋0⦌) (e : Interval ⟶ K) :
    IsPullbackSquare (comparisonSquare I (P.toSlice.app (op ⦋0⦌) x) e) := by
  let Q := P.comparisonCube x e
  have h₀ : IsPullbackSquare (SSet.ι₀ ≫ Q) := by
    change IsPullbackSquare (lift (𝟙 Square) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      P.comparisonCube x e)
    rw [comparisonCube_at]
    exact P.isPullbackSquare_eval hC x _
  have h₁ : IsPullbackSquare (SSet.ι₁ ≫ Q) := by
    change IsPullbackSquare (lift (𝟙 Square) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      P.comparisonCube x e)
    rw [comparisonCube_at]
    exact P.isPullbackSquare_eval hC x _
  have hb : IsPullbackSquare ((SSet.ι₁ ⊗ₘ 𝟙 Interval) ≫ Q) := by
    obtain ⟨r, hr⟩ := P.square_right x
    dsimp only [Q]
    rw [comparisonCube_side, hr, uncurry_natural_left, uncurry_functorDiagonal,
      whiskerLeft_snd, whiskerRight_snd_assoc, braiding_hom_snd_assoc]
    apply isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint
    · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
    · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
      exact isEquivalenceEdge_const _
  have h := UniversalToposSheafMorphisms.isPullbackSquare_cube_top_of_faces Q h₀ h₁ hb
  dsimp only [Q] at h
  rw [comparisonCube_side, P.square_left, ← isPullbackSquare_swap, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp] at h
  exact h

/-- The constant-product family lands in the full subcategory defined by any selected edges. -/
def toDiagrams [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {ι : Type w} (edges : ι → (Interval ⟶ K)) : C ⟶ (diagrams edges I : SSet.{u}) :=
  Subcomplex.lift P.toSlice (range_le_diagrams_of_vertices edges I P.toSlice fun x ↦
    hasPullbackComparisons_of_isPullbackSquare edges I _ fun n ↦
      P.isPullbackSquare_comparison hC x (edges n))

/-- Its underlying slice family is exactly the chosen coherent family. -/
theorem toDiagrams_ι [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {ι : Type w} (edges : ι → (Interval ⟶ K)) :
    P.toDiagrams hC edges ≫ (diagrams edges I).ι = P.toSlice :=
  Subcomplex.lift_ι _ _

private theorem square_corner (x : C _⦋0⦌) (i j : Fin 2) :
    (P.square x).app (op ⦋0⦌) (squareShapeVertex i j) =
      (P.squares ≫ arrowEndpoint ((ihom K).obj C) i).app (op ⦋0⦌)
        (x, stdSimplex.obj₀Equiv.symm j) := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
    (comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (IntervalCorrespondence.intervalEdge x ≫ P.squares))
  change _ =
    ((IntervalCorrespondence.intervalEdge (stdSimplex.obj₀Equiv.symm i) ≫ P.square x).app
      (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) at h
  change ((IntervalCorrespondence.intervalEdge x ≫ P.squares) ≫
    arrowEndpoint ((ihom K).obj C) i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = _ at h
  simp only [NatTrans.comp_app_apply, intervalEdge_vertex] at h ⊢
  exact h.symm

private theorem constant_value (x : C _⦋0⦌) (k : K _⦋0⦌) :
    (evalAtVertex k C).app (op ⦋0⦌) ((functorDiagonal K C).app (op ⦋0⦌) x) = x := by
  have h : functorDiagonal K C ≫ evalAtVertex k C = 𝟙 _ := by
    rw [comp_evalAtVertex, uncurry_functorDiagonal, lift_snd]
  exact congrArg (fun f ↦ f.app (op ⦋0⦌) x) h

/-- The actual degreewise pullback square, with the constant value in the first product foot
and the value of the base diagram in the second. -/
def degreeSquare (x : C _⦋0⦌) (k : K _⦋0⦌) : Square ⟶ C :=
  (β_ Interval Interval).hom ≫ P.square x ≫ evalAtVertex k C

/-- The binary cone of the actual pullback square at a vertex of the diagram shape. -/
def degreeProduct (x : C _⦋0⦌) (k : K _⦋0⦌) :
    simplicialLeftCone binaryProductShape.{u} ⟶ C :=
  productSpanShape ≫ P.degreeSquare x k

/-- The degreewise cone is a limit cone on its two actual values. -/
theorem isLimitDiagram_degreeProduct [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (x : C _⦋0⦌) (k : K _⦋0⦌) : IsLimitDiagram (P.degreeProduct x k) := by
  have ht : (P.square x).app (op ⦋0⦌) (squareShapeVertex 1 1) = constFunctorVertex K P.terminal := by
    obtain ⟨a, ha, ht⟩ := P.bottom
    rw [P.square_corner, ha]
    exact ht
  have hfin : IsFinal C ((P.degreeSquare x k).app (op ⦋0⦌) (squareShapeVertex 1 1)) := by
    change IsFinal C ((evalAtVertex k C).app (op ⦋0⦌)
      ((P.square x).app (op ⦋0⦌) (squareShapeVertex 1 1)))
    rw [ht, ← constantDiagram_vertex, constant_value]
    exact P.isFinal
  rw [degreeProduct, productSpanShape_comp]
  exact (isPullbackSquare_iff_isLimitDiagram_productSpan_of_isFinal _ hfin).1
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_eval hC x k))

/-- The cone point is the actual source diagram of the slice family, evaluated at the degree. -/
theorem degreeProduct_apex (x : C _⦋0⦌) (k : K _⦋0⦌) :
    (P.degreeProduct x k).app (op ⦋0⦌) (simplicialLeftConeVertex binaryProductShape) =
      (simplicialOvercategoryProjection (SSet.const I) ≫ evalAtVertex k C).app
        (op ⦋0⦌) (P.toSlice.app (op ⦋0⦌) x) := by
  rw [degreeProduct, NatTrans.comp_app_apply, productSpanShape_app_vertex]
  change (evalAtVertex k C).app (op ⦋0⦌) ((P.square x).app (op ⦋0⦌) (squareShapeVertex 0 0)) = _
  rw [P.square_corner]
  have h := congrArg (fun f ↦ (f ≫ arrowEndpoint ((ihom K).obj C) 0).app (op ⦋0⦌) x) P.left
  change (P.squares ≫ arrowEndpoint ((ihom K).obj C) 0).app (op ⦋0⦌)
      (x, stdSimplex.obj₀Equiv.symm 0) = _ at h
  rw [Category.assoc, overcategoryArrow_source] at h
  rw [h]
  rfl

/-- The first product foot is the original parameter. -/
theorem degreeProduct_first (x : C _⦋0⦌) (k : K _⦋0⦌) :
    (P.degreeProduct x k).app (op ⦋0⦌) (binaryProductFoot false) = x := by
  rw [degreeProduct, NatTrans.comp_app_apply, productSpanShape_app_foot]
  change (evalAtVertex k C).app (op ⦋0⦌) ((P.square x).app (op ⦋0⦌) (squareShapeVertex 0 1)) = _
  rw [P.square_corner]
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) x) P.topRight
  change (P.squares ≫ arrowEndpoint ((ihom K).obj C) 0).app (op ⦋0⦌)
      (x, stdSimplex.obj₀Equiv.symm 1) = _ at h
  rw [h, constant_value]

/-- The second product foot is the value of the original base diagram. -/
theorem degreeProduct_second (x : C _⦋0⦌) (k : K _⦋0⦌) :
    (P.degreeProduct x k).app (op ⦋0⦌) (binaryProductFoot true) =
      (evalAtVertex k C).app (op ⦋0⦌) I := by
  rw [degreeProduct, NatTrans.comp_app_apply, productSpanShape_app_foot]
  change (evalAtVertex k C).app (op ⦋0⦌) ((P.square x).app (op ⦋0⦌) (squareShapeVertex 1 0)) = _
  rw [P.square_corner]
  have h := congrArg (fun f ↦ (f ≫ arrowEndpoint ((ihom K).obj C) 1).app (op ⦋0⦌) x) P.left
  change (P.squares ≫ arrowEndpoint ((ihom K).obj C) 1).app (op ⦋0⦌)
      (x, stdSimplex.obj₀Equiv.symm 0) = _ at h
  rw [Category.assoc, overcategoryArrow_comp_target, SSet.comp_const] at h
  rw [h]
  change (evalAtVertex k C).app (op ⦋0⦌) ((SSet.const I : C ⟶ (ihom K).obj C).app (op ⦋0⦌) x) = _
  change (evalAtVertex k C).app (op ⦋0⦌)
    (((ihom K).obj C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op I) = _
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

private theorem squareEdge_ext {f g : Interval ⟶ Square}
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ g)
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ f = stdSimplex.δ (0 : Fin 2) ≫ g) : f = g := by
  have h (v : Interval _⦋0⦌) : f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
      have h := congrArg SSet.yonedaEquiv h₀
      simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
    · change f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
      have h := congrArg SSet.yonedaEquiv h₁
      simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using h
  apply CartesianMonoidalCategory.hom_ext <;> apply stdSimplex_hom_ext_on_vertices <;>
    intro v <;> rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, h]

open ToposSpaceTensoring (leftProjectionConeEdge rightProjectionConeEdge
  δ_one_comp_leftProjectionConeEdge δ_zero_comp_leftProjectionConeEdge
  δ_one_comp_rightProjectionConeEdge δ_zero_comp_rightProjectionConeEdge)

private theorem productSpanShape_leftEdge :
    leftProjectionConeEdge.{u} ≫ productSpanShape = SSet.ι₀ := by
  apply squareEdge_ext
  · rw [← Category.assoc, δ_one_comp_leftProjectionConeEdge, productSpanShape_point,
      stdSimplex.δ_one_eq_const, SSet.const_comp]
    rfl
  · rw [← Category.assoc, δ_zero_comp_leftProjectionConeEdge, Category.assoc]
    rw (config := { transparency := .default }) [productSpanShape_inl,
      stdSimplex.δ_zero_eq_const, SSet.const_comp]
    rfl

private theorem productSpanShape_rightEdge :
    rightProjectionConeEdge.{u} ≫ productSpanShape = leftCylinderEndpoint 0 Interval := by
  apply squareEdge_ext
  · rw [← Category.assoc, δ_one_comp_rightProjectionConeEdge, productSpanShape_point,
      stdSimplex.δ_one_eq_const, SSet.const_comp, leftCylinderEndpoint]
    rfl
  · rw [← Category.assoc, δ_zero_comp_rightProjectionConeEdge, Category.assoc]
    rw (config := { transparency := .default }) [productSpanShape_inr,
      stdSimplex.δ_zero_eq_const, SSet.const_comp, leftCylinderEndpoint]
    rfl

/-- The first leg of the binary product cone is the actual projection to the parameter diagram. -/
theorem degreeProduct_firstProjection (x : C _⦋0⦌) (k : K _⦋0⦌) :
    leftProjectionConeEdge ≫ P.degreeProduct x k =
      leftCylinderEndpoint 0 Interval ≫ uncurry (IntervalCorrespondence.intervalEdge x ≫ P.squares) ≫
        evalAtVertex k C := by
  rw [degreeProduct, ← Category.assoc, productSpanShape_leftEdge, degreeSquare,
    ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]

/-- The second leg of the binary product cone is the original slice arrow, evaluated at the
degree. -/
theorem degreeProduct_secondProjection (x : C _⦋0⦌) (k : K _⦋0⦌) :
    rightProjectionConeEdge ≫ P.degreeProduct x k =
      arrowVertexEquiv ((ihom K).obj C) ((overcategoryArrow (SSet.const I)).app (op ⦋0⦌)
        (P.toSlice.app (op ⦋0⦌) x)) ≫ evalAtVertex k C := by
  have h : leftCylinderEndpoint 0 Interval ≫ (β_ Interval Interval).hom = SSet.ι₀ := by
    rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
  rw [degreeProduct, ← Category.assoc, productSpanShape_rightEdge, degreeSquare,
    ← Category.assoc, ← Category.assoc, h, P.square_left]

/-- A left exact change of coefficients preserves the degree product with both projections. -/
theorem isLimitDiagram_degreeProduct_comp {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {R : C ⟶ D} (hR : IsLeftExact R)
    (x : C _⦋0⦌) (k : K _⦋0⦌) : IsLimitDiagram (P.degreeProduct x k ≫ R) :=
  hR.isLimitDiagram_postcomp (K := binaryProductShape) inferInstance
    (P.isLimitDiagram_degreeProduct hC x k)

private theorem evaluated_coefficientMap {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {R : C ⟶ D} (hR : IsLeftExact R)
    {ι : Type w} (edges : ι → (Interval ⟶ K)) (k : K _⦋0⦌) :
    (P.toDiagrams hC edges ≫ map hR edges I) ≫ (diagrams edges (imageDiagram R I)).ι ≫
        simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D =
      P.toSlice ≫ simplicialOvercategoryProjection (SSet.const I) ≫ evalAtVertex k C ≫ R := by
  rw [Category.assoc, ← Category.assoc (map hR edges I), map_ι,
    ← Category.assoc, ← Category.assoc (P.toDiagrams hC edges), P.toDiagrams_ι]
  simp only [Category.assoc, pointSliceMap_projection_assoc, ihom_map_comp_evalAtVertex]

/-- After left exact coefficient change, the actual degree values of the diagonal are the
products of the images of the two specified factors. -/
theorem degreeProduct_coefficientImage {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {R : C ⟶ D} (hR : IsLeftExact R)
    {ι : Type w} (edges : ι → (Interval ⟶ K)) (x : C _⦋0⦌) (k : K _⦋0⦌) :
    ∃ q : simplicialLeftCone binaryProductShape.{u} ⟶ D, IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex binaryProductShape) =
        (simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D).app
          (op ⦋0⦌) (((P.toDiagrams hC edges ≫ map hR edges I).app (op ⦋0⦌) x).val) ∧
      q.app (op ⦋0⦌) (binaryProductFoot false) = R.app (op ⦋0⦌) x ∧
      q.app (op ⦋0⦌) (binaryProductFoot true) = (evalAtVertex k C ≫ R).app (op ⦋0⦌) I := by
  refine ⟨P.degreeProduct x k ≫ R, P.isLimitDiagram_degreeProduct_comp hC hR x k, ?_, ?_, ?_⟩
  · have h := congrArg (fun f ↦ f.app (op ⦋0⦌) x) (P.evaluated_coefficientMap hC hR edges k)
    rw [NatTrans.comp_app_apply, P.degreeProduct_apex]
    exact h.symm
  · rw [NatTrans.comp_app_apply, P.degreeProduct_first]
  · rw [NatTrans.comp_app_apply, P.degreeProduct_second]
    rfl

/-- The actual coefficient image has pointwise values in the essential image, with witnesses
given by the original degree products. -/
theorem mem_essImage_degreeProduct_coefficientImage {D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    {R : C ⟶ D} (hR : IsLeftExact R) {ι : Type w} (edges : ι → (Interval ⟶ K))
    (x : C _⦋0⦌) (k : K _⦋0⦌) :
    (mapHomotopyCategory R).essImage (HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D).app
        (op ⦋0⦌) (((P.toDiagrams hC edges ≫ map hR edges I).app (op ⦋0⦌) x).val))) := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) x) (P.evaluated_coefficientMap hC hR edges k)
  refine ⟨HomotopyCategory.mk
    ((P.degreeProduct x k).app (op ⦋0⦌) (simplicialLeftConeVertex binaryProductShape)), ⟨?_⟩⟩
  rw [P.degreeProduct_apex]
  exact eqToIso (congrArg HomotopyCategory.mk h.symm)

end ConstantProductFamily

/-- The selected coherent constant-product family over the actual base diagram. -/
def constantProductFamily [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom K).obj C) _⦋0⦌) : ConstantProductFamily I :=
  Classical.choice (nonempty_constantProductFamily hC I)

/-- The native constant-product diagonal. It sends a coefficient to its constant product with
the given simplicial object, over that same simplicial object. -/
@[expose] def constantProductDiagonal [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom (simplexCategoryNerve.{u}).op).obj C) _⦋0⦌) :
    C ⟶ (overSimplicialObject I : SSet.{u}) :=
  (constantProductFamily hC I).toDiagrams hC initialVertex

/-- The diagonal uses the original coherent slice family on every simplex. -/
theorem constantProductDiagonal_ι [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom (simplexCategoryNerve.{u}).op).obj C) _⦋0⦌) :
    constantProductDiagonal hC I ≫ (overSimplicialObject I).ι =
      (constantProductFamily hC I).toSlice :=
  (constantProductFamily hC I).toDiagrams_ι hC initialVertex

/-- The constant-product diagonal is the restriction of the chosen family at the
initial-vertex maps. -/
theorem constantProductDiagonal_eq_toDiagrams [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom (simplexCategoryNerve.{u}).op).obj C) _⦋0⦌) :
    constantProductDiagonal hC I = (constantProductFamily hC I).toDiagrams hC initialVertex :=
  rfl


end

end HigherToposTheory.InternalLeftFibration
