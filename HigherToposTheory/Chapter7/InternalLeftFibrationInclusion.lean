module

public import HigherToposTheory.Chapter6.HomotopyGroupMaps
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter6.CanonicalTopologies
import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LocalMorphismClasses.Core
import HigherToposTheory.Chapter6.SliceEssentialImageReduction
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.NToposGiraudAxioms
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.ConnectivityLocalization
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SquareShapeCharts
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Coefficient change for internal left fibrations

An object of the slice over a diagram determines a square on each edge of the diagram shape.
For a simplicial object, the comparisons along the initial-vertex maps are the squares defining
its internal left fibrations. Postcomposition with a fully faithful left exact map preserves
and reflects these exact squares and restricts to a fully faithful functor on the corresponding
full subcategories of the two slices. Pullback comparison conditions are stable under finite
limits in the actual slice. The proof forms the comparison squares as a functor and applies
commutation of finite limits to its image of the slice pullbacks.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory
namespace InternalLeftFibration

noncomputable section

variable {K C D : SSet.{u}}

/-- The slice of the diagram quasicategory at the specified base diagram. -/
abbrev DiagramSlice (I : ((ihom K).obj C) _⦋0⦌) : SSet.{u} :=
  simplicialOvercategory (SSet.const I : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj C)

/-- Restrict the natural transformation underlying a slice object to an edge of its shape. -/
def comparisonSquare (I : ((ihom K).obj C) _⦋0⦌) (a : (DiagramSlice I) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ K) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
  (e ▷ (Δ[1] : SSet.{u})) ≫
    uncurry (arrowVertexEquiv ((ihom K).obj C)
      ((overcategoryArrow (SSet.const I)).app (op ⦋0⦌) a))

/-- The comparison square is the literal image square under postcomposition. -/
theorem comparisonSquare_pointSliceMap (R : C ⟶ D) (I : ((ihom K).obj C) _⦋0⦌)
    (a : (DiagramSlice I) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    comparisonSquare (((ihom K).map R).app (op ⦋0⦌) I)
      ((pointSliceMap ((ihom K).map R) I).app (op ⦋0⦌) a) e =
      comparisonSquare I a e ≫ R := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌) a)
    (overcategoryArrow_comp_ihom_map ((ihom K).map R) I rfl)
  rw [sliceMapOfEq_rfl] at h
  simp only [NatTrans.comp_app_apply] at h
  change (((ihom (Δ[1] : SSet.{u})).map ((ihom K).map R)).app (op ⦋0⦌)
      ((overcategoryArrow (SSet.const I)).app (op ⦋0⦌) a)) =
    (overcategoryArrow (SSet.const (((ihom K).map R).app (op ⦋0⦌) I))).app (op ⦋0⦌)
      ((pointSliceMap ((ihom K).map R) I).app (op ⦋0⦌) a) at h
  unfold comparisonSquare
  rw [← h, LocalMorphismClasses.arrowVertexEquiv_postcomp, uncurry_natural_right, Category.assoc]

/-- Over the identity of the base diagram the comparison is constant in the direction of the
slice arrow, with the original moving edge in the diagram direction. -/
theorem comparisonSquare_identity (I : ((ihom K).obj C) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ K) :
    comparisonSquare I (overcategoryVertex (Edge.id I)) e =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ e ≫ (SSet.functionSpaceVertexEquiv K C).symm I := by
  have h := arrowVertexEdge_overcategoryArrow (overcategoryVertex (Edge.id I))
  rw [overVertexEdgeStruct_overcategoryVertex, arrowVertexEdge_edge_eq] at h
  have ha := congrArg SSet.yonedaEquiv.symm h
  rw [Equiv.symm_apply_apply, yonedaEquiv_symm_id_edge] at ha
  unfold comparisonSquare
  let g := (SSet.functionSpaceVertexEquiv K C).symm I
  have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫
      functionSpaceDiagramPoint g = SSet.const I := by
    rw [SSet.const_comp,
      show stdSimplex.obj₀Equiv.symm 0 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) from
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _),
      ← SSet.yonedaEquiv_comp, Category.id_comp]
    simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, g]
  rw [ha, ← hconst, uncurry_functionSpaceDiagramPoint, whiskerRight_fst_assoc]

/-- The comparison squares of the identity diagram are pullbacks, for every selected edge. -/
theorem isPullbackSquare_comparisonSquare_identity [C.Quasicategory]
    (I : ((ihom K).obj C) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    IsPullbackSquare (comparisonSquare I (overcategoryVertex (Edge.id I)) e) := by
  rw [comparisonSquare_identity]
  apply isPullbackSquare_of_isEquivalenceEdge_leftCylinderEndpoint
  · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
    exact isEquivalenceEdge_const _
  · rw [← Category.assoc, leftCylinderEndpoint, lift_fst, SSet.const_comp]
    exact isEquivalenceEdge_const _

/-- The initial-vertex condition for the selected comparison edges of the shape. -/
def HasPullbackComparisons {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (a : (DiagramSlice I) _⦋0⦌) : Prop :=
  ∀ n, IsPullbackSquare (comparisonSquare I a (edges n))

/-- Pullback squares on the selected edges give the comparison condition at a slice vertex. -/
theorem hasPullbackComparisons_of_isPullbackSquare {ι : Type w}
    (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌)
    (a : (DiagramSlice I) _⦋0⦌) (h : ∀ n, IsPullbackSquare (comparisonSquare I a (edges n))) :
    HasPullbackComparisons edges I a :=
  h

/-- A fully faithful left exact map detects the initial-vertex pullback condition. -/
theorem hasPullbackComparisons_pointSliceMap_iff [C.Quasicategory] [D.Quasicategory]
    {R : C ⟶ D} (hR : IsLeftExact R) (hff : SimplicialMap.IsFullyFaithful R)
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌)
    (a : (DiagramSlice I) _⦋0⦌) :
    HasPullbackComparisons edges (((ihom K).map R).app (op ⦋0⦌) I)
      ((pointSliceMap ((ihom K).map R) I).app (op ⦋0⦌) a) ↔
      HasPullbackComparisons edges I a := by
  constructor
  · intro h n
    apply isPullbackSquare_of_fullyFaithful hff
    exact comparisonSquare_pointSliceMap R I a (edges n) ▸ h n
  · intro h n
    rw [comparisonSquare_pointSliceMap]
    exact hR.isPullbackSquare_comp _ (h n)

/-- The full subcategory of the actual slice cut out by the comparison squares. -/
def diagrams {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) : (DiagramSlice I).Subcomplex :=
  fullSubcategory (DiagramSlice I) (fun a ↦
    HasPullbackComparisons edges I (HomotopyCategory.objEquiv a))

/-- A family in the diagram slice lands in `diagrams` when its vertices satisfy the
selected pullback comparisons. -/
theorem range_le_diagrams_of_vertices {A : SSet.{u}}
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (f : A ⟶ DiagramSlice I)
    (h : ∀ a : A _⦋0⦌, HasPullbackComparisons edges I (f.app (op ⦋0⦌) a)) :
    Subcomplex.range f ≤ diagrams edges I :=
  range_le_fullSubcategory_of_vertices _ f h

abbrev imageDiagram (R : C ⟶ D) (I : ((ihom K).obj C) _⦋0⦌) : ((ihom K).obj D) _⦋0⦌ :=
  ((ihom K).map R).app (op ⦋0⦌) I

/-- Postcomposition maps diagrams satisfying the pullback comparisons into the corresponding
subcategory of the slice over the actual image diagram. -/
def map [C.Quasicategory] [D.Quasicategory] {R : C ⟶ D} (hR : IsLeftExact R)
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌) :
    (diagrams edges I : SSet.{u}) ⟶ (diagrams edges (imageDiagram R I) : SSet.{u}) :=
  Subcomplex.lift ((diagrams edges I).ι ≫ pointSliceMap ((ihom K).map R) I) (by
    apply range_le_fullSubcategory_of_vertices
    intro a
    have ha : HasPullbackComparisons edges I a.val :=
      (mem_fullSubcategory_obj_zero _ _).1 a.property
    change HasPullbackComparisons edges (imageDiagram R I)
      ((pointSliceMap ((ihom K).map R) I).app (op ⦋0⦌) a.val)
    intro n
    rw [comparisonSquare_pointSliceMap]
    exact hR.isPullbackSquare_comp _ (ha n))

/-- The restricted map acts by the actual postcomposition on the ambient slices. -/
theorem map_ι [C.Quasicategory] [D.Quasicategory] {R : C ⟶ D} (hR : IsLeftExact R)
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌) :
    map hR edges I ≫ (diagrams edges (imageDiagram R I)).ι =
      (diagrams edges I).ι ≫ pointSliceMap ((ihom K).map R) I :=
  Subcomplex.lift_ι _ _

/-- The restriction to the full subcategories of diagrams is fully faithful. -/
theorem isFullyFaithful_map [C.Quasicategory] [D.Quasicategory] {R : C ⟶ D}
    (hR : IsLeftExact R) (hff : SimplicialMap.IsFullyFaithful R)
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (map hR edges I) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : (DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  let : (DiagramSlice (imageDiagram R I)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (diagrams edges I : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (diagrams edges (imageDiagram R I) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine SimplicialMap.IsFullyFaithful.of_comp (g := (diagrams edges (imageDiagram R I)).ι) ?_
    (isFullyFaithful_fullSubcategory_ι _)
  rw [map_ι]
  exact SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _)
    ((FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hff).isFullyFaithful_pointSliceMap I)

/-- The map from degree `n` to degree zero induced by selecting the initial vertex. -/
def initialVertex (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op :=
  let f : AsSmall.up.obj ⦋0⦌ ⟶ AsSmall.up.obj ⦋n⦌ :=
    AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let e : (simplexCategoryNerve.{u}).Edge (nerveVertex (AsSmall.up.obj ⦋0⦌))
      (nerveVertex (AsSmall.up.obj ⦋n⦌)) :=
    Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  SSet.yonedaEquiv.symm (opEdge e).edge

/-- Internal left fibrations over a simplicial object form this full subcategory of its slice. -/
abbrev overSimplicialObject (I : ((ihom (simplexCategoryNerve.{u}).op).obj C) _⦋0⦌) :
    (DiagramSlice I).Subcomplex :=
  diagrams initialVertex I

/-- The localization's fully faithful right adjoint embeds the internal left fibrations over `I`
into the left fibrations over its literal presheaf image. -/
theorem isFullyFaithful_map_overSimplicialObject [C.Quasicategory] [D.Quasicategory]
    {R : C ⟶ D} (hR : IsLeftExact R) (hff : SimplicialMap.IsFullyFaithful R)
    (I : ((ihom (simplexCategoryNerve.{u}).op).obj C) _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (map hR initialVertex I) :=
  isFullyFaithful_map hR hff initialVertex I

local notation "Square" => ((Δ[1] : SSet) ⊗ Δ[1])

private def comparisonSquareInput (I : ((ihom K).obj C) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    Square ⊗ DiagramSlice I ⟶ K ⊗ ((Δ[1] : SSet.{u}) ⊗ DiagramSlice I) :=
  lift (fst Square (DiagramSlice I) ≫ fst Δ[1] Δ[1] ≫ e)
    (lift (fst Square (DiagramSlice I) ≫ snd Δ[1] Δ[1]) (snd Square (DiagramSlice I)))

/-- The comparison squares along a fixed diagram edge form an actual functor on its slice. -/
def comparisonSquareFamily (I : ((ihom K).obj C) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K) :
    DiagramSlice I ⟶ (ihom Square).obj C :=
  curry (comparisonSquareInput I e ≫ uncurry (uncurry (overcategoryArrow (SSet.const I))))

private theorem vertex_curry {A B : SSet.{u}} (f : A ⊗ B ⟶ C) (v : B _⦋0⦌) :
    (SSet.functionSpaceVertexEquiv A C).symm ((curry f).app (op ⦋0⦌) v) =
      lift (𝟙 A) (SSet.const v) ≫ f := by
  have hv : SSet.yonedaEquiv (SSet.const v : (Δ[0] : SSet.{u}) ⟶ B) = v :=
    SSet.yonedaEquiv_const _
  apply (SSet.functionSpaceVertexEquiv A C).injective
  rw [Equiv.apply_symm_apply, ← hv, ← SSet.yonedaEquiv_comp,
    ← curry_natural_left, SSet.functionSpaceVertexEquiv, Equiv.trans_apply,
    Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id,
    curryHomEquiv'_apply, curry', ← curry_natural_left]
  rw [hv]
  congr 2

private theorem arrowVertexEquiv_app (I : ((ihom K).obj C) _⦋0⦌) (a : (DiagramSlice I) _⦋0⦌) :
    arrowVertexEquiv ((ihom K).obj C) ((overcategoryArrow (SSet.const I)).app (op ⦋0⦌) a) =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ uncurry (overcategoryArrow (SSet.const I)) := by
  have h := NToposGiraud.arrowVertexEquiv_comp_curry (SSet.const a : (Δ[0] : SSet.{u}) ⟶ DiagramSlice I)
    (uncurry (overcategoryArrow (SSet.const I)))
  simpa only [curry_uncurry, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.comp_const] using h

set_option backward.isDefEq.respectTransparency false in
/-- The family evaluates to the original comparison square at each slice object. -/
theorem comparisonSquareFamily_vertex (I : ((ihom K).obj C) _⦋0⦌) (a : (DiagramSlice I) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ K) :
    (SSet.functionSpaceVertexEquiv Square C).symm
      ((comparisonSquareFamily I e).app (op ⦋0⦌) a) = comparisonSquare I a e := by
  have hInput : lift (𝟙 Square) (SSet.const a) ≫ comparisonSquareInput I e =
      e ▷ (Δ[1] : SSet.{u}) ≫ K ◁ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) := by
    unfold comparisonSquareInput
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [Category.assoc]
      · simp [Category.assoc]
  let F := overcategoryArrow (SSet.const I)
  unfold comparisonSquareFamily comparisonSquare
  rw [vertex_curry, arrowVertexEquiv_app]
  change lift (𝟙 Square) (SSet.const a) ≫ comparisonSquareInput I e ≫ uncurry (uncurry F) =
    e ▷ (Δ[1] : SSet.{u}) ≫ uncurry (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a) ≫ uncurry F)
  rw [uncurry_natural_left (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const a)) (uncurry F),
    ← Category.assoc, ← Category.assoc, hInput]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at a corner of a comparison square first evaluates the actual slice arrow at
its specified endpoint and then evaluates the corresponding diagram. -/
theorem comparisonSquareFamily_evaluation (I : ((ihom K).obj C) _⦋0⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ K) (i j : Fin 2) :
    comparisonSquareFamily I e ≫ evalAtVertex (squareShapeVertex i j) C =
      overcategoryArrow (SSet.const I) ≫ arrowEndpoint ((ihom K).obj C) j ≫
        evalAtVertex (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) C := by
  let x := stdSimplex.obj₀Equiv.symm i
  let y := stdSimplex.obj₀Equiv.symm j
  let z := e.app (op ⦋0⦌) x
  let A := DiagramSlice I
  let F := overcategoryArrow (SSet.const I)
  have hEnd : F ≫ arrowEndpoint ((ihom K).obj C) j =
      lift (SSet.const y) (𝟙 A) ≫ uncurry F := comp_evalAtVertex _ _
  have hInput : lift (SSet.const (squareShapeVertex i j)) (𝟙 A) ≫ comparisonSquareInput I e =
      lift (SSet.const z) (lift (SSet.const y) (𝟙 A)) := by
    dsimp only [A, comparisonSquareInput]
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp, squareShapeVertex, z, x]
      rfl
    · apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp, squareShapeVertex, y]
        rfl
      · simp
  calc
    comparisonSquareFamily I e ≫ evalAtVertex (squareShapeVertex i j) C =
        lift (SSet.const z) (lift (SSet.const y) (𝟙 A)) ≫ uncurry (uncurry F) := by
      rw [comp_evalAtVertex, comparisonSquareFamily, uncurry_curry, ← Category.assoc, hInput]
    _ = lift (SSet.const z) (𝟙 A) ≫ (K ◁ lift (SSet.const y) (𝟙 A)) ≫ uncurry (uncurry F) := by
      rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
    _ = F ≫ arrowEndpoint ((ihom K).obj C) j ≫ evalAtVertex z C := by
      rw [← Category.assoc F, comp_evalAtVertex, hEnd,
        uncurry_natural_left (lift (SSet.const y) (𝟙 A)) (uncurry F)]

private theorem overcategoryArrow_comp_target (I : ((ihom K).obj C) _⦋0⦌) :
    overcategoryArrow (SSet.const I) ≫ arrowEndpoint ((ihom K).obj C) 1 = SSet.const I := by
  rw [overcategoryArrow, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

private theorem arrowTarget_cartesian [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) :
    IsCartesianFibration (arrowEndpoint C 1) := by
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦ ?_
  exact (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) _ d

/-- The comparison-square family preserves pullback squares in the actual slice. -/
theorem isPullbackSquare_comparisonSquareFamily [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom K).obj C) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K)
    (s : Square ⟶ DiagramSlice I) (hs : IsPullbackSquare s) :
    IsPullbackSquare (s ≫ comparisonSquareFamily I e) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  refine SliceClassification.isPullbackSquare_functor_of_pointwise fun v ↦ ?_
  obtain ⟨v, w⟩ := v
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  change IsPullbackSquare ((s ≫ comparisonSquareFamily I e) ≫
    evalAtVertex (squareShapeVertex i j) C)
  rw [Category.assoc, comparisonSquareFamily_evaluation]
  fin_cases j
  · change IsPullbackSquare (s ≫ overcategoryArrow (SSet.const I) ≫
      arrowEndpoint ((ihom K).obj C) 0 ≫ evalAtVertex _ C)
    rw [← Category.assoc (overcategoryArrow _) (arrowEndpoint _ 0),
      overcategoryArrow_source, ← Category.assoc]
    apply SliceClassification.isPullbackSquare_evaluation (arrowTarget_cartesian hC)
    exact ((isRightFibration_simplicialOvercategoryProjection (SSet.const I)).isPullbackSquare_comp_iff
      (arrowTarget_cartesian (FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom K C hC)) s).2 hs
  · change IsPullbackSquare (s ≫ overcategoryArrow (SSet.const I) ≫
      arrowEndpoint ((ihom K).obj C) 1 ≫ evalAtVertex _ C)
    rw [← Category.assoc (overcategoryArrow _) (arrowEndpoint _ 1),
      overcategoryArrow_comp_target, SSet.const_comp, SSet.comp_const]
    exact isPullbackSquare_of_isEquivalenceEdge_ι _
      (by rw [SSet.comp_const]; exact isEquivalenceEdge_const _)
      (by rw [SSet.comp_const]; exact isEquivalenceEdge_const _)

/-- A finite limit of pullback squares in the square functor category is a pullback square. -/
theorem isPullbackSquare_of_isLimitDiagram_squareFamily [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {A : SSet.{u}} [A.Finite]
    (q : simplicialLeftCone A ⟶ (ihom Square).obj C) (hq : IsLimitDiagram q)
    (ha : ∀ a : A _⦋0⦌, IsPullbackSquare ((SSet.functionSpaceVertexEquiv Square C).symm
      (q.app (op ⦋0⦌) (leftConeBaseVertex a)))) :
    IsPullbackSquare ((SSet.functionSpaceVertexEquiv Square C).symm
      (q.app (op ⦋0⦌) (simplicialLeftConeVertex A))) := by
  refine isLimitDiagram_comp_of_pointwise horn22LeftConeIsoSquare.hom q (fun x ↦ ?_) ha
  apply (isLimitDiagram_functor_iff q ?_).1 hq
  intro v
  obtain ⟨c, hc⟩ := (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) A
    ((simplicialLeftConeDiagram.app A ≫ q) ≫ evalAtVertex v C)
  exact ⟨(simplicialOvercategoryVertexEquiv _ c).val,
    (simplicialOvercategoryVertexEquiv _ c).property, (isInfinityLimit_iff_isLimitDiagram _ _).1 hc⟩

private theorem areHomotopic_of_functorVertexIso {A T : SSet.{u}} (F : T ⟶ (ihom A).obj C)
    {a b : T _⦋0⦌} (t : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    AreHomotopic ((SSet.functionSpaceVertexEquiv A C).symm (F.app (op ⦋0⦌) a))
      ((SSet.functionSpaceVertexEquiv A C).symm (F.app (op ⦋0⦌) b)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨(mapHomotopyCategory F).mapIso t⟩

private theorem comparisonSquare_areHomotopic_of_iso
    (I : ((ihom K).obj C) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K)
    {a b : (DiagramSlice I) _⦋0⦌} (t : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    AreHomotopic (comparisonSquare I a e) (comparisonSquare I b e) := by
  have h := areHomotopic_of_functorVertexIso (comparisonSquareFamily I e) t
  rw [comparisonSquareFamily_vertex, comparisonSquareFamily_vertex] at h
  exact h

private theorem comparisonSquare_isPullbackSquare_of_iso [C.Quasicategory]
    (I : ((ihom K).obj C) _⦋0⦌) (e : (Δ[1] : SSet.{u}) ⟶ K)
    {a b : (DiagramSlice I) _⦋0⦌} (t : HomotopyCategory.mk a ≅ HomotopyCategory.mk b)
    (ha : IsPullbackSquare (comparisonSquare I a e)) : IsPullbackSquare (comparisonSquare I b e) :=
  (isLimitDiagram_iff_of_areHomotopic
    ((comparisonSquare_areHomotopic_of_iso I e t).comp_left horn22LeftConeIsoSquare.hom)).1 ha

private theorem horn22_apex :
    horn22LeftConeIsoSquare.{u}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u})) =
      squareShapeVertex 0 0 := by
  have h := congrArg SSet.yonedaEquiv bookCospanApexInSquare.{u}
  rw [Equiv.apply_symm_apply] at h
  change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫
    horn22LeftConeIsoSquare.hom) = _ at h
  rw [SSet.yonedaEquiv_comp] at h
  exact h.trans (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl))

private theorem horn22_base_vertex (v : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    let pt := bookCospanInSquare.app (op ⦋0⦌) v
    pt = squareShapeVertex 1 0 ∨ pt = squareShapeVertex 0 1 ∨ pt = squareShapeVertex 1 1 := by
  dsimp only
  have hv : (∃ x, horn₂₂.ι₀₂.app (op ⦋0⦌) x = v) ∨ ∃ x, horn₂₂.ι₁₂.app (op ⦋0⦌) x = v := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact .inl ⟨stdSimplex.obj₀Equiv.symm 0, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩
    · exact .inr ⟨stdSimplex.obj₀Equiv.symm 0, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩
    · exact .inl ⟨stdSimplex.obj₀Equiv.symm 1, Subtype.ext (stdSimplex.obj₀Equiv.injective rfl)⟩
  rcases hv with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · let x := (horn₂₂.ι₀₂ ≫ bookCospanInSquare).app (op ⦋0⦌) v
    change x = squareShapeVertex 1 0 ∨ x = squareShapeVertex 0 1 ∨ x = squareShapeVertex 1 1
    dsimp only [x]
    rw [bookCospanInSquare_first]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inr rfl)
  · let x := (horn₂₂.ι₁₂ ≫ bookCospanInSquare).app (op ⦋0⦌) v
    change x = squareShapeVertex 1 0 ∨ x = squareShapeVertex 0 1 ∨ x = squareShapeVertex 1 1
    dsimp only [x]
    rw [bookCospanInSquare_second]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

private theorem diagrams_sliceFiniteLimits [C.Quasicategory] (hC : AdmitsFiniteColimits C.op)
    (I : ((ihom K).obj C) _⦋0⦌) : AdmitsFiniteColimits (DiagramSlice I).op := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro A _ d
  apply SliceLimit.exists_limit _ d
  let : (simplicialJoin A (Δ[0] : SSet.{u})).Finite :=
    ⟨Finite.of_injective _ (LeanFormalizations.Quasicategories.simplicialJoinNondegenerateEmbedding
      A (Δ[0] : SSet.{u})).injective⟩
  exact (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    (FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom K C hC)) _

set_option backward.isDefEq.respectTransparency false in
/-- Finite limits of diagrams satisfying the comparison pullbacks are computed in the actual
slice of the diagram category. -/
theorem isStableUnderFiniteLimits_hasPullbackComparisons [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {ι : Type*} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) :
    IsStableUnderFiniteLimits (fun a : (DiagramSlice I).HomotopyCategory ↦
      HasPullbackComparisons edges I (HomotopyCategory.objEquiv a)) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : (DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  apply isStableUnderFiniteLimits_of_isPullbackSquare (diagrams_sliceFiniteLimits hC I)
  · intro a b t ha n
    exact comparisonSquare_isPullbackSquare_of_iso I (edges n) t (ha n)
  · intro a ha n
    obtain ⟨i⟩ := ToposShape.nonempty_iso_of_isFinal (isFinal_overcategoryVertex_id I) ha
    exact comparisonSquare_isPullbackSquare_of_iso I (edges n) i
      (isPullbackSquare_comparisonSquare_identity I (edges n))
  · intro s hs hx hy hz n
    let A : SSet.{u} := Λ[2, 2]
    let : A.Finite := SSet.finite_of_mono (SSet.horn 2 (2 : Fin 3)).ι
    let q : simplicialLeftCone A ⟶ (ihom Square).obj C :=
      horn22LeftConeIsoSquare.hom ≫ s ≫ comparisonSquareFamily I (edges n)
    have hq : IsLimitDiagram q := isPullbackSquare_comparisonSquareFamily hC I (edges n) s hs
    have H := isPullbackSquare_of_isLimitDiagram_squareFamily hC q hq
    have HH (v : (simplicialLeftCone (Λ[2, 2] : SSet.{u})) _⦋0⦌) :=
      comparisonSquareFamily_vertex I ((horn22LeftConeIsoSquare.hom ≫ s).app (op ⦋0⦌) v) (edges n)
    have hc : ∀ v : (Λ[2, 2] : SSet.{u}) _⦋0⦌,
        IsPullbackSquare ((SSet.functionSpaceVertexEquiv Square C).symm
          (q.app (op ⦋0⦌) (leftConeBaseVertex v))) := by
      intro v
      change IsPullbackSquare ((SSet.functionSpaceVertexEquiv Square C).symm
        ((comparisonSquareFamily I (edges n)).app (op ⦋0⦌)
          ((horn22LeftConeIsoSquare.hom ≫ s).app (op ⦋0⦌) (leftConeBaseVertex v))))
      rw [HH]
      have hVertex : (horn22LeftConeIsoSquare.hom ≫ s).app (op ⦋0⦌) (leftConeBaseVertex v) =
          (bookCospanInSquare ≫ s).app (op ⦋0⦌) v := by
        rw [bookCospanInSquare, Category.assoc]
        rfl
      rw [hVertex, NatTrans.comp_app_apply]
      rcases horn22_base_vertex v with hv | hv | hv
      · rw [hv]
        exact hx n
      · rw [hv]
        exact hy n
      · rw [hv]
        exact hz n
    have h := H hc
    change IsPullbackSquare ((SSet.functionSpaceVertexEquiv Square C).symm
      ((comparisonSquareFamily I (edges n)).app (op ⦋0⦌)
        ((horn22LeftConeIsoSquare.hom ≫ s).app (op ⦋0⦌) (simplicialLeftConeVertex _)))) at h
    rw [HH] at h
    change IsPullbackSquare (comparisonSquare I (s.app (op ⦋0⦌)
      (horn22LeftConeIsoSquare.{u}.hom.app (op ⦋0⦌) (simplicialLeftConeVertex (Λ[2, 2] : SSet.{u}))))
      (edges n)) at h
    change IsPullbackSquare (comparisonSquare I (s.app (op ⦋0⦌) (squareShapeVertex 0 0)) (edges n))
    rwa [horn22_apex] at h

set_option backward.isDefEq.respectTransparency false in
/-- A left exact coefficient functor preserves finite limits of internal left fibrations. -/
theorem isLeftExact_map {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {R : C ⟶ D} (hR : IsLeftExact R)
    {ι : Type*} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌) :
    IsLeftExact (map hR edges I) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : (DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  let : (DiagramSlice (imageDiagram R I)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (diagrams edges I : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (diagrams edges (imageDiagram R I) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hSub := isStableUnderFiniteLimits_hasPullbackComparisons hC edges I
  have hS := diagrams_sliceFiniteLimits hC I
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams (hSub.admitsFiniteColimits_op hS) _).2
  intro A hA q hq
  let : A.Finite := hA
  have hTarget : SimplicialMap.IsFullyFaithful (diagrams edges (imageDiagram R I)).ι :=
    isFullyFaithful_fullSubcategory_ι _
  apply isLimitDiagram_of_fullyFaithful hTarget
  change IsLimitDiagram ((q ≫ map hR edges I) ≫ (diagrams edges (imageDiagram R I)).ι)
  rw [Category.assoc, map_ι, ← Category.assoc]
  exact (FilteredDiagonalBaseChange.isLeftExact_ihom_map hC hR).isLimitDiagram_pointSliceMap I hA
    ((hSub.isLimitDiagram_comp_ι_iff hS q).2 hq)

/-- Left exactness of the actual coefficient-change functor on internal left fibrations over a
simplicial object. -/
theorem isLeftExact_map_overSimplicialObject {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {R : C ⟶ D} (hR : IsLeftExact R)
    (I : ((ihom (simplexCategoryNerve.{u}).op).obj C) _⦋0⦌) :
    IsLeftExact (map hR initialVertex I) :=
  isLeftExact_map hC hR initialVertex I

end
end InternalLeftFibration
end HigherToposTheory
