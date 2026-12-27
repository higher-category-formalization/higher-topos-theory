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

/-!
# Coefficient change for internal left fibrations

An object of the slice over a diagram determines a square on each edge of the diagram shape.
For a simplicial object, the comparisons along the initial-vertex maps are the squares defining
its internal left fibrations. Postcomposition with a fully faithful left exact map preserves
and reflects these exact squares and restricts to a fully faithful functor on the corresponding
full subcategories of the two slices.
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

end
end InternalLeftFibration
end HigherToposTheory
