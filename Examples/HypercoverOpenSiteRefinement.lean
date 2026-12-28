module

public import HigherToposTheory.Chapter7.HypercoverOpenSiteRefinement
public import HigherToposTheory.Chapter7.SplitHypercoverResolution
import all HigherToposTheory.Chapter7.BoundedSplitHypercover
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
import all HigherToposTheory.Chapter7.SplitHypercoverResolution
public import Examples.HypercoverFiniteRefinement

/-!
# The bounded refinement of the particular-point open cover

The two charts have intersecting images in the base. They nevertheless supply
different summands in the cover and distinct component labels.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

namespace HigherToposTheory.HypercoverInitiality.ParticularPointSite.Example

noncomputable section

open HypercoverFiniteRefinement SplitHypercoverResolution
open HypercoverIndex
open HypercoverFiniteRefinementExample (constMap hom_ext_const)
open StrictLocalLifting

abbrev InCover (U : Chart) : Prop := U ≤ leftChart ∨ U ≤ rightChart

def coverPresheaf : Chartᵒᵖ ⥤ SSet.{0} where
  obj U := (Functor.const SimplexCategoryᵒᵖ).obj (PLift (InCover U.unop))
  map f := (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom fun h ↦
    ⟨h.down.imp f.unop.le.trans f.unop.le.trans⟩)

theorem chart_le_whole (U : Chart) : U ≤ wholeChart := fun _ _ ↦ Set.mem_univ _

instance (U : Chartᵒᵖ) : Subsingleton ((yoneda.obj wholeChart).obj U) :=
  inferInstanceAs (Subsingleton (U.unop ⟶ wholeChart))

def coverAugmentation : coverPresheaf ⟶ representableSSet wholeChart where
  app U := constMap (homOfLE (chart_le_whole U.unop))
  naturality _ _ _ := hom_ext_const _ _

theorem coverAugmentation_local : StrictLocalAcyclic topology coverAugmentation := by
  intro n
  rw [locallyLift_iff_exists]
  intro U _ _ _
  exact ⟨coverSieve U, coverSieve_mem U, fun _ _ h ↦
    ⟨constMap ⟨h⟩, hom_ext_const _ _, hom_ext_const _ _⟩⟩

theorem no_global_cover_vertex (x : (coverPresheaf.obj (op wholeChart)) _⦋0⦌) : False :=
  coverSieve_proper x.down

def resolvedCover : OpenHypercover :=
  ⟨Over.mk (toBase coverPresheaf ≫ coverAugmentation),
    isSplitHypercover_toBase_comp topology coverAugmentation coverAugmentation_local⟩

def identityCover : OpenHypercover :=
  ⟨Over.mk (𝟙 _), HypercoverFiniteRefinementExample.Split.id_isSplitHypercover wholeChart topology⟩

def coverRefinement : resolvedCover ⟶ identityCover :=
  ObjectProperty.homMk (Over.homMk (toBase coverPresheaf ≫ coverAugmentation) (Category.comp_id _))

def coveringCell (U : Chart) (hU : InCover U) : Cell (stage coverPresheaf 0) 0 :=
  ⟨U, ((boundary_zero ▸ Subcomplex.isInitialBot) : IsInitial (∂Δ[0] : SSet)).to _,
    constMap ⟨hU⟩, SSet.boundary.hom_ext₀⟩

def chartVertex (U : Chart) (hU : InCover U) {V : Chart} (f : V ⟶ U) :
    (resolvedCover.obj.left.obj (op V)) _⦋0⦌ :=
  cellDecomp coverPresheaf (op V) (op ⦋0⦌)
    ⟨0, coveringCell U hU, f, 𝟙 _, SplitHypercoverResolution.surj_id 0⟩

set_option backward.isDefEq.respectTransparency false in
theorem chartVertex_restrict (U : Chart) (hU : InCover U) {V : Chart} (f : V ⟶ U) :
    (resolvedCover.obj.left.map f.op).app (op ⦋0⦌) (chartVertex U hU (𝟙 U)) =
      chartVertex U hU f := by
  refine (stageι_naturality_apply 1 f.op _ _).trans ?_
  change ((stageι coverPresheaf 1).app (op V)).app (op ⦋0⦌)
      (Sum.inr ⟨coveringCell U hU, f ≫ 𝟙 _, 𝟙 _, SplitHypercoverResolution.surj_id 0⟩ : _ ⊕ _) = _
  rw [Category.comp_id]
  rfl

theorem leftChart_ne_rightChart : leftChart ≠ rightChart := by
  intro h
  have hl : Point.left ∈ leftChart.val := by
    change Point.left ∈ ({Point.center, Point.left} : Set Point)
    simp
  rw [h] at hl
  change Point.left ∈ ({Point.center, Point.right} : Set Point) at hl
  simp at hl

theorem restricted_vertices_ne :
    chartVertex leftChart (Or.inl le_rfl) (homOfLE (centerChart_le leftChart)) ≠
      chartVertex rightChart (Or.inr le_rfl) (homOfLE (centerChart_le rightChart)) := by
  intro h
  have e := (cellDecomp_bijective (B := coverPresheaf) (op centerChart) (op ⦋0⦌)).injective h
  exact leftChart_ne_rightChart (congrArg
    (fun (a : Σ k, CellSimplices coverPresheaf k (op centerChart) (op ⦋0⦌)) ↦ a.2.1.1) e)

def leftLabel : (geometricComponents resolvedCover).obj (op ⦋0⦌) :=
  (resolvedCover.obj.left.map (terminalOpposite.from (op leftChart)) ≫
    (stageLabelIso resolvedCover).hom).app (op ⦋0⦌)
    (chartVertex leftChart (Or.inl le_rfl) (𝟙 leftChart))

def rightLabel : (geometricComponents resolvedCover).obj (op ⦋0⦌) :=
  (resolvedCover.obj.left.map (terminalOpposite.from (op rightChart)) ≫
    (stageLabelIso resolvedCover).hom).app (op ⦋0⦌)
    (chartVertex rightChart (Or.inr le_rfl) (𝟙 rightChart))

/-- The labels of the two local sections are distinct, even after restriction to the overlap.
The original refinement to the identity cover sends them to the same geometric component. -/
theorem geometricCover_moving :
    leftLabel ≠ rightLabel ∧
      (geometricComponentDiagram.map coverRefinement).app (op ⦋0⦌) leftLabel =
        (geometricComponentDiagram.map coverRefinement).app (op ⦋0⦌) rightLabel := by
  constructor
  · change (levelPresentation resolvedCover (op ⦋0⦌)).componentLabel
        ((resolvedCover.obj.left.map (terminalOpposite.from (op leftChart))).app _
          (chartVertex leftChart (Or.inl le_rfl) (𝟙 leftChart))) ≠
      (levelPresentation resolvedCover (op ⦋0⦌)).componentLabel
        ((resolvedCover.obj.left.map (terminalOpposite.from (op rightChart))).app _
          (chartVertex rightChart (Or.inr le_rfl) (𝟙 rightChart)))
    intro h
    have h' := (levelPresentation resolvedCover (op ⦋0⦌)).componentLabel.injective h
    have hl : terminalOpposite.from (op leftChart) =
        (homOfLE (centerChart_le leftChart)).op := Subsingleton.elim _ _
    have hr : terminalOpposite.from (op rightChart) =
        (homOfLE (centerChart_le rightChart)).op := Subsingleton.elim _ _
    rw [hl, hr, chartVertex_restrict, chartVertex_restrict] at h'
    exact restricted_vertices_ne h'
  · apply (levelLabelIso identityCover (op ⦋0⦌)).toEquiv.symm.injective
    exact Subsingleton.elim (α := centerChart ⟶ wholeChart) _ _


local notation "H" => ObjectClass.split topology wholeChart

private theorem chartFinite : Finite Chart := by
  let : Fintype Point := ⟨{.center, .left, .right}, by intro p; cases p <;> simp⟩
  exact Finite.of_injective (fun U : Chart ↦ (U.val : Set Point))
    (fun U V h ↦ Subtype.ext (Opens.ext h))

-- This is the stage argument from Examples/BoundedHypercoverColimit.lean applied to the
-- original covering presheaf. Each value of that presheaf is empty or a singleton.
private theorem finiteCoverResolutionStage (k : ℕ) (T : Chartᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    Finite (((stage coverPresheaf k).X.obj T).obj m) := by
  induction k generalizing T m with
  | zero => exact inferInstanceAs (Finite PEmpty)
  | succ k ih =>
    have hβ (V : Chart) :
        Finite ((∂Δ[k] : SSet) ⟶ (stage coverPresheaf k).X.obj (op V)) := by
      cases k with
      | zero =>
        let : Subsingleton ((∂Δ[0] : SSet) ⟶ (stage coverPresheaf 0).X.obj (op V)) :=
          ⟨fun _ _ ↦ SSet.boundary.hom_ext₀⟩
        infer_instance
      | succ n =>
        let := ih (op V) (op ⦋n⦌)
        exact Finite.of_injective _ (BoundedSplitHypercover.faceValues_injective n)
    have hb (V : Chart) : Finite ((Δ[k] : SSet) ⟶ coverPresheaf.obj (op V)) := by
      let : Finite (coverPresheaf.obj (op V) _⦋k⦌) := inferInstanceAs (Finite (PLift (InCover V)))
      exact Finite.of_injective SSet.yonedaEquiv SSet.yonedaEquiv.injective
    have hCell : Finite (Cell (stage coverPresheaf k) k) := by
      change Finite (Σ (V : Chart) (β : (∂Δ[k] : SSet) ⟶ (stage coverPresheaf k).X.obj (op V)),
        {b : (Δ[k] : SSet) ⟶ coverPresheaf.obj (op V) // _})
      let := chartFinite
      let := hβ
      let := hb
      infer_instance
    let := ih T m
    change Finite ((((stage coverPresheaf k).X.obj T).obj m) ⊕
      CellSimplex (fun c : Cell (stage coverPresheaf k) k ↦ c.1) k T m)
    unfold CellSimplex
    infer_instance

private theorem finiteResolvedCover (T : Chart) (n : ℕ) :
    Finite ((resolvedCover.obj.left.obj (op T)).obj (op ⦋n⦌)) :=
  letI := finiteCoverResolutionStage (n + 1) (op T) (op ⦋n⦌)
  Finite.of_surjective _ (stageι_surjective (B := coverPresheaf) _ _ _ (Nat.lt_succ_self n))

private theorem existsCodedCopy (a : OpenHypercover)
    (hFin : ∀ T n, Finite ((a.obj.left.obj (op T)).obj (op ⦋n⦌))) :
    ∃ i : BoundedSplitHypercover.Index topology wholeChart, Nonempty (decode H i ≅ a) := by
  obtain ⟨code, ⟨e⟩⟩ :=
    BoundedSplitHypercover.decode_essImage (A := BoundedSplitHypercover.Carrier Chart)
      a.obj.left (fun T n ↦ by
        let := hFin T n
        rw [BoundedSplitHypercover.Carrier, Cardinal.mk_out, BoundedSplitHypercover.siteCardinal]
        exact Cardinal.mk_le_aleph0.trans (le_max_left _ _))
  let i : BoundedSplitHypercover.Index topology wholeChart :=
    ⟨⟨code, e.hom ≫ a.obj.hom⟩, BoundedSplitHypercover.split_of_iso topology e a.property⟩
  exact ⟨i, ⟨ObjectProperty.isoMk _ (Over.isoMk e rfl)⟩⟩

/-- Both of the original open covers occur up to augmentation-preserving isomorphism. -/
theorem exists_boundedOpenCovers :
    ∃ i j : BoundedSplitHypercover.Index topology wholeChart,
      Nonempty (decode H i ≅ resolvedCover) ∧ Nonempty (decode H j ≅ identityCover) := by
  obtain ⟨i, hi⟩ := existsCodedCopy resolvedCover finiteResolvedCover
  obtain ⟨j, hj⟩ := existsCodedCopy identityCover (fun T _ ↦
    inferInstanceAs (Finite (T ⟶ wholeChart)))
  exact ⟨i, j, hi, hj⟩

def completedChartLabel (x : (geometricComponents resolvedCover).obj (op ⦋0⦌)) :
    (geometricKanDiagram.obj resolvedCover).obj _⦋0⦌ :=
  (exInfinityUnit.app (geometricComponentDiagram.obj resolvedCover)).app (op ⦋0⦌) x

/-- The degree-zero labels survive completion, and the mapped refinement still merges them. -/
theorem geometricKanCover_moving :
    completedChartLabel leftLabel ≠ completedChartLabel rightLabel ∧
      (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel leftLabel) =
        (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel rightLabel) := by
  constructor
  · have h := mono_exInfinityUnit_app (geometricComponentDiagram.obj resolvedCover)
    have hm := (NatTrans.mono_iff_mono_app _).1 h (op ⦋0⦌)
    exact ((CategoryTheory.mono_iff_injective _).1 hm).ne geometricCover_moving.1
  · let g := geometricComponentDiagram.map coverRefinement
    have h (x : (geometricComponents resolvedCover).obj (op ⦋0⦌)) :
        (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel x) =
          (exInfinityUnit.app (geometricComponentDiagram.obj identityCover)).app (op ⦋0⦌)
            (g.app (op ⦋0⦌) x) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (exInfinityUnit.naturality g) (op ⦋0⦌)) x).symm
    rw [h, h]
    exact congrArg _ geometricCover_moving.2


/-- The proper-cover refinement is a literal simplex of the bounded spaces diagram,
and the map of completed geometric stages identifies the two overlap labels. -/
theorem exists_boundedMovingOpenRefinement :
    ∃ (i j : BoundedSplitHypercover.Index topology wholeChart)
      (e : decode H i ≅ resolvedCover) (f : decode H j ≅ identityCover),
      (boundedToSpaces topology wholeChart).app (op ⦋1⦌)
        (boundedRefinement topology wholeChart (e.hom ≫ coverRefinement ≫ f.inv)) =
        (spacesEdgeOfHom ((geometricKanIso e).hom ≫ geometricKanDiagram.map coverRefinement ≫
          (geometricKanIso f).inv)).edge ∧
      completedChartLabel leftLabel ≠ completedChartLabel rightLabel ∧
      (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel leftLabel) =
        (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel rightLabel) := by
  obtain ⟨i, j, ⟨e⟩, ⟨f⟩⟩ := exists_boundedOpenCovers
  exact ⟨i, j, e, f, boundedToSpaces_geometricRefinement e f coverRefinement,
    geometricKanCover_moving⟩

end
end HigherToposTheory.HypercoverInitiality.ParticularPointSite.Example
