module

import HigherToposTheory.Chapter1.RealizedSimplexBoundary
import HigherToposTheory.Chapter1.RealizedWhitehead
import HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Contractible

/-!
# Examples for HTT Example 7.2.1.4 (Condition (3), Components, and Low Dimensions)

Discriminating witnesses for `HigherToposTheory.Chapter7.SpaceHomotopyDimensionComplete`:

1. **Disconnected `0`-dimensional witness (`twoPoints`)**: the singular Kan complex of
   `|Δ[0] ∐ Δ[0]|` is not path-connected (hence not contractible), yet satisfies condition (1)
   (`HasHomotopyDimensionLE` at `n = 0`), condition (3) (`IsHomotopyEquivToCWComplex` at `n = 0`),
   and homotopy equivalence to the discrete space `π₀`, while failing `n = -1`.
2. **Non-discrete contractible witness (`interval`)**: the singular Kan complex of `|Δ[1]|` (whose
   simplicial realization has a `1`-cell) satisfies condition (1) and condition (3) at `n = 0`, and
   admits an explicit `0`-skeleton retraction
   `exists_skeleton_retraction_of_hasHomotopyDimensionLE interval 0`.
3. **Empty boundary witness (`emptyKan`)**: `singularKan.obj |⊥|` satisfies `(1) ⇔ (3)` at `n = -1`.
4. **Negative control (`circle`) and mixed-dimension disconnected space (`circlePlusPoint`)**:
   the circle `|∂Δ[2]|` fails `IsHomotopyEquivToCWComplex ... 0`, satisfies condition (3) and
   `exists_skeleton_retraction_of_hasHomotopyDimensionLE` at `n = 1`, and the disconnected union
   `|∂Δ[2] ∐ Δ[0]|` has homotopy dimension `≤ 1` via `cwComplexCoproduct` while still failing
   `n = 0`.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.SpaceHomotopyDimensionComplete

private theorem cwComplex_point_cells_le_zero :
    ∀ e : (realizationCW (Δ[0] : SSet.{0})).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ (0 : ℕ) := by
  intro e
  let s := realizationCWCellsEquiv _ e
  have h : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  have hs := (Δ[0] : SSet.{0}).dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ 1
  exact WithBot.coe_le_coe.2 (h ▸ Nat.lt_succ_iff.1 hs)

private theorem cwComplex_boundary2_cells_le_one :
    ∀ e : (realizationCW (∂Δ[2] : SSet.{0})).Cells, ((e.j : ℕ) : WithBot ℕ) ≤ (1 : ℕ) := by
  intro e
  let s := realizationCWCellsEquiv _ e
  have h : s.dim = e.j := realizationCWCellsEquiv_dim _ e
  have hs := (∂Δ[2] : SSet.{0}).dim_lt_of_nonDegenerate ⟨_, s.nonDegenerate⟩ 2
  exact WithBot.coe_le_coe.2 (h ▸ Nat.lt_succ_iff.1 hs)

private theorem nonempty_homeomorph_addCircle :
    Nonempty ((toTop.obj (∂Δ[2] : SSet.{0}) : TopCat.{0}) ≃ₜ AddCircle (1 : ℝ)) := by
  let e₁ : toTop.obj (∂Δ[2] : SSet.{0}) ≅ TopCat.diskBoundary.{0} 2 :=
    Arrow.leftFunc.mapIso (RealizedSimplex.boundaryArrowIso 2)
  let e₂ : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z ↦ by simp
  let e₃ : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 := Homeomorph.setCongr (by ext z; simp)
  exact ⟨(TopCat.homeoOfIso e₁).trans (Homeomorph.ulift.trans (e₂.symm.trans
    (e₃.symm.trans (AddCircle.homeomorphCircle one_ne_zero).symm)))⟩

private theorem not_contractibleSpace_addCircle : ¬ ContractibleSpace (AddCircle (1 : ℝ)) := by
  intro h
  have := (AddCircle.windingNumberIso (p := 1) (0 : AddCircle (1 : ℝ))).symm.injective.subsingleton
  exact not_subsingleton (Multiplicative ℤ) this

/-- Two disjoint points as a simplicial set `∐_{b : Bool} Δ[0]`. -/
private noncomputable abbrev twoPointsSSet : SSet.{0} :=
  ∐ fun _ : Bool ↦ (Δ[0] : SSet.{0})

/-- The singular Kan complex of two disjoint points. -/
private noncomputable abbrev twoPoints : KanCat.{0} :=
  singularKan.obj (toTop.obj twoPointsSSet)

/-- Disconnected `n = 0` positive witness: `twoPoints` satisfies conditions (1) and (3) at `n = 0`
and is homotopy equivalent to discrete `π₀`, while being neither contractible nor of homotopy
dimension `-1`. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan twoPoints) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan twoPoints))) (0 : ℕ) ∧
      IsHomotopyEquivToCWComplex (toTop.obj twoPoints.obj) (0 : ℕ) ∧
      Nonempty (ContinuousMap.HomotopyEquiv
        (toTop.obj twoPoints.obj) (TopCat.discrete.obj (π₀ twoPoints.obj))) ∧
      ¬ ContractibleSpace (toTop.obj twoPoints.obj) ∧
      ¬ HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan twoPoints) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan twoPoints))) ⊥ := by
  let target : TopCat.{0} := ∐ fun _ : Bool ↦ toTop.obj (Δ[0] : SSet.{0})
  let eTop : toTop.obj twoPointsSSet ≅ target :=
    PreservesCoproduct.iso toTop (fun _ : Bool ↦ (Δ[0] : SSet.{0}))
  let eHom : ContinuousMap.HomotopyEquiv (toTop.obj twoPoints.obj) target :=
    (realizedSingularCounitHomotopyEquiv twoPointsSSet).trans
      (TopCat.homeoOfIso eTop).toHomotopyEquiv
  have h3 : IsHomotopyEquivToCWComplex (toTop.obj twoPoints.obj) (0 : ℕ) :=
    ⟨target,
      cwComplexCoproduct (fun _ : Bool ↦ realizationCW (Δ[0] : SSet.{0})),
      cwComplexCoproduct_cells_le _ (fun _ ↦ cwComplex_point_cells_le_zero),
      ⟨eHom⟩⟩
  have h1 : HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan twoPoints) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan twoPoints))) (0 : ℕ) :=
    (hasHomotopyDimensionLE_slice_spaces_zero_iff_isHomotopyEquivToCWComplex twoPoints).2 h3
  have hDisc :=
    (hasHomotopyDimensionLE_slice_spaces_zero_iff_homotopyEquiv_discrete twoPoints).1 h1
  let pt0 : toTop.obj (Δ[0] : SSet.{0}) :=
    (⦋0⦌.toTopHomeo.{0}).symm (Convexity.StdSimplex.single (0 : Fin 1))
  have hNotContr : ¬ ContractibleSpace (toTop.obj twoPoints.obj) := by
    intro hC
    let proj : target ⟶ TopCat.discrete.obj Bool :=
      Limits.Sigma.desc fun b ↦ TopCat.ofHom ⟨fun _ ↦ b, continuous_const⟩
    let f : C(toTop.obj twoPoints.obj, TopCat.discrete.obj Bool) := proj.hom.comp eHom.toFun
    have hSurj : Function.Surjective f := by
      intro b
      let y : target :=
        Limits.Sigma.ι (fun _ : Bool ↦ toTop.obj (Δ[0] : SSet.{0})) b pt0
      refine ⟨eHom.invFun y, ?_⟩
      have hjoin : Joined (eHom.toFun (eHom.invFun y)) y := by
        obtain ⟨H⟩ := eHom.right_inv
        exact ⟨{
          toFun := fun t ↦ H (t, y)
          continuous_toFun := H.continuous.comp (Continuous.prodMk_left y)
          source' := H.map_zero_left y
          target' := H.map_one_left y }⟩
      have hjoin' : Joined (proj (eHom.toFun (eHom.invFun y))) (proj y) :=
        hjoin.map proj.hom.continuous
      have hEq : proj (eHom.toFun (eHom.invFun y)) = proj y := by
        obtain ⟨γ⟩ := hjoin'
        exact (isPreconnected_univ.image γ γ.continuous.continuousOn).subsingleton
          ⟨0, Set.mem_univ _, γ.source⟩ ⟨1, Set.mem_univ _, γ.target⟩
      have hpy : proj y = b :=
        ConcreteCategory.congr_hom (Limits.Sigma.ι_comp_desc
          (fun b : Bool ↦ (TopCat.ofHom ⟨fun _ ↦ b, continuous_const⟩ :
            toTop.obj (Δ[0] : SSet.{0}) ⟶ TopCat.discrete.obj Bool)) b) pt0
      exact hEq.trans hpy
    have hPC : PathConnectedSpace (TopCat.discrete.obj Bool) :=
      hSurj.pathConnectedSpace f.continuous
    have hBool : (false : TopCat.discrete.obj Bool) = true := by
      obtain ⟨γ⟩ := @PathConnectedSpace.joined (TopCat.discrete.obj Bool) _ hPC false true
      exact (isPreconnected_range γ.continuous).subsingleton ⟨0, γ.source⟩ ⟨1, γ.target⟩
    exact Bool.false_ne_true hBool
  have hNotBot : ¬ HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan twoPoints) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan twoPoints))) ⊥ := by
    intro hBot
    have hEmpty : IsEmpty (twoPoints.obj _⦋0⦌) :=
      (hasHomotopyDimensionLE_slice_spaces_bot_iff twoPoints).1 hBot
    let pt : toTop.obj twoPointsSSet :=
      eTop.inv (Limits.Sigma.ι (fun _ : Bool ↦ toTop.obj (Δ[0] : SSet.{0})) false pt0)
    let g : (Δ[0] : SSet.{0}) ⟶ twoPoints.obj :=
      (sSetTopAdj.homEquiv (Δ[0] : SSet.{0}) (toTop.obj twoPointsSSet))
        (TopCat.ofHom (ContinuousMap.const _ pt))
    exact hEmpty.false (SSet.yonedaEquiv g)
  exact ⟨h1, h3, hDisc, hNotContr, hNotBot⟩

/-- The singular Kan complex of the topological 1-simplex `|Δ[1]|`. -/
private noncomputable abbrev interval : KanCat.{0} :=
  singularKan.obj (toTop.obj (Δ[1] : SSet.{0}))

/-- Non-discrete contractible `n = 0` positive witness: `|Δ[1]|` is contractible (though its CW
structure has a `1`-cell), so `interval` satisfies `(1) ⇔ (3)` at `n = 0` and admits an explicit
`0`-skeleton retraction. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan interval) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan interval))) (0 : ℕ) ∧
      IsHomotopyEquivToCWComplex (toTop.obj interval.obj) (0 : ℕ) ∧
      (∃ s : toTop.obj interval.obj ⟶ toTop.obj (interval.obj.skeleton 1 : SSet.{0}),
        (s ≫ toTop.map (interval.obj.skeleton 1).ι).hom.Homotopic (ContinuousMap.id _)) := by
  let eDisk : toTop.obj (Δ[1] : SSet.{0}) ≅ TopCat.disk.{0} 1 :=
    Arrow.rightFunc.mapIso (RealizedSimplex.boundaryArrowIso 1)
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let : Unique (toTop.obj (Δ[0] : SSet.{0})) := (⦋0⦌.toTopHomeo.{0}.toEquiv).unique
  obtain ⟨eBallPt⟩ := ContractibleSpace.hequiv
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (toTop.obj (Δ[0] : SSet.{0}))
  have h3 : IsHomotopyEquivToCWComplex (toTop.obj interval.obj) (0 : ℕ) :=
    ⟨toTop.obj (Δ[0] : SSet.{0}), realizationCW (Δ[0] : SSet.{0}),
      cwComplex_point_cells_le_zero,
      ⟨((realizedSingularCounitHomotopyEquiv (Δ[1] : SSet.{0})).trans
        ((TopCat.homeoOfIso eDisk).trans Homeomorph.ulift).toHomotopyEquiv).trans eBallPt⟩⟩
  have h1 : HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan interval) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan interval))) (0 : ℕ) :=
    (hasHomotopyDimensionLE_slice_spaces_zero_iff_isHomotopyEquivToCWComplex interval).2 h3
  exact ⟨h1, h3, exists_skeleton_retraction_of_hasHomotopyDimensionLE interval 0 h1⟩

/-- Empty Kan complex witness for `n = -1`. -/
private noncomputable abbrev emptyKan : KanCat.{0} :=
  singularKan.obj (toTop.obj (⊥_ SSet.{0}))

/-- Boundary case `n = -1`: `emptyKan` satisfies both condition (1) and condition (3) at `⊥`. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan emptyKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan emptyKan))) ⊥ ∧
      IsHomotopyEquivToCWComplex (toTop.obj emptyKan.obj) ⊥ := by
  have hEmptyTop : IsEmpty (toTop.obj (⊥_ SSet.{0})) := by
    let f : toTop.obj (⊥_ SSet.{0}) ⟶ TopCat.of PEmpty.{1} :=
      (PreservesInitial.iso toTop.{0}).hom ≫ initial.to (TopCat.of PEmpty.{1})
    exact ⟨fun x ↦ (f x : PEmpty.{1}).elim⟩
  let pt0 : toTop.obj (Δ[0] : SSet.{0}) :=
    (⦋0⦌.toTopHomeo.{0}).symm (Convexity.StdSimplex.single (0 : Fin 1))
  have hEmpty : IsEmpty (emptyKan.obj _⦋0⦌) :=
    ⟨fun σ ↦ hEmptyTop.false
      (((sSetTopAdj.homEquiv (Δ[0] : SSet.{0}) (toTop.obj (⊥_ SSet.{0}))).symm
        (SSet.yonedaEquiv.symm σ)) pt0)⟩
  have h1 : HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan emptyKan) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan emptyKan))) ⊥ :=
    (hasHomotopyDimensionLE_slice_spaces_bot_iff emptyKan).2 hEmpty
  exact ⟨h1, (hasHomotopyDimensionLE_slice_spaces_bot_iff_isHomotopyEquivToCWComplex emptyKan).1 h1⟩

/-- The circle, as a Kan complex. -/
private noncomputable abbrev circle : KanCat.{0} :=
  singularKan.obj (toTop.obj (∂Δ[2] : SSet.{0}))

/-- Negative control at `n = 0` and positive skeleton retraction at `n = 1` for the circle. -/
example :
    IsHomotopyEquivToCWComplex (toTop.obj circle.obj) (1 : ℕ) ∧
      ¬ IsHomotopyEquivToCWComplex (toTop.obj circle.obj) (0 : ℕ) ∧
      (∃ s : toTop.obj circle.obj ⟶ toTop.obj (circle.obj.skeleton 2 : SSet.{0}),
        (s ≫ toTop.map (circle.obj.skeleton 2).ι).hom.Homotopic (ContinuousMap.id _)) := by
  have h3 : IsHomotopyEquivToCWComplex (toTop.obj circle.obj) (1 : ℕ) :=
    ⟨toTop.obj (∂Δ[2] : SSet.{0}), realizationCW (∂Δ[2] : SSet.{0}),
      cwComplex_boundary2_cells_le_one,
      ⟨realizedSingularCounitHomotopyEquiv (∂Δ[2] : SSet.{0})⟩⟩
  have h1 : HasHomotopyDimensionLE
      (simplicialOvercategory
        (SSet.const (spaces.ofKan circle) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (overcategoryVertex (Edge.id (spaces.ofKan circle))) (1 : ℕ) :=
    hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex circle h3
  have hNot0 : ¬ IsHomotopyEquivToCWComplex (toTop.obj circle.obj) (0 : ℕ) := by
    intro h0
    obtain ⟨e⟩ := nonempty_homeomorph_addCircle
    have hZ : IsHomotopyRetractOfCWComplex (TopCat.of (AddCircle (1 : ℝ))) 0 :=
      h0.isHomotopyRetractOfCWComplex.congr
        ((realizedSingularCounitHomotopyEquiv (∂Δ[2] : SSet.{0})).trans e.toHomotopyEquiv)
    have : PathConnectedSpace (TopCat.of (AddCircle (1 : ℝ))) :=
      (AddCircle.homeomorphCircle one_ne_zero).symm.surjective.pathConnectedSpace
        (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
    exact not_contractibleSpace_addCircle hZ.contractibleSpace
  exact ⟨h3, hNot0, exists_skeleton_retraction_of_hasHomotopyDimensionLE circle 1 h1⟩

/-- Disconnected mixed-dimension union `|∂Δ[2] ∐ Δ[0]|`. -/
private noncomputable abbrev circlePlusPointSSet : SSet.{0} :=
  ∐ fun b : Bool ↦ cond b (∂Δ[2] : SSet.{0}) (Δ[0] : SSet.{0})

private noncomputable abbrev circlePlusPoint : KanCat.{0} :=
  singularKan.obj (toTop.obj circlePlusPointSSet)

/-- Mixed-dimension disconnected control: `circlePlusPoint` has homotopy dimension `≤ 1` (via
`cwComplexCoproduct`) and fails `n = 0` because its circle component is not contractible. -/
example :
    HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan circlePlusPoint) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan circlePlusPoint))) (1 : ℕ) ∧
      ¬ HasHomotopyDimensionLE
        (simplicialOvercategory
          (SSet.const (spaces.ofKan circlePlusPoint) : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
        (overcategoryVertex (Edge.id (spaces.ofKan circlePlusPoint))) (0 : ℕ) := by
  let F : Bool → SSet.{0} := fun b ↦ cond b (∂Δ[2] : SSet.{0}) (Δ[0] : SSet.{0})
  let target : TopCat.{0} := ∐ fun b : Bool ↦ toTop.obj (F b)
  let eTop : toTop.obj circlePlusPointSSet ≅ target := PreservesCoproduct.iso toTop F
  let eHom : ContinuousMap.HomotopyEquiv (toTop.obj circlePlusPoint.obj) target :=
    (realizedSingularCounitHomotopyEquiv circlePlusPointSSet).trans
      (TopCat.homeoOfIso eTop).toHomotopyEquiv
  have h3 : IsHomotopyEquivToCWComplex (toTop.obj circlePlusPoint.obj) (1 : ℕ) := by
    refine ⟨target,
      cwComplexCoproduct (fun b ↦ realizationCW (F b)),
      cwComplexCoproduct_cells_le _ fun b ↦ ?_, ⟨eHom⟩⟩
    cases b with
    | false => exact fun e ↦ (cwComplex_point_cells_le_zero e).trans (by decide)
    | true => exact cwComplex_boundary2_cells_le_one
  refine ⟨hasHomotopyDimensionLE_slice_spaces_of_isHomotopyEquivToCWComplex circlePlusPoint h3,
    fun h0 ↦ ?_⟩
  have hRet : IsHomotopyRetractOfCWComplex target 0 :=
    ((hasHomotopyDimensionLE_slice_spaces_iff circlePlusPoint 0).1 h0).congr eHom
  obtain ⟨e⟩ := nonempty_homeomorph_addCircle
  have hCircleRet : IsHomotopyRetractOfCWComplex (toTop.obj (∂Δ[2] : SSet.{0})) 0 := by
    have hpt : Nonempty (toTop.obj (∂Δ[2] : SSet.{0})) := ⟨e.symm 0⟩
    obtain ⟨pt⟩ := hpt
    let r : target ⟶ toTop.obj (∂Δ[2] : SSet.{0}) :=
      Limits.Sigma.desc fun b ↦ match b with
        | true => 𝟙 (toTop.obj (∂Δ[2] : SSet.{0}))
        | false => TopCat.ofHom ⟨fun _ ↦ pt, continuous_const⟩
    have hr : Limits.Sigma.ι (fun b : Bool ↦ toTop.obj (F b)) true ≫ r =
        𝟙 (toTop.obj (∂Δ[2] : SSet.{0})) := Limits.Sigma.ι_comp_desc _ true
    obtain ⟨K, c, hc, s, q, ⟨H⟩⟩ := hRet
    refine ⟨K, c, hc, Limits.Sigma.ι (fun b : Bool ↦ toTop.obj (F b)) true ≫ s, q ≫ r, ⟨{
      toFun := fun p ↦ r (H (p.1, Limits.Sigma.ι (fun b : Bool ↦ toTop.obj (F b)) true p.2))
      continuous_toFun := r.hom.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk
          ((Limits.Sigma.ι (fun b : Bool ↦ toTop.obj (F b)) true).hom.continuous.comp
            continuous_snd)))
      map_zero_left := fun x ↦ congrArg r (H.apply_zero _)
      map_one_left := fun x ↦
        (congrArg r (H.apply_one _)).trans (ConcreteCategory.congr_hom hr x) }⟩⟩
  have hAddCircle : IsHomotopyRetractOfCWComplex (TopCat.of (AddCircle (1 : ℝ))) 0 :=
    hCircleRet.congr e.toHomotopyEquiv
  have : PathConnectedSpace (TopCat.of (AddCircle (1 : ℝ))) :=
    (AddCircle.homeomorphCircle one_ne_zero).symm.surjective.pathConnectedSpace
      (AddCircle.homeomorphCircle one_ne_zero).symm.continuous
  exact not_contractibleSpace_addCircle hAddCircle.contractibleSpace

end HigherToposTheoryExamples.SpaceHomotopyDimensionComplete
