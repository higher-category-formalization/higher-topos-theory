module

import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianSquare
import all HigherToposTheory.Chapter6.OriginalHemisphereTriangleProjection

/-!
# Unconditional arbitrary-degree boundary assembly and lower marked restriction equality

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678).
This module closes the unconditional arbitrary-degree (`∀ i : ℕ`, without any
terminality hypothesis) lower marked restriction equality and full boundary
comparison on `CommonKanTriangle`:

1. `CommonKanTriangle.exists_shiftedRestrictionEdge` transports the
   unconditional initial-chart target restriction edge `L₀` across the single
   retained Cartesian cylinder `(U, W, V)` via `exists_fatTargetEdgeTransport`,
   extracts the Cartesian square `S₂ : Δ[1] ⊗ Δ[1] ⟶ M.total` over `R.jX`,
   compares it with `S₁ = (k_X ▷ Δ[1]) ≫ Hc.hom` via
   `exists_edgeComparison_of_cartesianSquare`, and reflects the resulting
   isomorphism along the categorical equivalence `Qσ` to obtain
   `φ : HomotopyCategory.mk bσ ≅ HomotopyCategory.mk b'` with
   `HomotopyCategory.homMk (representedEdge M.restriction) ≫ φ.hom = HomotopyCategory.homMk k₁'`.
2. `CommonKanTriangle.exists_originalHemisphereBoundaryAssembly` combines this
   with `exists_originalHemisphereBoundaryAssembly_of_shiftedRestrictionEdge` to
   discharge unconditionally for all `i : ℕ`:
   - joint-cone finality `IsHFinal (jointEnd eσ i aσ s)` and `IsIso γ`,
   - the equator evaluation isomorphism `dσ ≅ overcategoryVertex υ.evaluation`,
   - the exact lower marked restriction equality
     `projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
       projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs)`,
   - and the full `HemisphereIdentityComparison` and projected `B.boundary` unit
     equation.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section CartesianEdgeIdentification

open BifibrantSliceNerve KanAmbientComparison KanSliceBaseChange SplitUniverseQuillen

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

private theorem uncurry_inj {A B C : SSet.{u}} {f g : A ⟶ (ihom B).obj C}
    (h : uncurry f = uncurry g) : f = g := by
  rw [← curry_uncurry f, ← curry_uncurry g, h]

private def pbCastIso {X Y Z : SSet.{u}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂) :
    pullback f g₁ ≅ pullback f g₂ :=
  eqToIso (by subst h; rfl)

@[reassoc]
private theorem pbCastIso_hom_fst {X Y Z : SSet.{u}} (f : X ⟶ Z) {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂) :
    (pbCastIso f h).hom ≫ pullback.fst f g₂ = pullback.fst f g₁ := by
  subst h; dsimp [pbCastIso]; simp

/-- Project the fat boundary base `fatBoundaryBase (triangleEdgeInSlice σ)`
into the strict fixed-target arrow fiber over `pointClass x`. -/
def fatBoundaryBaseToArrowFiber {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) :
    fatBoundaryBase (triangleEdgeInSlice σ) ⟶ fixedTargetArrowFiber (pointClass x) :=
  fatOvercategoryChange (p := edgeMap (triangleEdgeInSlice σ)) (r := pointClass x)
    (stdSimplex.δ (1 : Fin 2)) (simplicialOvercategoryProjection (pointClass z)) (by
      rw [← Category.assoc, (triangleEdgeInSlice σ).δ_one_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp]
      exact congrArg pointClass (pointProjection_vertex h)) ≫
  (fatOvercategoryFixedTargetIso (pointClass x)).hom

set_option maxHeartbeats 600000 in
/-- Restricting along `fatBoundaryBaseMap (triangleEdgeInSlice σ)` matches
`triangleBoundaryProjection σ ≫ overcategoryToFixedTargetArrowFiber (pointClass x)`. -/
theorem fatBoundaryBaseMap_comp_toArrowFiber {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) :
    fatBoundaryBaseMap (triangleEdgeInSlice σ) ≫ fatBoundaryBaseToArrowFiber σ =
      triangleBoundaryProjection σ ≫ overcategoryToFixedTargetArrowFiber (pointClass x) := by
  let e := triangleEdgeInSlice σ
  let π := simplicialOvercategoryProjection (pointClass z)
  have hbase : stdSimplex.δ (1 : Fin 2) ≫ edgeMap e ≫ π = pointClass x := by
    rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
    exact congrArg pointClass (pointProjection_vertex h)
  dsimp only [fatBoundaryBaseMap, fatBoundaryBaseToArrowFiber, triangleBoundaryProjection,
    overcategoryToFixedTargetArrowFiber]
  simp only [Category.assoc]
  refine congrArg ((nativeBaseIso e).hom ≫ ·) ?_
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (fatOvercategoryFixedTargetIso (pointClass x)).hom) ?_
  apply (fatOvercategoryHomEquiv (pointClass x) (simplicialOvercategory (edgeMap e))).injective
  apply Subtype.ext
  rw [fatOvercategoryHomEquiv_comparison]
  change (fatOvercategoryHomEquiv (pointClass x) (simplicialOvercategory (edgeMap e))
      (fatOvercategoryComparison (edgeMap e) ≫
        fatOvercategoryChange (p := edgeMap e) (r := pointClass x)
          (stdSimplex.δ (1 : Fin 2)) π hbase)).val = _
  rw [fatOvercategoryHomEquiv_change, ← Category.id_comp (fatOvercategoryComparison (edgeMap e)),
    fatOvercategoryHomEquiv_comparison]
  simp only [Category.assoc]
  rw [fatJoinComparison_naturality_assoc]
  congr 1
  have hcast {p' p'' : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}} (heq : p' = p'')
      (k : simplicialOvercategory (edgeMap e) ⟶ simplicialOvercategory p') :
      (simplicialOvercategoryHomEquiv p'' _ (k ≫ eqToHom (congrArg simplicialOvercategory heq))).val =
        (simplicialOvercategoryHomEquiv p' _ k).val := by subst p''; simp
  rw [← Category.assoc (edgeSourceSlice _), hcast (congrArg pointClass (pointProjection_vertex h)),
    pointSliceMap, overcategoryChange_id (SSet.const (overcategoryVertex h)) π
      (SSet.const_comp (overcategoryVertex h) π), ← Category.assoc (edgeSourceSlice _),
    hcast (SSet.const_comp (overcategoryVertex h) π), edgeSourceSlice,
    simplicialOvercategoryHomEquiv_postcomp,
    ← Category.id_comp (simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) _),
    simplicialOvercategoryHomEquiv_restrict, Category.assoc]

/-- The uncurried formula for `fatBoundaryBaseToArrowFiber σ` into `arrow spaces`. -/
theorem fatBoundaryBaseToArrowFiber_uncurry {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h)
    {T : SSet.{u+1}} (v : T ⟶ fatBoundaryBase (triangleEdgeInSlice σ)) :
    uncurry (v ≫ fatBoundaryBaseToArrowFiber σ ≫ pullback.fst (arrowEndpoint spaces.{u} 1) (pointClass x)) =
      lift (lift (snd (Δ[1] : SSet.{u+1}) T) (SSet.stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u+1}) T) ≫
      fatJoinCylinder T (Δ[0] : SSet.{u+1}) ≫
      fatJoin.map (𝟙 T) (stdSimplex.δ (1 : Fin 2)) ≫
      (fatOvercategoryHomEquiv (edgeMap (triangleEdgeInSlice σ)) T v).val ≫
      simplicialOvercategoryProjection (pointClass z) := by
  simp only [fatBoundaryBaseToArrowFiber, Category.assoc]
  rw [← Category.assoc v, fatOvercategoryFixedTargetIso_hom_fst, fatOvercategoryHomEquiv_change]

private abbrev j01Map : (Δ[1] : SSet.{u}) ⟶ fatJoin (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (SSet.stdSimplex.isTerminalObj₀.from _)) (𝟙 (Δ[1] : SSet.{u})) ≫
    fatJoinCylinder (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
    fatJoin.map (𝟙 (Δ[0] : SSet.{u})) (stdSimplex.δ (1 : Fin 2))

private theorem j01Map_comp_fatLastTriangle :
    j01Map.{u} ≫ fatLastTriangle = stdSimplex.δ (2 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.objEquiv.injective
  ext k
  fin_cases k
  · refine congrArg Fin.val ?_
    change (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u} (j01Map.{u} ≫ fatLastTriangle.{u}))).toOrderHom 0 =
      (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u} (stdSimplex.δ.{u} (2 : Fin 3)))).toOrderHom 0
    have h0 : (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u}
          (stdSimplex.δ.{u} (1 : Fin 2) ≫ j01Map.{u} ≫ fatLastTriangle.{u}))).toOrderHom 0 =
        (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u} (j01Map.{u} ≫ fatLastTriangle.{u}))).toOrderHom 0 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
    rw [← h0]
    have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ j01Map.{u} =
        fatJoinInl (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) := by
      dsimp only [j01Map]
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫
            lift (lift (SSet.stdSimplex.isTerminalObj₀.from _)
                (SSet.stdSimplex.isTerminalObj₀.from _)) (𝟙 (Δ[1] : SSet.{u})) =
          lift (SSet.stdSimplex.isTerminalObj₀.from _)
            (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₀ by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext <;>
              exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const],
        Category.assoc, ι₀_fatJoinCylinder_assoc, lift_fst_assoc, fatJoin.inl_map,
        Category.id_comp]
      exact (congrArg (· ≫ fatJoinInl _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
    rw [← Category.assoc, hδ₁, fatLastTriangle, fatJoinInl_comparison_assoc,
      simplicialJoinStdIso_inl]
    rfl
  · refine congrArg Fin.val ?_
    change (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u} (j01Map.{u} ≫ fatLastTriangle.{u}))).toOrderHom 1 =
      (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u} (stdSimplex.δ.{u} (2 : Fin 3)))).toOrderHom 1
    have h1 : (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u}
          (stdSimplex.δ.{u} (0 : Fin 2) ≫ j01Map.{u} ≫ fatLastTriangle.{u}))).toOrderHom 0 =
        (stdSimplex.objEquiv.{u} (SSet.yonedaEquiv.{u} (j01Map.{u} ≫ fatLastTriangle.{u}))).toOrderHom 1 := by
      rw [stdSimplex.yonedaEquiv_δ_comp]; rfl
    rw [← h1]
    have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ j01Map.{u} =
        stdSimplex.δ (1 : Fin 2) ≫ fatJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) := by
      dsimp only [j01Map]
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫
            lift (lift (SSet.stdSimplex.isTerminalObj₀.from _)
                (SSet.stdSimplex.isTerminalObj₀.from _)) (𝟙 (Δ[1] : SSet.{u})) =
          lift (SSet.stdSimplex.isTerminalObj₀.from _)
            (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₁ by
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext <;>
              exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const],
        Category.assoc, ι₁_fatJoinCylinder_assoc, lift_snd_assoc, fatJoin.inr_map,
        ← Category.assoc]
      exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2) ≫ fatJoinInr _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _)) |>.trans (by simp)
    rw [← Category.assoc, hδ₀, Category.assoc, fatLastTriangle_inr]
    rfl

set_option maxHeartbeats 4800000 in
private theorem CommonKanTriangle.exists_initialTransportedTargetEdge
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let eσ := triangleEdgeInSlice σ
    let aσ := strictChartVertex J' (strictHemisphereSource p q i)
    ∃ (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
      (b' : (boundarySlice eσ) _⦋0⦌)
      (k₁' : Edge aσ b')
      (w_b' : Over.mk (pointClass b') ⟶ fatHemisphereTargetInSlice eσ i)
      (L₁ : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
      (L₀ : (Δ[1] : SSet.{u+1}) ⟶ fatHemisphereTarget e₀ i)
      (U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (T_tri : (Δ[2] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (V_edge : fatJoin (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶
        pointSlice spaces.{u} z)
      (v₁_edge : (Δ[1] : SSet.{u+1}) ⟶ fatBoundaryBase eσ)
      (H_base : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ fatBoundaryBase eσ),
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)) ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased eσ i)) ∧
      L₁ ≫ (fatHemisphereTargetInSlice eσ i).hom = SSet.yonedaEquiv.symm k₁'.edge ∧
      stdSimplex.δ 1 ≫ L₁ = (s ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L₁ = w_b'.left ∧
      ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U ≫
          simplicialOvercategoryProjection (pointClass z) =
        replacementSquareOf R.jX Hc
          (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
      (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{u+1}) ≫ U =
        (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ W ∧
      (stdSimplex.δ (2 : Fin 3) ▷ coherentIso.{u+1}) ≫ T_tri = U ∧
      fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
          fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)) ≫
          (fatOvercategoryHomEquiv (edgeSimplex e₀) (Δ[1] : SSet.{u+1})
            (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val =
        (fst (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ▷ (Δ[1] : SSet.{u+1})) ≫
          edgeTriangleMap ≫ targetRestrictionTriangle p q i ≫ CZ ∧
      transportEnd (fatJoin (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) coherentIso.x₀ ≫ V_edge =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) (Δ[1] : SSet.{u+1})
          (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val ∧
      (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ V_edge =
        (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T_tri ∧
      (fatJoinInr (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ▷ coherentIso.{u+1}) ≫ V_edge = W ∧
      transportEnd (fatJoin (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) coherentIso.x₁ ≫ V_edge =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm eσ.edge) (Δ[1] : SSet.{u+1}) v₁_edge).val ∧
      transportEnd (Δ[1] : SSet.{u+1}) coherentIso.x₀ ≫ H_base = v₁_edge ∧
      transportEnd (Δ[1] : SSet.{u+1}) coherentIso.x₁ ≫ H_base =
        SSet.yonedaEquiv.symm k₁'.edge ≫ fatBoundaryBaseMap eσ ∧
      (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ H_base =
        fst (Δ[0] : SSet.{u+1}) coherentIso.{u+1} ≫ pointClass aσ ≫ fatBoundaryBaseMap eσ := by
  intro hp hq p q CZ e₀ eσ aσ
  let : Fibration p := hp
  let : Fibration q := hq
  let : (modelObject R.Y).KanComplex := (isFibrant_iff _).1 (modelObject_bifibrant R.Y).2
  let : (modelObject R.Z).KanComplex := (isFibrant_iff _).1 (modelObject_bifibrant R.Z).2
  let D := pointSlice spaces.{u} z
  let A₀ := universalSource p q i
  -- Step 1: Obtain `L₀` from `exists_initialRestrictionTargetEdge` at `J = CZ`
  have hCZ : categoricalEquivalences CZ := categoricalEquivalences.comp_mem _ _
    (ambientSliceChart_equivalence R.Z) (categoricalEquivalences.of_isIso _)
  obtain ⟨L₀, hL₀_eq, hL₀_up, hL₀_end, hL₀_fin, _, hL₀_tri⟩ :=
    exists_initialRestrictionTargetEdge p q i CZ hCZ
  -- Build `s₀'` directly from `exists_strictHemispherePointInSlice` so its restriction equals `stdSimplex.δ 1 ≫ L₀`!
  let m₀ := fst A₀.val.left (Δ[0] : SSet.{u})
  have hm₀ : m₀ ≫ strictSphereBase p q i = fst _ _ ≫ A₀.val.hom := rfl
  obtain ⟨w_src, w_tgt, b_pt, s_pt, t_pt, hb_pt, hs_pt, ht_pt, hst_pt⟩ :=
    exists_strictHemispherePointInSlice p q CZ A₀ i m₀ hm₀
  let a₀' : (boundarySlice e₀) _⦋0⦌ := SSet.yonedaEquiv b_pt
  have ha₀'_pt : pointClass a₀' = b_pt := by
    change SSet.const (SSet.yonedaEquiv b_pt) = b_pt
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have ha₀' : strictHemisphereLastPoint p q i CZ a₀' := by
    unfold strictHemisphereLastPoint; dsimp only; rw [ha₀'_pt]; exact hb_pt
  let iso_base : Over.mk (pointClass a₀') ⟶ Over.mk b_pt :=
    Over.homMk (𝟙 _) (by rw [Category.id_comp]; exact ha₀'_pt.symm)
  let s₀' : Over.mk (pointClass a₀') ⟶ fatHemisphereSourceInSlice e₀ i := iso_base ≫ s_pt
  have hs₀'_eval : (s₀'.left ≫ fatSourceUnbased e₀ i) ≫ fatHemisphereSourceEvaluation e₀ i =
      pointClass a₀' ≫ fatBoundaryBaseMap e₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap e₀) (Over.w s₀')
  have hs₀'_eq_L₀ : (s₀' ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫ fatTargetUnbased e₀ i =
      stdSimplex.δ (1 : Fin 2) ≫ L₀ := by
    have hfat : (s₀' ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫ fatTargetUnbased e₀ i =
        t_pt.left ≫ pullback.fst _ _ := by
      change ((iso_base ≫ s_pt) ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
        pullback.fst _ _ = _
      rw [Category.assoc, hst_pt]
      change (𝟙 _ ≫ t_pt.left) ≫ pullback.fst _ _ = _
      rw [Category.id_comp]
    rw [hfat, ht_pt]
    apply pullback.hom_ext
    · change _ ≫ fatTargetUpper (targetChartEdge p q CZ) i =
        (stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetUpper (targetChartEdge p q CZ) i
      rw [hL₀_up]
      dsimp only [strictUpperCoordinate, coherentHemisphereTarget, fatTargetUpper]
      rw [pullback.lift_fst]
    · change _ ≫ fatTargetEquator (targetChartEdge p q CZ) i =
        (stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetEquator (targetChartEdge p q CZ) i
      rw [hL₀_eq]
      dsimp only [strictEquatorCoordinate, coherentHemisphereTarget, fatTargetEquator]
      rw [pullback.lift_snd]
  obtain ⟨U, W, hUπ, _, hUW, hU₀, hU₁, hW₀, hW₁⟩ :=
    R.exists_originalHemisphereFirstEdgeCylinder_retained σ i F Hc hHc J' hJ' a₀' ha₀'
  obtain ⟨T_tri, ht₀, ht₁, htU, htW⟩ := exists_lastVertexTriangleTransport U W hUW
    (nativeLastTriangle e₀ a₀') (nativeLastTriangle eσ aσ) hU₀ hU₁ hW₀ hW₁
  let V := (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T_tri
  have hVbase : (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W := by
    dsimp only [V]
    rw [← comp_whiskerRight_assoc, fatLastTriangle_inr, htW]
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀'
  have h₁ := fatBoundaryBaseMap_identity_triangle eσ aσ
  have hV₀_pt : transportEnd _ coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
        (pointClass a₀' ≫ fatBoundaryBaseMap e₀)).val := by
    dsimp only [V]
    rw [transportEnd_natural_assoc, ht₀, h₀.2]
  have hV₁_pt : transportEnd _ coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm eσ.edge) _
        (pointClass aσ ≫ fatBoundaryBaseMap eσ)).val := by
    dsimp only [V]
    rw [transportEnd_natural_assoc, ht₁, h₁.2]
  obtain ⟨H, G, s, H₀, G₀, Hj, Gj, Hb, Gb, H₁, G₁, _, hrestEq, hrestUp⟩ :=
    exists_fatHemisphereTransport_atIdentity_retained e₀ eσ i (s₀'.left ≫ fatSourceUnbased e₀ i) aσ
      W (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hVbase (hV₀_pt.trans (by rw [hs₀'_eval])) hV₁_pt
  -- Joint-cone finality for `s`
  have hGstart : transportEnd _ coherentIso.x₀ ≫ G =
      coherentFamilyCone (A := A₀) (C := midBoundaryObj q) CZ
        ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i + 1))
          (strictSphereEnriched p q A₀ i m₀ hm₀)) := by
    rw [G₀]
    have hsp : (s₀'.left ≫ fatSourceUnbased e₀ i) = s_pt.left ≫ pullback.fst _ _ := by
      change (𝟙 _ ≫ s_pt.left) ≫ pullback.fst _ _ = _
      rw [Category.id_comp]
    rw [hsp, hs_pt]
    dsimp only [coherentHemisphereSource, fatSourceSphere, coherentFamilyClassifier]
    rw [pullback.lift_fst, Equiv.apply_symm_apply]
  have hs_final : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)) :=
    jointEnd_final eσ i aσ s (jointRestriction_trivial_of_retained i CZ p q hCZ eσ
      a₀' ha₀' aσ s G T_tri (retainedSphereCylinder_lastVertex i V H G Hj Gj) hGstart ht₀ G₁.symm ht₁)
  -- Restrict `(H, G)` to `(A_res, B_res)` and apply `exists_fatTargetEdgeTransport` to `L₀`!
  let A_res := (fatJoin.map (𝟙 _) (equatorLower i ▷ (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ H
  let B_res := (fatJoin.map (𝟙 _) (upperSphere i) ▷ coherentIso.{u+1}) ≫ G
  have hAres₀ : transportEnd _ coherentIso.x₀ ≫ A_res =
      (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) _
        ((stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetEquator e₀ i)).val := by
    rw [← hs₀'_eq_L₀]
    dsimp only [A_res]
    rw [transportEnd_natural_assoc, H₀]
    change fatJoin.map (𝟙 _) (equatorLower i ▷ _) ≫
        (fatOvercategoryHomEquiv _ _ ((s₀'.left ≫ fatSourceUnbased e₀ i) ≫ fatSourceLower e₀ i)).val = _
    rw [← fatRestrict_probe (equatorLower i ▷ _) (cylinderDiagram_map e₀ (equatorLower i))]
    congr 2
    have hfat : (fatHemisphereRestrictionInSlice e₀ i).left ≫ fatTargetUnbased e₀ i =
        fatSourceUnbased e₀ i ≫ fatHemisphereRestriction e₀ i := pullback.lift_fst _ _ _
    simp only [Over.comp_left, Category.assoc]
    rw [reassoc_of% hfat, fatHemisphereRestriction, fatTargetEquator, pullback.lift_snd]
  have hBres₀ : transportEnd _ coherentIso.x₀ ≫ B_res =
      (fatOvercategoryHomEquiv (SSet.const _ : Upper i ⟶ D) _
        ((stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetUpper e₀ i)).val := by
    rw [← hs₀'_eq_L₀]
    dsimp only [B_res]
    rw [transportEnd_natural_assoc, G₀]
    change fatJoin.map (𝟙 _) (upperSphere i) ≫
        (fatOvercategoryHomEquiv _ _ ((s₀'.left ≫ fatSourceUnbased e₀ i) ≫ fatSourceSphere e₀ i)).val = _
    rw [← fatRestrict_probe (upperSphere i) (SSet.comp_const _ _)]
    congr 2
    have hfat : (fatHemisphereRestrictionInSlice e₀ i).left ≫ fatTargetUnbased e₀ i =
        fatSourceUnbased e₀ i ≫ fatHemisphereRestriction e₀ i := pullback.lift_fst _ _ _
    simp only [Over.comp_left, Category.assoc]
    rw [reassoc_of% hfat, fatHemisphereRestriction, fatTargetUpper, pullback.lift_fst]
  have hAres₁ : transportEnd _ coherentIso.x₁ ≫ A_res =
      (fatOvercategoryHomEquiv (cylinderDiagram eσ (Equator i)) _
        ((s ≫ fatHemisphereRestrictionInSlice eσ i).left ≫
          fatTargetUnbased eσ i ≫ fatTargetEquator eσ i)).val := by
    dsimp only [A_res]
    rw [transportEnd_natural_assoc, ← H₁, hrestEq, fatCylinderRestrict, fatRestrict_probe]
    rfl
  have hBres₁ : transportEnd _ coherentIso.x₁ ≫ B_res =
      (fatOvercategoryHomEquiv (SSet.const _ : Upper i ⟶ D) _
        ((s ≫ fatHemisphereRestrictionInSlice eσ i).left ≫
          fatTargetUnbased eσ i ≫ fatTargetUpper eσ i)).val := by
    dsimp only [B_res]
    rw [transportEnd_natural_assoc, ← G₁, hrestUp, sphereUp, fatRestrict_probe]
    rfl
  have hAres_j : (fatJoin.map (𝟙 _) (equatorLastEdge i) ▷ coherentIso.{u+1}) ≫ A_res = V := by
    dsimp only [A_res]
    rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.id_comp]
    have he : equatorLastEdge.{u+1} i ≫ (equatorLower i ▷ (Δ[1] : SSet.{u+1})) = lowerLastEdge i := by
      simp [equatorLastEdge, lowerLastEdge]
    rw [he]; exact Hj
  have hBres_j : (fatJoin.map (𝟙 _) (equatorUpper i) ▷ coherentIso.{u+1}) ≫ B_res =
      (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1})) ▷
        coherentIso.{u+1}) ≫ A_res := by
    dsimp only [A_res, B_res]
    rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.id_comp,
      ← (isPushout_hemispheres i).w,
      show fatJoin.map (𝟙 _) (equatorLower i ≫ lowerSphere i) =
        fatJoin.map (𝟙 _) (equatorLower i) ≫ fatJoin.map (𝟙 _) (lowerSphere i) by
          rw [← fatJoin.map_comp, Category.id_comp],
      comp_whiskerRight_assoc, Gj, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← fatJoin.map_comp, ← fatJoin.map_comp, Category.id_comp]
    exact congrArg (fun m ↦ (fatJoin.map (𝟙 _) m ▷ coherentIso.{u+1}) ≫ H)
      (SSet.ι₁_comp (equatorLower i)).symm
  have hAres_b : (fatJoinInr _ (Equator i ⊗ (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ A_res =
      (snd (Equator i) _ ▷ coherentIso.{u+1}) ≫ W := by
    dsimp only [A_res]
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc, Hb,
      ← comp_whiskerRight_assoc, whiskerRight_snd]
  have hBres_b : (fatJoinInr _ (Upper i) ▷ coherentIso.{u+1}) ≫ B_res =
      ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
        coherentIso.{u+1}) ≫ W := by
    dsimp only [B_res]
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc, Gb,
      ← comp_whiskerRight_assoc, ← Category.assoc]
    congr 2
  have hV₀_L₀ : transportEnd _ coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
        ((stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatHemisphereTargetEvaluation e₀ i)).val := by
    rw [hV₀_pt, ← hs₀'_eq_L₀, Category.assoc, pullback.condition, ← Category.assoc]
    change _ = (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
      (((s₀' ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
        (fatHemisphereTargetInSlice e₀ i).hom) ≫ fatBoundaryBaseMap e₀)).val
    rw [Over.w (s₀' ≫ fatHemisphereRestrictionInSlice e₀ i)]
    rfl
  obtain ⟨V_edge, v₁_edge, b', k₁', H_base, w_b', L₁,
      hVe₀, hVe_start, hVe_base, hv₁_val, hHb₀, hHb₁, hHb_start,
      hL₁_hom, hL₁_δ₁, hL₁_δ₀, hfin_iff⟩ :=
    exists_fatTargetEdgeTransport e₀ eσ i aσ (s ≫ fatHemisphereRestrictionInSlice eσ i)
      L₀ W (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hVbase hV₀_L₀ hV₁_pt
      A_res B_res hAres₀ hBres₀ hAres₁ hBres₁ hAres_j hBres_j hAres_b hBres_b
  have hw_b'_final : SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased eσ i)) :=
    hfin_iff.1 hL₀_fin
  exact ⟨s, b', k₁', w_b', L₁, L₀, U, W, T_tri, V_edge, v₁_edge, H_base,
    hs_final, hw_b'_final, hL₁_hom, hL₁_δ₁, hL₁_δ₀, hUπ, hUW, htU, hL₀_tri,
    hVe₀, hVe_start, hVe_base, hv₁_val, hHb₀, hHb₁, hHb_start⟩

set_option maxHeartbeats 3200000 in
/-- Unconditional arbitrary-degree (`∀ i : ℕ`, no terminality) construction of
a joint-final source `s`, a final target cone `w_b'`, an isomorphism
`φ : HomotopyCategory.mk bσ ≅ HomotopyCategory.mk b'`, and a target restriction
edge `L₁` over `k₁' : Edge aσ b'` matching `representedEdge M.restriction ≫ φ`. -/
theorem CommonKanTriangle.exists_shiftedRestrictionEdge
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F)
    (M : letI := R.pFibration; letI := R.qFibration
      OriginalStrictHemisphereDiagram σ (modelMap R.p) (modelMap R.q) i J') :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let eσ := triangleEdgeInSlice σ
    let aσ := strictChartVertex J' (strictHemisphereSource p q i)
    let bσ := strictChartVertex J' (strictHemisphereTarget p q i)
    ∃ (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
      (b' : (boundarySlice eσ) _⦋0⦌)
      (φ : HomotopyCategory.mk bσ ≅ HomotopyCategory.mk b')
      (k₁' : Edge aσ b')
      (w_b' : Over.mk (pointClass b') ⟶ fatHemisphereTargetInSlice eσ i)
      (L₁ : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left),
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)) ∧
      HomotopyCategory.homMk (representedEdge M.restriction) ≫ φ.hom =
        HomotopyCategory.homMk k₁' ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b'.left ≫ fatTargetUnbased eσ i)) ∧
      L₁ ≫ (fatHemisphereTargetInSlice eσ i).hom = SSet.yonedaEquiv.symm k₁'.edge ∧
      stdSimplex.δ 1 ≫ L₁ = (s ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L₁ = w_b'.left := by
  intro hp hq p q eσ aσ bσ
  let : Fibration p := hp
  let : Fibration q := hq
  let : (modelObject R.Y).KanComplex := (isFibrant_iff _).1 (modelObject_bifibrant R.Y).2
  let : (modelObject R.Z).KanComplex := (isFibrant_iff _).1 (modelObject_bifibrant R.Z).2
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
  let π := simplicialOvercategoryProjection (pointClass z)
  obtain ⟨s, b', k₁', w_b', L₁, L₀, U, W, T_tri, V_edge, v₁_edge, H_base,
      hs_final, hw_b'_final, hL₁_hom, hL₁_δ₁, hL₁_δ₀, hUπ, hUW, htU, hL₀_tri,
      hVe₀, hVe_start, hVe_base, hv₁_val, hHb₀, hHb₁, hHb_start⟩ :=
    R.exists_initialTransportedTargetEdge σ i F Hc hHc J' hJ'
  -- Step 2: Build the two squares `S₁, S₂ : Δ[1] ⊗ Δ[1] ⟶ M_corr.total` in
  -- `M_corr := slicePullbackCorrespondence (edgeMap R.jX)`!
  let M_corr := slicePullbackCorrespondence (edgeMap R.jX)
  let pM := M_corr.projection
  have hpM_cart : IsCartesianFibration pM :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint spaces.{u} 1)
      (edgeMap R.jX)) spaces_arrowTarget_isCartesianFibration
  let : InnerFibration pM := hpM_cart.innerFibration
  let : M_corr.total.Quasicategory := quasicategory_of_innerFibration pM
  let cast0 : pointSlice spaces.{u} x ≅
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0) :=
    eqToIso (congrArg simplicialOvercategory (endpoint_zero R.jX).symm)
  let cast1 : pointSlice spaces.{u} (ambientVertex R.X) ≅
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) :=
    eqToIso (congrArg simplicialOvercategory (endpoint_one R.jX).symm)
  let fib0Iso : fixedTargetArrowFiber (pointClass x) ≅
      pullback pM (stdSimplex.δ (1 : Fin 2)) :=
    eqToIso (congrArg fixedTargetArrowFiber (endpoint_zero R.jX).symm) ≪≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint spaces.{u} 1)
        (edgeMap R.jX) 0).symm ≪≫
      pbCastIso pM stdSimplex.δ_one_eq_const.symm
  let fib1Iso : fixedTargetArrowFiber (pointClass (ambientVertex R.X)) ≅
      pullback pM (stdSimplex.δ (0 : Fin 2)) :=
    eqToIso (congrArg fixedTargetArrowFiber (endpoint_one R.jX).symm) ≪≫
      (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint spaces.{u} 1)
        (edgeMap R.jX) 1).symm ≪≫
      pbCastIso pM stdSimplex.δ_zero_eq_const.symm
  have hfib0_fst : fib0Iso.hom ≫ pullback.fst pM (stdSimplex.δ (1 : Fin 2)) ≫
      pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) =
      pullback.fst (arrowEndpoint spaces.{u} 1) (pointClass x) := by
    dsimp only [fib0Iso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [pbCastIso_hom_fst_assoc pM stdSimplex.δ_one_eq_const.symm]
    have h := SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst
      (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) 0
    have h' : (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint spaces.{u} 1)
        (edgeMap R.jX) 0).inv ≫
        pullback.fst pM (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) =
        pullback.fst (arrowEndpoint spaces.{u} 1) (edgeEndpointPoint (edgeMap R.jX) 0) := by
      change (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 0).inv ≫
        pullback.fst (pullback.snd _ _) _ ≫ pullback.fst _ _ = _
      rw [← h, Iso.inv_hom_id_assoc]
    rw [h']
    exact fixedTarget_fst_cast (endpoint_zero R.jX).symm
  have hfib1_fst : fib1Iso.hom ≫ pullback.fst pM (stdSimplex.δ (0 : Fin 2)) ≫
      pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) =
      pullback.fst (arrowEndpoint spaces.{u} 1) (pointClass (ambientVertex R.X)) := by
    dsimp only [fib1Iso]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [pbCastIso_hom_fst_assoc pM stdSimplex.δ_zero_eq_const.symm]
    have h := SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst
      (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) 1
    have h' : (SimplicialCorrespondence.edgeEndpointFiberIso (arrowEndpoint spaces.{u} 1)
        (edgeMap R.jX) 1).inv ≫
        pullback.fst pM (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) =
        pullback.fst (arrowEndpoint spaces.{u} 1) (edgeEndpointPoint (edgeMap R.jX) 1) := by
      change (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 1).inv ≫
        pullback.fst (pullback.snd _ _) _ ≫ pullback.fst _ _ = _
      rw [← h, Iso.inv_hom_id_assoc]
    rw [h']
    exact fixedTarget_fst_cast (endpoint_one R.jX).symm
  -- Square 1: `S₁ = (k_X ▷ Δ[1]) ≫ Hc.hom`
  have hres_src : stdSimplex.δ (1 : Fin 2) ≫ edgeMap (strictRestrictionEdge p q i) =
      pointClass (sliceVertex (strictHemisphereSource p q i)) :=
    (strictRestrictionEdge p q i).δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hres_tgt : stdSimplex.δ (0 : Fin 2) ≫ edgeMap (strictRestrictionEdge p q i) =
      pointClass (sliceVertex (strictHemisphereTarget p q i)) :=
    (strictRestrictionEdge p q i).δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  let k_X : (Δ[1] : SSet.{u+1}) ⟶ simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) :=
    edgeMap (strictRestrictionEdge p q i) ≫ ambientSliceChart R.X ≫ cast1.hom
  let S₁ : (Δ[1] : SSet.{u+1}) ⊗ (Δ[1] : SSet.{u+1}) ⟶ M_corr.total :=
    (k_X ▷ (Δ[1] : SSet.{u+1})) ≫ Hc.hom
  have hS₁_proj : S₁ ≫ pM = snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) := by
    dsimp only [S₁]
    rw [Category.assoc, Hc.over, whiskerRight_snd]
  -- Square 2: `S₂` from `V_edge ≫ π`
  let Q_edge : (Δ[1] : SSet.{u+1}) ⊗ ((Δ[1] : SSet.{u+1}) ⊗ (Δ[1] : SSet.{u+1})) ⟶ spaces.{u} :=
    lift
      (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
        fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
        fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
      (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) ≫ V_edge ≫ π
  have hQ_cod : curry Q_edge ≫ arrowEndpoint spaces.{u} 1 =
      snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ≫ edgeMap R.jX := by
    rw [curry_arrowEndpoint]
    dsimp only [Q_edge]
    rw [← Category.assoc]
    have h1 : leftCylinderEndpoint 1 ((Δ[1] : SSet.{u+1}) ⊗ (Δ[1] : SSet.{u+1})) ≫
        lift
          (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
            fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
            fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
          (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) =
        snd _ _ ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2))
          coherentIsoBackward ≫ (fatJoinInr (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ▷ coherentIso.{u+1}) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc,
          show leftCylinderEndpoint 1 ((Δ[1] : SSet.{u+1}) ⊗ (Δ[1] : SSet.{u+1})) ≫
              lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) =
            lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.ι₁ by
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · simp [leftCylinderEndpoint, SSet.ι₁]
              · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp [leftCylinderEndpoint, SSet.ι₁, SSet.comp_const],
          Category.assoc, ι₁_fatJoinCylinder_assoc, lift_snd_assoc, fatJoin.inr_map]
        simp only [lift_fst_assoc, whiskerRight_fst, Category.assoc]
        rw [← Category.assoc (snd _ _)]
        exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2) ≫ fatJoinInr _ _)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp [leftCylinderEndpoint]
    rw [h1, Category.assoc, Category.assoc, reassoc_of% hVe_base]
    have h2 : lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2))
          coherentIsoBackward ≫ W ≫ π = edgeMap R.jX := by
      have hW_U : lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2))
            coherentIsoBackward ≫ W =
          leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U := by
        rw [← Category.assoc,
          show lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2))
              coherentIsoBackward =
            lift (SSet.stdSimplex.isTerminalObj₀.from _) coherentIsoBackward ≫
              (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, ← hUW, ← Category.assoc]
        congr 1
      rw [← Category.assoc, hW_U, Category.assoc, Category.assoc, hUπ]
      exact (replacementSquareOf_spec spaces_arrowTarget_isCartesianFibration R.jX R.jXEquivalence
        Hc hHc _).2.2.1
    rw [h2]
  let S₂ : (Δ[1] : SSet.{u+1}) ⊗ (Δ[1] : SSet.{u+1}) ⟶ M_corr.total :=
    pullback.lift (curry Q_edge) (snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) hQ_cod
  have hS₂_proj : S₂ ≫ pM = snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) := pullback.lift_snd _ _ _
  -- Check `hleft : leftCylinderEndpoint 0 Δ[1] ≫ S₁ = leftCylinderEndpoint 0 Δ[1] ≫ S₂`!
  have hleft : leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ S₁ =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ S₂ := by
    apply pullback.hom_ext
    · apply uncurry_inj
      -- Compute LHS uncurry = `replacementSquareOf R.jX Hc (pointClass (sliceVertex A) ≫ ambientSliceChart R.X)`
      have hL : uncurry ((leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ S₁) ≫
            pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX)) =
          replacementSquareOf R.jX Hc
            (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) := by
        dsimp only [S₁, replacementSquareOf]
        congr 1
        simp only [Category.assoc]
        rw [← Category.assoc (leftCylinderEndpoint 0 _)]
        refine congrArg (· ≫ Hc.hom ≫ pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX)) ?_
        have h0 : leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ (k_X ▷ Δ[1]) =
            lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) ≫ k_X)
              (𝟙 (Δ[1] : SSet.{u+1})) := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [h0]
        dsimp only [k_X]
        rw [reassoc_of% hres_src]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [IntervalCorrespondence.intervalEdge, lift_fst]
          rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u+1})),
            ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
          rfl
        · simp [IntervalCorrespondence.intervalEdge]
      -- Compute RHS uncurry = `((Δ[1] ◁ coherentIsoBackward) ≫ U ≫ π) = replacementSquareOf ...`
      have hR : uncurry ((leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ S₂) ≫
            pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX)) =
          replacementSquareOf R.jX Hc
            (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) := by
        rw [Category.assoc, pullback.lift_fst, uncurry_natural_left, uncurry_curry, ← hUπ]
        dsimp only [Q_edge]
        rw [← Category.assoc]
        have hfat0 : ((Δ[1] : SSet.{u+1}) ◁ leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1})) ≫
            lift
              (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
                fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
                fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
              (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) ≫ V_edge =
            ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U := by
          have h1 : ((Δ[1] : SSet.{u+1}) ◁ leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1})) ≫
              lift
                (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
                  fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
                  fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
                (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) =
              ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫
              (j01Map.{u+1} ▷ coherentIso.{u+1}) ≫
              (fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [lift_fst, whiskerRight_fst, whiskerRight_fst_assoc,
                whiskerLeft_fst_assoc, Category.assoc]
              rw [← fatJoin.map_comp, Category.id_comp, Category.comp_id,
                fatJoin.cylinder_map, fatJoin.cylinder_map]
              simp only [← Category.assoc]
              refine congrArg (· ≫ fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) ?_
              apply CartesianMonoidalCategory.hom_ext
              · apply CartesianMonoidalCategory.hom_ext
                · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const, SSet.comp_const]
                · simp only [Category.assoc, whiskerRight_fst,
                    tensorHom_snd, lift_fst_assoc, lift_snd_assoc]
                  rw [← Category.assoc, ← Category.assoc]
                  exact congrArg (· ≫ stdSimplex.δ (1 : Fin 2))
                    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
              · simp
            · simp [leftCylinderEndpoint]
          rw [← Category.assoc, h1, Category.assoc, Category.assoc, hVe_start,
            ← comp_whiskerRight_assoc, j01Map_comp_fatLastTriangle, htU]
        rw [Category.assoc ((Δ[1] : SSet.{u+1}) ◁ _)]
        exact (reassoc_of% hfat0) π
      exact hL.trans hR.symm
    · change leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ S₁ ≫ pM =
        leftCylinderEndpoint 0 (Δ[1] : SSet.{u+1}) ≫ S₂ ≫ pM
      rw [hS₁_proj, hS₂_proj]
  -- Check `hr₁` and `hr₂`: both right vertical edges are `pM`-Cartesian!
  have hr₁ : IsCartesianEdge pM (leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ S₁) := by
    dsimp only [S₁]
    rw [← Category.assoc,
      show leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ (k_X ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv
          (pointClass (sliceVertex (strictHemisphereTarget p q i)) ≫
            ambientSliceChart R.X ≫ cast1.hom)) by
        have h1 : leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ (k_X ▷ Δ[1]) =
            lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) ≫ k_X)
              (𝟙 (Δ[1] : SSet.{u+1})) := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
        rw [h1]
        dsimp only [k_X]
        rw [reassoc_of% hres_tgt]
        apply CartesianMonoidalCategory.hom_ext
        · simp only [IntervalCorrespondence.intervalEdge, lift_fst]
          rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u+1})),
            ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
        · simp [IntervalCorrespondence.intervalEdge]]
    exact hHc _
  have hr₂ : IsCartesianEdge pM (leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ S₂) := by
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint spaces.{u} 1)
      (edgeMap R.jX))
    -- Factor `(leftCylinderEndpoint 1 Δ[1] ≫ S₂) ≫ pullback.fst` through `coherentIsoBackward`!
    let γ_arr : coherentIso.{u+1} ⟶ (ihom (Δ[1] : SSet.{u+1})).obj spaces.{u} :=
      curry (lift
        (lift (lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2))
            (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
          fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
          fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
        (snd _ _) ≫ V_edge ≫ π)
    have hfac : (leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ S₂) ≫
        pullback.fst (arrowEndpoint spaces.{u} 1) (edgeMap R.jX) =
        coherentIsoBackward ≫ γ_arr := by
      apply uncurry_inj
      rw [Category.assoc, pullback.lift_fst, uncurry_natural_left, uncurry_natural_left,
        uncurry_curry, uncurry_curry]
      dsimp only [Q_edge]
      rw [← Category.assoc _ _ (V_edge ≫ π), ← Category.assoc _ _ (V_edge ≫ π)]
      refine congrArg (· ≫ V_edge ≫ π) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
        simp only [← Category.assoc]
        refine congrArg (· ≫ fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2))) ?_
        refine congrArg (· ≫ fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1})) ?_
        apply CartesianMonoidalCategory.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      · simp [leftCylinderEndpoint]
    rw [hfac]
    have hIso_bw : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv coherentIsoBackward.{u+1}))) := by
      have : IsIso (HomotopyCategory.homMk coherentIso.hom.{u+1}) :=
        (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
      have hsw_inv : coherentIsoSwap.{u+1} ≫ coherentIsoSwap.{u+1} = 𝟙 _ := by
        apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro g_s
        exact CategoryTheory.Functor.ext
          (fun j ↦ by
            change Codiscrete.mk (ULift.up (!(!((g_s.obj j).as.down)))) = g_s.obj j
            rcases g_s.obj j with ⟨⟨b⟩⟩
            cases b <;> rfl)
          (by intros; apply Subsingleton.elim)
      have hsw : coherentIsoBackward.{u+1} =
          SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ coherentIsoSwap := by
        rw [← coherentIsoBackward_swap, Category.assoc, hsw_inv, Category.comp_id]
      have h1 : IsIso (HomotopyCategory.homMk (coherentIso.hom.{u+1}.map coherentIsoSwap)) := by
        rw [← mapHomotopyCategory_map_homMk]
        exact (mapHomotopyCategory coherentIsoSwap).map_isIso _
      exact isIso_homMk_of_edge_eq (coherentIso.hom.map coherentIsoSwap)
        (Edge.mk' (SSet.yonedaEquiv coherentIsoBackward)) (by
          rw [Edge.mk'_edge, hsw, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl) h1
    let e_arr := Edge.mk' (SSet.yonedaEquiv (coherentIsoBackward ≫ γ_arr))
    have hIso_arr : IsIso (HomotopyCategory.homMk e_arr) := by
      have h1 : IsIso (HomotopyCategory.homMk
          ((Edge.mk' (SSet.yonedaEquiv coherentIsoBackward.{u+1})).map γ_arr)) := by
        rw [← mapHomotopyCategory_map_homMk]
        exact (mapHomotopyCategory γ_arr).map_isIso _
      exact isIso_homMk_of_edge_eq _ e_arr (by
        rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]) h1
    let : InnerFibration (arrowEndpoint spaces.{u} 1) :=
      spaces_arrowTarget_isCartesianFibration.innerFibration
    have hcart := ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map
      (arrowEndpoint spaces.{u} 1) e_arr).1 hIso_arr).1
    rwa [Edge.mk'_edge, Equiv.symm_apply_apply] at hcart
  -- Check bottom and top edges of `S₁` and `S₂`!
  let e_res_X : (Δ[1] : SSet.{u+1}) ⟶ pullback pM (stdSimplex.δ (0 : Fin 2)) :=
    edgeMap (strictRestrictionEdge p q i) ≫ ambientSliceChart R.X ≫
      overcategoryToFixedTargetArrowFiber (pointClass (ambientVertex R.X)) ≫ fib1Iso.hom
  let e_res_0 : (Δ[1] : SSet.{u+1}) ⟶ pullback pM (stdSimplex.δ (1 : Fin 2)) :=
    edgeMap (strictRestrictionEdge p q i) ≫ J' ≫ triangleBoundaryProjection σ ≫
      overcategoryToFixedTargetArrowFiber (pointClass x) ≫ fib0Iso.hom
  let e_v1_0 : (Δ[1] : SSet.{u+1}) ⟶ pullback pM (stdSimplex.δ (1 : Fin 2)) :=
    v₁_edge ≫ fatBoundaryBaseToArrowFiber σ ≫ fib0Iso.hom
  have hcast_ot_inv {p₁ p₂ : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}} (heq : p₁ = p₂) :
      (eqToIso (congrArg simplicialOvercategory heq)).inv ≫
        overcategoryToFixedTargetArrowFiber p₁ ≫
        (eqToIso (congrArg fixedTargetArrowFiber heq)).hom =
      overcategoryToFixedTargetArrowFiber p₂ := by
    subst heq; simp
  have hcast_ot_hom {p₁ p₂ : (Δ[0] : SSet.{u+1}) ⟶ spaces.{u}} (heq : p₁ = p₂) :
      (eqToIso (congrArg simplicialOvercategory heq)).hom ≫
        overcategoryToFixedTargetArrowFiber p₂ =
      overcategoryToFixedTargetArrowFiber p₁ ≫
        (eqToIso (congrArg fixedTargetArrowFiber heq)).hom := by
    subst heq; simp
  have hS₁_bot : SSet.ι₀ ≫ S₁ = e_res_0 ≫ pullback.fst pM (stdSimplex.δ (1 : Fin 2)) := by
    dsimp only [S₁, e_res_0]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
    change k_X ≫ IntervalCorrespondence.intervalFace _ 0 ≫ Hc.hom = _
    rw [Hc.atSource, ← Category.assoc k_X, Category.assoc]
    have hF_J : edgeMap (strictRestrictionEdge p q i) ≫ J' ≫ triangleBoundaryProjection σ =
        k_X ≫ F ≫ cast0.inv := by
      rw [hJ']
      dsimp only [k_X, typedSlicePullback, cast1, cast0]
      simp only [Category.assoc]
      rfl
    simp only [Category.assoc]
    rw [← Category.assoc J', ← Category.assoc (edgeMap _), hF_J]
    dsimp only [M_corr, slicePullbackCorrespondence, fib0Iso, cast0]
    simp only [IntervalCorrespondence.sourceInclusion, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [pbCastIso_hom_fst pM stdSimplex.δ_one_eq_const.symm,
      ← Category.assoc (overcategoryToFixedTargetArrowFiber (pointClass x)),
      ← Category.assoc (eqToIso _).inv, hcast_ot_inv (endpoint_zero R.jX).symm]
    rfl
  have hS₁_top : SSet.ι₁ ≫ S₁ = e_res_X ≫ pullback.fst pM (stdSimplex.δ (0 : Fin 2)) := by
    dsimp only [S₁, e_res_X]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc]
    change k_X ≫ IntervalCorrespondence.intervalFace _ 1 ≫ Hc.hom = _
    rw [Hc.atTarget]
    dsimp only [M_corr, slicePullbackCorrespondence, fib1Iso, cast1, k_X]
    simp only [IntervalCorrespondence.targetInclusion, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [pbCastIso_hom_fst pM stdSimplex.δ_zero_eq_const.symm,
      ← Category.assoc (eqToIso _).hom, hcast_ot_hom (endpoint_one R.jX).symm]
    simp only [Category.assoc]
    rfl
  have hS₂_bot : SSet.ι₀ ≫ S₂ = e_v1_0 ≫ pullback.fst pM (stdSimplex.δ (1 : Fin 2)) := by
    apply pullback.hom_ext
    · apply uncurry_inj
      dsimp only [e_v1_0]
      simp only [Category.assoc]
      rw [pullback.lift_fst, hfib0_fst,
        fatBoundaryBaseToArrowFiber_uncurry σ v₁_edge, uncurry_natural_left, uncurry_curry]
      dsimp only [Q_edge]
      rw [← Category.assoc, ← hv₁_val]
      have hbot_eq : ((Δ[1] : SSet.{u+1}) ◁ SSet.ι₀) ≫
          lift
            (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
              fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
              fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
            (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) =
          lift (lift (snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}))
              (SSet.stdSimplex.isTerminalObj₀.from _)) (fst (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) ≫
          fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
          fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)) ≫
          transportEnd _ SSet.coherentIso.x₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_fst, transportEnd, Category.comp_id]
          rw [← Category.assoc, ← Category.assoc _ (fatJoinCylinder _ _)]
          refine congrArg (· ≫ fatJoinCylinder _ _ ≫ fatJoin.map (𝟙 _) (stdSimplex.δ (1 : Fin 2))) ?_
          apply CartesianMonoidalCategory.hom_ext
          · apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀]
            · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp [SSet.ι₀]
        · simp only [Category.assoc, lift_snd, transportEnd, SSet.ι₀, whiskerLeft_snd_assoc,
            lift_snd_assoc]
          rw [← Category.assoc (snd _ _), SSet.comp_const]
          exact const_comp_coherentIsoBackward_zero _
      rw [hbot_eq]
      simp only [Category.assoc]
      rfl
    · change (SSet.ι₀ ≫ S₂) ≫ pM = (e_v1_0 ≫ pullback.fst pM (stdSimplex.δ (1 : Fin 2))) ≫ pM
      rw [Category.assoc, hS₂_proj, Category.assoc, pullback.condition, SSet.ι₀, lift_snd,
        ← Category.assoc e_v1_0,
        stdSimplex.isTerminalObj₀.hom_ext (e_v1_0 ≫ pullback.snd pM (stdSimplex.δ (1 : Fin 2)))
          (stdSimplex.isTerminalObj₀.from _),
        stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hS₂_top : SSet.ι₁ ≫ S₂ = e_res_X ≫ pullback.fst pM (stdSimplex.δ (0 : Fin 2)) := by
    apply pullback.hom_ext
    · apply uncurry_inj
      dsimp only [e_res_X]
      simp only [Category.assoc]
      rw [pullback.lift_fst, hfib1_fst, overcategoryToFixedTargetArrowFiber]
      simp only [Category.assoc]
      rw [← Category.assoc (ambientSliceChart R.X), ← Category.assoc (edgeMap _),
        fatOvercategoryFixedTargetIso_hom_fst,
        ← Category.assoc (edgeMap _), fatOvercategoryHomEquiv_comparison,
        uncurry_natural_left, uncurry_curry]
      dsimp only [Q_edge]
      have htop_eval : ((Δ[1] : SSet.{u+1}) ◁ SSet.ι₁) ≫
          lift
            (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
              fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
              fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
            (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) ≫ V_edge ≫ π =
          lift (lift (snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}))
              (SSet.stdSimplex.isTerminalObj₀.from _)) (fst (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) ≫
          (fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
            fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)) ≫
            (transportEnd _ SSet.coherentIso.x₀ ≫ V_edge)) ≫ π := by
        have htop_eq : ((Δ[1] : SSet.{u+1}) ◁ SSet.ι₁) ≫
            lift
              (lift (lift (snd _ _ ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
                fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
                fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)))
              (snd _ _ ≫ snd _ _ ≫ coherentIsoBackward) =
            lift (lift (snd (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}))
                (SSet.stdSimplex.isTerminalObj₀.from _)) (fst (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1})) ≫
            fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
            fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)) ≫
            transportEnd _ SSet.coherentIso.x₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, lift_fst, transportEnd, Category.comp_id]
            rw [← Category.assoc, ← Category.assoc _ (fatJoinCylinder _ _)]
            refine congrArg (· ≫ fatJoinCylinder _ _ ≫ fatJoin.map (𝟙 _) (stdSimplex.δ (1 : Fin 2))) ?_
            apply CartesianMonoidalCategory.hom_ext
            · apply CartesianMonoidalCategory.hom_ext
              · simp [SSet.ι₁]
              · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp [SSet.ι₁]
          · simp only [Category.assoc, lift_snd, transportEnd, SSet.ι₁, whiskerLeft_snd_assoc,
              lift_snd_assoc]
            rw [← Category.assoc (snd _ _), SSet.comp_const]
            exact const_comp_coherentIsoBackward _
        rw [← Category.assoc _ _ (V_edge ≫ π), htop_eq]
        simp only [Category.assoc]
      rw [htop_eval, hVe₀]
      change _ ≫ (fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
        fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)) ≫
        (fatOvercategoryHomEquiv (edgeSimplex _) (Δ[1] : SSet.{u+1})
          (L₀ ≫ fatHemisphereTargetEvaluation _ i)).val) ≫ π = _
      rw [hL₀_tri]
      -- Now use `targetRestrictionTriangle_projection_eq_ambientSliceChart` + `fatJoinCylinder_comparison_deltaOne`!
      have hCZ_π : targetRestrictionTriangle p q i ≫ ambientSliceChart R.Z ≫
            eqToHom (congrArg (pointSlice spaces.{u}) R.target) ≫ π =
          targetRestrictionTriangle p q i ≫ ambientSliceChart R.Z ≫
            simplicialOvercategoryProjection (pointClass (ambientVertex R.Z)) := by
        have aux {z' : spaces.{u} _⦋0⦌} (hz : ambientVertex R.Z = z') :
            eqToHom (congrArg (pointSlice spaces.{u}) hz) ≫
              simplicialOvercategoryProjection (pointClass z') =
            simplicialOvercategoryProjection (pointClass (ambientVertex R.Z)) := by
          subst z'; simp
        rw [aux R.target]
      simp only [Category.assoc]
      rw [hCZ_π, targetRestrictionTriangle_projection_eq_ambientSliceChart R i,
        ← Category.assoc (fst _ _ ▷ _),
        ← fatJoinCylinder_comparison_deltaOne, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc]
    · change (SSet.ι₁ ≫ S₂) ≫ pM = (e_res_X ≫ pullback.fst pM (stdSimplex.δ (0 : Fin 2))) ≫ pM
      rw [Category.assoc, hS₂_proj, Category.assoc, pullback.condition, SSet.ι₁, lift_snd,
        ← Category.assoc e_res_X,
        stdSimplex.isTerminalObj₀.hom_ext (e_res_X ≫ pullback.snd pM (stdSimplex.δ (0 : Fin 2)))
          (stdSimplex.isTerminalObj₀.from _),
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
  -- Step 3: Apply `exists_edgeComparison_of_cartesianSquare` to `S₁` and `S₂`!
  let a₁_src := (pullback pM (stdSimplex.δ (1 : Fin 2))).δ (1 : Fin 2) (SSet.yonedaEquiv e_res_0)
  let b₁_tgt := (pullback pM (stdSimplex.δ (1 : Fin 2))).δ (0 : Fin 2) (SSet.yonedaEquiv e_res_0)
  let a₂_src := (pullback pM (stdSimplex.δ (1 : Fin 2))).δ (1 : Fin 2) (SSet.yonedaEquiv e_v1_0)
  let b₂_tgt := (pullback pM (stdSimplex.δ (1 : Fin 2))).δ (0 : Fin 2) (SSet.yonedaEquiv e_v1_0)
  let b₁_edge : Edge a₁_src b₁_tgt := Edge.mk' (SSet.yonedaEquiv e_res_0)
  let b₂_edge : Edge a₂_src b₂_tgt := Edge.mk' (SSet.yonedaEquiv e_v1_0)
  let t_edge := Edge.mk' (SSet.yonedaEquiv e_res_X)
  have hb_src_eq : a₁_src = a₂_src := by
    dsimp only [a₁_src, a₂_src]
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [e_res_0, e_v1_0]
    have hv₁_src : stdSimplex.δ (1 : Fin 2) ≫ v₁_edge = pointClass aσ ≫ fatBoundaryBaseMap eσ := by
      rw [← hHb₀, ← transportEnd_natural_assoc, hHb_start]
      change lift (𝟙 _) (SSet.const SSet.coherentIso.x₀) ≫ fst _ _ ≫ _ = _
      rw [lift_fst_assoc, Category.id_comp]
    rw [← Category.assoc (triangleBoundaryProjection σ), ← fatBoundaryBaseMap_comp_toArrowFiber σ,
      ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hres_src, ← Category.assoc (pointClass _),
      SSet.const_comp, ← Category.assoc (stdSimplex.δ (1 : Fin 2)), hv₁_src]
    rfl
  let b₂_edge' : Edge a₁_src b₂_tgt := b₂_edge.ofEq hb_src_eq.symm rfl
  obtain ⟨φ_v1, hφ_v1⟩ := exists_edgeComparison_of_cartesianSquare pM S₁ S₂ hS₁_proj hS₂_proj
    b₁_edge b₂_edge' t_edge t_edge
    (hS₁_bot.trans (by rw [Edge.mk'_edge, Equiv.symm_apply_apply]))
    (hS₂_bot.trans (by
      change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv e_v1_0) ≫ _
      rw [Equiv.symm_apply_apply]))
    (hS₁_top.trans (by rw [Edge.mk'_edge, Equiv.symm_apply_apply]))
    (hS₂_top.trans (by rw [Edge.mk'_edge, Equiv.symm_apply_apply]))
    hleft hr₁ hr₂ rfl
  -- Step 4: Compose with `homMk_coherentCylinder_comm` on `H_base ≫ fatBoundaryBaseToArrowFiber σ ≫ fib0Iso.hom`
  -- to replace `v₁_edge` by `k₁' ≫ fatBoundaryBaseMap eσ`!
  let : InnerFibration (pullback.snd pM (stdSimplex.δ (1 : Fin 2))) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback pM (stdSimplex.δ (1 : Fin 2)))
      ((innerFibration_iff pM).1 inferInstance))
  let : (pullback pM (stdSimplex.δ (1 : Fin 2))).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd pM (stdSimplex.δ (1 : Fin 2)))
  let G_fib : boundarySlice eσ ⟶ pullback pM (stdSimplex.δ (1 : Fin 2)) :=
    triangleBoundaryProjection σ ≫ overcategoryToFixedTargetArrowFiber (pointClass x) ≫ fib0Iso.hom
  have hG_fib_cat : categoricalEquivalences G_fib :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_of_trivialKanFibrations (triangleBoundaryProjection_trivialKanFibrations σ))
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (pointClass x))
        (categoricalEquivalences.of_isIso _))
  have ha₁_src_eq : G_fib.app _ aσ = a₁_src := by
    symm
    rw [← SSet.yonedaEquiv_const aσ, ← SSet.yonedaEquiv_comp]
    dsimp only [a₁_src]
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [e_res_0, G_fib]
    rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), hres_src, ← Category.assoc (pointClass _),
      SSet.const_comp]
  have hH_base_fib := homMk_coherentCylinder_comm
    (H_base ≫ fatBoundaryBaseToArrowFiber σ ≫ fib0Iso.hom)
    b₂_edge'
    ((k₁'.map G_fib).ofEq ha₁_src_eq rfl)
    (by
      rw [← Category.assoc, hHb₀]
      change e_v1_0 = SSet.yonedaEquiv.symm (SSet.yonedaEquiv e_v1_0)
      rw [Equiv.symm_apply_apply])
    (by
      rw [← Category.assoc, hHb₁, Category.assoc, ← Category.assoc (fatBoundaryBaseMap eσ),
        fatBoundaryBaseMap_comp_toArrowFiber σ, Category.assoc]
      change _ = SSet.yonedaEquiv.symm (k₁'.map G_fib).edge
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp])
    (by
      rw [← Category.assoc, hHb_start, Category.assoc, Category.assoc,
        ← Category.assoc (fatBoundaryBaseMap eσ), fatBoundaryBaseMap_comp_toArrowFiber σ,
        Category.assoc]
      congr 1
      change pointClass aσ ≫ G_fib = pointClass a₁_src
      rw [SSet.const_comp]
      exact congrArg pointClass ha₁_src_eq)
  obtain ⟨ψ_ret, hψ_ret⟩ := hH_base_fib
  -- Combine `φ_v1 ≪≫ ψ_ret` and reflect along the equivalence `mapHomotopyCategory G_fib`!
  let : (mapHomotopyCategory G_fib).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hG_fib_cat
  have hb₁_eq : b₁_tgt = G_fib.app _ bσ := by
    rw [← SSet.yonedaEquiv_const bσ, ← SSet.yonedaEquiv_comp]
    dsimp only [b₁_tgt]
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    congr 1
    dsimp only [e_res_0, G_fib]
    rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), hres_tgt, ← Category.assoc (pointClass _),
      SSet.const_comp]
  let φ_G : (mapHomotopyCategory G_fib).obj (HomotopyCategory.mk bσ) ≅
      (mapHomotopyCategory G_fib).obj (HomotopyCategory.mk b') :=
    eqToIso (congrArg HomotopyCategory.mk hb₁_eq.symm) ≪≫ φ_v1 ≪≫ ψ_ret
  let φ : HomotopyCategory.mk bσ ≅ HomotopyCategory.mk b' :=
    (mapHomotopyCategory G_fib).preimageIso φ_G
  have hk₁'_eq : HomotopyCategory.homMk (representedEdge M.restriction) ≫ φ.hom =
      HomotopyCategory.homMk k₁' := by
    apply (mapHomotopyCategory G_fib).map_injective
    rw [Functor.map_comp]
    have hφ_map : (mapHomotopyCategory G_fib).map φ.hom = φ_G.hom :=
      Functor.map_preimage (mapHomotopyCategory G_fib) φ_G.hom
    rw [hφ_map]
    have hM_res : HomotopyCategory.homMk (representedEdge M.restriction) =
        HomotopyCategory.homMk ((strictRestrictionEdge p q i).map J') :=
      congrArg HomotopyCategory.homMk M.restriction_edge
    rw [hM_res, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    have hcomp_eq : HomotopyCategory.homMk (((strictRestrictionEdge p q i).map J').map G_fib) ≫
        (eqToIso (congrArg HomotopyCategory.mk hb₁_eq.symm)).hom =
        (eqToIso (congrArg HomotopyCategory.mk ha₁_src_eq)).hom ≫
          HomotopyCategory.homMk b₁_edge := by
      have aux {E : SSet.{u+1}} [E.Quasicategory] {x y x' y' : E _⦋0⦌}
          (e : Edge x y) (e' : Edge x' y') (hx : x = x') (hy : y = y')
          (he : e.edge = e'.edge) :
          HomotopyCategory.homMk e ≫ (eqToIso (congrArg HomotopyCategory.mk hy)).hom =
            (eqToIso (congrArg HomotopyCategory.mk hx)).hom ≫ HomotopyCategory.homMk e' := by
        subst hx; subst hy
        have h : e = e' := Edge.ext he
        subst h; simp
      exact aux _ _ ha₁_src_eq hb₁_eq.symm (by
        dsimp only [b₁_edge, e_res_0, G_fib]
        rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge]
        have h1 : (strictRestrictionEdge p q i).edge =
            SSet.yonedaEquiv (edgeMap (strictRestrictionEdge p q i)) :=
          (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
        rw [h1, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
        simp only [Category.assoc])
    dsimp only [φ_G]
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, hcomp_eq]
    simp only [Category.assoc]
    rw [reassoc_of% hφ_v1, hψ_ret]
    have aux2 {E : SSet.{u+1}} [E.Quasicategory] {x y x' : E _⦋0⦌}
        (hx : x = x') (e : Edge x y) (e' : Edge x' y) (he : e.edge = e'.edge) :
        (eqToIso (congrArg HomotopyCategory.mk hx)).hom ≫ HomotopyCategory.homMk e' =
          HomotopyCategory.homMk e := by
      subst hx
      have h : e = e' := Edge.ext he
      subst h; simp
    exact aux2 ha₁_src_eq _ _ rfl
  exact ⟨s, b', φ, k₁', w_b', L₁, hs_final, hk₁'_eq, hw_b'_final, hL₁_hom, hL₁_δ₁, hL₁_δ₀⟩

end CartesianEdgeIdentification

section UnconditionalBoundaryAssembly

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option maxHeartbeats 3200000 in
/-- **Unconditional arbitrary-degree boundary assembly and lower marked
restriction equality (HTT Remark 6.5.1.5, printed p. 660, PDF p. 678).**
For arbitrary degree `i : ℕ` without any terminality assumption, any
`CommonKanTriangle R` with an associated pullback functor `F` and slice chart
`J'` admits a joint-final transported hemisphere source `s` for which:
- the fixed-sphere transport class `γ` is invertible,
- the equator vertex `dσ` is canonically isomorphic to `overcategoryVertex υ.evaluation`,
- the general lower marked restriction equality holds through `tAbs`:
  `projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
    projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs)`,
- and the full `HemisphereIdentityComparison` and projected `B.boundary` unit
  equation hold. -/
theorem CommonKanTriangle.exists_originalHemisphereBoundaryAssembly
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (hF : (slicePullbackCorrespondence (edgeMap R.jX)).IsAssociatedRight F)
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F)
    (M : letI := R.pFibration; letI := R.qFibration
      OriginalStrictHemisphereDiagram σ (modelMap R.p) (modelMap R.q) i J')
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    {Fy : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ Fy)
    (CY : nerve (modelObject R.Y) ⟶ pointSlice spaces.{u} y)
    (sphere : letI := R.qFibration
      HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere (modelMap R.q) i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let eσ := triangleEdgeInSlice σ
    let Qσ := triangleBoundaryProjection σ
    let aσ := strictChartVertex J' (strictHemisphereSource p q i)
    let bσ := strictChartVertex J' (strictHemisphereTarget p q i)
    let cσ := strictChartVertex J' (strictSourceProduct p q i)
    let dσ := strictChartVertex J' (strictEvaluatedEquator p i)
    let CX := ambientSliceChart R.X ≫ typedSlicePullback R.jX F
    ∃ (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
      (_hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
      (_hγ : IsIso (fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s))
      (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation))
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorMap : pointRepresentable dσ ⟶ nativeTargetCones eσ i)
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
      let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
        (chartIdentity aσ ≫ M.restriction ≫ T)) ∧
      M.inclusion ≫ T = equatorMap ≫ nativeJoinedLeg eσ i ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map Qσ) =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory Fy).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ Fy) ≫
          HomotopyCategory.homMk B.boundary ∧
      L ≫ (fatHemisphereTargetInSlice eσ i).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  intro hp hq p q eσ Qσ aσ bσ cσ dσ CX
  let : Fibration p := hp
  let : Fibration q := hq
  let : (modelObject R.Y).KanComplex := (isFibrant_iff _).1 (modelObject_bifibrant R.Y).2
  let : (modelObject R.Z).KanComplex := (isFibrant_iff _).1 (modelObject_bifibrant R.Z).2
  obtain ⟨Hc, hHc⟩ := hF
  obtain ⟨s, b', φ, k₁', w_b', L₁, hs, hk₁', hw_b', hL₁, hδ₁, hδ₀⟩ :=
    R.exists_shiftedRestrictionEdge σ i F Hc hHc J' hJ' M
  obtain ⟨hγ, equator, m, u, equatorMap, S, T, tAbs, t, L, W, hrest⟩ :=
    exists_originalHemisphereBoundaryAssembly_of_shiftedRestrictionEdge σ p q i J' M s hs υ B
      CX CY hJ' sphere b' φ k₁' hk₁' w_b' hw_b' L₁ hL₁ hδ₁ hδ₀
  exact ⟨s, hs, hγ, equator, m, u, equatorMap, S, T, tAbs, t, L, W, hrest⟩

end UnconditionalBoundaryAssembly

end

end HigherToposTheory.RelativeHomotopyBoundary
