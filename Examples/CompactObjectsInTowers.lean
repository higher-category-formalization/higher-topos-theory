module

import HigherToposTheory.Chapter5.CompactObjectsInProducts
import HigherToposTheory.Chapter5.CompactObjectsInTowers
import all Examples.AdjointCompactObjects
import Mathlib.CategoryTheory.Functor.OfSequence

/-! A strict countable tower of products of two walking arrows whose transitions
swap the two coordinates. The initial vertex is `ℵ₁`-compact at every stage
and therefore `ℵ₁`-compact in the inverse limit. A moving edge diagram changes
axes between consecutive stages, and the corepresentable of the limit initial
vertex preserves its colimit. -/

open CategoryTheory Limits Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Cardinal Simplicial

namespace HigherToposTheory.Examples.CompactObjectsInTowers

noncomputable section

private abbrev walkingArrow : SSet.{0} := Δ[1]
private abbrev stage : SSet.{0} := ∏ᶜ (fun _ : Bool ↦ walkingArrow)
private abbrev initialVertex : walkingArrow _⦋0⦌ :=
  AdjointCompactObjects.includeInitial.app (op ⦋0⦌) AdjointCompactObjects.pt

private abbrev κ₁ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}

private theorem isRegular_κ₁ : κ₁.IsRegular := Cardinal.isRegular_succ (le_refl _)

private theorem aleph0_lt_κ₁ : Cardinal.aleph0.{0} < κ₁ := Order.lt_succ _

private theorem hasSmallKappaFilteredColimits_walkingArrow_κ₁ :
    HasSmallKappaFilteredColimits.{0, 0, 0} walkingArrow κ₁ where
  quasicategory := AdjointCompactObjects.compactInitialImage.1.quasicategory
  isRegular := isRegular_κ₁
  exists_colimit {_} _ hK p :=
    AdjointCompactObjects.compactInitialImage.1.exists_colimit
      (hK.of_le Cardinal.isRegular_aleph0 (le_of_lt aleph0_lt_κ₁)) p

private theorem isKappaCompactObject_initialVertex_κ₁ :
    IsKappaCompactObject.{0, 0, 0} κ₁ initialVertex :=
  ⟨hasSmallKappaFilteredColimits_walkingArrow_κ₁, fun hK c hc ↦
    AdjointCompactObjects.compactInitialImage.2
      (hK.of_le Cardinal.isRegular_aleph0 (le_of_lt aleph0_lt_κ₁)) c hc⟩

private def swapStage : stage ⟶ stage :=
  Pi.lift fun b : Bool ↦ Pi.π (fun _ : Bool ↦ walkingArrow) (!b)

private theorem swapStage_π (b : Bool) :
    swapStage ≫ Pi.π (fun _ : Bool ↦ walkingArrow) b = Pi.π (fun _ : Bool ↦ walkingArrow) (!b) :=
  Pi.lift_comp_π _ b

private theorem swapStage_twice : swapStage ≫ swapStage = 𝟙 stage := by
  apply Pi.hom_ext
  intro b
  rw [Category.assoc, swapStage_π, swapStage_π, Bool.not_not, Category.id_comp]

private abbrev tower : ℕᵒᵖ ⥤ SSet.{0} :=
  Functor.ofOpSequence (X := fun _ ↦ stage) (fun _ ↦ swapStage)

private abbrev projection (n : ℕ) : limit tower ⟶ stage := limit.π tower (op n)

private def stageInitial : stage _⦋0⦌ :=
  yonedaEquiv (Pi.lift (fun _ : Bool ↦ SSet.const (X := Δ[0]) initialVertex))

private theorem stageInitial_proj (b : Bool) :
    (Pi.π (fun _ : Bool ↦ walkingArrow) b).app (op ⦋0⦌) stageInitial = initialVertex := by
  have h := congrArg SSet.yonedaEquiv
    (Pi.lift_comp_π (fun _ : Bool ↦ SSet.const (X := Δ[0]) initialVertex) b)
  simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stageInitial] using h

private theorem swapStage_stageInitial :
    swapStage.app (op ⦋0⦌) stageInitial = stageInitial := by
  apply SSet.yonedaEquiv.symm.injective
  apply Pi.hom_ext
  intro b
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
    Category.assoc, swapStage_π, SSet.const_comp, SSet.const_comp,
    stageInitial_proj (!b), stageInitial_proj b]

private abbrev towerInitialCone : Cone tower :=
  ⟨Δ[0], NatTrans.ofOpSequence (fun _ ↦ SSet.const (X := Δ[0]) stageInitial) (fun _ ↦ by
    change 𝟙 _ ≫ SSet.const stageInitial = SSet.const stageInitial ≫ tower.map _
    rw [Category.id_comp, Functor.ofOpSequence_map_homOfLE_succ]
    change SSet.const stageInitial = SSet.const stageInitial ≫ swapStage
    rw [SSet.const_comp, swapStage_stageInitial])⟩

private def towerInitial : (limit tower) _⦋0⦌ :=
  yonedaEquiv (limit.lift tower towerInitialCone)

private theorem towerInitial_proj (n : ℕ) :
    (limit.π tower (op n)).app (op ⦋0⦌) towerInitial = stageInitial := by
  let f : (Δ[0] : SSet.{0}) ⟶ limit tower := limit.lift tower towerInitialCone
  change (limit.π tower (op n)).app (op ⦋0⦌) (SSet.yonedaEquiv f) = stageInitial
  rw [← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (limit.lift tower towerInitialCone ≫ limit.π tower (op n)) = stageInitial
  rw [limit.lift_π]
  exact SSet.yonedaEquiv_const stageInitial

private def verticalEdge : walkingArrow ⟶ stage :=
  Pi.lift fun b : Bool ↦ if b then 𝟙 walkingArrow else SSet.const initialVertex

private theorem verticalEdge_π (b : Bool) :
    verticalEdge ≫ Pi.π (fun _ : Bool ↦ walkingArrow) b =
      if b then 𝟙 walkingArrow else SSet.const initialVertex :=
  Pi.lift_comp_π _ b

private def movingStages : ℕ → (walkingArrow ⟶ stage) :=
  Nat.rec verticalEdge (fun _ p ↦ p ≫ swapStage)

private def movingDiagram : walkingArrow ⟶ limit tower :=
  limit.lift tower ⟨walkingArrow, NatTrans.ofOpSequence movingStages (fun n ↦ by
    change 𝟙 _ ≫ movingStages n = movingStages (n + 1) ≫ tower.map _
    rw [Category.id_comp, Functor.ofOpSequence_map_homOfLE_succ]
    change movingStages n = (movingStages n ≫ swapStage) ≫ swapStage
    rw [Category.assoc, swapStage_twice, Category.comp_id])⟩

private theorem movingDiagram_proj (n : ℕ) : movingDiagram ≫ projection n = movingStages n :=
  limit.lift_π _ (op n)

private def stageEndpointCoord (b : Bool) (p : walkingArrow ⟶ stage) : Fin 2 :=
  stdSimplex.obj₀Equiv (SSet.yonedaEquiv
    (stdSimplex.δ (0 : Fin 2) ≫ p ≫ Pi.π (fun _ : Bool ↦ walkingArrow) b))

private theorem movingStages_distinct :
    stageEndpointCoord true (movingDiagram ≫ projection 0) ≠
      stageEndpointCoord true (movingDiagram ≫ projection 1) := by
  rw [movingDiagram_proj 0, movingDiagram_proj 1]
  have hv0 : stageEndpointCoord true (movingStages 0) = 1 := by
    rw [show movingStages 0 = verticalEdge from rfl, stageEndpointCoord, verticalEdge_π true]
    change stdSimplex.obj₀Equiv (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{0}))) = 1
    rw [Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply]
  have hv1 : stageEndpointCoord true (movingStages 1) = 0 := by
    rw [show movingStages 1 = verticalEdge ≫ swapStage from rfl, stageEndpointCoord,
      Category.assoc, swapStage_π true, verticalEdge_π (!true)]
    change stdSimplex.obj₀Equiv (SSet.yonedaEquiv
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.const initialVertex)) = 0
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
    rfl
  rw [hv0, hv1]
  decide

private theorem hasSmallKappaFilteredColimits_stage :
    HasSmallKappaFilteredColimits.{0, 0, 0} stage κ₁ :=
  hasSmallKappaFilteredColimits_pi isRegular_κ₁
    (fun _ ↦ hasSmallKappaFilteredColimits_walkingArrow_κ₁)

private theorem isSmallKappaContinuous_swapStage :
    IsSmallKappaContinuous.{0, 0, 0} swapStage κ₁ := by
  refine ⟨hasSmallKappaFilteredColimits_stage, hasSmallKappaFilteredColimits_stage.quasicategory,
    fun _ c hc ↦ ?_⟩
  refine (isColimitDiagram_pi_iff (c ≫ swapStage)).2 fun b ↦ ?_
  have h : (c ≫ swapStage) ≫ Pi.π (fun _ : Bool ↦ walkingArrow) b =
      c ≫ Pi.π (fun _ : Bool ↦ walkingArrow) (!b) := by
    rw [Category.assoc, swapStage_π]
  exact (congrArg (fun p : simplicialRightCone _ ⟶ walkingArrow ↦ IsColimitDiagram p) h).mpr
    ((isColimitDiagram_pi_iff c).1 hc (!b))

/-- The initial vertex of the swapping tower is `ℵ₁`-compact in the strict
inverse limit, and its corepresentable preserves the colimit of the moving
edge diagram whose stage projections have distinct endpoints. -/
theorem compactInitialTower_on_moving_colimit :
    ∃ c : simplicialRightCone walkingArrow ⟶ limit tower,
      simplicialRightConeDiagram.app walkingArrow ≫ c = movingDiagram ∧
      IsColimitDiagram c ∧
      (∀ n : ℕ, IsColimitDiagram (c ≫ projection n)) ∧
      IsColimitDiagram (compactTestCone towerInitial c) ∧
      stageEndpointCoord true (simplicialRightConeDiagram.app walkingArrow ≫ c ≫ projection 0) ≠
        stageEndpointCoord true (simplicialRightConeDiagram.app walkingArrow ≫ c ≫ projection 1) := by
  have hBool : HasCardinalLT Bool κ₁ :=
    ((hasCardinalLT_aleph0_iff Bool).2 inferInstance).of_le (le_of_lt aleph0_lt_κ₁)
  have hStageCompact : IsKappaCompactObject.{0, 0, 0} κ₁ stageInitial :=
    isKappaCompactObject_pi_of_projections isRegular_κ₁ hBool
      (fun _ ↦ hasSmallKappaFilteredColimits_walkingArrow_κ₁) stageInitial
      (fun b ↦ by rw [stageInitial_proj b]; exact isKappaCompactObject_initialVertex_κ₁)
  have hfib (n : ℕ) : categoricalFibrations (tower.map (homOfLE (Nat.le_add_right n 1)).op) := by
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    let : IsIso swapStage := ⟨⟨swapStage, swapStage_twice, swapStage_twice⟩⟩
    exact categoricalFibrations.of_isIso swapStage
  have hpres (n : ℕ) :
      IsSmallKappaContinuous.{0, 0, 0} (tower.map (homOfLE (Nat.le_add_right n 1)).op) κ₁ := by
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact isSmallKappaContinuous_swapStage
  obtain ⟨⟨hLimColim, hLimCont⟩, hLimCompact⟩ :=
    hasSmallKappaFilteredColimits_and_isKappaCompactObject_limit_categoricalFibrationTower
      tower aleph0_lt_κ₁ (fun _ ↦ hasSmallKappaFilteredColimits_stage) hfib hpres
  have hCompact : IsKappaCompactObject.{0, 0, 0} κ₁ towerInitial :=
    hLimCompact towerInitial (fun n ↦ by rw [towerInitial_proj n]; exact hStageCompact)
  let : FunctorToTypes.Small.{0} walkingArrow := fun _ ↦ inferInstance
  have hK : HigherToposTheory.IsKappaFiltered walkingArrow κ₁ :=
    HigherToposTheory.isKappaFiltered_of_isFinal isRegular_κ₁ _ isFinal_stdSimplexOne_one
  obtain ⟨c, hbase, hc⟩ := hLimColim.exists_colimit hK movingDiagram
  refine ⟨c, hbase, hc, fun n ↦ (hLimCont n).preserves_colimit hK c hc,
    hCompact.2 hK c hc, ?_⟩
  rw [← Category.assoc, ← Category.assoc, hbase]
  exact movingStages_distinct

end

end HigherToposTheory.Examples.CompactObjectsInTowers
