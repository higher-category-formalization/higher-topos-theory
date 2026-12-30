module

import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure
import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
import HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop

/-!
# Moving examples for `CofilteredSliceLimitReceiver` (Hub #4352, HTT Remark 7.1.6.15)

We exercise the disjoint `RTop` cofiltered slice-limit receiver on a genuinely nonconstant
cofiltered tower indexed by `I = (N(ℕ))ᵒᵖ`:

1. **Moving tower in `RTop`:** using the order-preserving map `ℕ ⟶ Fin 2` sending `0 ↦ 0` and
   `n + 1 ↦ 1`, dualized to `(N(ℕ))ᵒᵖ ⟶ Δ[1]` (sending `0 ↦ 1` and `n + 1 ↦ 0`) and composed with
   the geometric morphism edge `Δ[0] ⟶ 𝒮`
   (`overSpacesEdge (toposVertex ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos)`), we
   obtain a nonconstant cofiltered diagram `I↑ ⟶ RTop` whose stages at `0` (`𝒮`) and `1` (`Δ[0]`)
   are provably distinct (`movingRTopTower_nonconstant`). We construct its literal limit cone in
   `RTop` (preserved in `Ĉat∞`), exercise universal cone factorization, contractibility of the
   factorization space, the mapping-space trivial-Kan-fibration zig-zag, representable
   section-space equivalence, and coherent limit-functor agreement.
2. **Moving `CofilteredSpaceDiagram` into `receiveCofilteredSliceLimit`:** using an edge
   `∅ ⟶ *` in `spaces.{0}`, we form a nonconstant cofiltered space diagram on `(N(ℕ))ᵒᵖ` and feed
   it into `receiveCofilteredSliceLimit` for any supplied representable-slice functor
   `S : SuppliedRepresentableSliceFunctor.{0}` (and for `SuppliedRepresentableSliceFunctor.ofLTop`).
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse sectionSpaceRestriction)
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ToposShape
open scoped Simplicial CategoryTheory.Prod

noncomputable section

namespace HigherToposTheory.Examples.CofilteredSliceLimitReceiver

/-! ### Small cofiltered index `I = (N(ℕ))ᵒᵖ` and the nonconstant map `I ⟶ Δ[1]` -/

/-- The small cofiltered index `(N(ℕ))ᵒᵖ` in `SSet.{0}`. -/
private abbrev NatOpIndex : SSet.{0} := (nerve ℕ).op

/-- `N(ℕ)` is a small filtered ∞-category. -/
private theorem isFiltered_nerve_nat : IsKappaFiltered (nerve ℕ) Cardinal.aleph0.{0} := by
  rw [isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0]
  intro S hS
  have hFin : S.Finite := Set.finite_coe_iff.mp ((hasCardinalLT_aleph0_iff S).1 hS)
  exact ⟨hFin.toFinset.sup id, fun a ha ↦ Finset.le_sup (f := id) (hFin.mem_toFinset.2 ha)⟩

/-- Its opposite `((N(ℕ))ᵒᵖ)ᵒᵖ ≅ N(ℕ)` is a small filtered ∞-category. -/
private theorem isFiltered_natOpIndex_op :
    IsKappaFiltered NatOpIndex.op Cardinal.aleph0.{0} :=
  (isKappaFiltered_iff_of_iso (opFunctorCompOpFunctorIso.app (nerve ℕ)) _).2
    isFiltered_nerve_nat

/-- Monotone functor `ℕ ⥤ Fin 2` sending `0 ↦ 0` and `n + 1 ↦ 1`. -/
private def natToDeltaOneFun : ℕ ⥤ Fin 2 :=
  Monotone.functor (f := fun n : ℕ ↦ if n = 0 then (0 : Fin 2) else 1) (by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb])

/-- The canonical map `nerve (Fin 2) ⟶ Δ[1]`. -/
private def nerveFinTwoToDeltaOne : (nerve (Fin 2) : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) where
  app _ := ↾fun f ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i ↦ f.obj i
      monotone' := fun _ _ h ↦ leOfHom (f.map (homOfLE h)) })
  naturality _ _ _ := rfl

/-- The nonconstant map `NatOpIndex ⟶ Δ[1]` sending `0` to vertex `1` and `n + 1` to vertex `0`. -/
private def natOpToDeltaOne : NatOpIndex ⟶ (Δ[1] : SSet.{0}) :=
  opFunctor.map (nerveMap natToDeltaOneFun ≫ nerveFinTwoToDeltaOne) ≫
    (stdSimplex.opIso.{0} ⦋1⦌).hom

/-- The vertex `n` of `NatOpIndex = (N(ℕ))ᵒᵖ`. -/
private abbrev natOpVertex (n : ℕ) : NatOpIndex _⦋0⦌ :=
  opObjEquiv.symm (ComposableArrows.mk₀ n)

private theorem natOpToDeltaOne_zero :
    natOpToDeltaOne.app (op ⦋0⦌) (natOpVertex 0) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  change (Fin.rev (0 : Fin 2)) = 1
  rfl

private theorem natOpToDeltaOne_succ (n : ℕ) :
    natOpToDeltaOne.app (op ⦋0⦌) (natOpVertex (n + 1)) = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
  apply stdSimplex.obj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  change (Fin.rev (1 : Fin 2)) = 0
  rfl

/-- `∅` and `*` are distinct vertices of `spaces.{0}`. -/
private theorem emptySpace_ne_onePointSpace :
    spaces.ofKan (discreteKan PEmpty.{1}) ≠ spaces.ofKan onePointSpace.{0} := by
  intro heq
  have hobj : (discreteKan PEmpty.{1}).obj = onePointSpace.{0}.obj := by
    have := congrArg (fun x : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv x).obj) heq
    simpa only [spaces.vertexEquiv_ofKan] using this
  have h0 : ((discreteKan PEmpty.{1}).obj _⦋0⦌) = (onePointSpace.{0}.obj _⦋0⦌) :=
    congrArg (fun X : SSet.{0} ↦ X _⦋0⦌) hobj
  have : Nonempty ((discreteKan PEmpty.{1}).obj _⦋0⦌) := h0 ▸ ⟨PUnit.unit⟩
  exact this.some.elim

/-! ### Example 1: Moving cofiltered tower in `RTop` from `Δ[0]` to `𝒮` -/

/-- The trivial ∞-topos `Δ[0]` as a vertex of `RTop`. -/
private abbrev trivialToposVertex : (rTop.{0} : SSet.{2}) _⦋0⦌ :=
  toposVertex ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{0}

/-- The trivial ∞-topos `Δ[0]` and the ∞-topos of spaces `𝒮` are distinct vertices of `RTop`. -/
private theorem trivialToposVertex_ne_spacesRTopVertex :
    trivialToposVertex ≠ spacesRTopVertex.{0} := by
  intro h
  have hcar : (Δ[0] : SSet.{1}) = spaces.{0} := by
    have h1 := congrArg (fun v : (rTop.{0} : SSet.{2}) _⦋0⦌ ↦ vertexCarrier v.1) h
    rw [vertexCarrier_toposVertex_eq ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{0},
      vertexCarrier_spacesRTopVertex] at h1
    exact h1
  have hsub0 : Subsingleton ((Δ[0] : SSet.{1}) _⦋0⦌) :=
    ⟨fun a b ↦ stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩
  have hsub : Subsingleton (spaces.{0} _⦋0⦌) := hcar ▸ hsub0
  exact emptySpace_ne_onePointSpace (Subsingleton.elim _ _)

/-- The moving cofiltered tower `(N(ℕ))ᵒᵖ↑ ⟶ RTop` sending `0 ↦ 𝒮` and `n + 1 ↦ Δ[0]`, with
transition `1 → 0` given by the geometric morphism `overSpacesEdge trivialToposVertex`. -/
private def movingRTopTower :
    (SSet.uliftFunctor.{2, 0}).obj NatOpIndex ⟶ (rTop.{0} : SSet.{2}) :=
  (SSet.uliftFunctor.{2, 0}).map natOpToDeltaOne ≫
    (LeanFormalizations.Quasicategories.uliftStdIso.{0, 2} ⦋1⦌).hom ≫
    SSet.yonedaEquiv.symm (overSpacesEdge trivialToposVertex).edge

private theorem movingRTopTower_zero :
    movingRTopTower.app (op ⦋0⦌) (ULift.up (natOpVertex 0)) = spacesRTopVertex.{0} := by
  have h := (overSpacesEdge trivialToposVertex).tgt_eq
  change (SSet.yonedaEquiv.symm (overSpacesEdge trivialToposVertex).edge).app (op ⦋0⦌)
      ((LeanFormalizations.Quasicategories.uliftStdIso.{0, 2} ⦋1⦌).hom.app (op ⦋0⦌)
        (ULift.up (natOpToDeltaOne.app (op ⦋0⦌) (natOpVertex 0)))) = _
  rw [natOpToDeltaOne_zero]
  have hv : (LeanFormalizations.Quasicategories.uliftStdIso.{0, 2} ⦋1⦌).hom.app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{2}) ⟶ Δ[1]) := by
    ext i; fin_cases i; rfl
  rw [hv, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact h

private theorem movingRTopTower_succ (n : ℕ) :
    movingRTopTower.app (op ⦋0⦌) (ULift.up (natOpVertex (n + 1))) = trivialToposVertex := by
  have h := (overSpacesEdge trivialToposVertex).src_eq
  change (SSet.yonedaEquiv.symm (overSpacesEdge trivialToposVertex).edge).app (op ⦋0⦌)
      ((LeanFormalizations.Quasicategories.uliftStdIso.{0, 2} ⦋1⦌).hom.app (op ⦋0⦌)
        (ULift.up (natOpToDeltaOne.app (op ⦋0⦌) (natOpVertex (n + 1))))) = _
  rw [natOpToDeltaOne_succ]
  have hv : (LeanFormalizations.Quasicategories.uliftStdIso.{0, 2} ⦋1⦌).hom.app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{2}) ⟶ Δ[1]) := by
    ext i; fin_cases i; rfl
  rw [hv, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact h

/-- Witness that `movingRTopTower` is genuinely nonconstant on objects. -/
theorem movingRTopTower_nonconstant :
    movingRTopTower.app (op ⦋0⦌) (ULift.up (natOpVertex 1)) ≠
      movingRTopTower.app (op ⦋0⦌) (ULift.up (natOpVertex 0)) := by
  rw [movingRTopTower_succ 0, movingRTopTower_zero]
  exact trivialToposVertex_ne_spacesRTopVertex

/-- The literal cofiltered limit cone in `RTop` over `movingRTopTower`. -/
def movingRTopTowerLimit : CofilteredRTopLimitCone movingRTopTower :=
  cofilteredRTopLimitCone (isFiltered_op_ulift isFiltered_natOpIndex_op) movingRTopTower

/-- Exercise preservation in `Ĉat∞`, universal cone factorization, mapping-space trivial Kan
fibration zig-zag, representable section-space equivalence, and coherent limit-functor agreement
on the moving tower `movingRTopTower`. -/
example (X : (rTop.{0} : SSet.{2}) _⦋0⦌) :
    IsLimitDiagram movingRTopTowerLimit.cone ∧
    IsLimitDiagram (movingRTopTowerLimit.cone ≫ rTop.{0}.ι) ∧
    (trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := movingRTopTowerLimit.cone) (r := movingRTopTower)
          (simplicialLeftConeDiagram.app _) movingRTopTowerLimit.cone_base (SSet.const X)) ∧
      trivialKanFibrations
        (simplicialOvercategoryFiberRestrict
          (p := movingRTopTowerLimit.cone) (r := SSet.const movingRTopTowerLimit.apex)
          (simplicialLeftConePoint.app _) movingRTopTowerLimit.cone_point (SSet.const X))) ∧
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app _)
        (simplicialUndercategoryProjection (SSet.const X : (Δ[0] : SSet.{2}) ⟶ _))
        movingRTopTowerLimit.cone) ∧
    Nonempty (HomotopyCategory.mk movingRTopTowerLimit.apex ≅
      HomotopyCategory.mk
        ((cofilteredRTopLimitFunctor (isFiltered_op_ulift isFiltered_natOpIndex_op)).app (op ⦋0⦌)
          (functionSpaceVertexEquiv _ _ movingRTopTower))) := by
  refine ⟨movingRTopTowerLimit.isLimitInRTop, movingRTopTowerLimit.isLimitInCatInfinity,
    movingRTopTowerLimit.trivialKanFibrations_mappingSpace_zigzag X,
    movingRTopTowerLimit.hasSimplicialHomotopyInverse_representableSectionRestriction X, ?_⟩
  rw [cofilteredRTopLimitFunctor_vertex]
  exact movingRTopTowerLimit.nonempty_iso_apex_of_areHomotopic_base
    (cofilteredRTopLimitConeOfCompletion (isFiltered_op_ulift isFiltered_natOpIndex_op)
      movingRTopTower)
    (AreHomotopic.refl _)

/-- Exercise explicit universal cone factorization `Δ[1] ⋆ K ⟶ RTop` and contractibility of the
factorization space on `movingRTopTowerLimit`. -/
example (c : simplicialLeftCone ((SSet.uliftFunctor.{2, 0}).obj NatOpIndex) ⟶ (rTop.{0} : SSet.{2}))
    (hc : simplicialLeftConeDiagram.app _ ≫ c = movingRTopTower) :
    (∃ F : simplicialJoin (Δ[1] : SSet.{2}) ((SSet.uliftFunctor.{2, 0}).obj NatOpIndex) ⟶
        (rTop.{0} : SSet.{2}),
      simplicialJoinInr _ _ ≫ F = movingRTopTower ∧
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 _) ≫ F = c ∧
      simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 _) ≫ F =
        movingRTopTowerLimit.cone) ∧
    trivialKanFibrations
      (terminal.from (rightMappingSpace
        ((simplicialOvercategoryVertexEquiv movingRTopTower).symm ⟨c, hc⟩)
        movingRTopTowerLimit.coneVertex)) :=
  ⟨movingRTopTowerLimit.exists_coneFactorization c hc,
    movingRTopTowerLimit.trivialKanFibrations_factorizationSpace _⟩

/-! ### Example 2: Moving `CofilteredSpaceDiagram` fed into `receiveCofilteredSliceLimit` -/

/-- An edge `∅ ⟶ *` in `spaces.{0}`, obtained from finality of the one-point space. -/
private def emptyToPointEdge :
    Edge (spaces.ofKan (discreteKan PEmpty.{1})) (spaces.ofKan onePointSpace.{0}) :=
  let h := isFinal_onePointSpace.{0}.exists_hom (spaces.ofKan (discreteKan PEmpty.{1}))
  Edge.mk h.choose h.choose_spec.1 h.choose_spec.2

/-- A genuinely nonconstant cofiltered space diagram on `NatOpIndex = (N(ℕ))ᵒᵖ`, sending `0 ↦ *`
and `n + 1 ↦ ∅`. -/
def movingSpaceDiagram : CofilteredSpaceDiagram.{0} where
  index := NatOpIndex
  filteredOpposite := isFiltered_natOpIndex_op
  diagram :=
    (SSet.uliftFunctor.{1, 0}).map natOpToDeltaOne ≫
      (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌).hom ≫
      SSet.yonedaEquiv.symm emptyToPointEdge.edge

/-- `movingSpaceDiagram` is genuinely nonconstant on stages (`∅ ≠ *`). -/
theorem movingSpaceDiagram_nonconstant :
    movingSpaceDiagram.diagram.app (op ⦋0⦌) (ULift.up (natOpVertex 1)) ≠
      movingSpaceDiagram.diagram.app (op ⦋0⦌) (ULift.up (natOpVertex 0)) := by
  have h0 : movingSpaceDiagram.diagram.app (op ⦋0⦌) (ULift.up (natOpVertex 0)) =
      spaces.ofKan onePointSpace.{0} := by
    change (SSet.yonedaEquiv.symm emptyToPointEdge.edge).app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌)
          (ULift.up (natOpToDeltaOne.app (op ⦋0⦌) (natOpVertex 0)))) = _
    rw [natOpToDeltaOne_zero]
    have hv : (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌)
        (ULift.up (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) := by
      ext i; fin_cases i; rfl
    rw [hv, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact emptyToPointEdge.tgt_eq
  have h1 : movingSpaceDiagram.diagram.app (op ⦋0⦌) (ULift.up (natOpVertex 1)) =
      spaces.ofKan (discreteKan PEmpty.{1}) := by
    change (SSet.yonedaEquiv.symm emptyToPointEdge.edge).app (op ⦋0⦌)
        ((LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌)
          (ULift.up (natOpToDeltaOne.app (op ⦋0⦌) (natOpVertex 1)))) = _
    rw [natOpToDeltaOne_succ 0]
    have hv : (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌).hom.app (op ⦋0⦌)
        (ULift.up (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) := by
      ext i; fin_cases i; rfl
    rw [hv, ← SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact emptyToPointEdge.src_eq
  rw [h0, h1]
  exact emptySpace_ne_onePointSpace

/-- Exercising `receiveCofilteredSliceLimit` on the moving cofiltered space diagram for any
supplied coherent representable-slice functor `S` (and its `LTop`-variance variant). -/
example (S : SuppliedRepresentableSliceFunctor.{0}) :
    let L := receiveCofilteredSliceLimit movingSpaceDiagram S
    IsLimitDiagram L.cone ∧ IsLimitDiagram (L.cone ≫ rTop.{0}.ι) ∧
      IsInfinityTopos.{0, 1} (vertexCarrier L.apex.1) :=
  let L := receiveCofilteredSliceLimit movingSpaceDiagram S
  ⟨L.isLimitInRTop, L.isLimitInCatInfinity, L.apex_isInfinityTopos⟩

example (S_L : ((SSet.uliftFunctor.{2, 1}).obj spaces.{0}).op ⟶ (LTop.{0} : SSet.{2})) :
    let L := receiveCofilteredSliceLimit movingSpaceDiagram
      (SuppliedRepresentableSliceFunctor.ofLTop S_L)
    IsLimitDiagram L.cone ∧ IsLimitDiagram (L.cone ≫ rTop.{0}.ι) :=
  let L := receiveCofilteredSliceLimit movingSpaceDiagram
    (SuppliedRepresentableSliceFunctor.ofLTop S_L)
  ⟨L.isLimitInRTop, L.isLimitInCatInfinity⟩

end HigherToposTheory.Examples.CofilteredSliceLimitReceiver
