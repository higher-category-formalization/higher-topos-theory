module

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter2.OneSidedFibrationDuality
import HigherToposTheory.Chapter4.SmoothMaps
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
Examples and negative controls for HTT Remark 4.1.2.10, Propositions 4.1.2.13 and 4.1.2.15,
and Lemma 4.1.3.2 (`HigherToposTheory.Chapter4.SmoothMaps`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HigherToposTheory SSet
open scoped Simplicial

universe u

namespace SmoothMapsTests

noncomputable section

/-! ### 1. Negative controls for smoothness and properness -/

/-- Any map from an empty simplicial set to `⊤_ SSet` is a right fibration (vacuously, since every
right horn has a vertex). -/
private theorem isRightFibration_of_isEmpty {E : SSet.{u}} (hE : IsEmpty (E _⦋0⦌)) :
    IsRightFibration (terminal.from E) := by
  rw [isRightFibration_iff_rightFibrations]
  intro A B i hi
  cases hi with
  | intro k hk =>
    refine ⟨fun {f g} _ ↦ ?_⟩
    exfalso
    have hne : (0 : Fin _) ≠ k := Fin.ne_of_lt hk
    let v : (Λ[_, k] : SSet.{u}) _⦋0⦌ :=
      (Λ[_, k] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋_⦌ 0).op (SSet.horn.face k 0 hne)
    exact hE.false (f.app (op ⦋0⦌) v)

/-- A map from an empty simplicial set to a nonempty simplicial set is not right anodyne. -/
private theorem not_isRightAnodyne_of_isEmpty_nonempty {E B : SSet.{u}}
    (hE : IsEmpty (E _⦋0⦌)) (hB : Nonempty (B _⦋0⦌)) (i : E ⟶ B) :
    ¬ IsRightAnodyne i := by
  intro hi
  have hrf : LeanFormalizations.Quasicategories.rightFibrations (terminal.from E) :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_of_isEmpty hE)
  have hLift := ((isRightAnodyne_iff_rightAnodyneExtensions i).1 hi _ hrf).sq_hasLift
    (CommSq.mk (by exact terminal.hom_ext _ _ : 𝟙 E ≫ terminal.from E = i ≫ terminal.from B))
  obtain ⟨L⟩ := hLift.exists_lift
  exact hE.false (L.l.app (op ⦋0⦌) hB.some)

/-- Negative control: the initial vertex inclusion `δ 1 : Δ[0] ⟶ Δ[1]` is **not** smooth.
Pulling back the right-anodyne terminal vertex inclusion `δ 0 : Δ[0] ⟶ Δ[1]` along `δ 1`
produces a map from the empty pullback to a nonempty simplicial set, which is not right anodyne. -/
theorem not_isSmooth_initialEndpoint :
    ¬ IsSmooth (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro hSmooth
  let i : Over.mk (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ⟶
      Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
    Over.homMk (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _)
  have hi : IsRightAnodyne i.left :=
    (isCofinal_iff_isRightAnodyne_of_mono i.left).1 isCofinal_terminalEndpoint
  have hPb : IsRightAnodyne
      (((Over.pullback (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).map i).left) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isSmooth_iff_smoothMaps _).1 hSmooth i ((isRightAnodyne_iff_rightAnodyneExtensions _).1 hi))
  have hEmpty : IsEmpty ((pullback (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (stdSimplex.δ (1 : Fin 2))) _⦋0⦌) :=
    ⟨fun x ↦ by
      have hCond := congrArg (fun f ↦ f.app (op ⦋0⦌) x)
        (pullback.condition (f := (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
          (g := stdSimplex.δ (1 : Fin 2)))
      let p1 := pullback.fst (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (stdSimplex.δ (1 : Fin 2))
      let p2 := pullback.snd (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (stdSimplex.δ (1 : Fin 2))
      have hp1 : p1.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      have hp2 : p2.app (op ⦋0⦌) x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      have h0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (p1.app (op ⦋0⦌) x) 0 = 1 := by rw [hp1]; rfl
      have h1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (p2.app (op ⦋0⦌) x) 0 = 0 := by rw [hp2]; rfl
      have hVal := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0) hCond
      change (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (p1.app (op ⦋0⦌) x) 0 =
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app (op ⦋0⦌)
          (p2.app (op ⦋0⦌) x) 0 at hVal
      rw [h0, h1] at hVal
      exact absurd hVal (by decide)⟩
  have hNonempty : Nonempty ((pullback (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.δ (1 : Fin 2))) _⦋0⦌) :=
    ⟨(pullback.lift (stdSimplex.δ (1 : Fin 2)) (𝟙 Δ[0]) (by simp)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)⟩
  exact not_isRightAnodyne_of_isEmpty_nonempty hEmpty hNonempty _ hPb

/-- Negative control: the terminal vertex inclusion `δ 0 : Δ[0] ⟶ Δ[1]` is **not** proper. -/
theorem not_isProper_terminalEndpoint :
    ¬ IsProper (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro hProper
  let e₀ := SSet.stdSimplex.opIso.{u} ⦋0⦌
  let e₁ := SSet.stdSimplex.opIso.{u} ⦋1⦌
  have hNat := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{u}
    (SimplexCategory.δ (1 : Fin 2))
  rw [SimplexCategory.rev_map_δ] at hNat
  have hEq : stdSimplex.δ.{u} (1 : Fin 2) =
      e₀.inv ≫ SSet.opFunctor.map (stdSimplex.δ.{u} (0 : Fin 2)) ≫ e₁.hom := by
    rw [← Category.assoc, ← Iso.comp_inv_eq]
    exact hNat
  have hSmoothOp : IsSmooth (SSet.opFunctor.map (stdSimplex.δ.{u} (0 : Fin 2))) := hProper
  have hSmooth : IsSmooth (stdSimplex.δ.{u} (1 : Fin 2)) := by
    rw [hEq]
    exact (isSmooth_of_isIso e₀.inv).comp (hSmoothOp.comp (isSmooth_of_isIso e₁.hom))
  exact not_isSmooth_initialEndpoint hSmooth

/-! ### 2. Positive witness for HTT Proposition 4.1.2.15 beyond left/right fibrations -/

local instance : Quasicategory (Δ[0] : SSet.{u}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
    ⟨innerFibrations.of_isIso _⟩

private abbrev toPoint : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

local instance : InnerFibration toPoint.{u} :=
  (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance

private theorem isCartesianFibration_toPoint : IsCartesianFibration toPoint.{u} := by
  refine ⟨inferInstance, fun f y _ ↦ ⟨SSet.const (yonedaEquiv y), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _, isPCartesianEdge_const toPoint _⟩⟩
  rw [SSet.comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private theorem isCocartesianFibration_toPoint : IsCocartesianFibration toPoint.{u} := by
  rw [IsCocartesianFibration]
  let e₁ := SSet.stdSimplex.opIso.{u} ⦋1⦌
  let e₀ := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hsq : IsPullback e₁.hom (SSet.opFunctor.map toPoint.{u}) toPoint.{u} e₀.hom :=
    IsPullback.of_horiz_isIso ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact isCartesianFibration_of_isPullback hsq isCartesianFibration_toPoint

private theorem noDescendingEdge {a b : (Δ[1] : SSet.{u}) _⦋0⦌} (e : Edge a b)
    (ha : a 0 = 1) (hb : b 0 = 0) : False := by
  have hs : e.edge 0 = 1 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.src_eq).trans ha
  have ht : e.edge 1 = 0 := (congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) e.tgt_eq).trans hb
  have le : e.edge 0 ≤ e.edge 1 := stdSimplex.monotone_apply e.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [hs, ht] at le
  exact absurd le (by decide)

private theorem not_isRightFibration_toPoint : ¬ IsRightFibration toPoint.{u} := fun h ↦ by
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 h).2
    (𝟙 (Δ[1] : SSet.{u}))
  let f := Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have hf : yonedaEquiv.symm f.edge = 𝟙 (Δ[1] : SSet.{u}) := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at hCart
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 hCart
  exact noDescendingEdge I.inv rfl rfl

private theorem not_isLeftFibration_toPoint : ¬ IsLeftFibration toPoint.{u} := fun h ↦ by
  have hRightOp : IsRightFibration (SSet.opFunctor.map toPoint.{u}) :=
    (isLeftFibration_iff_op_isRightFibration toPoint.{u}).1 h
  let e₁ := SSet.stdSimplex.opIso.{u} ⦋1⦌
  let e₀ := SSet.stdSimplex.opIso.{u} ⦋0⦌
  have hEq : toPoint.{u} = e₁.inv ≫ SSet.opFunctor.map toPoint.{u} ≫ e₀.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRight : IsRightFibration toPoint.{u} := by
    rw [isRightFibration_iff_rightFibrations, hEq]
    exact LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      (LeanFormalizations.Quasicategories.rightFibrations.of_isIso _)
      (LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
        ((isRightFibration_iff_rightFibrations _).1 hRightOp)
        (LeanFormalizations.Quasicategories.rightFibrations.of_isIso _))
  exact not_isRightFibration_toPoint hRight

/-- The projection `fst : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is a Cartesian fibration that is not a right
fibration, and a coCartesian fibration that is not a left fibration. -/
private theorem isCartesianFibration_fst_delta1 :
    IsCartesianFibration (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) := by
  have hPb : IsPullback (snd (Δ[1] : SSet.{u}) Δ[1]) (fst (Δ[1] : SSet.{u}) Δ[1])
      toPoint.{u} toPoint.{u} :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct (Δ[1] : SSet.{u}) Δ[1]) stdSimplex.isTerminalObj₀).flip
  exact isCartesianFibration_of_isPullback hPb isCartesianFibration_toPoint

private theorem isCocartesianFibration_fst_delta1 :
    IsCocartesianFibration (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) := by
  have hPb : IsPullback (snd (Δ[1] : SSet.{u}) Δ[1]) (fst (Δ[1] : SSet.{u}) Δ[1])
      toPoint.{u} toPoint.{u} :=
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct (Δ[1] : SSet.{u}) Δ[1]) stdSimplex.isTerminalObj₀).flip
  exact isCocartesianFibration_of_isPullback hPb isCocartesianFibration_toPoint

private theorem not_isLeftFibration_fst_delta1 :
    ¬ IsLeftFibration (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) := fun h ↦ by
  let s : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 Δ[1])
  have hsfst : s ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
      toPoint.{u} ≫ stdSimplex.δ (0 : Fin 2) := by
    simp [s]
  have hssnd : s ≫ snd (Δ[1] : SSet.{u}) Δ[1] = 𝟙 Δ[1] := by
    simp [s]
  have hPb : IsPullback s toPoint.{u} (fst (Δ[1] : SSet.{u}) Δ[1])
      (stdSimplex.δ (0 : Fin 2)) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsfst
      (fun t ↦ t.fst ≫ snd Δ[1] Δ[1])
      (fun t ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, hsfst, ← Category.assoc,
            show (t.fst ≫ snd Δ[1] Δ[1]) ≫ toPoint.{u} = t.snd from
              stdSimplex.isTerminalObj₀.hom_ext _ _]
          exact t.condition.symm
        · rw [Category.assoc, hssnd, Category.comp_id])
      (fun t ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
      (fun t m hm _ ↦ by
        have h2 := congrArg (· ≫ snd (Δ[1] : SSet.{u}) Δ[1]) hm
        rw [Category.assoc, hssnd, Category.comp_id] at h2
        exact h2))
  have hLeft : IsLeftFibration toPoint.{u} :=
    (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations.of_isPullback hPb
        ((isLeftFibration_iff_leftFibrations _).1 h))
  exact not_isLeftFibration_toPoint hLeft

-- HTT Proposition 4.1.2.15 applied to a coCartesian fibration that is NOT a left fibration.
example :
    IsCocartesianFibration (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) ∧
      ¬ IsLeftFibration (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) ∧
      IsSmooth (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) :=
  ⟨isCocartesianFibration_fst_delta1, not_isLeftFibration_fst_delta1,
    isSmooth_of_isCocartesianFibration isCocartesianFibration_fst_delta1⟩

-- Dual of HTT Proposition 4.1.2.15 applied to a Cartesian fibration that is NOT a right fibration.
example :
    IsCartesianFibration toPoint.{u} ∧ ¬ IsRightFibration toPoint.{u} ∧ IsProper toPoint.{u} :=
  ⟨isCartesianFibration_toPoint, not_isRightFibration_toPoint,
    isProper_of_isCartesianFibration isCartesianFibration_toPoint⟩

/-! ### 3. Positive witness for HTT Remark 4.1.2.10 -/

-- Pulling back the cofinal map `δ 0 : Δ[0] ⟶ Δ[1]` along the smooth map `fst : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`
-- yields a cofinal map.
example : IsCofinal ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (Δ[1] : SSet.{u})) := by
  have hPb : IsPullback (fst (Δ[0] : SSet.{u}) Δ[1])
      ((stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (Δ[1] : SSet.{u}))
      (stdSimplex.δ (0 : Fin 2)) (fst (Δ[1] : SSet.{u}) Δ[1]) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
      (fun t ↦ lift t.fst (t.snd ≫ snd Δ[1] Δ[1]))
      (fun t ↦ by simp)
      (fun t ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simp [t.condition]
        · simp)
      (fun t m hm₁ hm₂ ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · simpa using hm₁
        · have := congrArg (· ≫ snd (Δ[1] : SSet.{u}) Δ[1]) hm₂
          simpa using this))
  exact IsCofinal.of_isPullback_isSmooth hPb isCofinal_terminalEndpoint
    (isSmooth_of_isCocartesianFibration isCocartesianFibration_fst_delta1)

-- Dual of HTT Lemma 4.1.3.2 + dual of HTT Remark 4.1.2.10 + Proposition 4.1.2.15:
-- `toPoint : Δ[1] ⟶ Δ[0]` is a coCartesian fibration with weakly contractible fiber `Δ[1]`, hence
-- left cofinal; pulling it back along the Cartesian fibration `toPoint : Δ[1] ⟶ Δ[0]` yields the
-- left cofinal projection `snd : Δ[1] ⊗ Δ[1] ⟶ Δ[1]`.
private theorem isWeaklyContractible_delta1 :
    HigherToposTheory.IsWeaklyContractible (Δ[1] : SSet.{u}) :=
  (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_stdSimplexOne_toPoint toPoint.{u}))).2
    (by
      rw [HigherToposTheory.IsWeaklyContractible]
      have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId]
      exact simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isIso (𝟙 Δ[0])))

private theorem isLeftCofinal_toPoint :
    LeanFormalizations.Quasicategories.IsLeftCofinal toPoint.{u} := by
  refine isLeftCofinal_of_isCocartesianFibration_of_isWeaklyContractible_fibers
    isCocartesianFibration_toPoint fun s ↦ ?_
  let e : pullback toPoint.{u} (SSet.const s : (Δ[0] : SSet.{u}) ⟶ Δ[0]) ≅ (Δ[1] : SSet.{u}) :=
    { hom := pullback.fst _ _
      inv := pullback.lift (𝟙 Δ[1]) toPoint.{u} (stdSimplex.isTerminalObj₀.hom_ext _ _)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  rw [isWeaklyContractible_iff_of_iso e]
  exact isWeaklyContractible_delta1

example : LeanFormalizations.Quasicategories.IsLeftCofinal
    (snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) := by
  have hPb : IsPullback (fst (Δ[1] : SSet.{u}) Δ[1]) (snd (Δ[1] : SSet.{u}) Δ[1])
      toPoint.{u} toPoint.{u} :=
    IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct (Δ[1] : SSet.{u}) Δ[1]) stdSimplex.isTerminalObj₀
  exact IsLeftCofinal.of_isPullback_isCartesianFibration hPb
    isLeftCofinal_toPoint isCartesianFibration_toPoint

/-! ### 4. Positive witness for HTT Proposition 4.1.2.13 -/

-- Gluing two copies of `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` along the monomorphism `Δ[1] ◁ δ 0` preserves
-- smoothness (and properness).
example :
    let i : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
      (Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2)
    let p' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] := fst Δ[1] Δ[1]
    IsSmooth (pushout.desc p' p' (rfl : i ≫ p' = i ≫ p')) ∧
      IsProper (pushout.desc p' p' (rfl : i ≫ p' = i ≫ p')) := by
  intro i p'
  have : Mono i := by
    refine ⟨fun {W} f g hEq ↦ ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · have := congrArg (· ≫ fst (Δ[1] : SSet.{u}) Δ[1]) hEq
      simpa [i] using this
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hpo : IsPushout i i (pushout.inl i i) (pushout.inr i i) := IsPushout.of_hasPushout i i
  have hip : i ≫ p' = fst (Δ[1] : SSet.{u}) Δ[0] := by simp [i, p']
  refine ⟨isSmooth_of_isPushout hpo hip hip
      (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
      (isSmooth_fst _ _) (isSmooth_fst _ _) (isSmooth_fst _ _),
    isProper_of_isPushout hpo hip hip
      (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
      (isProper_fst _ _) (isProper_fst _ _) (isProper_fst _ _)⟩

/-! ### 5. Positive witness and negative control for HTT Lemma 4.1.3.2 -/

-- Positive witness: `fst : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is a non-right-fibration Cartesian fibration over
-- `Δ[1]` whose fibers are isomorphic to `Δ[1]` (weakly contractible), hence it is cofinal.
example : IsCofinal (fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})) := by
  refine isCofinal_of_isCartesianFibration_of_isWeaklyContractible_fibers
    isCartesianFibration_fst_delta1 fun s ↦ ?_
  let e : pullback (fst (Δ[1] : SSet.{u}) Δ[1]) (SSet.const s : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≅
      (Δ[1] : SSet.{u}) :=
    { hom := pullback.fst _ _ ≫ snd Δ[1] Δ[1]
      inv := pullback.lift (lift (SSet.const s) (𝟙 Δ[1])) (stdSimplex.isTerminalObj₀.from Δ[1])
        (by rw [lift_fst, SSet.comp_const])
      hom_inv_id := by
        apply pullback.hom_ext
        · apply CartesianMonoidalCategory.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, lift_fst, SSet.comp_const, Category.id_comp]
            rw [pullback.condition, SSet.comp_const]
          · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  rw [isWeaklyContractible_iff_of_iso e]
  exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_isCofinal
      (isCofinal_stdSimplexOne_toPoint toPoint.{u}))).2
    (by
      rw [HigherToposTheory.IsWeaklyContractible]
      have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 Δ[0] :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId]
      exact simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isIso (𝟙 Δ[0])))

-- Negative control: the inclusion `⊥ ⟶ Δ[0]` of the empty subcomplex is a Cartesian fibration
-- (in fact a right fibration) whose unique fiber is empty (not weakly contractible), and it is
-- NOT cofinal.
private abbrev emptyToPoint :
    ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ Δ[0] :=
  Subcomplex.ι ⊥

theorem isCartesianFibration_emptyToPoint :
    IsCartesianFibration emptyToPoint.{u} := by
  have hEmpty : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) :=
    ⟨fun x ↦ x.2⟩
  have hEq : emptyToPoint.{u} =
      terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRight : IsRightFibration emptyToPoint.{u} := by
    rw [isRightFibration_iff_rightFibrations, hEq]
    exact LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_of_isEmpty hEmpty))
      (LeanFormalizations.Quasicategories.rightFibrations.of_isIso _)
  exact ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1 hRight).1

theorem not_isCofinal_emptyToPoint :
    ¬ IsCofinal emptyToPoint.{u} := by
  intro hCof
  have hEmpty : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌) :=
    ⟨fun x ↦ x.2⟩
  have hAnod : IsRightAnodyne emptyToPoint.{u} :=
    (isCofinal_iff_isRightAnodyne_of_mono _).1 hCof
  exact not_isRightAnodyne_of_isEmpty_nonempty hEmpty ⟨stdSimplex.obj₀Equiv.symm 0⟩ _ hAnod

example :
    IsCartesianFibration emptyToPoint.{u} ∧ ¬ IsCofinal emptyToPoint.{u} :=
  ⟨isCartesianFibration_emptyToPoint, not_isCofinal_emptyToPoint⟩

end

end SmoothMapsTests
