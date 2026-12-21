module

import HigherToposTheory.Chapter5.CovariantTowerHomotopyLimits
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
A tower over `Δ[1]` with the two-sheet projection at its first transition
and the identity thereafter. The strict limit still has both sheets,
with its stage-one projection an isomorphism. Its map to the limit of a
covariant fibrant replacement compares the original limit projections.
-/

open CategoryTheory Limits HigherToposTheory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (kanFibrations_eq_left_inf_right leftFibrations)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev base : SSet.{0} := Δ[1]
private abbrev sheets : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private abbrev projection : base ⨯ sheets ⟶ base := prod.fst
private abbrev cover : Over base := Over.mk projection

private theorem projection_leftFibrations : leftFibrations projection := by
  let T : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
  let hT : IsTerminal T := Functor.isTerminalConst _ Types.isTerminalPUnit
  let t : sheets ⟶ T := SSet.const PUnit.unit
  let e := hT.uniqueUpToIso terminalIsTerminal
  have ht : fibrations SSet.{0} t := (HomotopicalAlgebra.fibration_iff _).1 (SSet.fibration_of_const t)
  rw [kanFibrations_eq_left_inf_right] at ht
  have h : leftFibrations (terminal.from sheets) := by
    rw [show terminal.from sheets = t ≫ e.hom from terminalIsTerminal.hom_ext _ _]
    exact leftFibrations.comp_mem _ _ ht.1 (MorphismProperty.of_isIso _ _)
  exact leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' base sheets).flip h

private theorem projection_not_mono : ¬ Mono projection := by
  intro h
  let x : (Δ[0] : SSet.{0}) ⟶ base := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let a := prod.lift x (SSet.const (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ sheets)
  let b := prod.lift x (SSet.const (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ sheets)
  have he : a = b := (cancel_mono projection).1 (by simp [a, b, projection])
  have hm := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ prod.snd)) he
  exact (by decide : (0 : Fin 2) ≠ 1)
    (by simpa only [a, b, prod.lift_snd, SSet.yonedaEquiv_const] using hm)

private abbrev stage (n : ℕ) : Over base :=
  match n with
  | 0 => Over.mk (𝟙 base)
  | _ + 1 => cover

private abbrev transition (n : ℕ) : stage (n + 1) ⟶ stage n :=
  match n with
  | 0 => Over.homMk projection (Category.comp_id projection)
  | _ + 1 => 𝟙 cover

private abbrev tower : ℕᵒᵖ ⥤ Over base := Functor.ofOpSequence (X := stage) transition

example : ¬ Mono (tower.map (homOfLE (Nat.le_add_right 0 1)).op).left := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  exact projection_not_mono

private abbrev towerLeg (n : ℕ) : cover ⟶ stage n :=
  match n with
  | 0 => transition 0
  | _ + 1 => 𝟙 cover

private def coverCone : Cone tower :=
  ⟨cover, NatTrans.ofOpSequence towerLeg (by
    intro n
    change 𝟙 cover ≫ towerLeg n = towerLeg (n + 1) ≫ tower.map (homOfLE (Nat.le_add_right n 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    cases n <;> exact (Category.id_comp _).symm)⟩

private def coverConeIsLimit : IsLimit coverCone := by
  have htail (c : Cone tower) (n : ℕ) : c.π.app (op (n + 1)) = c.π.app (op 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := c.w ((homOfLE (Nat.le_add_right (n + 1) 1)).op : op (n + 2) ⟶ op (n + 1))
      rw [Functor.ofOpSequence_map_homOfLE_succ] at h
      exact ((Category.comp_id _).symm.trans h).trans ih
  refine ⟨fun c ↦ c.π.app (op 1), ?_, ?_⟩
  · intro c j
    cases j with
    | op n =>
      cases n with
      | zero =>
        have h := c.w ((homOfLE (Nat.le_add_right 0 1)).op : op 1 ⟶ op 0)
        rwa [Functor.ofOpSequence_map_homOfLE_succ] at h
      | succ n =>
        change c.π.app (op 1) ≫ 𝟙 cover = c.π.app (op (n + 1))
        exact (Category.comp_id (c.π.app (op 1))).trans (htail c n).symm
  · intro c m h
    have h₁ := h (op 1)
    change m ≫ 𝟙 cover = c.π.app (op 1) at h₁
    exact (Category.comp_id m).symm.trans h₁

example : IsIso (limit.π tower (op 1)) ∧
    ∃ (G : ℕᵒᵖ ⥤ Over base) (g : tower ⟶ G),
      IsCovariantFibrantTower G ∧ covariantHEquivalences base (limMap g) ∧
      ∀ n : ℕ, limMap g ≫ limit.π G (op n) = limit.π tower (op n) ≫ g.app (op n) := by
  let e := (limit.isLimit tower).conePointUniqueUpToIso coverConeIsLimit
  have he : e.hom = limit.π tower (op 1) := by
    have h₁ := (limit.isLimit tower).conePointUniqueUpToIso_hom_comp coverConeIsLimit (op 1)
    change e.hom ≫ 𝟙 cover = limit.π tower (op 1) at h₁
    exact (Category.comp_id e.hom).symm.trans h₁
  refine ⟨he ▸ e.isIso_hom, ?_⟩
  obtain ⟨G, g, hG, hg⟩ := exists_covariantFibrantTowerReplacement tower
  have hz : leftFibrations (tower.obj (op 0)).hom := leftFibrations.id_mem _
  have hs (n : ℕ) : leftFibrations (tower.map (homOfLE (Nat.le_add_right n 1)).op).left := by
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    cases n with
    | zero =>
      exact projection_leftFibrations
    | succ n =>
      exact leftFibrations.id_mem _
  exact ⟨G, g, hG, covariantHEquivalences_limMap_of_leftFibrationTower g hz hs hG hg,
    fun n ↦ limMap_π g (op n)⟩
