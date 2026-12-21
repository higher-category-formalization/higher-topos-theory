module

import HigherToposTheory.Chapter1.EnrichedFinality
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import HigherToposTheory.Chapter6.FiberwiseLocalization

/-!
# A reflective subcategory assembled fiberwise (HTT Lemmas 6.5.2.3 and 6.5.2.4)

Let `p = snd : Δ[1] × Δ[1] ⟶ Δ[1]`, a Cartesian fibration as a base change of `Δ[1] ⟶ Δ[0]`.
Let `C₀` be the full subcategory on the pairs `(x, s)` with `x` final in `Δ[1]`, that is,
`x = 1`. It is not all of `Δ[1] × Δ[1]`, and the base `Δ[1]` is not a point.

- `C₀` is closed under `p`-Cartesian pullback. The first component of a `p`-Cartesian edge is
  Cartesian over `Δ[0]` (`IsCartesianFibration.isCartesianEdge_comp_of_forall_exists`), so it is
  an equivalence of `Δ[1]` and has equal endpoints.
- Each strict fiber `C_s` maps isomorphically to `Δ[1]` by the first projection, and `(C₀)_s` is
  the preimage of the final objects of `Δ[1]`. These are reflective by Example 5.2.7.10, and the
  preimage along an isomorphism is reflective by Corollary 5.2.7.11.

Lemma 6.5.2.4 (through Lemma 6.5.2.3) then shows that `C₀` is reflective in `Δ[1] × Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet HigherToposTheory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace FiberwiseLocalizationExamples

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

private abbrev deltaOne : SSet.{0} := Δ[1]

private instance : deltaOne.Quasicategory := quasicategory_stdSimplex 1

/-- The full subcategory `C₀ ⊆ Δ[1] × Δ[1]` on the pairs whose first entry is final. -/
private abbrev P₀ : ObjectProperty (deltaOne ⊗ deltaOne).HomotopyCategory :=
  (hFinal deltaOne).inverseImage (SSet.mapHomotopyCategory (fst deltaOne deltaOne))

private theorem isPullback_fst_snd :
    IsPullback (fst deltaOne deltaOne) (snd deltaOne deltaOne)
      (stdSimplex.isTerminalObj₀.from deltaOne) (stdSimplex.isTerminalObj₀.from deltaOne) :=
  IsPullback.of_isLimit_binaryFan_of_isTerminal
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀

/-- The projection `Δ[1] × Δ[1] ⟶ Δ[1]` onto the second factor is a Cartesian fibration. -/
private theorem isCartesianFibration_snd : IsCartesianFibration (snd deltaOne deltaOne) :=
  isCartesianFibration_of_isPullback isPullback_fst_snd
    (MarkedSSet.isCartesianFibration_toPoint deltaOne)

/-- The source of an edge of `Δ[1]` is at most its target. -/
private theorem le_of_edge {a b : deltaOne _⦋0⦌} (e : Edge a b) :
    stdSimplex.obj₀Equiv a ≤ stdSimplex.obj₀Equiv b := by
  have hs : e.edge 0 = stdSimplex.obj₀Equiv a :=
    congrArg (fun z : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ z 0) e.src_eq
  have ht : e.edge 1 = stdSimplex.obj₀Equiv b :=
    congrArg (fun z : (Δ[1] : SSet.{0}) _⦋0⦌ ↦ z 0) e.tgt_eq
  rw [← hs, ← ht]
  exact stdSimplex.monotone_apply e.edge (by decide : (0 : Fin 2) ≤ 1)

/-- A Cartesian edge of `Δ[1] ⟶ Δ[0]` is an equivalence, so its endpoints agree. -/
private theorem eq_of_isCartesianEdge_toPoint (g : (Δ[1] : SSet.{0}) ⟶ deltaOne)
    (hg : IsCartesianEdge (stdSimplex.isTerminalObj₀.from deltaOne) g) :
    g.app (op ⦋0⦌) (iv 0) = g.app (op ⦋0⦌) (iv 1) := by
  let f := Edge.mk' (SSet.yonedaEquiv g)
  have hf : SSet.yonedaEquiv.symm f.edge = g := Equiv.symm_apply_apply _ _
  rw [← hf, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀] at hg
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct f).1 hg
  have h₀ : deltaOne.δ 1 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (iv 0) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  have h₁ : deltaOne.δ 0 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (iv 1) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  rw [← h₀, ← h₁]
  exact stdSimplex.obj₀Equiv.injective (le_antisymm (le_of_edge f) (le_of_edge I.inv))

/-- `C₀` is closed under pullback along Cartesian edges of `snd`. -/
private theorem closed_under_cartesian (e : (Δ[1] : SSet.{0}) ⟶ deltaOne ⊗ deltaOne)
    (he : IsCartesianEdge (snd deltaOne deltaOne) e)
    (h₁ : P₀ (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 1)))) :
    P₀ (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 0))) := by
  have : InnerFibration (snd deltaOne deltaOne) := isCartesianFibration_snd.innerFibration
  have : InnerFibration (stdSimplex.isTerminalObj₀.from deltaOne) :=
    (MarkedSSet.isCartesianFibration_toPoint deltaOne).innerFibration
  have : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  have hfst : IsCartesianEdge (stdSimplex.isTerminalObj₀.from deltaOne)
      (e ≫ fst deltaOne deltaOne) := by
    refine isCartesianFibration_snd.isCartesianEdge_comp_of_forall_exists
      (MarkedSSet.isCartesianFibration_toPoint deltaOne) isPullback_fst_snd.w (fun y g hy ↦ ?_) he
    let y₀ : (deltaOne ⊗ deltaOne) _⦋0⦌ := SSet.yonedaEquiv y
    have hy_const : y = SSet.const y₀ := by
      rw [← SSet.yonedaEquiv_symm_zero]; exact (Equiv.symm_apply_apply _ _).symm
    let g₁ : (Δ[1] : SSet.{0}) ⟶ deltaOne ⊗ deltaOne := lift (SSet.const y₀.1) g
    have hconst : IsCartesianEdge (stdSimplex.isTerminalObj₀.from deltaOne)
        (g₁ ≫ fst deltaOne deltaOne) := by
      rw [CartesianMonoidalCategory.lift_fst]
      exact isPCartesianEdge_const _ y₀.1
    refine ⟨g₁, ?_, CartesianMonoidalCategory.lift_snd _ _,
      isCartesianEdge_of_isPullback isPullback_fst_snd g₁ hconst, hconst⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const, hy_const,
        SSet.const_comp]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact hy.symm
  have h := eq_of_isCartesianEdge_toPoint _ hfst
  change hFinal deltaOne ((SSet.mapHomotopyCategory (fst deltaOne deltaOne)).obj
    (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 1)))) at h₁
  change hFinal deltaOne ((SSet.mapHomotopyCategory (fst deltaOne deltaOne)).obj
    (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (iv 0))))
  rw [SSet.mapHomotopyCategory_obj_mk] at h₁ ⊢
  exact (congrArg (fun x ↦ hFinal deltaOne (SSet.HomotopyCategory.mk x)) h).mpr h₁

/-- The section `x ↦ (x, s)` of the strict fiber of `snd` over `s`. -/
private def fiberSection (s : deltaOne _⦋0⦌) :
    deltaOne ⟶ pullback (snd deltaOne deltaOne) (SSet.const s : (Δ[0] : SSet.{0}) ⟶ deltaOne) :=
  pullback.lift (lift (𝟙 _) (SSet.const s)) (stdSimplex.isTerminalObj₀.from _) (by
    rw [CartesianMonoidalCategory.lift_snd, SSet.comp_const])

/-- The first projection identifies each strict fiber of `snd` with `Δ[1]`. -/
private theorem isIso_fiber_fst (s : deltaOne _⦋0⦌) :
    IsIso (pullback.fst (snd deltaOne deltaOne) (SSet.const s : (Δ[0] : SSet.{0}) ⟶ deltaOne) ≫
      fst deltaOne deltaOne) := by
  refine ⟨fiberSection s, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, fiberSection, pullback.lift_fst_assoc,
          CartesianMonoidalCategory.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, Category.assoc, fiberSection, pullback.lift_fst_assoc,
          CartesianMonoidalCategory.lift_snd, Category.id_comp, pullback.condition,
          SSet.comp_const, SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [fiberSection, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]

/-- Each strict fiber `(C₀)_s ⊆ C_s` is reflective. -/
private theorem isReflectiveSubcategory_fiber (s : deltaOne _⦋0⦌) :
    IsReflectiveSubcategory (P₀.inverseImage (SSet.mapHomotopyCategory
      (pullback.fst (snd deltaOne deltaOne) (SSet.const s : (Δ[0] : SSet.{0}) ⟶ deltaOne)))) := by
  have : InnerFibration (snd deltaOne deltaOne) := isCartesianFibration_snd.innerFibration
  have : (deltaOne ⊗ deltaOne).Quasicategory :=
    quasicategory_of_innerFibration (snd deltaOne deltaOne)
  have : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  have : (pullback (snd deltaOne deltaOne)
      (SSet.const s : (Δ[0] : SSet.{0}) ⟶ deltaOne)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (snd deltaOne deltaOne) (SSet.const s))
  have := isIso_fiber_fst s
  have hφ : IsCocartesianFibration (pullback.fst (snd deltaOne deltaOne)
      (SSet.const s : (Δ[0] : SSet.{0}) ⟶ deltaOne) ≫ fst deltaOne deltaOne) :=
    isCartesianFibration_of_isIso _
  have hRefl : IsReflectiveSubcategory (hFinal deltaOne) :=
    isReflectiveSubcategory_hFinal_of_exists_isHFinal ⟨iv 1, isHFinal_stdSimplex_one⟩
  exact hφ.isReflectiveSubcategory_preimage (hFinal deltaOne) hRefl

/-- **HTT Lemma 6.5.2.4** on `snd : Δ[1] × Δ[1] ⟶ Δ[1]`: the full subcategory on the pairs `(1, s)`
is reflective. -/
example : IsReflectiveSubcategory P₀ :=
  isCartesianFibration_snd.isReflectiveSubcategory_of_strictFiber P₀ closed_under_cartesian
    isReflectiveSubcategory_fiber

/-- `C₀` is a proper full subcategory: the vertex `(0, 0)` does not belong to it. -/
example : ¬ P₀ (SSet.HomotopyCategory.mk ((iv 0, iv 0) : (deltaOne ⊗ deltaOne) _⦋0⦌)) := by
  change ¬ SimplicialMap.IsHFinal ((fst deltaOne deltaOne).app (op ⦋0⦌)
    ((iv 0, iv 0) : (deltaOne ⊗ deltaOne) _⦋0⦌))
  exact not_isHFinal_stdSimplex_zero

end

end FiberwiseLocalizationExamples
