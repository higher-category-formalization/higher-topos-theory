module

import all HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Right transport for the shifted Cartesian sections

HTT Theorem 6.3.5.13 (b″), pp. 625–626. The terminal shift convention follows
Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence

set_option backward.isDefEq.respectTransparency false in
/-- Over the shift edge, the given Cartesian family and the one defining right
transport agree at time one. Compare their sources in the strict zero fiber.
Only the Cartesian half of the bicartesian fibration is needed here. -/
private theorem rightChart {D M T : SSet.{v}} {p : M ⟶ T} (hp : IsCartesianFibration p)
    (b : Δ[1] ⟶ T)
    (a : D ⟶ correspondenceFiber (pullback.snd p b) 0)
    (d : D ⟶ correspondenceFiber (pullback.snd p b) 1)
    (H : D ⊗ Δ[1] ⟶ M) (hH : H ≫ p = snd D Δ[1] ≫ b)
    (h₀ : SSet.ι₀ ≫ H = a ≫ pullback.fst _ _ ≫ pullback.fst p b)
    (h₁ : SSet.ι₁ ≫ H = d ≫ pullback.fst _ _ ≫ pullback.fst p b)
    (hc : ∀ x : D _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ H))
    (G : correspondenceFiber (pullback.snd p b) 1 ⟶ correspondenceFiber (pullback.snd p b) 0)
    (hG : (strictIntervalCorrespondence (pullback.snd p b)).IsAssociatedRight G) :
    AreHomotopic (d ≫ G) a := by
  let m := pullback.snd p b
  have hm : IsCartesianFibration m :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp
  let L := pullback.lift H (snd D Δ[1]) hH
  have hL : L ≫ m = snd D Δ[1] := pullback.lift_snd _ _ _
  have face (i : Fin 2) (f : D ⟶ correspondenceFiber m i)
      (hf : intervalFace D i ≫ H = f ≫ pullback.fst _ _ ≫ pullback.fst p b) :
      intervalFace D i ≫ L = f ≫ pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, show L ≫ pullback.fst p b = H from
        pullback.lift_fst _ _ _, hf]
    · rw [Category.assoc, Category.assoc, pullback.condition, SSet.comp_const]
      exact (congrArg (intervalFace D i ≫ ·) hL).trans (lift_snd _ _)
  have hL₀ := face 0 a (by simpa [intervalFace, SSet.ι₀] using h₀)
  have hL₁ := face 1 d (by simpa [intervalFace, SSet.ι₁] using h₁)
  obtain ⟨R, hR⟩ := hG
  let K : D ⊗ Δ[1] ⟶ pullback p b := (d ▷ (Δ[1] : SSet.{v})) ≫ R.hom
  have hK : K ≫ m = snd D Δ[1] :=
    (Category.assoc _ _ _).trans
      ((congrArg ((d ▷ (Δ[1] : SSet.{v})) ≫ ·) R.over).trans (whiskerRight_snd _ _))
  have whisker (i : Fin 2) : intervalFace D i ≫ K = d ≫ intervalFace _ i ≫ R.hom := by
    have e : intervalFace D i ≫ (d ▷ (Δ[1] : SSet.{v})) = d ≫ intervalFace _ i := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    dsimp only [K]
    rw [← Category.assoc, e, Category.assoc]
  have hK₁ : intervalFace D 1 ≫ K = intervalFace D 1 ≫ L := by
    rw [whisker, R.atTarget, hL₁]
    simp only [targetInclusion, strictIntervalCorrespondence, Category.id_comp, m]
  have hK₀ : intervalFace D 0 ≫ K = (d ≫ G) ≫ pullback.fst _ _ := by
    rw [whisker, R.atSource]
    simp only [sourceInclusion, strictIntervalCorrespondence, Category.id_comp, Category.assoc]
  have cartK (x : D _⦋0⦌) : IsCartesianEdge m (intervalEdge x ≫ K) := by
    have e : intervalEdge x ≫ (d ▷ (Δ[1] : SSet.{v})) = intervalEdge (d.app _ x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    dsimp only [K]
    rw [← Category.assoc, e]
    exact hR _
  have cartL (x : D _⦋0⦌) : IsCartesianEdge m (intervalEdge x ≫ L) := by
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p b)
    rw [Category.assoc, show L ≫ pullback.fst p b = H from pullback.lift_fst _ _ _]
    exact hc x
  have h := areHomotopic_of_cartesian_cylinders hm K L hK hL hK₁ cartK cartL
  convert h using 1
  · apply pullback.hom_ext
    · rw [pullback.lift_fst, hK₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [pullback.lift_fst, hL₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end HigherToposTheory.ShiftSection
