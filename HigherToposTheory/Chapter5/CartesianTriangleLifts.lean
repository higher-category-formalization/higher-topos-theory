module

public import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.CocartesianCylinderComposition
import LeanFormalizations.Quasicategories.CartesianTriangleCancellation

/-!
# Cartesian lifts over triangles

For a coCartesian fibration over the standard triangle, Cartesian lifts
in the pullbacks to the two short edges suffice to construct Cartesian
lifts over the entire triangle. The local lifting tests pass to the original
total space by the dual of HTT Corollary 5.2.2.4, and an inner horn gives
the lifts over the long edge.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private abbrev HasCartesianLiftsOver {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) : Prop :=
  ∀ x : (Δ[0] : SSet.{u}) ⟶ X, x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ e →
    ∃ l : (Δ[1] : SSet.{u}) ⟶ X,
      stdSimplex.δ (0 : Fin 2) ≫ l = x ∧ l ≫ p = e ∧ IsCartesianEdge p l

private theorem HasCartesianLiftsOver.of_pullback {X Y S : SSet.{u}} {p : X ⟶ S}
    {r : Y ⟶ Δ[1]} {u : Y ⟶ X} {e : (Δ[1] : SSet.{u}) ⟶ S}
    (hp : IsCocartesianFibration p) (pb : IsPullback u r p e) (hr : IsCartesianFibration r) :
    HasCartesianLiftsOver p e := by
  intro x hx
  let y := pb.lift x (stdSimplex.δ (0 : Fin 2)) hx
  have hy : y ≫ r = stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _ := by
    rw [show y ≫ r = _ from pb.lift_snd x _ hx, Category.comp_id]
  obtain ⟨l, hlx, hlp, hl⟩ := hr.2 (𝟙 _) y hy
  refine ⟨l ≫ u, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hlx, show y ≫ u = _ from pb.lift_fst x _ hx]
  · rw [Category.assoc, pb.w, ← Category.assoc, hlp, Category.id_comp]
  · have hp' : IsCartesianFibration (opFunctor.map p) := hp
    exact (isCartesianEdge_iff_isCocartesianEdge_op p _).2
      ((hp'.isCocartesianEdge_iff_isLocallyCocartesianEdge _).2
        ((isLocallyCartesianEdge_iff_isLocallyCocartesianEdge_op p _).1
          ((isLocallyCartesianEdge_iff_of_isPullback pb l).1 hl.isLocallyCartesianEdge)))

private theorem HasCartesianLiftsOver.degenerate {X S : SSet.{u}} [S.Quasicategory] (p : X ⟶ S)
    [InnerFibration p]
    (v : (Δ[0] : SSet.{u}) ⟶ S) : HasCartesianLiftsOver p (stdSimplex.σ 0 ≫ v) := by
  intro x hx
  have hδσ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{u}) :=
    CosimplicialObject.δ_comp_σ_self' stdSimplex rfl
  have hx' : x ≫ p = v := by simpa only [← Category.assoc, hδσ, Category.id_comp] using hx
  let y := SSet.yonedaEquiv x
  have hy : (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) = x := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  refine ⟨SSet.const y, (SSet.comp_const _ _).trans hy, ?_, ?_⟩
  · rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) y, Category.assoc, hy, hx']
  · exact isPCartesianEdge_const p y

private theorem HasCartesianLiftsOver.of_short {X S : SSet.{u}} [S.Quasicategory]
    (p : X ⟶ S) [InnerFibration p] (σ : (Δ[2] : SSet.{u}) ⟶ S)
    (h01 : HasCartesianLiftsOver p (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h12 : HasCartesianLiftsOver p (stdSimplex.δ (0 : Fin 3) ≫ σ)) :
    HasCartesianLiftsOver p (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  intro x hx
  have hTarget : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    (CosimplicialObject.δ_comp_δ_self stdSimplex (i := 0)).symm
  have hMiddle : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide)
  obtain ⟨r, hrx, hrp, hr⟩ := h12 x (by
    rw [← Category.assoc, ← hTarget, Category.assoc]
    exact hx)
  obtain ⟨l, hly, hlp, hl⟩ := h01 (stdSimplex.δ 1 ≫ r) (by
    rw [Category.assoc, hrp, ← Category.assoc, ← Category.assoc, hMiddle])
  let a := horn₂₁.isPushout.desc l r hly
  have ha₀ : horn₂₁.ι₀₁ ≫ a = l := horn₂₁.isPushout.inl_desc _ _ _
  have ha₁ : horn₂₁.ι₁₂ ≫ a = r := horn₂₁.isPushout.inr_desc _ _ _
  have hδ₂ : horn₂₁.ι₀₁.{u} ≫ (horn 2 1).ι = stdSimplex.δ (2 : Fin 3) := by simp
  have hδ₀ : horn₂₁.ι₁₂.{u} ≫ (horn 2 1).ι = stdSimplex.δ (0 : Fin 3) := by simp
  have sq : CommSq a (horn 2 1).ι p σ := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₀, ← Category.assoc, hδ₂, hlp]
    · rw [← Category.assoc, ha₁, ← Category.assoc, hδ₀, hrp]⟩
  have hi := innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)
  obtain ⟨T⟩ := ((hi p (mem_innerFibrations p)).sq_hasLift sq).exists_lift
  have hT₂ : stdSimplex.δ (2 : Fin 3) ≫ T.l = l := by
    rw [← hδ₂, Category.assoc, T.fac_left, ha₀]
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T.l = r := by
    rw [← hδ₀, Category.assoc, T.fac_left, ha₁]
  refine ⟨stdSimplex.δ 1 ≫ T.l, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hTarget, Category.assoc, hT₀, hrx]
  · rw [Category.assoc, T.fac_right]
  · apply (isCartesianEdge_iff_shared _ _).2
    exact (LeanFormalizations.Quasicategories.isCartesianEdge_first_iff_long_of_isCartesianEdge_last
      p T.l (by rw [hT₀]; exact (isCartesianEdge_iff_shared _ _).1 hr)).1
        (by rw [hT₂]; exact (isCartesianEdge_iff_shared _ _).1 hl)

private theorem triangleEdge_cases (e : (Δ[1] : SSet.{u}) ⟶ Δ[2]) :
    (∃ v : (Δ[0] : SSet.{u}) ⟶ Δ[2], e = stdSimplex.σ 0 ≫ v) ∨
    ∃ i : Fin 3, e = stdSimplex.δ i := by
  by_cases he : SSet.yonedaEquiv e 0 = SSet.yonedaEquiv e 1
  · exact Or.inl ⟨stdSimplex.δ 0 ≫ e, stdSimplex_edge_eq_of_apply_eq e he⟩
  right
  have h := stdSimplex.monotone_apply (SSet.yonedaEquiv e) (show (0 : Fin 2) ≤ 1 by decide)
  let a := SSet.yonedaEquiv e 0
  let b := SSet.yonedaEquiv e 1
  change a ≤ b at h
  change a ≠ b at he
  rw [stdSimplex_edge_eq_mkOfLe e]
  change ∃ i : Fin 3, stdSimplex.map (SimplexCategory.mkOfLe a b h) = stdSimplex.map (SimplexCategory.δ i)
  generalize a = a' at *
  generalize b = b' at *
  fin_cases a' <;> fin_cases b' <;> try (exact (he rfl).elim)
  · refine ⟨2, congrArg stdSimplex.map ?_⟩
    ext i
    fin_cases i <;> rfl
  · refine ⟨1, congrArg stdSimplex.map ?_⟩
    ext i
    fin_cases i <;> rfl
  · exact False.elim ((by decide : ¬ ((1 : Fin 3) ≤ 0)) h)
  · refine ⟨0, congrArg stdSimplex.map ?_⟩
    ext i
    fin_cases i <;> rfl
  · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 0)) h)
  · exact False.elim ((by decide : ¬ ((2 : Fin 3) ≤ 1)) h)

/-- The two short faces determine Cartesianness of a coCartesian fibration
over the standard triangle. Any strict pullback presentations of the two faces
may be used. -/
theorem IsCocartesianFibration.isCartesianFibration_triangle_of_short
    {X Y Z : SSet.{u}} {p : X ⟶ Δ[2]} {u : Y ⟶ X} {v : Z ⟶ X}
    {q : Y ⟶ Δ[1]} {r : Z ⟶ Δ[1]} (hp : IsCocartesianFibration p)
    (pbq : IsPullback u q p (stdSimplex.δ (2 : Fin 3)))
    (pbr : IsPullback v r p (stdSimplex.δ (0 : Fin 3)))
    (hq : IsCartesianFibration q) (hr : IsCartesianFibration r) :
    IsCartesianFibration p := by
  let : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hp |>.1
  have h01 := HasCartesianLiftsOver.of_pullback hp pbq hq
  have h12 := HasCartesianLiftsOver.of_pullback hp pbr hr
  have h02 := HasCartesianLiftsOver.of_short p (𝟙 _) (by simpa only [Category.comp_id] using h01)
    (by simpa only [Category.comp_id] using h12)
  refine ⟨inferInstance, fun e ↦ ?_⟩
  rcases triangleEdge_cases e with ⟨w, rfl⟩ | ⟨i, rfl⟩
  · exact HasCartesianLiftsOver.degenerate p w
  · fin_cases i
    · exact h12
    · have H : HasCartesianLiftsOver p (stdSimplex.δ (1 : Fin 3)) := by simpa only [Category.comp_id] using h02
      exact H
    · exact h01

end HigherToposTheory
