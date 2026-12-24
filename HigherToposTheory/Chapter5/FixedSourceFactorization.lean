module

public import HigherToposTheory.Chapter5.FixedSourceComma

import HigherToposTheory.Chapter5.AdjointFunctorCategories.FixedSourceIdentity
import LeanFormalizations.Quasicategories.CoherentZeroTriangles

/-!
# Initial objects of `T ×_Y Y^{x/}` along a full inclusion

Let `F' ⟶ F ⟶ Γ` be maps of ∞-categories whose composite is a full inclusion, and let `y` be an
object of `F'`. If `θ`, with a morphism from `y` in `Γ`, is a best approximation of `y` by objects
of `F`, then `y` is a best approximation of `θ` by objects of `F'`: an initial object of
`F ×_Γ Γ^{y/}` over `θ` gives an initial object of `F' ×_F F^{θ/}` over `y`.

## Main declarations

- `isLeftFibration_fixedSourceCommaProjection`: the projection `T ×_Y Y^{x/} ⟶ T` is a left
  fibration.
- `isInitial_fixedSourceComma_id`: the identity of `y` is an initial object of `X ×_X X^{y/}`.
- `exists_isInitial_fixedSourceComma_of_factorization`: the statement above.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open LeanFormalizations.Quasicategories (IsInitial boundaryFirstVertex isInitial_iff_boundary
  fixedSourceArrows fixedSourceArrowsTarget fixedSourceArrowsHomEquiv leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem const_yonedaEquiv {X : SSet.{u}} (z : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.const (SSet.yonedaEquiv z) = z := by
  rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

theorem isLeftFibration_fixedSourceCommaProjection {T Y : SSet.{u}} [Y.Quasicategory] (x : Y _⦋0⦌)
    (g : T ⟶ Y) : IsLeftFibration (fixedSourceCommaProjection x g) := by
  rw [isLeftFibration_iff_leftFibrations]
  exact MorphismProperty.of_isPullback (P := LeanFormalizations.Quasicategories.leftFibrations)
    (IsPullback.of_hasPullback _ _)
    (LeanFormalizations.Quasicategories.leftFibrations_fixedSourceArrowsTarget x)

/-- The pair of an object and its identity is an initial object of `X^{y/}`. -/
theorem isInitial_fixedSourceComma_id {X : SSet.{u}} [X.Quasicategory] (y : (Δ[0] : SSet.{u}) ⟶ X) :
    IsInitial (fixedSourceComma (SSet.yonedaEquiv y) (𝟙 X))
      (SSet.yonedaEquiv (fixedSourceCommaLift y (fst _ _ ≫ y)
        (by rw [SSet.ι₀_fst_assoc, const_yonedaEquiv])
        (by rw [SSet.ι₁_fst_assoc, Category.comp_id]))) := by
  let z := fixedSourceCommaLift y (fst _ _ ≫ y)
    (by rw [SSet.ι₀_fst_assoc, const_yonedaEquiv]) (by rw [SSet.ι₁_fst_assoc, Category.comp_id])
  change IsInitial _ (SSet.yonedaEquiv z)
  have : IsIso (pullback.fst (fixedSourceArrowsTarget (SSet.yonedaEquiv y)) (𝟙 X)) := inferInstance
  rw [isInitial_iff_of_trivialKanFibrations (trivialKanFibrations.of_isIso
    (pullback.fst (fixedSourceArrowsTarget (SSet.yonedaEquiv y)) (𝟙 X))), ← SSet.yonedaEquiv_comp]
  have h : z ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (fixedSourceIdentityVertex (SSet.yonedaEquiv y)) := by
    apply (fixedSourceArrowsHomEquiv _).injective
    apply Subtype.ext
    rw [fixedSourceIdentityVertex_cylinder]
    apply (cancel_epi (β_ (Δ[0] : SSet.{u}) Δ[1]).hom).1
    have hz : (fixedSourceCommaEquiv _ _ _ z).val.2 = fst _ _ ≫ y :=
      congrArg Prod.snd (fixedSourceCommaEquiv_lift _ _ _ _)
    rw [fixedSourceCommaEquiv_snd] at hz
    rw [hz, ← const_yonedaEquiv y, SSet.comp_const, SSet.comp_const, const_yonedaEquiv]
  rw [h, Equiv.apply_symm_apply]
  exact isInitial_fixedSourceIdentityVertex _

/-- A vertex receives a homotopy from every initial vertex. -/
theorem exists_homotopy_of_isInitial {P : SSet.{u}} [P.Quasicategory] {σ : P _⦋0⦌}
    (hσ : IsInitial P σ) (r : (Δ[0] : SSet.{u}) ⟶ P) :
    ∃ H : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ P, SSet.ι₀ ≫ H = SSet.const σ ∧ SSet.ι₁ ≫ H = r := by
  have h :=
    LeanFormalizations.Quasicategories.rlp_monomorphisms_fixedSourceArrowsTarget_of_isInitial σ hσ
  have : Mono (initial.to (Δ[0] : SSet.{u})) := inferInstance
  have sq : CommSq (initial.to _) (initial.to (Δ[0] : SSet.{u})) (fixedSourceArrowsTarget σ) r :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨⟨a, _, ha⟩⟩ := (h _ this).sq_hasLift sq
  let b : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma σ (𝟙 P) :=
    pullback.lift a r (by rw [ha, Category.comp_id])
  have hb : b ≫ fixedSourceCommaProjection σ (𝟙 P) = r := pullback.lift_snd _ _ _
  let B := fixedSourceCommaEquiv _ _ _ b
  refine ⟨B.val.2, B.property.1, B.property.2.trans ?_⟩
  rw [Category.comp_id, fixedSourceCommaEquiv_fst, hb]

/-- **Initial objects along a full inclusion.** Let `g : F' ⟶ F` and `e : F ⟶ Γ` be maps of
∞-categories whose composite is a monomorphism, and suppose that every homotopy in `Γ` between maps
with values in `F'` takes place in `F'`. Let `y` be an object of `F'` and let `σ = (θ, k)` be an
initial object of `F ×_Γ Γ^{e(g(y))/}`. Then there is a morphism `κ : θ ⟶ g(y)` such that `(y, κ)`
is an initial object of `F' ×_F F^{θ/}`. -/
theorem exists_isInitial_fixedSourceComma_of_factorization {F' F Γ : SSet.{u}} [F'.Quasicategory]
    [F.Quasicategory] [Γ.Quasicategory] (g : F' ⟶ F) (e : F ⟶ Γ) (hmono : Mono (g ≫ e))
    (hfull : ∀ {K : SSet.{u}} (a b : K ⟶ F') (h : K ⊗ (Δ[1] : SSet.{u}) ⟶ Γ),
      SSet.ι₀ ≫ h = a ≫ g ≫ e → SSet.ι₁ ≫ h = b ≫ g ≫ e → ∃ H : K ⊗ Δ[1] ⟶ F', H ≫ g ≫ e = h)
    (y : (Δ[0] : SSet.{u}) ⟶ F') {x : Γ _⦋0⦌} (hx : SSet.const x = y ≫ g ≫ e)
    (σ : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma x e) (hσ : IsInitial _ (SSet.yonedaEquiv σ)) :
    ∃ z : (Δ[0] : SSet.{u}) ⟶
        fixedSourceComma (SSet.yonedaEquiv (σ ≫ fixedSourceCommaProjection x e)) g,
      IsInitial _ (SSet.yonedaEquiv z) ∧ z ≫ fixedSourceCommaProjection _ g = y := by
  let q := fixedSourceCommaProjection x e
  have hq : IsLeftFibration q := isLeftFibration_fixedSourceCommaProjection x e
  have : (fixedSourceComma x e).Quasicategory := by
    have : InnerFibration q := by
      rw [innerFibration_iff]
      rintro _ _ _ ⟨i, _, hn⟩
      exact hq _ i hn
    exact quasicategory_of_innerFibration q
  let r₁ : (Δ[0] : SSet.{u}) ⟶ fixedSourceComma x e :=
    fixedSourceCommaLift (y ≫ g) (fst _ _ ≫ y ≫ g ≫ e) (by rw [SSet.ι₀_fst_assoc, hx])
      (by rw [SSet.ι₁_fst_assoc, Category.assoc])
  let r : (Δ[0] : SSet.{u}) ⟶ pullback q g :=
    pullback.lift r₁ y (fixedSourceCommaLift_projection _ _ _ _)
  have hr : IsInitial _ (SSet.yonedaEquiv r) := by
    apply isInitial_iff_boundary.2
    intro n f hf
    let v : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryFirstVertex n)
    have hv : v ≫ f = r := by
      apply SSet.yonedaEquiv.injective
      rw [← hf, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    let φ : (∂Δ[n + 1] : SSet.{u}) ⟶ F' := f ≫ pullback.snd q g
    let A := fixedSourceCommaEquiv x e _ (f ≫ pullback.fst q g)
    have hA : A.val.1 = φ ≫ g := by
      rw [fixedSourceCommaEquiv_fst, Category.assoc, pullback.condition, Category.assoc]
    have hA₀ : SSet.ι₀ ≫ A.val.2 = (SSet.const (SSet.yonedaEquiv y) : _ ⟶ F') ≫ g ≫ e := by
      rw [A.property.1, ← SSet.comp_const (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        (∂Δ[n + 1] : SSet.{u}) ⟶ Δ[0]) x, hx, ← Category.assoc]
      congr 1
      rw [← const_yonedaEquiv y, SSet.comp_const, const_yonedaEquiv]
    obtain ⟨H, hH⟩ := hfull _ φ A.val.2 hA₀ (by rw [A.property.2, hA, Category.assoc])
    have hH₀ : SSet.ι₀ ≫ H = SSet.const (SSet.yonedaEquiv y) := by
      apply (cancel_mono (g ≫ e)).1
      rw [Category.assoc, hH, hA₀]
    have hH₁ : SSet.ι₁ ≫ H = φ := by
      apply (cancel_mono (g ≫ e)).1
      rw [Category.assoc, hH, A.property.2, hA, Category.assoc]
    let b : (∂Δ[n + 1] : SSet.{u}) ⟶ fixedSourceComma (SSet.yonedaEquiv y) (𝟙 F') :=
      fixedSourceCommaLift φ H hH₀ (by rw [hH₁, Category.comp_id])
    have hφv : v ≫ φ = y := by rw [← Category.assoc, hv, pullback.lift_snd]
    have hb : b.app (op ⦋0⦌) (boundaryFirstVertex n) =
        SSet.yonedaEquiv (fixedSourceCommaLift y (fst _ _ ≫ y)
          (by rw [SSet.ι₀_fst_assoc, const_yonedaEquiv])
          (by rw [SSet.ι₁_fst_assoc, Category.comp_id])) := by
      have : v ≫ b = fixedSourceCommaLift y (fst _ _ ≫ y)
          (by rw [SSet.ι₀_fst_assoc, const_yonedaEquiv])
          (by rw [SSet.ι₁_fst_assoc, Category.comp_id]) := by
        apply fixedSourceComma_hom_ext
        rw [comp_fixedSourceCommaLift, fixedSourceCommaEquiv_lift, fixedSourceCommaEquiv_lift]
        refine Prod.ext hφv ?_
        apply (cancel_mono (g ≫ e)).1
        have h := congrArg (fun a ↦ (fixedSourceCommaEquiv x e _ (a ≫ pullback.fst q g)).val.2) hv
        rw [Category.assoc, fixedSourceCommaEquiv_precomp, pullback.lift_fst,
          fixedSourceCommaEquiv_lift] at h
        rw [Category.assoc, hH, Category.assoc]
        exact h
      rw [← this, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    obtain ⟨c, hc⟩ := isInitial_iff_boundary.1 (isInitial_fixedSourceComma_id y) n b hb
    let C := fixedSourceCommaEquiv _ _ _ c
    have hC := congrArg (fun a ↦ (fixedSourceCommaEquiv _ (𝟙 F') _ a).val) hc
    rw [fixedSourceCommaEquiv_precomp, fixedSourceCommaEquiv_lift] at hC
    have hC₁ : (boundary (n + 1)).ι ≫ C.val.1 = φ := congrArg Prod.fst hC
    have hC₂ : (boundary (n + 1)).ι ▷ Δ[1] ≫ C.val.2 = H := congrArg Prod.snd hC
    refine ⟨pullback.lift (fixedSourceCommaLift (C.val.1 ≫ g) (C.val.2 ≫ g ≫ e)
      (by
        rw [← Category.assoc, C.property.1, SSet.const_comp]
        have h := congrArg SSet.yonedaEquiv hx
        rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h
        rw [h])
      (by rw [← Category.assoc, C.property.2, Category.comp_id, Category.assoc])) C.val.1
      (fixedSourceCommaLift_projection _ _ _ _), ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply fixedSourceComma_hom_ext
      rw [comp_fixedSourceCommaLift, fixedSourceCommaEquiv_lift]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [← Category.assoc, hC₁, ← hA]
      · dsimp only
        rw [← Category.assoc, hC₂, hH]
    · rw [Category.assoc, pullback.lift_snd, hC₁]
  obtain ⟨H, H₀, H₁⟩ := exists_homotopy_of_isInitial hσ r₁
  have hθ : q.app (op ⦋0⦌) (SSet.yonedaEquiv σ) = SSet.yonedaEquiv (σ ≫ q) :=
    (SSet.yonedaEquiv_comp _ _).symm
  have h := isInitial_fixedSourceComma_of_isLeftFibration hq hσ g r hr H H₀
    (H₁.trans (pullback.lift_fst _ _ _).symm) hθ
    (by rw [← Category.assoc, H₀, SSet.const_comp, hθ])
    (by
      rw [← Category.assoc, H₁, pullback.lift_snd]
      exact fixedSourceCommaLift_projection _ _ _ _)
  exact ⟨_, h, (fixedSourceCommaLift_projection _ _ _ _).trans (pullback.lift_snd _ _ _)⟩

end

end HigherToposTheory
