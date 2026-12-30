module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceStraightening
import HigherToposTheory.Chapter2.LocallyCartesianConsequences
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import LeanFormalizations.Quasicategories.CartesianFixedBaseTriangle
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraightening
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraighteningFunctor
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceData
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceStraightening

/-!
# Section bijection for `etaleSliceTriangleSection`

Given an ∞-topos `Z`, a final object `t : Z _⦋0⦌`, and edges `f : Z.Edge X t` and `w : Z.Edge W t`,
this module proves:

1. `homMk_straightenedEdge_eq_of_sourceEval_eq`: two edges `e₁, e₂ : Δ[1] ⟶ Fun(Δ¹, Z)` with the
   same endpoints and base `w` whose source edges in `Z` agree in `Ho(Z)` produce equal morphisms
   in `Ho((etaleSliceObj hZ W).val.1)` under `etaleSliceStraightenedEdge`.
2. `homMk_etaleSliceTriangleSection_eq_of_homMk_eq`: `homMk (etaleSliceTriangleSection hZ hΔ)`
   depends only on `homMk g` in `Ho(Z)`.
3. `bijective_homMk_etaleSliceTriangleSection`: the induced map
   `Hom_{Ho(Z)}(W, X) → Hom_{Ho((etaleSliceObj hZ W).val.1)}(1_W, (etaleSliceMap hZ w)(U_f))`
   sending `homMk g` to `homMk (etaleSliceTriangleSection hZ hΔ)` is **bijective**.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Small simplicial and horn-filling helpers -/

private theorem straightenedVertex_congr_sb {Y : SSet.{u + 2}}
    {w₁ w₂ : (Δ[0] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left}
    (hw : w₁ = w₂)
    {h1 : (ambientMarkedValue ((SSet.yonedaEquiv
      (w₁ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y}
    {h2 : (ambientMarkedValue ((SSet.yonedaEquiv
      (w₂ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y} :
    straightenedVertex w₁ ≫ eqToHom h1 = straightenedVertex w₂ ≫ eqToHom h2 := by
  subst hw; rfl

private theorem straightenedEdge_congr {Y : SSet.{u + 2}}
    {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left}
    (he : e₁ = e₂)
    {h1 : (ambientMarkedValue ((SSet.yonedaEquiv
      (e₁ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y}
    {h2 : (ambientMarkedValue ((SSet.yonedaEquiv
      (e₂ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj = Y} :
    straightenedEdge e₁ ≫ eqToHom h1 = straightenedEdge e₂ ≫ eqToHom h2 := by
  subst he; rfl

private theorem δ0_comp_σ0_std :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← stdSimplex.map_comp,
    show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by
      ext i; fin_cases i <;> rfl,
    CategoryTheory.Functor.map_id]

private theorem δ1_comp_σ0_std :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 1}) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = _
  rw [← stdSimplex.map_comp,
    show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ by
      ext i; fin_cases i <;> rfl,
    CategoryTheory.Functor.map_id]

private theorem δ2_comp_σ0_std :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
  rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]
  congr 1; ext i; fin_cases i <;> rfl

private theorem stdSimplex_σ0_comp_liftSimplex {A : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ A) :
    liftSimplex (stdSimplex.σ (0 : Fin 2) ≫ e) =
      stdSimplex.σ (0 : Fin 2) ≫ liftSimplex e := by
  dsimp only [liftSimplex]
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Inner horn filling `(horn 2 1)` over an inner fibration `r : E ⟶ B`. -/
private theorem exists_twoSimplex_over_innerFibration {E B : SSet.{u + 1}} {r : E ⟶ B}
    (hr : InnerFibration r) (τ : (Δ[2] : SSet.{u + 1}) ⟶ B)
    (e₀₁ e₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ E)
    (hJoin : stdSimplex.δ (0 : Fin 2) ≫ e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ e₁₂)
    (h₀₁ : e₀₁ ≫ r = stdSimplex.δ (2 : Fin 3) ≫ τ)
    (h₁₂ : e₁₂ ≫ r = stdSimplex.δ (0 : Fin 3) ≫ τ) :
    ∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ E,
      σ ≫ r = τ ∧ stdSimplex.δ (2 : Fin 3) ≫ σ = e₀₁ ∧ stdSimplex.δ (0 : Fin 3) ≫ σ = e₁₂ := by
  let H := horn₂₁.isPushout.{u + 1}
  let d := H.desc e₀₁ e₁₂ hJoin
  have sq : CommSq d (horn 2 1).ι r τ := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, h₀₁, ← Category.assoc, horn.ι_ι]
    · rw [← Category.assoc, H.inr_desc, h₁₂, ← Category.assoc, horn.ι_ι]⟩
  obtain ⟨l⟩ := ((mem_innerFibrations r) _ (horn_ι_mem_innerHornInclusions
    (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2))).sq_hasLift sq
    |>.exists_lift
  refine ⟨l.l, l.fac_right, ?_, ?_⟩
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, l.fac_left, H.inl_desc]
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, l.fac_left, H.inr_desc]

/-- Outer horn filling `(horn 2 2)` for a Cartesian edge `c : Δ[1] ⟶ E` over `p : E ⟶ B`. -/
private theorem exists_twoSimplex_of_isCartesianEdge {E B : SSet.{u + 1}} {p : E ⟶ B}
    {c : (Δ[1] : SSet.{u + 1}) ⟶ E} (hc : IsCartesianEdge p c)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ E)
    (hTgt : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ c)
    (b : (Δ[2] : SSet.{u + 1}) ⟶ B)
    (hb₁ : stdSimplex.δ (1 : Fin 3) ≫ b = e ≫ p)
    (hb₀ : stdSimplex.δ (0 : Fin 3) ≫ b = c ≫ p) :
    ∃ σ : (Δ[2] : SSet.{u + 1}) ⟶ E,
      σ ≫ p = b ∧ stdSimplex.δ (1 : Fin 3) ≫ σ = e ∧ stdSimplex.δ (0 : Fin 3) ≫ σ = c := by
  let H := horn₂₂.isPushout.{u + 1}
  let d := H.desc e c hTgt
  have hd₀ : horn₂₂.ι₁₂ ≫ d = c := H.inr_desc _ _ _
  have hd₁ : horn₂₂.ι₀₂ ≫ d = e := H.inl_desc _ _ _
  have sq : CommSq d (horn 2 2).ι p b := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι, hb₁]
    · rw [← Category.assoc, hd₀, ← Category.assoc, horn.ι_ι, hb₀]⟩
  have hm : lastOuterHornFinalEdge.{u + 1} 0 ≫ d = c := by
    rw [lastOuterHornFinalEdge_zero_eq]; exact hd₀
  obtain ⟨lift⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p c).1 hc 0 sq hm).exists_lift
  have hl : (horn 2 (2 : Fin 3)).ι ≫ lift.l = d := lift.fac_left
  refine ⟨lift.l, lift.fac_right, ?_, ?_⟩
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, hl, hd₁]
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, hl, hd₀]

private theorem δ1_arrowSliceTriangle_sourceEval {Z : SSet.{u + 1}}
    (Δ : (Δ[2] : SSet.{u + 1}) ⟶ Z) :
    (stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle Δ) ≫ arrowEndpoint Z 0 =
      stdSimplex.δ (2 : Fin 3) ≫ Δ := by
  dsimp only [arrowSliceTriangle]
  rw [Category.assoc, curry_comp_arrowEndpoint, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply stdSimplex.ext; intro i
  change (if (0 : Fin 2) = 0 then min ((1 : Fin 3).succAbove (stdSimplex.objEquiv x i)) 1
    else (1 : Fin 3).succAbove (stdSimplex.objEquiv x i)) =
    (2 : Fin 3).succAbove (stdSimplex.objEquiv x i)
  generalize stdSimplex.objEquiv x i = k
  fin_cases k <;> rfl

private theorem mapHomotopyCategory_obj_mk {X Y : SSet.{u + 2}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (SSet.mapHomotopyCategory f).obj (SSet.HomotopyCategory.mk x) =
      SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) x) := rfl

/-- Helper: `homMk` equality in `U₂(A)` implies `homMk` equality in `A`. -/
private theorem homMk_eq_of_edgeULiftUp_eq {A : SSet.{u + 1}} [A.Quasicategory]
    {a b : A _⦋0⦌} {e₁ e₂ : A.Edge a b}
    (h : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁) =
      SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂)) :
    SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂ := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  have hComp : SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁) ≫
      SSet.HomotopyCategory.homMk (SSet.Edge.id (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj A) (ULift.up b)) =
      SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂) := by
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]; exact h
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
  have hCS : e₁.CompStruct (SSet.Edge.id b) e₂ :=
    { simplex := σ.simplex.down
      d₀ := congrArg ULift.down σ.d₀
      d₁ := congrArg ULift.down σ.d₁
      d₂ := congrArg ULift.down σ.d₂ }
  have hRes := SSet.HomotopyCategory.homMk_comp_homMk hCS
  rwa [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hRes

/-- Helper: `homMk` equality in `A` implies `homMk` equality in `U₂(A)`. -/
private theorem homMk_edgeULiftUp_eq {A : SSet.{u + 1}} [A.Quasicategory]
    {a b : A _⦋0⦌} {e₁ e₂ : A.Edge a b}
    (h : SSet.HomotopyCategory.homMk e₁ = SSet.HomotopyCategory.homMk e₂) :
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A).Quasicategory :=
      (quasicategory_ulift_iff A).2 inferInstance
    SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁) =
      SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂) := by
  intro _
  have hComp : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk (SSet.Edge.id b) =
      SSet.HomotopyCategory.homMk e₂ := by
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]; exact h
  obtain ⟨σ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hComp
  have hCS : (edgeULiftUp.{u + 2} e₁).CompStruct
      (SSet.Edge.id (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj A) (ULift.up b))
      (edgeULiftUp.{u + 2} e₂) :=
    { simplex := ULift.up σ.simplex
      d₀ := congrArg ULift.up σ.d₀
      d₁ := congrArg ULift.up σ.d₁
      d₂ := congrArg ULift.up σ.d₂ }
  have hRes := SSet.HomotopyCategory.homMk_comp_homMk hCS
  rwa [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hRes

/-- The edge in `Z` obtained by applying `arrowEndpoint Z 0` to an edge in `Fun(Δ¹, Z)`. -/
def edgeOfArrowSource {Z : SSet.{u + 1}} {V₀ V₁ X t : Z _⦋0⦌}
    (a₀ : Z.Edge V₀ X) (a₁ : Z.Edge V₁ t)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁)) :
    Z.Edge V₀ V₁ :=
  SSet.Edge.mk (SSet.yonedaEquiv (e ≫ arrowEndpoint Z 0))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h0, arrowVertexOfEdge_source,
        SSet.yonedaEquiv_const])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h1, arrowVertexOfEdge_source,
        SSet.yonedaEquiv_const])

/-! ### Section 2: `homMk_straightenedEdge_eq_of_sourceEval_eq` and invariance -/

/-- Two edges `e₁, e₂ : Δ[1] ⟶ Fun(Δ¹, Z)` with the same endpoints `a₀, a₁` over the same base
edge `base : W ⟶ t` (with `t` final in `Z`) induce the same morphism in
`Ho((etaleSliceObj hZ W).val.1)` whenever their source edges in `Z` agree in `Ho(Z)`. -/
theorem homMk_straightenedEdge_eq_of_sourceEval_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W t V₀ V₁ : Z _⦋0⦌} (ht : IsFinal Z t)
    (base : Z.Edge W t) (a₀ : Z.Edge V₀ W) (a₁ : Z.Edge V₁ t)
    (e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (he₁ : e₁ ≫ targetEval Z = SSet.yonedaEquiv.symm base.edge)
    (he₂ : e₂ ≫ targetEval Z = SSet.yonedaEquiv.symm base.edge)
    (h0₁ : stdSimplex.δ (1 : Fin 2) ≫ e₁ = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀))
    (h1₁ : stdSimplex.δ (0 : Fin 2) ≫ e₁ = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁))
    (h0₂ : stdSimplex.δ (1 : Fin 2) ≫ e₂ = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀))
    (h1₂ : stdSimplex.δ (0 : Fin 2) ≫ e₂ = SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁))
    (hsrc : SSet.HomotopyCategory.homMk (edgeOfArrowSource a₀ a₁ e₁ h0₁ h1₁) =
      SSet.HomotopyCategory.homMk (edgeOfArrowSource a₀ a₁ e₂ h0₂ h1₂)) :
    SSet.HomotopyCategory.homMk (etaleSliceStraightenedEdge hZ base a₀ a₁ e₁ he₁ h0₁ h1₁) =
      SSet.HomotopyCategory.homMk (etaleSliceStraightenedEdge hZ base a₀ a₁ e₂ he₂ h0₂ h1₂) := by
  have := hZ.quasicategory_ambient
  have := (etaleSliceObj hZ W).property.quasicategory_ambient
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (etaleSliceObj hZ W).val.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let E₁ : ((ihom (Δ[1] : SSet.{u + 1})).obj Z).Edge (arrowVertexOfEdge a₀) (arrowVertexOfEdge a₁) :=
    SSet.Edge.mk (SSet.yonedaEquiv e₁)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0₁, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1₁, Equiv.apply_symm_apply])
  let E₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj Z).Edge (arrowVertexOfEdge a₀) (arrowVertexOfEdge a₁) :=
    SSet.Edge.mk (SSet.yonedaEquiv e₂)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0₂, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1₂, Equiv.apply_symm_apply])
  have hE₁Symm : SSet.yonedaEquiv.symm E₁.edge = e₁ := Equiv.symm_apply_apply SSet.yonedaEquiv e₁
  have hE₂Symm : SSet.yonedaEquiv.symm E₂.edge = e₂ := Equiv.symm_apply_apply SSet.yonedaEquiv e₂
  have hTgtFin : IsFinal Z ((arrowEndpoint Z 1).app (op ⦋0⦌) (arrowVertexOfEdge a₁)) := by
    have hEq : (arrowEndpoint Z 1).app (op ⦋0⦌) (arrowVertexOfEdge a₁) = t := by
      have h1 := arrowVertexOfEdge_target a₁
      change SSet.yonedaEquiv.symm (arrowVertexOfEdge a₁) ≫ arrowEndpoint Z 1 = SSet.const t at h1
      have hY := congrArg SSet.yonedaEquiv h1
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY
      exact hY
    rwa [hEq]
  have hSrcMap : SSet.HomotopyCategory.homMk (E₁.map (arrowEndpoint Z 0)) =
      SSet.HomotopyCategory.homMk (E₂.map (arrowEndpoint Z 0)) := by
    have hV0 : (arrowEndpoint Z 0).app (op ⦋0⦌) (arrowVertexOfEdge a₀) = V₀ := by
      have hY := congrArg SSet.yonedaEquiv (arrowVertexOfEdge_source a₀)
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY; exact hY
    have hV1 : (arrowEndpoint Z 0).app (op ⦋0⦌) (arrowVertexOfEdge a₁) = V₁ := by
      have hY := congrArg SSet.yonedaEquiv (arrowVertexOfEdge_source a₁)
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY; exact hY
    have hEqCast : ∀ {x₁ y₁ : Z _⦋0⦌} (hx : x₁ = V₀) (hy : y₁ = V₁)
        (m₁ m₂ : Z.Edge x₁ y₁),
        m₁.edge = (edgeOfArrowSource a₀ a₁ e₁ h0₁ h1₁).edge →
        m₂.edge = (edgeOfArrowSource a₀ a₁ e₂ h0₂ h1₂).edge →
        SSet.HomotopyCategory.homMk m₁ = SSet.HomotopyCategory.homMk m₂ := by
      rintro _ _ rfl rfl m₁ m₂ hm₁ hm₂
      have heq1 : m₁ = edgeOfArrowSource a₀ a₁ e₁ h0₁ h1₁ := SSet.Edge.ext hm₁
      have heq2 : m₂ = edgeOfArrowSource a₀ a₁ e₂ h0₂ h1₂ := SSet.Edge.ext hm₂
      rw [heq1, heq2]; exact hsrc
    refine hEqCast hV0 hV1 _ _ ?_ ?_
    · change (arrowEndpoint Z 0).app (op ⦋1⦌) (SSet.yonedaEquiv e₁) =
        SSet.yonedaEquiv (e₁ ≫ arrowEndpoint Z 0)
      exact (SSet.yonedaEquiv_comp e₁ (arrowEndpoint Z 0)).symm
    · change (arrowEndpoint Z 0).app (op ⦋1⦌) (SSet.yonedaEquiv e₂) =
        SSet.yonedaEquiv (e₂ ≫ arrowEndpoint Z 0)
      exact (SSet.yonedaEquiv_comp e₂ (arrowEndpoint Z 0)).symm
  obtain ⟨τ, hτ₂, hτ₀, hτ₁, hτBase⟩ := arrowHom_ext_of_isFinal_over hTgtFin E₁ E₂
    (SSet.yonedaEquiv.symm base.edge) (by rw [hE₁Symm]; exact he₁) (by rw [hE₂Symm]; exact he₂)
    hSrcMap
  let τAmb : (Δ[2] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left :=
    liftSimplex τ ≫ etaleSliceTotalMap hZ
  let σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (liftSimplex e₁ ≫ etaleSliceTotalMap hZ) ≫ ambientUniversalProjection.{u + 1}.hom
  have hτAmb : τAmb ≫ ambientUniversalProjection.{u + 1}.hom =
      stdSimplex.σ (0 : Fin 2) ≫ σ_base := by
    dsimp only [τAmb, σ_base]
    rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc,
      Category.assoc (liftSimplex e₁), etaleSliceTotalMap_proj, ← Category.assoc (liftSimplex e₁)]
    have hL : liftSimplex τ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
        stdSimplex.σ (0 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm base.edge) := by
      rw [← stdSimplex_σ0_comp_liftSimplex]
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hτBase]
    have hR : liftSimplex e₁ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
        liftSimplex (SSet.yonedaEquiv.symm base.edge) := by
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, he₁]
    rw [hL, hR, Category.assoc]
  have hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ W).val :=
    etaleSliceTotalMap_edge_source_eq hZ a₀ e₁ h0₁
  let u₀ : ambVal (op (etaleSliceObj hZ W).val) _⦋0⦌ :=
    ULift.up (etaleSliceStraightenedObj hZ a₀)
  let U₁ := edgeULiftUp.{u + 2} (etaleSliceStraightenedEdge hZ base a₀ a₁ e₁ he₁ h0₁ h1₁)
  let U₂ := edgeULiftUp.{u + 2} (etaleSliceStraightenedEdge hZ base a₀ a₁ e₂ he₂ h0₂ h1₂)
  have hComp := homMk_straightenedEdge_of_σ0_base σ_base (op (etaleSliceObj hZ W).val) hb₀
    τAmb hτAmb (SSet.Edge.id u₀) U₂ U₁ ?_ ?_ ?_
  · rw [SSet.HomotopyCategory.homMk_id, Category.id_comp] at hComp
    exact homMk_eq_of_edgeULiftUp_eq hComp.symm
  · have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τAmb =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          (liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫ etaleSliceTotalMap hZ) := by
      dsimp only [τAmb]
      rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₂]
      have hIdA : SSet.yonedaEquiv.symm (SSet.Edge.id (arrowVertexOfEdge a₀)).edge =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
            SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.Edge.id_edge,
          show stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) = stdSimplex.σ (0 : Fin 1) from
            stdSimplex.isTerminalObj₀.hom_ext _ _,
          stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
      rw [hIdA, ← Category.assoc]
      congr 1
    have h2_eq : (ambientMarkedValue ((SSet.yonedaEquiv
        ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          (liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫ etaleSliceTotalMap hZ)) ≫
          ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj =
        ambVal (op (etaleSliceObj hZ W).val) := by
      rw [← hδ2, Category.assoc, hτAmb, ← Category.assoc]
      exact congrArg ambVal
        ((yonedaEquiv_precomp_obj (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 0) σ_base 0).trans hb₀)
    refine (straightenedEdge_congr hδ2 (h2 := h2_eq)).trans ?_
    have hSplit : straightenedEdge (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
        (liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫ etaleSliceTotalMap hZ)) ≫
        eqToHom h2_eq =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          SSet.const (ULift.up (etaleSliceStraightenedObj hZ a₀)) := by
      have hV := uliftUp_etaleSliceStraightenedObj hZ a₀
      have hC := straightenedEdge_const_vertex
        (liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫ etaleSliceTotalMap hZ)
      have hV_eq : (ambientMarkedValue ((SSet.yonedaEquiv
          ((liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫ etaleSliceTotalMap hZ) ≫
            ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj =
          ambVal (op (etaleSliceObj hZ W).val) := by
        rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
        have hP : liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge a₀)) ≫
            (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
            SSet.const (ULift.up W) := by
          dsimp only [liftSimplex]
          rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp,
            arrowVertexOfEdge_target]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
        rw [hP]
        exact congrArg ambVal (etaleSliceObjPoint_yonedaEquiv_obj hZ W)
      have hStep := congrArg (· ≫ eqToHom hV_eq) hC
      simpa only [Category.assoc, eqToHom_trans, hV] using hStep
    rw [hSplit]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.Edge.id_edge,
      show stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) = stdSimplex.σ (0 : Fin 1) from
        stdSimplex.isTerminalObj₀.hom_ext _ _,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  · have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τAmb = liftSimplex e₂ ≫ etaleSliceTotalMap hZ := by
      dsimp only [τAmb]
      rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₀, hE₂Symm]
    exact (straightenedEdge_congr hδ0).trans
      (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ base a₀ a₁ e₂ he₂ h0₂ h1₂)
  · have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ τAmb = liftSimplex e₁ ≫ etaleSliceTotalMap hZ := by
      dsimp only [τAmb]
      rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₁, hE₁Symm]
    exact (straightenedEdge_congr hδ1).trans
      (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ base a₀ a₁ e₁ he₁ h0₁ h1₁)

/-- `homMk (etaleSliceTriangleSection hZ hΔ)` depends only on `homMk g` in `Ho(Z)`. -/
theorem homMk_etaleSliceTriangleSection_eq_of_homMk_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} (ht : IsFinal Z t)
    {g₁ g₂ : Z.Edge W X} {f : Z.Edge X t} {w : Z.Edge W t}
    (hΔ₁ : g₁.CompStruct f w) (hΔ₂ : g₂.CompStruct f w)
    (hg : SSet.HomotopyCategory.homMk g₁ = SSet.HomotopyCategory.homMk g₂) :
    SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₁) =
      SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₂) := by
  dsimp only [etaleSliceTriangleSection]
  refine homMk_straightenedEdge_eq_of_sourceEval_eq hZ ht w (SSet.Edge.id W) f _ _ _ _ _ _ _ _ ?_
  have := hZ.quasicategory_ambient
  refine (congrArg SSet.HomotopyCategory.homMk ?_).trans
    (hg.trans (congrArg SSet.HomotopyCategory.homMk ?_).symm)
  · apply SSet.Edge.ext
    change SSet.yonedaEquiv _ = g₁.edge
    rw [δ1_arrowSliceTriangle_sourceEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ₁.d₂,
      Equiv.apply_symm_apply]
  · apply SSet.Edge.ext
    change SSet.yonedaEquiv _ = g₂.edge
    rw [δ1_arrowSliceTriangle_sourceEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ₂.d₂,
      Equiv.apply_symm_apply]

/-! ### Section 3: Fiber equivalence and Cartesian lift helpers -/

private theorem straightenedEdge_fiberEdge_base_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W : Z _⦋0⦌}
    {v₀ v₁ : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌}
    (e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge v₀ v₁) :
    (ambientMarkedValue ((SSet.yonedaEquiv
      ((liftSimplex (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) ≫
        etaleSliceTotalMap hZ) ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩)).obj =
      ambVal (op (etaleSliceObj hZ W).val) := by
  let eF := (edgeULiftUp.{u + 2} e').map (etaleSliceFiberMap hZ W)
  have hMapEq : SSet.yonedaEquiv.symm eF.edge ≫
      pullback.fst ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W) =
      liftSimplex (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) ≫
        etaleSliceTotalMap hZ := by
    have hEF : SSet.yonedaEquiv.symm eF.edge =
        liftSimplex (SSet.yonedaEquiv.symm e'.edge) ≫ etaleSliceFiberMap hZ W := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change (etaleSliceFiberMap hZ W).app (op ⦋1⦌) (ULift.up e'.edge) =
        (etaleSliceFiberMap hZ W).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge)))
      rw [Equiv.apply_symm_apply]
    rw [hEF, Category.assoc, etaleSliceFiberMap_fst, ← Category.assoc]
    congr 1
  rw [← hMapEq]
  exact congrArg ambVal ((fiberEdge_base_eq (etaleSliceObjPoint hZ W)
    (SSet.yonedaEquiv.symm eF.edge)).trans (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W))

/-- Helper: given a fiber edge `e' : Δ[1] ⟶ fixedTargetArrowFiber (SSet.const W)`, relate its
straightened edge under `etaleSliceTotalMap hZ` to `straightenedFiberEdge`. -/
private theorem straightenedEdge_fiberEdge_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W : Z _⦋0⦌}
    {v₀ v₁ : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌}
    (e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge v₀ v₁) :
    straightenedEdge
        (liftSimplex (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) ≫
          etaleSliceTotalMap hZ) ≫ eqToHom (straightenedEdge_fiberEdge_base_eq hZ e') =
      SSet.yonedaEquiv.symm
        (((straightenedFiberEdge (etaleSliceObjPoint hZ W)
            ((edgeULiftUp.{u + 2} e').map (etaleSliceFiberMap hZ W))).map
          (eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W)))).edge) := by
  let eF := (edgeULiftUp.{u + 2} e').map (etaleSliceFiberMap hZ W)
  have hMapEq : SSet.yonedaEquiv.symm eF.edge ≫
      pullback.fst ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W) =
      liftSimplex (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) ≫
        etaleSliceTotalMap hZ := by
    have hEF : SSet.yonedaEquiv.symm eF.edge =
        liftSimplex (SSet.yonedaEquiv.symm e'.edge) ≫ etaleSliceFiberMap hZ W := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      change (etaleSliceFiberMap hZ W).app (op ⦋1⦌) (ULift.up e'.edge) =
        (etaleSliceFiberMap hZ W).app (op ⦋1⦌)
          (ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge)))
      rw [Equiv.apply_symm_apply]
    rw [hEF, Category.assoc, etaleSliceFiberMap_fst, ← Category.assoc]
    congr 1
  refine (straightenedEdge_congr hMapEq.symm
    (h2 := congrArg ambVal (fiberEdge_base_eq (etaleSliceObjPoint hZ W) (SSet.yonedaEquiv.symm eF.edge)
      |>.trans (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W)))).trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.Edge.map_edge]
  change SSet.yonedaEquiv (straightenedEdge _ ≫ eqToHom _) =
    (eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W))).app (op ⦋1⦌)
      (SSet.yonedaEquiv (straightenedEdge _ ≫ eqToHom _))
  rw [← SSet.yonedaEquiv_comp]
  congr 1
  rw [Category.assoc (straightenedEdge _), eqToHom_trans]
  rfl

/-- Helper: build the Cartesian lift `c : Δ[1] ⟶ Fun(Δ¹, Z)` of `w : W ⟶ t` ending at `f : X ⟶ t`,
together with its straightened isomorphism `cStrEdge` in `ambVal (op (etaleSliceObj hZ W).val)`. -/
private theorem exists_cartesianLift_straightenedIso {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} (f : Z.Edge X t) (w : Z.Edge W t) :
    have := (etaleSliceObj hZ W).property.quasicategory_ambient
    have : (ambVal (op (etaleSliceObj hZ W).val)).Quasicategory :=
      (quasicategory_ulift_iff _).2 (etaleSliceObj hZ W).val.2
    ∃ (c : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
      (vc : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌)
      (cStrEdge : (ambVal (op (etaleSliceObj hZ W).val)).Edge
        (((eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W))).app (op ⦋0⦌))
          (straightenedFiberObj (etaleSliceObjPoint hZ W)
            ((etaleSliceFiberMap hZ W).app (op ⦋0⦌) (ULift.up vc))))
        (ULift.up ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f)))),
      stdSimplex.δ (0 : Fin 2) ≫ c = SSet.yonedaEquiv.symm (arrowVertexOfEdge f) ∧
      c ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge ∧
      IsCartesianEdge (targetEval Z) c ∧
      SSet.yonedaEquiv.symm vc ≫ pullback.fst (targetEval Z) (SSet.const W) =
        stdSimplex.δ (1 : Fin 2) ≫ c ∧
      (∃ hcSrc : (SSet.yonedaEquiv ((liftSimplex c ≫ etaleSliceTotalMap hZ) ≫
          ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ W).val,
        straightenedEdge (liftSimplex c ≫ etaleSliceTotalMap hZ) ≫ eqToHom (congrArg ambVal hcSrc) =
          SSet.yonedaEquiv.symm cStrEdge.edge) ∧
      IsIso (SSet.HomotopyCategory.homMk cStrEdge) := by
  have := hZ.quasicategory_ambient
  have := (etaleSliceObj hZ W).property.quasicategory_ambient
  have : (ambVal (op (etaleSliceObj hZ W).val)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (etaleSliceObj hZ W).val.2
  obtain ⟨c, hcTgt, hcBase, hcCart⟩ := (isCartesianFibration_targetEval hZ).2
    (SSet.yonedaEquiv.symm w.edge) (SSet.yonedaEquiv.symm (arrowVertexOfEdge f))
    (by
      rw [arrowVertexOfEdge_target, w.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  have hcSrcTarget : (stdSimplex.δ (1 : Fin 2) ≫ c) ≫ targetEval Z = SSet.const W := by
    rw [Category.assoc, hcBase, w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let vc : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ c) (𝟙 Δ[0])
      (by rw [hcSrcTarget, Category.id_comp]))
  have hvcFst : SSet.yonedaEquiv.symm vc ≫ pullback.fst (targetEval Z) (SSet.const W) =
      stdSimplex.δ (1 : Fin 2) ≫ c := by
    dsimp only [vc]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
  let cAmb := liftSimplex c ≫ etaleSliceTotalMap hZ
  have hcAmbBase := etaleSliceTotalMap_edge_base hZ w c hcBase
  have hcAmbCart : IsCartesianEdge ambientUniversalProjection.{u + 1}.hom cAmb :=
    etaleSliceTotalMap_isCartesian hZ c hcCart
  have hcAmbSrcB : (SSet.yonedaEquiv (cAmb ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ =
      op (etaleSliceObj hZ W).val := by
    have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = stdSimplex.δ (1 : Fin 2) := by
      congr 1; ext i; fin_cases i; rfl
    refine (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) _ 0).symm.trans ?_
    rw [hδ, ← Category.assoc, ← Category.assoc]
    dsimp only [cAmb]
    rw [stdSimplex_δ_comp_liftSimplex, Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc]
    have hP : liftSimplex (stdSimplex.δ (1 : Fin 2) ≫ c) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) = SSet.const (ULift.up W) := by
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hcSrcTarget]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hP]
    exact etaleSliceObjPoint_yonedaEquiv_obj hZ W
  let hCoEq := coherentNerveVertexEquiv_etaleSliceObjPoint hZ W
  let mC : (Δ[1] : SSet.{u + 2}) ⟶ ambVal (op (etaleSliceObj hZ W).val) :=
    straightenedEdge cAmb ≫ eqToHom (congrArg ambVal hcAmbSrcB)
  let cStrSrc : ambVal (op (etaleSliceObj hZ W).val) _⦋0⦌ :=
    ((eqToHom (congrArg ambVal hCoEq)).app (op ⦋0⦌))
      (straightenedFiberObj (etaleSliceObjPoint hZ W)
        ((etaleSliceFiberMap hZ W).app (op ⦋0⦌) (ULift.up vc)))
  let cStrTgt : ambVal (op (etaleSliceObj hZ W).val) _⦋0⦌ :=
    ULift.up ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f))
  have hmCSrc : stdSimplex.δ (1 : Fin 2) ≫ mC = SSet.const cStrSrc := by
    dsimp only [mC, cStrSrc]
    rw [← Category.assoc, δ1_comp_straightenedEdge cAmb, Category.assoc, eqToHom_trans]
    set vFib := (etaleSliceFiberMap hZ W).app (op ⦋0⦌) (ULift.up vc)
    have hV : stdSimplex.δ (1 : Fin 2) ≫ cAmb =
        SSet.yonedaEquiv.symm vFib ≫
          pullback.fst ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W) := by
      have hY : SSet.yonedaEquiv.symm vFib =
          liftSimplex (SSet.yonedaEquiv.symm vc) ≫ etaleSliceFiberMap hZ W := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        change vFib = (etaleSliceFiberMap hZ W).app (op ⦋0⦌)
          (ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm vc)))
        rw [Equiv.apply_symm_apply]
      rw [hY, Category.assoc, etaleSliceFiberMap_fst, ← Category.assoc]
      rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex]
      congr 1
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hvcFst]
    refine (straightenedVertex_congr_sb hV
      (h2 := congrArg ambVal ((fiberVertex_base_eq (etaleSliceObjPoint hZ W) vFib).trans hCoEq))).trans ?_
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    dsimp only [straightenedFiberObj]
    rw [← SSet.yonedaEquiv_comp]
    congr 1
    rw [Category.assoc (straightenedVertex _), eqToHom_trans]
  have hmCTgt : stdSimplex.δ (0 : Fin 2) ≫ mC = SSet.const cStrTgt := by
    dsimp only [mC, cStrTgt]
    refine (δ0_comp_straightenedEdge_of_lTopEdge
      (isInverseImageFunctor_etaleSliceMap hZ w) cAmb hcAmbBase).trans ?_
    have hv1 : stdSimplex.δ (0 : Fin 2) ≫ cAmb =
        liftSimplex (SSet.yonedaEquiv.symm (arrowVertexOfEdge f)) ≫ etaleSliceTotalMap hZ := by
      dsimp only [cAmb]
      rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hcTgt]
    refine (congrArg (· ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (etaleSliceMap hZ w))
      ((straightenedVertex_congr_sb hv1).trans (uliftUp_etaleSliceStraightenedObj hZ f))).trans ?_
    rw [SSet.const_comp]; rfl
  let cStrEdge : (ambVal (op (etaleSliceObj hZ W).val)).Edge cStrSrc cStrTgt :=
    SSet.Edge.mk (SSet.yonedaEquiv mC)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hmCSrc, SSet.yonedaEquiv_const])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hmCTgt, SSet.yonedaEquiv_const])
  have hcStrIso : IsIso (SSet.HomotopyCategory.homMk cStrEdge) := by
    have hIso0 := isIso_homMk_straightenedEdge_of_isCartesian cAmb hcAmbCart
    let bC := (SSet.yonedaEquiv (cAmb ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩
    have hCastIso : ∀ (b' : ambientOppositeQuasicategories.{u + 1}) (hb : b' = op (etaleSliceObj hZ W).val)
        {x₀ x₁ : (ambVal b') _⦋0⦌} (e0 : (ambVal b').Edge x₀ x₁),
        IsIso (SSet.HomotopyCategory.homMk e0) →
        (e0.map (eqToHom (congrArg ambVal hb))).edge = cStrEdge.edge →
        IsIso (SSet.HomotopyCategory.homMk cStrEdge) := by
      rintro _ rfl x₀ x₁ e0 he0 hEdge
      have hE : e0.edge = cStrEdge.edge := by simpa using hEdge
      have hS := e0.src_eq.symm.trans ((congrArg ((ambVal _).δ 1) hE).trans cStrEdge.src_eq)
      have hT := e0.tgt_eq.symm.trans ((congrArg ((ambVal _).δ 0) hE).trans cStrEdge.tgt_eq)
      subst hS; subst hT
      have hEq : e0 = cStrEdge := SSet.Edge.ext hE
      rwa [← hEq]
    refine hCastIso bC hcAmbSrcB (SSet.Edge.mk' (SSet.yonedaEquiv (straightenedEdge cAmb))) hIso0 ?_
    rw [SSet.Edge.map_edge]
    exact (SSet.yonedaEquiv_comp (straightenedEdge cAmb) (eqToHom (congrArg ambVal hcAmbSrcB))).symm
  refine ⟨c, vc, cStrEdge, hcTgt, hcBase, hcCart, hvcFst, ⟨hcAmbSrcB, ?_⟩, hcStrIso⟩
  exact (Equiv.symm_apply_apply SSet.yonedaEquiv mC).symm

/-- Helper: factorization of the straightened edge of `δ 1 ≫ τ` through a fiber edge `e'` and the
Cartesian lift `c` when `τ` lies over `σ 0 ≫ w`. -/
private theorem hFactor_cartesianLift {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} (f : Z.Edge X t) (w : Z.Edge W t)
    (c : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (vc : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌)
    (hcBase : c ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge)
    (cStrEdge : (ambVal (op (etaleSliceObj hZ W).val)).Edge
      (((eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W))).app (op ⦋0⦌))
        (straightenedFiberObj (etaleSliceObjPoint hZ W)
          ((etaleSliceFiberMap hZ W).app (op ⦋0⦌) (ULift.up vc))))
      (ULift.up ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f))))
    (hcSrc : (SSet.yonedaEquiv ((liftSimplex c ≫ etaleSliceTotalMap hZ) ≫
      ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = op (etaleSliceObj hZ W).val)
    (hcStr : straightenedEdge (liftSimplex c ≫ etaleSliceTotalMap hZ) ≫
      eqToHom (congrArg ambVal hcSrc) = SSet.yonedaEquiv.symm cStrEdge.edge)
    (e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex (SSet.Edge.id W)) vc)
    (τ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W))
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = c)
    (hτBase : τ ≫ targetEval Z = stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge)
    (he : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge)
    (h0 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id W)))
    (h1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge f)) :
    have := (etaleSliceObj hZ W).property.quasicategory_ambient
    have : (ambVal (op (etaleSliceObj hZ W).val)).Quasicategory :=
      (quasicategory_ulift_iff _).2 (etaleSliceObj hZ W).val.2
    have : InnerFibration (pullback.snd (targetEval Z) (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (isCartesianFibration_targetEval hZ)).innerFibration
    have : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (targetEval Z) _)
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory :=
      (quasicategory_ulift_iff _).2 inferInstance
    have : InnerFibration (pullback.snd ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        isCartesianFibration_ambientUniversalProjection.{u + 1}).innerFibration
    have : (pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    let Φ_W : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
          (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z))).HomotopyCategory ⥤
        (ambVal (op (etaleSliceObj hZ W).val)).HomotopyCategory :=
      SSet.mapHomotopyCategory (etaleSliceFiberMap hZ W) ⋙
        straightenedFiberFunctor (etaleSliceObjPoint hZ W) ⋙
        SSet.mapHomotopyCategory (eqToHom (congrArg ambVal (coherentNerveVertexEquiv_etaleSliceObjPoint hZ W)))
    have hObj0 : Φ_W.obj (SSet.HomotopyCategory.mk
          (ULift.up (fixedTargetFiberVertex (SSet.Edge.id W)))) =
        SSet.HomotopyCategory.mk (ULift.up (etaleSliceFinalObj hZ W)) := by
      dsimp only [Φ_W, Functor.comp_obj]
      rw [mapHomotopyCategory_obj_mk, straightenedFiberFunctor_obj, mapHomotopyCategory_obj_mk]; rfl
    eqToHom hObj0.symm ≫ Φ_W.map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e')) ≫
      SSet.HomotopyCategory.homMk cStrEdge =
    SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2}
      (etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f
        (stdSimplex.δ (1 : Fin 3) ≫ τ) he h0 h1)) := by
  intro _ _ _ _ _ _ _ Φ_W hObj0
  let hCoEq := coherentNerveVertexEquiv_etaleSliceObjPoint hZ W
  let cAmb := liftSimplex c ≫ etaleSliceTotalMap hZ
  let σ_w := cAmb ≫ ambientUniversalProjection.{u + 1}.hom
  let τAmb := liftSimplex τ ≫ etaleSliceTotalMap hZ
  have hτAmb : τAmb ≫ ambientUniversalProjection.{u + 1}.hom =
      stdSimplex.σ (0 : Fin 2) ≫ σ_w := by
    dsimp only [τAmb, σ_w, cAmb]
    rw [Category.assoc, etaleSliceTotalMap_proj, ← Category.assoc,
      Category.assoc (liftSimplex c), etaleSliceTotalMap_proj, ← Category.assoc (liftSimplex c)]
    have hL : liftSimplex τ ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
        stdSimplex.σ (0 : Fin 2) ≫ liftSimplex (SSet.yonedaEquiv.symm w.edge) := by
      rw [← stdSimplex_σ0_comp_liftSimplex]
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hτBase]
    have hR : liftSimplex c ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval Z) =
        liftSimplex (SSet.yonedaEquiv.symm w.edge) := by
      dsimp only [liftSimplex]
      rw [Category.assoc, ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp, hcBase]
    rw [hL, hR, Category.assoc]
  let E01_raw := (straightenedFiberEdge (etaleSliceObjPoint hZ W)
      ((edgeULiftUp.{u + 2} e').map (etaleSliceFiberMap hZ W))).map
    (eqToHom (congrArg ambVal hCoEq))
  have hE01_src : ((eqToHom (congrArg ambVal hCoEq)).app (op ⦋0⦌))
      (straightenedFiberObj (etaleSliceObjPoint hZ W)
        ((etaleSliceFiberMap hZ W).app (op ⦋0⦌) (ULift.up (fixedTargetFiberVertex (SSet.Edge.id W))))) =
      ULift.up (etaleSliceFinalObj hZ W) := by
    apply ULift.ext; rfl
  let E01 : (ambVal (op (etaleSliceObj hZ W).val)).Edge
      (ULift.up (etaleSliceFinalObj hZ W)) _ :=
    E01_raw.ofEq hE01_src rfl
  have hComp := homMk_straightenedEdge_of_σ0_base σ_w (op (etaleSliceObj hZ W).val) hcSrc
    τAmb hτAmb E01 cStrEdge
    (edgeULiftUp.{u + 2} (etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f
      (stdSimplex.δ (1 : Fin 3) ≫ τ) he h0 h1))
    ?_ ?_ ?_
  · have hΦMap : eqToHom hObj0.symm ≫
        Φ_W.map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e')) =
        SSet.HomotopyCategory.homMk E01 := by
      dsimp only [Φ_W, Functor.comp_map]
      rw [SSet.mapHomotopyCategory_map_homMk, straightenedFiberFunctor_map_homMk,
        SSet.mapHomotopyCategory_map_homMk]
      change eqToHom hObj0.symm ≫ SSet.HomotopyCategory.homMk E01_raw =
        SSet.HomotopyCategory.homMk (E01_raw.ofEq hE01_src rfl)
      cases hE01_src
      rw [eqToHom_refl, Category.id_comp]; rfl
    rw [← Category.assoc, hΦMap]; exact hComp
  · have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ τAmb =
        liftSimplex (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) ≫
          etaleSliceTotalMap hZ := by
      dsimp only [τAmb]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₂]
    exact (straightenedEdge_congr hδ2).trans (straightenedEdge_fiberEdge_eq hZ e')
  · have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ τAmb = cAmb := by
      dsimp only [τAmb, cAmb]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex, hτ₀]
    exact (straightenedEdge_congr hδ0 (h2 := congrArg ambVal hcSrc)).trans hcStr
  · have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ τAmb =
        liftSimplex (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ etaleSliceTotalMap hZ := by
      dsimp only [τAmb]; rw [← Category.assoc, stdSimplex_δ_comp_liftSimplex]
    exact (straightenedEdge_congr hδ1).trans
      (yonedaEquiv_symm_ulift_etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f _ he h0 h1)

/-! ### Section 4: Main bijection theorem (split into injectivity and surjectivity) -/

/-- Helper: lift a composition 2-simplex `hΔ : g.CompStruct f w` against a Cartesian lift `c` of
`w` ending at `f`, producing a fiber edge `e'` and a 2-simplex `τ` over `σ 0 ≫ w`. -/
private theorem exists_fiberLift_of_compStruct {Z : SSet.{u + 1}}
    {W X t : Z _⦋0⦌} {f : Z.Edge X t} {w : Z.Edge W t}
    (c : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z)
    (vc : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) _⦋0⦌)
    (hcTgt : stdSimplex.δ (0 : Fin 2) ≫ c = SSet.yonedaEquiv.symm (arrowVertexOfEdge f))
    (hcBase : c ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge)
    (hcCart : IsCartesianEdge (targetEval Z) c)
    (hvcFst : SSet.yonedaEquiv.symm vc ≫ pullback.fst (targetEval Z) (SSet.const W) =
      stdSimplex.δ (1 : Fin 2) ≫ c)
    {g : Z.Edge W X} (hΔ : g.CompStruct f w) :
    ∃ (e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
        (fixedTargetFiberVertex (SSet.Edge.id W)) vc)
      (τ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z),
      stdSimplex.δ (2 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W) ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = c ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ =
        stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle (SSet.yonedaEquiv.symm hΔ.simplex) ∧
      τ ≫ targetEval Z = stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge := by
  let e := stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle (SSet.yonedaEquiv.symm hΔ.simplex)
  have heBase : e ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge := by
    dsimp only [e]
    rw [Category.assoc, arrowSliceTriangle_targetEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁]
  have heTgt : stdSimplex.δ (0 : Fin 2) ≫ e = stdSimplex.δ (0 : Fin 2) ≫ c := by
    rw [hcTgt]
    dsimp only [e, arrowVertexOfEdge]
    rw [Equiv.symm_apply_apply, ← Category.assoc]
    have h01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
    rw [h01, vertex2_arrowSliceTriangle, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀]
  obtain ⟨τ, hτBase, hτ₁, hτ₀⟩ := exists_twoSimplex_of_isCartesianEdge hcCart e heTgt
    (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge)
    (by rw [← Category.assoc, δ1_comp_σ0_std, Category.id_comp, heBase])
    (by rw [← Category.assoc, δ0_comp_σ0_std, Category.id_comp, hcBase])
  have hδ2Target : (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫ targetEval Z =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ SSet.const W := by
    rw [Category.assoc, hτBase, ← Category.assoc, δ2_comp_σ0_std, Category.assoc,
      w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      show stdSimplex.σ (0 : Fin 1) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) from
        stdSimplex.isTerminalObj₀.hom_ext _ _]
  let e'Map : (Δ[1] : SSet.{u + 1}) ⟶
      fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z) :=
    pullback.lift (stdSimplex.δ (2 : Fin 3) ≫ τ) (stdSimplex.isTerminalObj₀.from Δ[1]) hδ2Target
  have he'Src : stdSimplex.δ (1 : Fin 2) ≫ e'Map =
      SSet.yonedaEquiv.symm (fixedTargetFiberVertex (SSet.Edge.id W)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, fixedTargetFiberVertex_fst, arrowVertexOfEdge_id_eq,
        ← Category.assoc]
      have h12 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h12, Category.assoc, hτ₁]
      dsimp only [e]
      rw [← Category.assoc]
      have h11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h11, vertex0_arrowSliceTriangle]
      congr 2
      rw [← h11, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁,
        w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have he'Tgt : stdSimplex.δ (0 : Fin 2) ≫ e'Map = SSet.yonedaEquiv.symm vc := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hvcFst, ← Category.assoc]
      have h02 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
      rw [h02, Category.assoc, hτ₀]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex (SSet.Edge.id W)) vc :=
    SSet.Edge.mk (SSet.yonedaEquiv e'Map)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, he'Src, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, he'Tgt, Equiv.apply_symm_apply])
  refine ⟨e', τ, ?_, hτ₀, hτ₁, hτBase⟩
  change stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv e'Map) ≫ _
  rw [Equiv.symm_apply_apply, pullback.lift_fst]

private theorem triangleSection_eq_of_δ1_eq {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} {f : Z.Edge X t} {w : Z.Edge W t}
    {g : Z.Edge W X} (hΔ : g.CompStruct f w)
    {τ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z}
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ =
      stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle (SSet.yonedaEquiv.symm hΔ.simplex)) :
    ∃ (he : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge)
      (h0 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
        SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id W)))
      (h1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
        SSet.yonedaEquiv.symm (arrowVertexOfEdge f)),
      etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f (stdSimplex.δ (1 : Fin 3) ≫ τ) he h0 h1 =
        etaleSliceTriangleSection hZ hΔ := by
  have he : (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge := by
    rw [hτ₁, Category.assoc, arrowSliceTriangle_targetEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁]
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id W)) := by
    rw [hτ₁, arrowVertexOfEdge_id_eq, ← Category.assoc]
    have h11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
    rw [h11, vertex0_arrowSliceTriangle]
    congr 2
    rw [← h11, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₁,
      w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ τ) =
      SSet.yonedaEquiv.symm (arrowVertexOfEdge f) := by
    rw [hτ₁]; dsimp only [arrowVertexOfEdge]; rw [Equiv.symm_apply_apply, ← Category.assoc]
    have h01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
    rw [h01, vertex2_arrowSliceTriangle, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₀]
  refine ⟨he, h0, h1, ?_⟩
  apply SSet.Edge.ext
  dsimp only [etaleSliceTriangleSection]
  have hCast : ∀ {e₁ e₂ : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z}
      (heq : e₁ = e₂) (he₁ he₂ h0₁ h0₂ h1₁ h1₂),
      (etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f e₁ he₁ h0₁ h1₁).edge =
        (etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f e₂ he₂ h0₂ h1₂).edge := by
    rintro _ _ rfl _ _ _ _ _ _; rfl
  exact hCast hτ₁ _ _ _ _ _ _

private theorem injective_homMk_etaleSliceTriangleSection {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌}
    (f : Z.Edge X t) (w : Z.Edge W t)
    (g₁ g₂ : Z.Edge W X) (hΔ₁ : g₁.CompStruct f w) (hΔ₂ : g₂.CompStruct f w)
    (hEq : SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₁) =
      SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₂)) :
    SSet.HomotopyCategory.homMk g₁ = SSet.HomotopyCategory.homMk g₂ := by
  have := hZ.quasicategory_ambient
  have := (etaleSliceObj hZ W).property.quasicategory_ambient
  have : (ambVal (op (etaleSliceObj hZ W).val)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (etaleSliceObj hZ W).val.2
  have : InnerFibration (pullback.snd (targetEval Z) (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_targetEval hZ)).innerFibration
  have : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval Z) _)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : InnerFibration (pullback.snd ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_ambientUniversalProjection.{u + 1}).innerFibration
  have : (pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨c, vc, cStrEdge, hcTgt, hcBase, hcCart, hvcFst, ⟨hcSrc, hcStr⟩, hcStrIso⟩ :=
    exists_cartesianLift_straightenedIso hZ f w
  let hCoEq := coherentNerveVertexEquiv_etaleSliceObjPoint hZ W
  let F_W := (SSet.uliftFunctor.{u + 2, u + 1}).obj
    (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z))
  let Φ_W : F_W.HomotopyCategory ⥤ (ambVal (op (etaleSliceObj hZ W).val)).HomotopyCategory :=
    SSet.mapHomotopyCategory (etaleSliceFiberMap hZ W) ⋙
      straightenedFiberFunctor (etaleSliceObjPoint hZ W) ⋙
      SSet.mapHomotopyCategory (eqToHom (congrArg ambVal hCoEq))
  have : (SSet.mapHomotopyCategory (etaleSliceFiberMap hZ W)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_etaleSliceFiberMap hZ W)
  have : (straightenedFiberFunctor (etaleSliceObjPoint hZ W)).IsEquivalence :=
    isEquivalence_straightenedFiberFunctor (etaleSliceObjPoint hZ W)
  have : (SSet.mapHomotopyCategory (eqToHom (congrArg ambVal hCoEq))).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)
  have : Φ_W.IsEquivalence := inferInstance
  have hObj0 : Φ_W.obj (SSet.HomotopyCategory.mk
        (ULift.up (fixedTargetFiberVertex (SSet.Edge.id W)))) =
      SSet.HomotopyCategory.mk (ULift.up (etaleSliceFinalObj hZ W)) := by
    dsimp only [Φ_W, Functor.comp_obj]
    rw [mapHomotopyCategory_obj_mk, straightenedFiberFunctor_obj, mapHomotopyCategory_obj_mk]; rfl
  obtain ⟨e₁', τ₁, hτ₁₂, hτ₁₀, hτ₁₁, hτ₁Base⟩ :=
    exists_fiberLift_of_compStruct c vc hcTgt hcBase hcCart hvcFst hΔ₁
  obtain ⟨e₂', τ₂, hτ₂₂, hτ₂₀, hτ₂₁, hτ₂Base⟩ :=
    exists_fiberLift_of_compStruct c vc hcTgt hcBase hcCart hvcFst hΔ₂
  obtain ⟨he₁, h0₁, h1₁, hEdge1⟩ := triangleSection_eq_of_δ1_eq hZ hΔ₁ hτ₁₁
  obtain ⟨he₂, h0₂, h1₂, hEdge2⟩ := triangleSection_eq_of_δ1_eq hZ hΔ₂ hτ₂₁
  have hF1 := hFactor_cartesianLift hZ f w c vc hcBase cStrEdge hcSrc hcStr e₁' τ₁
    hτ₁₂ hτ₁₀ hτ₁Base he₁ h0₁ h1₁
  have hF2 := hFactor_cartesianLift hZ f w c vc hcBase cStrEdge hcSrc hcStr e₂' τ₂
    hτ₂₂ hτ₂₀ hτ₂Base he₂ h0₂ h1₂
  rw [hEdge1] at hF1; rw [hEdge2] at hF2
  have hEqU := homMk_edgeULiftUp_eq hEq
  have hΦEq : Φ_W.map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₁')) =
      Φ_W.map (SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} e₂')) := by
    have h1 := hF1.trans (hEqU.trans hF2.symm)
    rw [← Category.assoc, ← Category.assoc] at h1
    have h2 := (cancel_mono (SSet.HomotopyCategory.homMk cStrEdge)).1 h1
    exact (cancel_epi (eqToHom hObj0.symm)).1 h2
  have he'Eq : SSet.HomotopyCategory.homMk e₁' = SSet.HomotopyCategory.homMk e₂' :=
    homMk_eq_of_edgeULiftUp_eq (Φ_W.map_injective hΦEq)
  let projSrc : fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z) ⟶ Z :=
    pullback.fst (targetEval Z) (SSet.const W) ≫ arrowEndpoint Z 0
  have hProjEq : SSet.HomotopyCategory.homMk (e₁'.map projSrc) =
      SSet.HomotopyCategory.homMk (e₂'.map projSrc) := by
    have hMap := congrArg (SSet.mapHomotopyCategory projSrc).map he'Eq
    simpa only [SSet.mapHomotopyCategory_map_homMk] using hMap
  let P_c : Z _⦋0⦌ := (arrowEndpoint Z 0).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ c))
  let cSrcEdge : Z.Edge P_c X :=
    SSet.Edge.mk (SSet.yonedaEquiv (c ≫ arrowEndpoint Z 0))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hcTgt, arrowVertexOfEdge_source,
        SSet.yonedaEquiv_const])
  have h0eq : projSrc.app (op ⦋0⦌) (fixedTargetFiberVertex (SSet.Edge.id W)) = W := by
    have hY := congrArg SSet.yonedaEquiv
      (show SSet.yonedaEquiv.symm (fixedTargetFiberVertex (SSet.Edge.id W)) ≫ projSrc = SSet.const W by
        dsimp only [projSrc]; rw [← Category.assoc, fixedTargetFiberVertex_fst, arrowVertexOfEdge_source])
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hY; exact hY
  have h1eq : projSrc.app (op ⦋0⦌) vc = P_c := by
    have hY := congrArg SSet.yonedaEquiv
      (show SSet.yonedaEquiv.symm vc ≫ projSrc =
          stdSimplex.δ (1 : Fin 2) ≫ c ≫ arrowEndpoint Z 0 by
        dsimp only [projSrc]; rw [← Category.assoc, hvcFst, Category.assoc])
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp] at hY
    exact hY
  have hCompSrc : ∀ {g : Z.Edge W X} (hΔ : g.CompStruct f w)
      (e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
        (fixedTargetFiberVertex (SSet.Edge.id W)) vc)
      (τ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Z),
      stdSimplex.δ (2 : Fin 3) ≫ τ =
        SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W) →
      stdSimplex.δ (0 : Fin 3) ≫ τ = c →
      stdSimplex.δ (1 : Fin 3) ≫ τ =
        stdSimplex.δ (1 : Fin 3) ≫ arrowSliceTriangle (SSet.yonedaEquiv.symm hΔ.simplex) →
      eqToHom (congrArg SSet.HomotopyCategory.mk h0eq).symm ≫
      SSet.HomotopyCategory.homMk (e'.map projSrc) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk h1eq) ≫
      SSet.HomotopyCategory.homMk cSrcEdge = SSet.HomotopyCategory.homMk g := by
    intro g hΔ e' τ h2 h0 h1
    let eSrc : Z.Edge W P_c := (e'.map projSrc).ofEq h0eq h1eq
    have hCS : eSrc.CompStruct cSrcEdge g :=
      { simplex := SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)
        d₀ := by
          change Z.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)) = cSrcEdge.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h0]; rfl
        d₁ := by
          change Z.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)) = g.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h1,
            δ1_arrowSliceTriangle_sourceEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂,
            Equiv.apply_symm_apply]
        d₂ := by
          change Z.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint Z 0)) = eSrc.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h2, Category.assoc]
          change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e'.edge ≫ projSrc) =
            projSrc.app (op ⦋1⦌) e'.edge
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] }
    have hEqE : eqToHom (congrArg SSet.HomotopyCategory.mk h0eq).symm ≫
        SSet.HomotopyCategory.homMk (e'.map projSrc) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk h1eq) =
        SSet.HomotopyCategory.homMk eSrc := by
      have hCast : ∀ {x y : Z _⦋0⦌} (hx : x = W) (hy : y = P_c) (a : Z.Edge x y),
          eqToHom (congrArg SSet.HomotopyCategory.mk hx).symm ≫
            SSet.HomotopyCategory.homMk a ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk hy) =
            SSet.HomotopyCategory.homMk (a.ofEq hx hy) := by
        rintro _ _ rfl rfl a
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      exact hCast h0eq h1eq (e'.map projSrc)
    rw [← Category.assoc, ← Category.assoc, Category.assoc (eqToHom _), hEqE]
    exact SSet.HomotopyCategory.homMk_comp_homMk hCS
  rw [← hCompSrc hΔ₁ e₁' τ₁ hτ₁₂ hτ₁₀ hτ₁₁, ← hCompSrc hΔ₂ e₂' τ₂ hτ₂₂ hτ₂₀ hτ₂₁, hProjEq]

private theorem surjective_homMk_etaleSliceTriangleSection {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (w : Z.Edge W t)
    (β : have := (etaleSliceObj hZ W).property.quasicategory_ambient
      SSet.HomotopyCategory.mk (etaleSliceFinalObj hZ W) ⟶
        SSet.HomotopyCategory.mk ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f))) :
    ∃ (g : Z.Edge W X) (hΔ : g.CompStruct f w),
      have := (etaleSliceObj hZ W).property.quasicategory_ambient
      SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ) = β := by
  have := hZ.quasicategory_ambient
  have := (etaleSliceObj hZ W).property.quasicategory_ambient
  have : (ambVal (op (etaleSliceObj hZ W).val)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (etaleSliceObj hZ W).val.2
  have : InnerFibration (pullback.snd (targetEval Z) (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCartesianFibration_targetEval hZ)).innerFibration
  have : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval Z) _)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : InnerFibration (pullback.snd ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_ambientUniversalProjection.{u + 1}).innerFibration
  have : (pullback ambientUniversalProjection.{u + 1}.hom (etaleSliceObjPoint hZ W)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨c, vc, cStrEdge, hcTgt, hcBase, _, hvcFst, ⟨hcSrc, hcStr⟩, hcStrIso⟩ :=
    exists_cartesianLift_straightenedIso hZ f w
  let hCoEq := coherentNerveVertexEquiv_etaleSliceObjPoint hZ W
  let F_W := (SSet.uliftFunctor.{u + 2, u + 1}).obj
    (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z))
  let Φ_W : F_W.HomotopyCategory ⥤ (ambVal (op (etaleSliceObj hZ W).val)).HomotopyCategory :=
    SSet.mapHomotopyCategory (etaleSliceFiberMap hZ W) ⋙
      straightenedFiberFunctor (etaleSliceObjPoint hZ W) ⋙
      SSet.mapHomotopyCategory (eqToHom (congrArg ambVal hCoEq))
  have : (SSet.mapHomotopyCategory (etaleSliceFiberMap hZ W)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_etaleSliceFiberMap hZ W)
  have : (straightenedFiberFunctor (etaleSliceObjPoint hZ W)).IsEquivalence :=
    isEquivalence_straightenedFiberFunctor (etaleSliceObjPoint hZ W)
  have : (SSet.mapHomotopyCategory (eqToHom (congrArg ambVal hCoEq))).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _)
  have : Φ_W.IsEquivalence := inferInstance
  have hObj0 : Φ_W.obj (SSet.HomotopyCategory.mk
        (ULift.up (fixedTargetFiberVertex (SSet.Edge.id W)))) =
      SSet.HomotopyCategory.mk (ULift.up (etaleSliceFinalObj hZ W)) := by
    dsimp only [Φ_W, Functor.comp_obj]
    rw [mapHomotopyCategory_obj_mk, straightenedFiberFunctor_obj, mapHomotopyCategory_obj_mk]; rfl
  obtain ⟨βEdge, hβEdge⟩ := exists_homMk_eq β
  let βU : SSet.HomotopyCategory.mk (X := ambVal (op (etaleSliceObj hZ W).val))
        (ULift.up (etaleSliceFinalObj hZ W)) ⟶
      SSet.HomotopyCategory.mk (X := ambVal (op (etaleSliceObj hZ W).val))
        (ULift.up ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f))) :=
    SSet.HomotopyCategory.homMk (edgeULiftUp.{u + 2} βEdge)
  let γ : Φ_W.obj (SSet.HomotopyCategory.mk (ULift.up (fixedTargetFiberVertex (SSet.Edge.id W)))) ⟶
      Φ_W.obj (SSet.HomotopyCategory.mk (ULift.up vc)) :=
    eqToHom hObj0 ≫ βU ≫ inv (SSet.HomotopyCategory.homMk cStrEdge)
  obtain ⟨eU_hom, heU_hom⟩ := Φ_W.map_surjective γ
  obtain ⟨eU, heU⟩ := exists_homMk_eq eU_hom
  let e' : (fixedTargetArrowFiber (SSet.const W : (Δ[0] : SSet.{u + 1}) ⟶ Z)).Edge
      (fixedTargetFiberVertex (SSet.Edge.id W)) vc :=
    SSet.Edge.mk eU.edge.down (congrArg ULift.down eU.src_eq) (congrArg ULift.down eU.tgt_eq)
  have heU_eq : edgeULiftUp.{u + 2} e' = eU := SSet.Edge.ext rfl
  have hJoin : stdSimplex.δ (0 : Fin 2) ≫
      (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) =
      stdSimplex.δ (1 : Fin 2) ≫ c := by
    rw [← Category.assoc, e'.δ_zero_yonedaEquiv_symm, hvcFst]
  have h01Base : (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) ≫
      targetEval Z = stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc (stdSimplex.δ 2), δ2_comp_σ0_std,
      Category.assoc (stdSimplex.σ 0), w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      ← Category.assoc (SSet.yonedaEquiv.symm e'.edge),
      show SSet.yonedaEquiv.symm e'.edge ≫ pullback.snd (targetEval Z) (SSet.const W) =
          stdSimplex.σ (0 : Fin 1) from stdSimplex.isTerminalObj₀.hom_ext _ _]
  have h12Base : c ≫ targetEval Z =
      stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge) := by
    rw [← Category.assoc, δ0_comp_σ0_std, Category.id_comp, hcBase]
  obtain ⟨τ, hτBase, hτ₂, hτ₀⟩ := exists_twoSimplex_over_innerFibration
    (isCartesianFibration_targetEval hZ).innerFibration
    (stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm w.edge)
    (SSet.yonedaEquiv.symm e'.edge ≫ pullback.fst (targetEval Z) (SSet.const W)) c
    hJoin h01Base h12Base
  let e := stdSimplex.δ (1 : Fin 3) ≫ τ
  have heBase : e ≫ targetEval Z = SSet.yonedaEquiv.symm w.edge := by
    dsimp only [e]; rw [Category.assoc, hτBase, ← Category.assoc, δ1_comp_σ0_std, Category.id_comp]
  have he0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge (SSet.Edge.id W)) := by
    dsimp only [e]; rw [← Category.assoc]
    have h11 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext i; fin_cases i; rfl
    rw [h11, Category.assoc, hτ₂, ← Category.assoc, e'.δ_one_yonedaEquiv_symm,
      fixedTargetFiberVertex_fst]
  have he1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm (arrowVertexOfEdge f) := by
    dsimp only [e]; rw [← Category.assoc]
    have h01 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1
    rw [h01, Category.assoc, hτ₀, hcTgt]
  let g : Z.Edge W X := edgeOfArrowSource (SSet.Edge.id W) f e he0 he1
  obtain ⟨T⟩ := nonempty_isTerminal_of_isFinal ht
  obtain ⟨hΔ⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show SSet.HomotopyCategory.homMk g ≫ SSet.HomotopyCategory.homMk f =
        SSet.HomotopyCategory.homMk w from T.hom_ext _ _)
  refine ⟨g, hΔ, ?_⟩
  have hTriEq : SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ) =
      SSet.HomotopyCategory.homMk (etaleSliceStraightenedEdge hZ w (SSet.Edge.id W) f e heBase he0 he1) := by
    dsimp only [etaleSliceTriangleSection]
    refine homMk_straightenedEdge_eq_of_sourceEval_eq hZ ht w (SSet.Edge.id W) f _ e _ heBase _ _ he0 he1 ?_
    refine congrArg SSet.HomotopyCategory.homMk ?_
    apply SSet.Edge.ext
    change SSet.yonedaEquiv _ = g.edge
    rw [δ1_arrowSliceTriangle_sourceEval, stdSimplex.δ_comp_yonedaEquiv_symm, hΔ.d₂,
      Equiv.apply_symm_apply]
  rw [hTriEq, ← hβEdge]
  apply homMk_eq_of_edgeULiftUp_eq
  have hF := hFactor_cartesianLift hZ f w c vc hcBase cStrEdge hcSrc hcStr e' τ
    hτ₂ hτ₀ hτBase heBase he0 he1
  rw [← hF, heU_eq, heU, heU_hom]
  dsimp only [γ, βU]
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **Bijectivity of `etaleSliceTriangleSection` on homotopy-category Hom sets:**
for any ∞-topos `Z`, final object `t : Z _⦋0⦌`, and edges `f : Z.Edge X t`, `w : Z.Edge W t`,
the assignment sending `homMk g` (`g : Z.Edge W X`, with any `hΔ : g.CompStruct f w`) to
`homMk (etaleSliceTriangleSection hZ hΔ)` is a bijection from
`Hom_{Ho(Z)}(W, X)` to
`Hom_{Ho((etaleSliceObj hZ W).val.1)}(etaleSliceFinalObj hZ W, (etaleSliceMap hZ w)(etaleSliceStraightenedObj hZ f))`. -/
theorem bijective_homMk_etaleSliceTriangleSection {Z : SSet.{u + 1}}
    (hZ : IsInfinityTopos.{u, u + 1} Z) {W X t : Z _⦋0⦌} (ht : IsFinal Z t)
    (f : Z.Edge X t) (w : Z.Edge W t) :
    (∀ (g₁ g₂ : Z.Edge W X) (hΔ₁ : g₁.CompStruct f w) (hΔ₂ : g₂.CompStruct f w),
      SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₁) =
        SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ₂) →
      SSet.HomotopyCategory.homMk g₁ = SSet.HomotopyCategory.homMk g₂) ∧
    (∀ β : SSet.HomotopyCategory.mk (etaleSliceFinalObj hZ W) ⟶
        SSet.HomotopyCategory.mk ((etaleSliceMap hZ w).app (op ⦋0⦌) (etaleSliceStraightenedObj hZ f)),
      ∃ (g : Z.Edge W X) (hΔ : g.CompStruct f w),
        SSet.HomotopyCategory.homMk (etaleSliceTriangleSection hZ hΔ) = β) :=
  ⟨fun g₁ g₂ hΔ₁ hΔ₂ hEq ↦ injective_homMk_etaleSliceTriangleSection hZ f w g₁ g₂ hΔ₁ hΔ₂ hEq,
   fun β ↦ surjective_homMk_etaleSliceTriangleSection hZ ht f w β⟩

end

end HigherToposTheory.EtaleRepresentableUniversal
