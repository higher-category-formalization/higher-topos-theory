module

public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter5.CompactObjectRetracts
public import HigherToposTheory.Chapter6.EquivalencePullbackSquares
import HigherToposTheory.Chapter5.FactorizationLocalization

/-!
# Compact sources over a compact filtered apex

Two lemmas toward [HTT Proposition 6.1.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=586)
(April 9, 2017, printed pp. 568–570) at every regular rank above an accessibility rank. They
replace the pullback stability of compact objects that the printed proof uses at that point.

* `isKappaCompactObject_source_of_filteredConePullbacks`: let `f : W → Y` be an arrow whose target
  is the apex of a small `κ`-filtered colimit diagram, and suppose `f` has supplied pullbacks
  along the colimit legs. If `Y` is `κ`-compact and the sources of all the supplied pullbacks are
  `κ`-compact, then `W` is `κ`-compact. The identity of `Y` factors through some leg, and pulling
  `f` back along the resulting triangle exhibits `W` as a retract of the source of a supplied
  pullback (HTT Remark 5.3.4.16).
* `isKappaCompactObject_corner_of_pullbackSquares`: two pullback squares with the same right edge
  and the same bottom edge have equivalent upper left corners. So `κ`-compactness of that corner
  does not depend on the choice of pullback square.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

local notation "I" => Δ[1]

private theorem zeroVertex_eq {X : SSet.{u}} (g : I ⟶ X) :
    X.δ 1 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
    SSet.yonedaEquiv_const]

private theorem ι₀_whisker {A B : SSet.{u}} (d : A ⟶ B) :
    (SSet.ι₀ : A ⟶ A ⊗ I) ≫ (d ⊗ₘ 𝟙 I) = d ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]

/-- **Compact source over a compact filtered apex.** Let `c` be a small `κ`-filtered colimit
diagram with apex `Y`, and let `f : W → Y` have supplied pullback squares `R k` along the colimit
legs. If `Y` is `κ`-compact and the upper left corner of each `R k` is `κ`-compact, then `W` is
`κ`-compact. No pullback stability of `κ`-compact objects is assumed. -/
theorem isKappaCompactObject_source_of_filteredConePullbacks
    {X K : SSet.{u}} [X.Quasicategory] [FunctorToTypes.Small.{w} K] {κ : Cardinal.{v}}
    (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    (f : I ⟶ X) (hf : stdSimplex.δ (0 : Fin 2) ≫ f = simplicialRightConePoint.app K ≫ c)
    (R : K _⦋0⦌ → (I ⊗ I ⟶ X))
    (hR : ∀ k, IsPullbackSquare (R k))
    (hRight : ∀ k, leftCylinderEndpoint 1 I ≫ R k = f)
    (hBase : ∀ k, SSet.ι₁ ≫ R k =
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ c)
    (hTarget : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)))
    (hStage : ∀ k, IsKappaCompactObject.{u,v,w} κ
      ((SSet.ι₀ ≫ R k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    IsKappaCompactObject.{u,v,w} κ (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let y := SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  have hy : simplicialRightConePoint.app K ≫ c = SSet.const y :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero y)
  obtain ⟨k, T, h₀, h₁⟩ := hTarget.exists_triangle_along_filteredConeLeg hK c hc hy (Edge.id y)
  let O : I ⊗ I ⟶ X := CartesianMonoidalCategory.snd I I ≫ f
  have hCol : leftCylinderEndpoint 1 I ≫ O = leftCylinderEndpoint 1 I ≫ R k := by
    rw [hRight k]; simp [O, leftCylinderEndpoint]
  have hy1 : f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have := congrArg SSet.yonedaEquiv hf
    rw [SSet.yonedaEquiv_comp] at this
    exact (congrArg (f.app (op ⦋0⦌))
      (by rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const])).trans this
  have hO₁ : SSet.ι₁ ≫ O = SSet.const y := by
    rw [← hy1]; simp [O, SSet.ι₁, SSet.const_comp]
  have hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O := by
    rw [h₁, hO₁]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    rfl
  obtain ⟨P, hPr, hPo, _, _⟩ := exists_pullbackPrism_of_triangle O (R k) T (hR k) hCol
    (h₀.trans (hBase k).symm) hT₁
  let U : (Δ[2] : SSet.{u}) ⟶ X := SSet.ι₀ ≫ P
  have hU₁ : stdSimplex.δ (1 : Fin 3) ≫ U = SSet.ι₀ ≫ O := by
    rw [← hPo]; dsimp only [U, outerSquareInclusion]; rw [← Category.assoc, ← ι₀_whisker]; rfl
  have hU₀ : stdSimplex.δ (0 : Fin 3) ≫ U = SSet.ι₀ ≫ R k := by
    rw [← hPr]; dsimp only [U, rightSquareInclusion]; rw [← Category.assoc, ← ι₀_whisker]; rfl
  let v₀ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hO₀ : SSet.ι₀ ≫ O = SSet.const v₀ := by
    simp [O, v₀, SSet.ι₀, SSet.const_comp]
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, hs⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv U)
  have hd₁ : e₀₂.edge = (Edge.id v₀).edge := by
    rw [← h.d₁, hs, ← stdSimplex.yonedaEquiv_δ_comp, hU₁, hO₀, Edge.id_edge,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
  have hx₀ : x₀ = v₀ := by
    rw [← e₀₂.src_eq, hd₁, (Edge.id v₀).src_eq]
  have hx₂ : x₂ = v₀ := by
    rw [← e₀₂.tgt_eq, hd₁, (Edge.id v₀).tgt_eq]
  have hx₁ : x₁ = (SSet.ι₀ ≫ R k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← e₁₂.src_eq, ← h.d₀, hs, ← stdSimplex.yonedaEquiv_δ_comp, hU₀, zeroVertex_eq]
  subst hx₀ hx₂ hx₁
  have he : e₀₂ = Edge.id _ := Edge.ext hd₁
  subst he
  exact IsKappaCompactObject.of_retractTriangle h (hStage k)

/-- **Compactness of a pullback corner is independent of the pullback square.** Let `O` and `R`
be pullback squares with the same right edge and the same bottom edge. If the upper left corner
of `R` is `κ`-compact, then so is the upper left corner of `O`. The comparison edge between the
two corners is a pullback of an identity, hence an equivalence. -/
theorem isKappaCompactObject_corner_of_pullbackSquares {X : SSet.{u}} [X.Quasicategory]
    {κ : Cardinal.{v}} (O R : I ⊗ I ⟶ X) (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hCol : leftCylinderEndpoint 1 I ≫ O = leftCylinderEndpoint 1 I ≫ R)
    (hBot : SSet.ι₁ ≫ O = SSet.ι₁ ≫ R)
    (hc : IsKappaCompactObject.{u,v,w} κ
      ((SSet.ι₀ ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    IsKappaCompactObject.{u,v,w} κ
      ((SSet.ι₀ ≫ O).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let z : I ⟶ X := SSet.ι₁ ≫ R
  let T : (Δ[2] : SSet.{u}) ⟶ X := stdSimplex.σ (0 : Fin 2) ≫ z
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ R := by
    have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self' (by rfl), CategoryTheory.Functor.map_id]
    dsimp only [T, z]
    rw [← Category.assoc, h, Category.id_comp]
  have hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O := by
    have h : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ' (by rfl), CategoryTheory.Functor.map_id]
    dsimp only [T, z]
    rw [← Category.assoc, h, Category.id_comp, hBot]
  obtain ⟨P, hPr, hPo, hPT, hPl⟩ := exists_pullbackPrism_of_triangle O R T hR hCol hT₀ hT₁
  have hL : IsPullbackSquare (leftSquareInclusion ≫ P) := hPl.2 hO
  have hLbot : IsEquivalenceEdge (SSet.ι₁ ≫ leftSquareInclusion ≫ P) := by
    have h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    have he : SSet.ι₁ ≫ leftSquareInclusion ≫ P = stdSimplex.δ (2 : Fin 3) ≫ T := by
      rw [← hPT, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [he]
    dsimp only [T]
    rw [← Category.assoc, h, Category.assoc, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.comp_const]
    exact isEquivalenceEdge_const _
  have hLtop := (isPullbackSquare_iff_isEquivalenceEdge_ι₀ _ hLbot).1 hL
  let U : (Δ[2] : SSet.{u}) ⟶ X := SSet.ι₀ ≫ P
  have hU₁ : stdSimplex.δ (1 : Fin 3) ≫ U = SSet.ι₀ ≫ O := by
    rw [← hPo]; dsimp only [U, outerSquareInclusion]; rw [← Category.assoc, ← ι₀_whisker]; rfl
  have hU₀ : stdSimplex.δ (0 : Fin 3) ≫ U = SSet.ι₀ ≫ R := by
    rw [← hPr]; dsimp only [U, rightSquareInclusion]; rw [← Category.assoc, ← ι₀_whisker]; rfl
  have hU₂ : stdSimplex.δ (2 : Fin 3) ≫ U = SSet.ι₀ ≫ leftSquareInclusion ≫ P := by
    dsimp only [U, leftSquareInclusion]; rw [← Category.assoc, ← ι₀_whisker]; rfl
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, hs⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv U)
  have hx₀ : x₀ = (SSet.ι₀ ≫ O).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← e₀₂.src_eq, ← h.d₁, hs, ← stdSimplex.yonedaEquiv_δ_comp, hU₁, zeroVertex_eq]
  have hx₁ : x₁ = (SSet.ι₀ ≫ R).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← e₁₂.src_eq, ← h.d₀, hs, ← stdSimplex.yonedaEquiv_δ_comp, hU₀, zeroVertex_eq]
  subst hx₀ hx₁
  have hiso : IsIso (SSet.HomotopyCategory.homMk e₀₁) :=
    isIso_homMk_of_edge_eq _ e₀₁
      (by simp only [Edge.mk'_edge]; rw [← h.d₂, hs, ← stdSimplex.yonedaEquiv_δ_comp, hU₂]) hLtop
  exact IsKappaCompactObject.of_retract (Retract.ofIso (asIso (SSet.HomotopyCategory.homMk e₀₁))) hc

end
end HigherToposTheory
