module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.ActionSquareHelpers
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.ArrowClassPullbacks
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.ArrowSquares

/-!
# Pullback comparison invariance under equivalence of squares

Establishes `bijective_spacesπ₀_pullbackComparison_of_equiv_squares`: for two squares
`s₁, s₂ : Δ[1] ⊗ Δ[1] ⟶ spaces.{u + 2}` whose vertical edges in `Ho(Fun(Δ[1], spaces.{u + 2}))`
are conjugated by isomorphisms `α_top` and `α_bot`, their strict pullback comparison maps in
`spaces.{u + 2}` have `spacesπ₀`-bijectivity simultaneously.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The vertical edge of a square `s : Δ[1] ⊗ Δ[1] ⟶ C` viewed as an edge in `Fun(Δ[1], C)`
from `SSet.ι₀ ≫ s` (top edge) to `SSet.ι₁ ≫ s` (bottom edge). -/
def squareVertEdge {C : SSet.{u + 3}} (s : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C) :
    ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
      (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ s))
      (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ s)) :=
  (functorSimplicialSetEdgeEquiv (SSet.ι₀ ≫ s) (SSet.ι₁ ≫ s)).symm
    { h := s
      h₀ := rfl
      h₁ := rfl
      rel := ((SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u + 3}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 3}))).hom_ext _ _ }

/-- The horizontal edge of a square `s : Δ[1] ⊗ Δ[1] ⟶ C` viewed as an edge in `Fun(Δ[1], C)`
from the left edge `(0, -) ↦ s(0, -)` to the right edge `(1, -) ↦ s(1, -)`. -/
def squareHorizEdge {C : SSet.{u + 3}} (s : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C) :
    ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s))
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s)) :=
  (functorSimplicialSetEdgeEquiv _ _).symm
    { h := (β_ (Δ[1] : SSet.{u + 3}) Δ[1]).hom ≫ s
      h₀ := by
        rw [← Category.assoc]
        refine congrArg (· ≫ s) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      h₁ := by
        rw [← Category.assoc]
        refine congrArg (· ≫ s) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      rel := ((SSet.Subcomplex.isInitialBot (X := (Δ[1] : SSet.{u + 3}))).isInitialObj
        (tensorRight (Δ[1] : SSet.{u + 3}))).hom_ext _ _ }

theorem uncurry_squareHorizEdge {C : SSet.{u + 3}} (s : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C) :
    uncurry (SSet.yonedaEquiv.symm (squareHorizEdge s).edge) =
      (β_ (Δ[1] : SSet.{u + 3}) Δ[1]).hom ≫ s := by
  change uncurry (curry ((β_ (Δ[1] : SSet.{u + 3}) Δ[1]).hom ≫ s)) = _
  exact uncurry_curry _

theorem isPullbackSquare_braiding_iff {C : SSet.{u + 3}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C) :
    IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 3}) Δ[1]).hom ≫ s) ↔ IsPullbackSquare s :=
  isPullbackSquare_swap s

/-- Outer-horn `Λ³₃` comparison for Cartesian factorizations. -/
private theorem homMk_comp_eq_of_isCartesianEdge_horn33 {E S : SSet.{u + 3}} (p : E ⟶ S)
    {v₀ w' w v₁ : E _⦋0⦌}
    {I : Edge w' w} {K : Edge w v₁} {K' : Edge w' v₁} {Γ : Edge v₀ w} {Γ' : Edge v₀ w'}
    {F : Edge v₀ v₁}
    (hK : IsCartesianEdge p (SSet.yonedaEquiv.symm K.edge))
    (α τ τ' : (Δ[2] : SSet.{u + 3}) ⟶ E)
    (hα₂ : stdSimplex.δ (2 : Fin 3) ≫ α = SSet.yonedaEquiv.symm I.edge)
    (hα₀ : stdSimplex.δ (0 : Fin 3) ≫ α = SSet.yonedaEquiv.symm K.edge)
    (hα₁ : stdSimplex.δ (1 : Fin 3) ≫ α = SSet.yonedaEquiv.symm K'.edge)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm Γ.edge)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm K.edge)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm F.edge)
    (hτ'₂ : stdSimplex.δ (2 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm Γ'.edge)
    (hτ'₀ : stdSimplex.δ (0 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm K'.edge)
    (hτ'₁ : stdSimplex.δ (1 : Fin 3) ≫ τ' = SSet.yonedaEquiv.symm F.edge)
    (hbase₁ : α ≫ p = τ ≫ p)
    (hbase₂ : τ' ≫ p = stdSimplex.σ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm F.edge ≫ p)) :
    SSet.HomotopyCategory.homMk Γ' ≫ SSet.HomotopyCategory.homMk I =
      SSet.HomotopyCategory.homMk Γ := by
  let G (j : Fin 4) (_ : j ≠ 3) : (Δ[2] : SSet.{u + 3}) ⟶ E :=
    if j = 0 then α else if j = 1 then τ else τ'
  have hG : horn.IsCompatible (i := (3 : Fin 4)) G := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try (first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide))
    · exact hα₀.trans hτ₀.symm
    · exact hα₁.trans hτ'₀.symm
    · exact hτ₁.trans hτ'₁.symm
  have hd (j : Fin 4) (hj : j ≠ 3) : horn.ι 3 j hj ≫ hG.desc = G j hj := hG.ι_desc j hj
  have hαδ : α ≫ p = stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p) := by
    rw [← Category.assoc, show stdSimplex.δ.{u + 3} (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp, hbase₁]
  have hτδ : τ ≫ p = stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p) := by
    rw [← Category.assoc, show stdSimplex.δ.{u + 3} (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
      CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp]
  have hτ'δ : τ' ≫ p = stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p) := by
    rw [← Category.assoc, show stdSimplex.δ.{u + 3} (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
      stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      Category.assoc, ← Category.assoc (stdSimplex.δ 1), hτ₁, hbase₂]
  have sq : CommSq hG.desc (horn 3 (3 : Fin 4)).ι p (stdSimplex.σ (0 : Fin 3) ≫ (τ ≫ p)) := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hd, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact hαδ
    · exact hτδ
    · exact hτ'δ
    · exact absurd rfl hj⟩
  obtain ⟨L, hL⟩ : ∃ L : (Δ[3] : SSet.{u + 3}) ⟶ E, (horn 3 (3 : Fin 4)).ι ≫ L = hG.desc := by
    have hEdge : lastOuterHornFinalEdge.{u + 3} (1 : ℕ) =
        stdSimplex.δ (0 : Fin 3) ≫ horn.ι (3 : Fin 4) (0 : Fin 4) (by decide) := by
      apply (cancel_mono (horn 3 (3 : Fin 4)).ι).1
      refine (lastOuterHornFinalEdge_comp_inclusion 1).trans ?_
      rw [Category.assoc, horn.ι_ι]
      change stdSimplex.map _ = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
        stdSimplex.map (SimplexCategory.δ (0 : Fin 4))
      rw [← Functor.map_comp]
      apply congrArg stdSimplex.map
      ext i : 3; fin_cases i <;> decide
    obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p _).1 hK 1 sq (by
      rw [hEdge, Category.assoc, hd]
      exact hα₀)).exists_lift
    exact ⟨l.l, l.fac_left⟩
  have hl (j : Fin 4) (hj : j ≠ 3) : stdSimplex.δ j ≫ L = G j hj := by
    rw [← horn.ι_ι (3 : Fin 4) j hj, Category.assoc, hL, hd]
  let θ : (Δ[2] : SSet.{u + 3}) ⟶ E := stdSimplex.δ (3 : Fin 4) ≫ L
  have hδ {i j : Fin 3} (hij : i ≤ j) (hj : i.castSucc ≠ 3) :
      stdSimplex.δ i ≫ stdSimplex.δ j.succ ≫ L = stdSimplex.δ j ≫ G i.castSucc hj := by
    rw [← hl _ hj, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ L) (CosimplicialObject.δ_comp_δ stdSimplex hij)
  have hθ₀ : stdSimplex.δ (0 : Fin 3) ≫ θ = SSet.yonedaEquiv.symm I.edge :=
    (hδ (i := 0) (j := 2) (by decide) (by decide)).trans hα₂
  have hθ₁ : stdSimplex.δ (1 : Fin 3) ≫ θ = SSet.yonedaEquiv.symm Γ.edge :=
    (hδ (i := 1) (j := 2) (by decide) (by decide)).trans hτ₂
  have hθ₂ : stdSimplex.δ (2 : Fin 3) ≫ θ = SSet.yonedaEquiv.symm Γ'.edge :=
    (hδ (i := 2) (j := 2) (by decide) (by decide)).trans hτ'₂
  exact SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv θ)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₂, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₀, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hθ₁, Equiv.apply_symm_apply]))

/-- Fill an inner horn `Λ²₁` over a given base 2-simplex along an inner fibration. -/
private theorem exists_innerFill_two {E S : SSet.{u + 3}} (p : E ⟶ S) [InnerFibration p]
    (f₂ f₀ : (Δ[1] : SSet.{u + 3}) ⟶ E) (b : (Δ[2] : SSet.{u + 3}) ⟶ S)
    (hCompat : stdSimplex.δ (0 : Fin 2) ≫ f₂ = stdSimplex.δ (1 : Fin 2) ≫ f₀)
    (hb₂ : f₂ ≫ p = stdSimplex.δ (2 : Fin 3) ≫ b)
    (hb₀ : f₀ ≫ p = stdSimplex.δ (0 : Fin 3) ≫ b) :
    ∃ σ : (Δ[2] : SSet.{u + 3}) ⟶ E,
      stdSimplex.δ (2 : Fin 3) ≫ σ = f₂ ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = f₀ ∧
      σ ≫ p = b := by
  let G (j : Fin 3) (_ : j ≠ 1) : (Δ[1] : SSet.{u + 3}) ⟶ E := if j = 0 then f₀ else f₂
  have hG : horn.IsCompatible (i := (1 : Fin 3)) G := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try (first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide))
    exact hCompat.symm
  have sq : CommSq hG.desc (horn 2 (1 : Fin 3)).ι p b := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hG.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact hb₀
    · exact absurd rfl hj
    · exact hb₂⟩
  have hLift : HasLiftingProperty (horn 2 (1 : Fin 3)).ι p :=
    (innerFibration_iff p).1 inferInstance _ (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))
  have : sq.HasLift := hLift.sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl
  · rw [← horn.ι_ι (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl

/-- Fill an inner horn `Λ³₂` over a given base 3-simplex along an inner fibration. -/
private theorem exists_innerFill_three_two {E S : SSet.{u + 3}} (p : E ⟶ S) [InnerFibration p]
    (f₀ f₁ f₃ : (Δ[2] : SSet.{u + 3}) ⟶ E) (b : (Δ[3] : SSet.{u + 3}) ⟶ S)
    (h01 : stdSimplex.δ (0 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₁)
    (h03 : stdSimplex.δ (2 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₃)
    (h13 : stdSimplex.δ (2 : Fin 3) ≫ f₁ = stdSimplex.δ (1 : Fin 3) ≫ f₃)
    (hb₀ : f₀ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ b)
    (hb₁ : f₁ ≫ p = stdSimplex.δ (1 : Fin 4) ≫ b)
    (hb₃ : f₃ ≫ p = stdSimplex.δ (3 : Fin 4) ≫ b) :
    ∃ σ : (Δ[3] : SSet.{u + 3}) ⟶ E,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (1 : Fin 4) ≫ σ = f₁ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ ∧
      σ ≫ p = b := by
  let G (j : Fin 4) (_ : j ≠ 2) : (Δ[2] : SSet.{u + 3}) ⟶ E :=
    if j = 0 then f₀ else if j = 1 then f₁ else f₃
  have hG : horn.IsCompatible (i := (2 : Fin 4)) G := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try (first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide))
    · exact h01
    · exact h03
    · exact h13
  have sq : CommSq hG.desc (horn 3 (2 : Fin 4)).ι p b := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hG.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact hb₀
    · exact hb₁
    · exact absurd rfl hj
    · exact hb₃⟩
  have hLift : HasLiftingProperty (horn 3 (2 : Fin 4)).ι p :=
    (innerFibration_iff p).1 inferInstance _ (innerHornInclusions.intro (2 : Fin 4) (by decide) (by decide))
  have : sq.HasLift := hLift.sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι (i := (2 : Fin 4)) (j := (0 : Fin 4)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl
  · rw [← horn.ι_ι (i := (2 : Fin 4)) (j := (1 : Fin 4)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl
  · rw [← horn.ι_ι (i := (2 : Fin 4)) (j := (3 : Fin 4)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl

/-- Fill an inner horn `Λ³₁` over a given base 3-simplex along an inner fibration. -/
private theorem exists_innerFill_three_one {E S : SSet.{u + 3}} (p : E ⟶ S) [InnerFibration p]
    (f₀ f₂ f₃ : (Δ[2] : SSet.{u + 3}) ⟶ E) (b : (Δ[3] : SSet.{u + 3}) ⟶ S)
    (h02 : stdSimplex.δ (1 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₂)
    (h03 : stdSimplex.δ (2 : Fin 3) ≫ f₀ = stdSimplex.δ (0 : Fin 3) ≫ f₃)
    (h23 : stdSimplex.δ (2 : Fin 3) ≫ f₂ = stdSimplex.δ (2 : Fin 3) ≫ f₃)
    (hb₀ : f₀ ≫ p = stdSimplex.δ (0 : Fin 4) ≫ b)
    (hb₂ : f₂ ≫ p = stdSimplex.δ (2 : Fin 4) ≫ b)
    (hb₃ : f₃ ≫ p = stdSimplex.δ (3 : Fin 4) ≫ b) :
    ∃ σ : (Δ[3] : SSet.{u + 3}) ⟶ E,
      stdSimplex.δ (0 : Fin 4) ≫ σ = f₀ ∧
      stdSimplex.δ (2 : Fin 4) ≫ σ = f₂ ∧
      stdSimplex.δ (3 : Fin 4) ≫ σ = f₃ ∧
      σ ≫ p = b := by
  let G (j : Fin 4) (_ : j ≠ 1) : (Δ[2] : SSet.{u + 3}) ⟶ E :=
    if j = 0 then f₀ else if j = 2 then f₂ else f₃
  have hG : horn.IsCompatible (i := (1 : Fin 4)) G := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;>
      try (first
        | exact absurd rfl hi
        | exact absurd rfl hj
        | exact absurd hij (by decide))
    · exact h02
    · exact h03
    · exact h23
  have sq : CommSq hG.desc (horn 3 (1 : Fin 4)).ι p b := ⟨by
    refine horn.hom_ext' fun j hj ↦ ?_
    rw [← Category.assoc, hG.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j
    · exact hb₀
    · exact absurd rfl hj
    · exact hb₂
    · exact hb₃⟩
  have hLift : HasLiftingProperty (horn 3 (1 : Fin 4)).ι p :=
    (innerFibration_iff p).1 inferInstance _ (innerHornInclusions.intro (1 : Fin 4) (by decide) (by decide))
  have : sq.HasLift := hLift.sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (0 : Fin 4)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl
  · rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl
  · rw [← horn.ι_ι (i := (1 : Fin 4)) (j := (3 : Fin 4)) (by decide), Category.assoc, sq.fac_left,
      hG.ι_desc]; rfl

/-- Given a square `s : Δ[1] ⊗ Δ[1] ⟶ C` and a pullback square edge `ePb` in `Fun(Δ[1], C)` with
the same right vertical edge and the same bottom edge, construct a strict pullback comparison
2-simplex `T : Δ[2] ⟶ Fun(Δ[1], C)` over the degenerate 2-simplex `σ₀ (squareHorizEdge s ≫ p1)`. -/
theorem exists_strictPullbackComparison {C : SSet.{u + 3}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C)
    {vB : ((ihom (Δ[1] : SSet.{u + 3})).obj C) _⦋0⦌}
    (ePb : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge vB
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s)))
    (hPb : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ePb.edge)))
    (hBot : SSet.yonedaEquiv.symm ePb.edge ≫ arrowEndpoint C 1 =
      SSet.yonedaEquiv.symm (squareHorizEdge s).edge ≫ arrowEndpoint C 1) :
    ∃ T : (Δ[2] : SSet.{u + 3}) ⟶ (ihom (Δ[1] : SSet.{u + 3})).obj C,
      stdSimplex.δ (0 : Fin 3) ≫ T = SSet.yonedaEquiv.symm ePb.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ T = SSet.yonedaEquiv.symm (squareHorizEdge s).edge ∧
      T ≫ arrowEndpoint C 1 =
        stdSimplex.σ (0 : Fin 2) ≫
          (SSet.yonedaEquiv.symm (squareHorizEdge s).edge ≫ arrowEndpoint C 1) := by
  have hCart : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm ePb.edge) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 hPb
  obtain ⟨T, h0, h1, hBase⟩ := hCart.exists_triangle
    (SSet.yonedaEquiv.symm (squareHorizEdge s).edge)
    (by rw [(squareHorizEdge s).δ_zero_yonedaEquiv_symm, ePb.δ_zero_yonedaEquiv_symm])
    (stdSimplex.σ (0 : Fin 2) ≫
      (SSet.yonedaEquiv.symm (squareHorizEdge s).edge ≫ arrowEndpoint C 1))
    (by
      rw [← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp, hBot])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ.{u + 3} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp])
  exact ⟨T, h0, h1, hBase⟩

/-- The lower triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`. -/
private def lowerSquareTriangle : (Δ[2] : SSet.{u + 3}) ⟶ (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
    (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))

/-- The upper triangle `Δ[2] ⟶ Δ[1] ⊗ Δ[1]` sending `0 ↦ (0, 0)`, `1 ↦ (0, 1)`, `2 ↦ (1, 1)`. -/
private def upperSquareTriangle : (Δ[2] : SSet.{u + 3}) ⟶ (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] :=
  lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
    (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))

private theorem δ2_lowerSquareTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ lowerSquareTriangle.{u} = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [lowerSquareTriangle, SSet.ι₀]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl
  · simp [lowerSquareTriangle, SSet.ι₀]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ0_lowerSquareTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ lowerSquareTriangle.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [lowerSquareTriangle]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl
  · simp [lowerSquareTriangle]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ2_upperSquareTriangle :
    stdSimplex.δ (2 : Fin 3) ≫ upperSquareTriangle.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [upperSquareTriangle]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl
  · simp [upperSquareTriangle]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ0_upperSquareTriangle :
    stdSimplex.δ (0 : Fin 3) ≫ upperSquareTriangle.{u} = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [upperSquareTriangle, SSet.ι₁]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl
  · simp [upperSquareTriangle, SSet.ι₁]; apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro k; fin_cases k <;> rfl

private theorem δ1_lower_eq_upper :
    stdSimplex.δ (1 : Fin 3) ≫ lowerSquareTriangle.{u} =
      stdSimplex.δ (1 : Fin 3) ≫ upperSquareTriangle.{u} := by
  apply CartesianMonoidalCategory.hom_ext <;>
    · simp [lowerSquareTriangle, upperSquareTriangle]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl

/-- Helper 1a: Identify each of the 4 endpoint edges of the horizontal cube sides `α₀, α₁`
with the corresponding endpoint edge of the vertical cube sides `eTop, eBot`, transferring `IsIso`. -/
private theorem isIso_horizCube_side {C : SSet.{u + 3}} [C.Quasicategory]
    (Q : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 3})).obj C)
    (swap3 : (Δ[1] : SSet.{u + 3}) ⊗ (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶
      (Δ[1] : SSet.{u + 3}) ⊗ (Δ[1] : SSet.{u + 3}) ⊗ Δ[1])
    (hSwapEq : ∀ i j : Fin 2,
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 3})) ≫
        leftCylinderEndpoint j ((Δ[1] : SSet.{u + 3}) ⊗ Δ[1]) ≫ swap3 =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 3})) ≫
        leftCylinderEndpoint i ((Δ[1] : SSet.{u + 3}) ⊗ Δ[1]))
    {a b c d : ((ihom (Δ[1] : SSet.{u + 3})).obj C) _⦋0⦌}
    (i j : Fin 2)
    (α : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge a b)
    (e : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge c d)
    (hα : SSet.yonedaEquiv.symm α.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 3})) ≫
        curry (swap3 ≫ uncurry Q))
    (he : SSet.yonedaEquiv.symm e.edge =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q)
    (hIso : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk (α.map (arrowEndpoint C j))) := by
  have : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hQi : Q ≫ arrowEndpoint C i = leftCylinderEndpoint i _ ≫ uncurry Q := by
    rw [← curry_uncurry Q, curry_arrowEndpoint, uncurry_curry]
  have hEq : (α.map (arrowEndpoint C j)).edge = (e.map (arrowEndpoint C i)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SSet.Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp, hα, he]
    rw [Category.assoc, curry_arrowEndpoint, Category.assoc, hQi,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc (lift _ _), hSwapEq i j]
  exact isIso_homMk_of_edge_eq _ _ hEq.symm (by
    rw [← SSet.mapHomotopyCategory_map_homMk]; infer_instance)

/-- Helper 1: Given a vertical conjugation between `s₁` and `s₂` in `Ho(Fun(Δ[1], C))`, recurry
the witnessing 3-cube to a horizontal square `Q_h : Δ[1] ⊗ Δ[1] ⟶ Fun(Δ[1], C)` whose left and
right edges are `squareHorizEdge s₁` and `squareHorizEdge s₂` and whose top and bottom edges
`α₀, α₁` are isomorphisms in `Ho(Fun(Δ[1], C))`. -/
private theorem exists_horizSquare_of_vertConj {C : SSet.{u + 3}} [C.Quasicategory]
    (s₁ s₂ : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C)
    (α_top : SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj C)
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ s₁)) ≅
      SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj C)
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ s₂)))
    (α_bot : SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj C)
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ s₁)) ≅
      SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj C)
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ s₂)))
    (hConj : SSet.HomotopyCategory.homMk (squareVertEdge s₁) =
      α_top.hom ≫ SSet.HomotopyCategory.homMk (squareVertEdge s₂) ≫ α_bot.inv) :
    ∃ (Q_h : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 3})).obj C)
      (α₀ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
        (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₁))
        (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₂)))
      (α₁ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
        (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₁))
        (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₂))),
      SSet.ι₀ ≫ Q_h = SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge ∧
      SSet.ι₁ ≫ Q_h = SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q_h =
        SSet.yonedaEquiv.symm α₀.edge ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q_h =
        SSet.yonedaEquiv.symm α₁.edge ∧
      IsIso (SSet.HomotopyCategory.homMk α₀) ∧
      IsIso (SSet.HomotopyCategory.homMk α₁) ∧
      IsIso (SSet.HomotopyCategory.homMk (α₀.map (arrowEndpoint C 1))) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 3})).obj C
  have : Arr.Quasicategory := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 3}) C
  obtain ⟨eTop, heTop⟩ := exists_edge_of_homotopyCategory_hom α_top.hom
  obtain ⟨eBot, heBot⟩ := exists_edge_of_homotopyCategory_hom α_bot.hom
  have hSqComm : SSet.HomotopyCategory.homMk (squareVertEdge s₁) ≫ SSet.HomotopyCategory.homMk eBot =
      SSet.HomotopyCategory.homMk eTop ≫ SSet.HomotopyCategory.homMk (squareVertEdge s₂) := by
    rw [heTop, heBot, hConj, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨Q, hQ⟩ := exists_square_of_comp_eq (squareVertEdge s₁) eTop eBot (squareVertEdge s₂) hSqComm
  let swap3 : (Δ[1] : SSet.{u + 3}) ⊗ ((Δ[1] : SSet.{u + 3}) ⊗ Δ[1]) ⟶
      (Δ[1] : SSet.{u + 3}) ⊗ ((Δ[1] : SSet.{u + 3}) ⊗ Δ[1]) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  let Q_h : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ Arr := curry (swap3 ≫ uncurry Q)
  have hQh_left : SSet.ι₀ ≫ Q_h = SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_squareHorizEdge]
    have hSwap : ((Δ[1] : SSet.{u + 3}) ◁ SSet.ι₀) ≫ swap3 =
        (β_ (Δ[1] : SSet.{u + 3}) Δ[1]).hom ≫ ((Δ[1] : SSet.{u + 3}) ◁ SSet.ι₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [swap3]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [swap3, SSet.comp_const]
    have hL : SSet.ι₀ ≫ Q = SSet.yonedaEquiv.symm (squareVertEdge s₁).edge := by
      simpa [SSet.ι₀] using hQ.left.symm
    rw [← Category.assoc, hSwap, Category.assoc, ← uncurry_natural_left, hL]
    congr 1
    change uncurry (curry s₁) = s₁
    exact uncurry_curry s₁
  have hQh_right : SSet.ι₁ ≫ Q_h = SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_squareHorizEdge]
    have hSwap : ((Δ[1] : SSet.{u + 3}) ◁ SSet.ι₁) ≫ swap3 =
        (β_ (Δ[1] : SSet.{u + 3}) Δ[1]).hom ≫ ((Δ[1] : SSet.{u + 3}) ◁ SSet.ι₁) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [swap3]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [swap3, SSet.comp_const]
    have hR : SSet.ι₁ ≫ Q = SSet.yonedaEquiv.symm (squareVertEdge s₂).edge := by
      simpa [SSet.ι₁] using hQ.right.symm
    rw [← Category.assoc, hSwap, Category.assoc, ← uncurry_natural_left, hR]
    congr 1
    change uncurry (curry s₂) = s₂
    exact uncurry_curry s₂
  let α₀_map : (Δ[1] : SSet.{u + 3}) ⟶ Arr :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q_h
  let α₁_map : (Δ[1] : SSet.{u + 3}) ⟶ Arr :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q_h
  have hα₀_src : stdSimplex.δ (1 : Fin 2) ≫ α₀_map =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₁)) := by
    have hL : stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.ι₀]
    dsimp only [α₀_map]
    rw [← Category.assoc, hL, Category.assoc, hQh_left, (squareHorizEdge s₁).δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have hα₀_tgt : stdSimplex.δ (0 : Fin 2) ≫ α₀_map =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₂)) := by
    have hL : stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.ι₁]
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.ι₁]
    dsimp only [α₀_map]
    rw [← Category.assoc, hL, Category.assoc, hQh_right, (squareHorizEdge s₂).δ_one_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have hα₁_src : stdSimplex.δ (1 : Fin 2) ≫ α₁_map =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₁)) := by
    have hL : stdSimplex.δ (1 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.ι₀]
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.ι₀]
    dsimp only [α₁_map]
    rw [← Category.assoc, hL, Category.assoc, hQh_left, (squareHorizEdge s₁).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  have hα₁_tgt : stdSimplex.δ (0 : Fin 2) ≫ α₁_map =
      SSet.const (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₂)) := by
    have hL : stdSimplex.δ (0 : Fin 2) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) =
        stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const, SSet.comp_const, SSet.ι₁]
    dsimp only [α₁_map]
    rw [← Category.assoc, hL, Category.assoc, hQh_right, (squareHorizEdge s₂).δ_zero_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero]
  let α₀ : Arr.Edge _ _ := SSet.Edge.mk (SSet.yonedaEquiv α₀_map)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hα₀_src, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hα₀_tgt, SSet.yonedaEquiv_const])
  let α₁ : Arr.Edge _ _ := SSet.Edge.mk (SSet.yonedaEquiv α₁_map)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hα₁_src, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hα₁_tgt, SSet.yonedaEquiv_const])
  have hα₀_symm : SSet.yonedaEquiv.symm α₀.edge = α₀_map := Equiv.symm_apply_apply SSet.yonedaEquiv α₀_map
  have hα₁_symm : SSet.yonedaEquiv.symm α₁.edge = α₁_map := Equiv.symm_apply_apply SSet.yonedaEquiv α₁_map
  have hSwapEq (i j : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 3})) ≫
        leftCylinderEndpoint j ((Δ[1] : SSet.{u + 3}) ⊗ Δ[1]) ≫ swap3 =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Δ[1] : SSet.{u + 3})) ≫
        leftCylinderEndpoint i ((Δ[1] : SSet.{u + 3}) ⊗ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [swap3, leftCylinderEndpoint, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [swap3, leftCylinderEndpoint, SSet.comp_const]
  have hIsoETop : IsIso (SSet.HomotopyCategory.homMk eTop) := by rw [heTop]; infer_instance
  have hIsoEBot : IsIso (SSet.HomotopyCategory.homMk eBot) := by rw [heBot]; infer_instance
  have hIso00 := isIso_horizCube_side Q swap3 hSwapEq 0 0 α₀ eTop hα₀_symm hQ.top hIsoETop
  have hIso01 := isIso_horizCube_side Q swap3 hSwapEq 0 1 α₀ eBot hα₀_symm hQ.bottom hIsoEBot
  have hIso10 := isIso_horizCube_side Q swap3 hSwapEq 1 0 α₁ eTop hα₁_symm hQ.top hIsoETop
  have hIso11 := isIso_horizCube_side Q swap3 hSwapEq 1 1 α₁ eBot hα₁_symm hQ.bottom hIsoEBot
  have hIsoα₀ : IsIso (SSet.HomotopyCategory.homMk α₀) :=
    isIso_arrowHom (SSet.HomotopyCategory.homMk α₀)
      (by rw [sourceMap, SSet.mapHomotopyCategory_map_homMk]; exact hIso00)
      (by rw [targetMap, SSet.mapHomotopyCategory_map_homMk]; exact hIso01)
  have hIsoα₁ : IsIso (SSet.HomotopyCategory.homMk α₁) :=
    isIso_arrowHom (SSet.HomotopyCategory.homMk α₁)
      (by rw [sourceMap, SSet.mapHomotopyCategory_map_homMk]; exact hIso10)
      (by rw [targetMap, SSet.mapHomotopyCategory_map_homMk]; exact hIso11)
  exact ⟨Q_h, α₀, α₁, hQh_left, hQh_right,
    (Equiv.symm_apply_apply SSet.yonedaEquiv α₀_map).symm,
    (Equiv.symm_apply_apply SSet.yonedaEquiv α₁_map).symm,
    hIsoα₀, hIsoα₁, hIso01⟩

/-- Helper 2a: Given `Q_L = (e₁, α₁, d)` and `T₁ = (φ₁, ePb₁, e₁)` over `σ₀(e₁ ≫ p)`, build
`k₁` (Cartesian) and `T₁' = (φ₁, k₁, d)` over `σ₀(d ≫ p)`. -/
private theorem exists_left_comparison_simplex {E S : SSet.{u + 3}} [E.Quasicategory] [S.Quasicategory]
    (p : E ⟶ S) [InnerFibration p]
    {a₁ b₁ c₁ c₂ : E _⦋0⦌}
    (e₁ : E.Edge a₁ c₁) (α₁ : E.Edge c₁ c₂) (dEdge : E.Edge a₁ c₂)
    (ePb₁ : E.Edge b₁ c₁) (φ₁ : E.Edge a₁ b₁)
    (Q_L T₁ : (Δ[2] : SSet.{u + 3}) ⟶ E)
    (hQL₂ : stdSimplex.δ (2 : Fin 3) ≫ Q_L = SSet.yonedaEquiv.symm e₁.edge)
    (hQL₀ : stdSimplex.δ (0 : Fin 3) ≫ Q_L = SSet.yonedaEquiv.symm α₁.edge)
    (hQL₁ : stdSimplex.δ (1 : Fin 3) ≫ Q_L = SSet.yonedaEquiv.symm dEdge.edge)
    (hT₁₂ : stdSimplex.δ (2 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm φ₁.edge)
    (hT₁₀ : stdSimplex.δ (0 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm ePb₁.edge)
    (hT₁₁ : stdSimplex.δ (1 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm e₁.edge)
    (hT₁Base : T₁ ≫ p = stdSimplex.σ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm e₁.edge ≫ p))
    (hCart₁ : IsCartesianEdge p (SSet.yonedaEquiv.symm ePb₁.edge))
    (hIsoα₁ : IsIso (SSet.HomotopyCategory.homMk α₁)) :
    ∃ (k₁ : E.Edge b₁ c₂) (T₁' : (Δ[2] : SSet.{u + 3}) ⟶ E),
      IsCartesianHom p (SSet.HomotopyCategory.homMk k₁) ∧
      SSet.yonedaEquiv.symm k₁.edge ≫ p = SSet.yonedaEquiv.symm dEdge.edge ≫ p ∧
      stdSimplex.δ (2 : Fin 3) ≫ T₁' = SSet.yonedaEquiv.symm φ₁.edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ T₁' = SSet.yonedaEquiv.symm k₁.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ T₁' = SSet.yonedaEquiv.symm dEdge.edge ∧
      T₁' ≫ p = stdSimplex.σ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm dEdge.edge ≫ p) := by
  have hePb₁Base : SSet.yonedaEquiv.symm ePb₁.edge ≫ p = stdSimplex.δ (2 : Fin 3) ≫ Q_L ≫ p := by
    rw [← Category.assoc, hQL₂, ← hT₁₀, Category.assoc, hT₁Base, ← Category.assoc,
      show stdSimplex.δ.{u + 3} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ from
        CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp]
  obtain ⟨σ_ePb, hσePb₂, hσePb₀, hσePbBase⟩ := exists_innerFill_two p
    (SSet.yonedaEquiv.symm ePb₁.edge) (SSet.yonedaEquiv.symm α₁.edge) (Q_L ≫ p)
    (by rw [ePb₁.δ_zero_yonedaEquiv_symm, α₁.δ_one_yonedaEquiv_symm])
    hePb₁Base (by rw [← Category.assoc, hQL₀])
  let k₁ : E.Edge b₁ c₂ := SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ_ePb))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl).symm,
        Category.assoc, hσePb₂, ePb₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) le_rfl).symm,
        Category.assoc, hσePb₀, α₁.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  obtain ⟨H₁, hH₁₀, hH₁₁, hH₁₃, hH₁Base⟩ := exists_innerFill_three_two p
    σ_ePb Q_L T₁ (stdSimplex.σ (0 : Fin 3) ≫ (Q_L ≫ p))
    (hσePb₀.trans hQL₀.symm) (hσePb₂.trans hT₁₀.symm) (hQL₂.trans hT₁₁.symm)
    (by
      rw [hσePbBase, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ.{u + 3} (1 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp])
    (by
      rw [hT₁Base, ← Category.assoc (stdSimplex.δ 3),
        show stdSimplex.δ.{u + 3} (3 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
            stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 2) (j := 0) (by decide),
        Category.assoc, ← Category.assoc (stdSimplex.δ 2), hQL₂])
  let T₁' : (Δ[2] : SSet.{u + 3}) ⟶ E := stdSimplex.δ (2 : Fin 4) ≫ H₁
  have hk₁Symm : SSet.yonedaEquiv.symm k₁.edge = stdSimplex.δ (1 : Fin 3) ≫ σ_ePb :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hCartk₁ : IsCartesianHom p (SSet.HomotopyCategory.homMk k₁) := by
    have hCompk₁ : SSet.HomotopyCategory.homMk ePb₁ ≫ SSet.HomotopyCategory.homMk α₁ =
        SSet.HomotopyCategory.homMk k₁ :=
      SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ_ePb)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσePb₂, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσePb₀, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl))
    rw [← hCompk₁]
    exact (isCartesianHom_of_isIso (p := p) hIsoα₁).comp_iff.2
      ((isCartesianHom_homMk_iff (p := p) ePb₁).2 hCart₁)
  refine ⟨k₁, T₁', hCartk₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk₁Symm, Category.assoc, hσePbBase, ← Category.assoc, hQL₁]
  · dsimp only [T₁']
    rw [← Category.assoc,
      show stdSimplex.δ.{u + 3} (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
          stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) from
        (CosimplicialObject.δ_comp_δ stdSimplex (i := 2) (j := 2) le_rfl).symm,
      Category.assoc, hH₁₃, hT₁₂]
  · dsimp only [T₁']
    rw [hk₁Symm, ← Category.assoc,
      show stdSimplex.δ.{u + 3} (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
          stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) from
        CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide),
      Category.assoc, hH₁₀]
  · dsimp only [T₁']
    rw [← Category.assoc,
      show stdSimplex.δ.{u + 3} (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
          stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) from
        CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl,
      Category.assoc, hH₁₁, hQL₁]
  · dsimp only [T₁']
    rw [Category.assoc, hH₁Base, ← Category.assoc (stdSimplex.δ 2),
      show stdSimplex.δ.{u + 3} (2 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) =
          stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      Category.assoc, ← Category.assoc (stdSimplex.δ 1), hQL₁]

/-- Helper 2b: Given `Q_R = (α₀, e₂, d)` and `T₂ = (φ₂, ePb₂, e₂)` over `σ₀(e₂ ≫ p)`, build
`ψ` (`homMk ψ = homMk α₀ ≫ homMk φ₂`) and `T₂' = (ψ, ePb₂, d)` over `Q_R ≫ p`. -/
private theorem exists_right_comparison_simplex {E S : SSet.{u + 3}} [E.Quasicategory]
    (p : E ⟶ S) [InnerFibration p]
    {a₁ a₂ b₂ c₂ : E _⦋0⦌}
    (α₀ : E.Edge a₁ a₂) (e₂ : E.Edge a₂ c₂) (dEdge : E.Edge a₁ c₂)
    (ePb₂ : E.Edge b₂ c₂) (φ₂ : E.Edge a₂ b₂)
    (Q_R T₂ : (Δ[2] : SSet.{u + 3}) ⟶ E)
    (hQR₂ : stdSimplex.δ (2 : Fin 3) ≫ Q_R = SSet.yonedaEquiv.symm α₀.edge)
    (hQR₀ : stdSimplex.δ (0 : Fin 3) ≫ Q_R = SSet.yonedaEquiv.symm e₂.edge)
    (hQR₁ : stdSimplex.δ (1 : Fin 3) ≫ Q_R = SSet.yonedaEquiv.symm dEdge.edge)
    (hT₂₂ : stdSimplex.δ (2 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm φ₂.edge)
    (hT₂₀ : stdSimplex.δ (0 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm ePb₂.edge)
    (hT₂₁ : stdSimplex.δ (1 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm e₂.edge)
    (hT₂Base : T₂ ≫ p = stdSimplex.σ (0 : Fin 2) ≫ (SSet.yonedaEquiv.symm e₂.edge ≫ p)) :
    ∃ (ψ : E.Edge a₁ b₂) (T₂' : (Δ[2] : SSet.{u + 3}) ⟶ E),
      SSet.HomotopyCategory.homMk α₀ ≫ SSet.HomotopyCategory.homMk φ₂ =
        SSet.HomotopyCategory.homMk ψ ∧
      stdSimplex.δ (2 : Fin 3) ≫ T₂' = SSet.yonedaEquiv.symm ψ.edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ T₂' = SSet.yonedaEquiv.symm ePb₂.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ T₂' = SSet.yonedaEquiv.symm dEdge.edge ∧
      T₂' ≫ p = Q_R ≫ p := by
  have hφ₂Base : SSet.yonedaEquiv.symm φ₂.edge ≫ p =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm α₀.edge ≫ p) := by
    rw [← hT₂₂, Category.assoc, hT₂Base, ← Category.assoc (stdSimplex.δ 2),
      ← Category.assoc (stdSimplex.δ 0),
      show stdSimplex.δ.{u + 3} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) from
        CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 1) (j := 0) (by decide),
      show stdSimplex.δ.{u + 3} (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) from
        CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) le_rfl,
      Category.assoc, Category.assoc, ← Category.assoc (stdSimplex.δ 1),
      ← Category.assoc (stdSimplex.δ 0), e₂.δ_one_yonedaEquiv_symm, α₀.δ_zero_yonedaEquiv_symm]
  obtain ⟨σ_top, hσtop₂, hσtop₀, hσtopBase⟩ := exists_innerFill_two p
    (SSet.yonedaEquiv.symm α₀.edge) (SSet.yonedaEquiv.symm φ₂.edge)
    (stdSimplex.σ (1 : Fin 2) ≫ (SSet.yonedaEquiv.symm α₀.edge ≫ p))
    (by rw [α₀.δ_zero_yonedaEquiv_symm, φ₂.δ_one_yonedaEquiv_symm])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ.{u + 3} (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp])
    hφ₂Base
  let ψ : E.Edge a₁ b₂ := SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ_top))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl).symm,
        Category.assoc, hσtop₂, α₀.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) le_rfl).symm,
        Category.assoc, hσtop₀, φ₂.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hψSymm : SSet.yonedaEquiv.symm ψ.edge = stdSimplex.δ (1 : Fin 3) ≫ σ_top :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hψComp : SSet.HomotopyCategory.homMk α₀ ≫ SSet.HomotopyCategory.homMk φ₂ =
      SSet.HomotopyCategory.homMk ψ :=
    SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv σ_top)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσtop₂, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσtop₀, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl))
  obtain ⟨H₂, hH₂₀, hH₂₂, hH₂₃, hH₂Base⟩ := exists_innerFill_three_one p
    T₂ Q_R σ_top (stdSimplex.σ (1 : Fin 3) ≫ (Q_R ≫ p))
    (hT₂₁.trans hQR₀.symm) (hT₂₂.trans hσtop₀.symm) (hQR₂.trans hσtop₂.symm)
    (by
      rw [hT₂Base, ← Category.assoc (stdSimplex.δ 0),
        show stdSimplex.δ.{u + 3} (0 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) =
            stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := 0) (j := 0) le_rfl,
        Category.assoc, ← Category.assoc (stdSimplex.δ 0), hQR₀])
    (by
      rw [← Category.assoc,
        show stdSimplex.δ.{u + 3} (2 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_succ' stdSimplex rfl, Category.id_comp])
    (by
      rw [hσtopBase, ← Category.assoc (stdSimplex.δ 3),
        show stdSimplex.δ.{u + 3} (3 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) =
            stdSimplex.σ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := 2) (j := 1) (by decide),
        Category.assoc, ← Category.assoc (stdSimplex.δ 2), hQR₂])
  let T₂' : (Δ[2] : SSet.{u + 3}) ⟶ E := stdSimplex.δ (1 : Fin 4) ≫ H₂
  refine ⟨ψ, T₂', hψComp, ?_, ?_, ?_, ?_⟩
  · dsimp only [T₂']
    rw [hψSymm, ← Category.assoc,
      show stdSimplex.δ.{u + 3} (2 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
          stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) from
        (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 2) (by decide)).symm,
      Category.assoc, hH₂₃]
  · dsimp only [T₂']
    rw [← Category.assoc,
      show stdSimplex.δ.{u + 3} (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
          stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) from
        (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) le_rfl).symm,
      Category.assoc, hH₂₀, hT₂₀]
  · dsimp only [T₂']
    rw [← Category.assoc,
      show stdSimplex.δ.{u + 3} (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) =
          stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) from
        (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl).symm,
      Category.assoc, hH₂₂, hQR₁]
  · dsimp only [T₂']
    rw [Category.assoc, hH₂Base, ← Category.assoc,
      show stdSimplex.δ.{u + 3} (1 : Fin 4) ≫ stdSimplex.σ (1 : Fin 3) = 𝟙 _ from
        CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp]

/-- Helper 2c: Combine `exists_left_comparison_simplex`, `exists_right_comparison_simplex`,
`IsCartesianEdge.exists_triangle`, and `homMk_comp_eq_of_isCartesianEdge_horn33`. -/
private theorem exists_iso_comparison_of_horizSquare {C : SSet.{u + 3}} [C.Quasicategory]
    (s₁ s₂ : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ C)
    (Q_h : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 3})).obj C)
    (α₀ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₁))
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₂)))
    (α₁ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₁))
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₂)))
    (hQh_left : SSet.ι₀ ≫ Q_h = SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge)
    (hQh_right : SSet.ι₁ ≫ Q_h = SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge)
    (hQh_top : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q_h =
      SSet.yonedaEquiv.symm α₀.edge)
    (hQh_bot : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (Δ[1] : SSet.{u + 3})) ≫ Q_h =
      SSet.yonedaEquiv.symm α₁.edge)
    (hIsoα₁ : IsIso (SSet.HomotopyCategory.homMk α₁))
    (hIsoα₀1 : IsIso (SSet.HomotopyCategory.homMk (α₀.map (arrowEndpoint C 1))))
    {vB₁ vB₂ : ((ihom (Δ[1] : SSet.{u + 3})).obj C) _⦋0⦌}
    (ePb₁ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge vB₁
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₁)))
    (ePb₂ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge vB₂
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₂)))
    (hPb₁ : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ePb₁.edge)))
    (hPb₂ : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ePb₂.edge)))
    (φ₁ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₁)) vB₁)
    (φ₂ : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₂)) vB₂)
    (T₁ T₂ : (Δ[2] : SSet.{u + 3}) ⟶ (ihom (Δ[1] : SSet.{u + 3})).obj C)
    (hT₁₂ : stdSimplex.δ (2 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm φ₁.edge)
    (hT₁₀ : stdSimplex.δ (0 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm ePb₁.edge)
    (hT₁₁ : stdSimplex.δ (1 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge)
    (hT₁Base : T₁ ≫ arrowEndpoint C 1 =
      stdSimplex.σ (0 : Fin 2) ≫
        (SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge ≫ arrowEndpoint C 1))
    (hT₂₂ : stdSimplex.δ (2 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm φ₂.edge)
    (hT₂₀ : stdSimplex.δ (0 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm ePb₂.edge)
    (hT₂₁ : stdSimplex.δ (1 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge)
    (hT₂Base : T₂ ≫ arrowEndpoint C 1 =
      stdSimplex.σ (0 : Fin 2) ≫
        (SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge ≫ arrowEndpoint C 1)) :
    ∃ β : ((ihom (Δ[1] : SSet.{u + 3})).obj C).Edge vB₁ vB₂,
      IsIso (SSet.HomotopyCategory.homMk β) ∧
      SSet.HomotopyCategory.homMk φ₁ ≫ SSet.HomotopyCategory.homMk β =
        SSet.HomotopyCategory.homMk α₀ ≫ SSet.HomotopyCategory.homMk φ₂ := by
  let Arr := (ihom (Δ[1] : SSet.{u + 3})).obj C
  let p := arrowEndpoint C 1
  have : Arr.Quasicategory := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 3}) C
  have : InnerFibration p := arrowTarget_innerFibration
  let Q_L : (Δ[2] : SSet.{u + 3}) ⟶ Arr := lowerSquareTriangle ≫ Q_h
  let Q_R : (Δ[2] : SSet.{u + 3}) ⟶ Arr := upperSquareTriangle ≫ Q_h
  have hQL₂ : stdSimplex.δ (2 : Fin 3) ≫ Q_L = SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge := by
    dsimp only [Q_L]; rw [← Category.assoc, δ2_lowerSquareTriangle, hQh_left]
  have hQL₀ : stdSimplex.δ (0 : Fin 3) ≫ Q_L = SSet.yonedaEquiv.symm α₁.edge := by
    dsimp only [Q_L]; rw [← Category.assoc, δ0_lowerSquareTriangle, hQh_bot]
  have hQR₂ : stdSimplex.δ (2 : Fin 3) ≫ Q_R = SSet.yonedaEquiv.symm α₀.edge := by
    dsimp only [Q_R]; rw [← Category.assoc, δ2_upperSquareTriangle, hQh_top]
  have hQR₀ : stdSimplex.δ (0 : Fin 3) ≫ Q_R = SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge := by
    dsimp only [Q_R]; rw [← Category.assoc, δ0_upperSquareTriangle, hQh_right]
  have hDiag : stdSimplex.δ (1 : Fin 3) ≫ Q_L = stdSimplex.δ (1 : Fin 3) ≫ Q_R := by
    dsimp only [Q_L, Q_R]; rw [← Category.assoc, ← Category.assoc, δ1_lower_eq_upper]
  let dEdge : Arr.Edge _ _ := SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ Q_L))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl).symm,
        Category.assoc, hQL₂, (squareHorizEdge s₁).δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          (CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 0) le_rfl).symm,
        Category.assoc, hQL₀, α₁.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hCart₁ : IsCartesianEdge p (SSet.yonedaEquiv.symm ePb₁.edge) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 hPb₁
  have hCart₂ : IsCartesianEdge p (SSet.yonedaEquiv.symm ePb₂.edge) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 hPb₂
  obtain ⟨k₁, T₁', hCartk₁, hk₁Base, hT₁'₂, hT₁'₀, hT₁'₁, hT₁'Base⟩ :=
    exists_left_comparison_simplex p (squareHorizEdge s₁) α₁ dEdge ePb₁ φ₁ Q_L T₁
      hQL₂ hQL₀ (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm hT₁₂ hT₁₀ hT₁₁ hT₁Base hCart₁ hIsoα₁
  obtain ⟨ψ, T₂', hψComp, hT₂'₂, hT₂'₀, hT₂'₁, hT₂'Base⟩ :=
    exists_right_comparison_simplex p α₀ (squareHorizEdge s₂) dEdge ePb₂ φ₂ Q_R T₂
      hQR₂ hQR₀ (hDiag.symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm)
      hT₂₂ hT₂₀ hT₂₁ hT₂Base
  obtain ⟨α, hα₀, hα₁, hαBase⟩ := hCart₂.exists_triangle
    (SSet.yonedaEquiv.symm k₁.edge)
    (by rw [k₁.δ_zero_yonedaEquiv_symm, ePb₂.δ_zero_yonedaEquiv_symm])
    (Q_R ≫ p)
    (by
      rw [← Category.assoc, hQR₀, ← hT₂₀, Category.assoc, hT₂Base, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ from
          CosimplicialObject.δ_comp_σ_self' stdSimplex rfl, Category.id_comp])
    (by
      rw [hk₁Base, ← Category.assoc, ← hDiag]
      exact congrArg (· ≫ p) (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm)
  let β : Arr.Edge vB₁ vB₂ := SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ α))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
          CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) le_rfl,
        Category.assoc, hα₁, k₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ.{u + 3} (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
          CosimplicialObject.δ_comp_δ stdSimplex (i := 0) (j := 1) (by decide),
        Category.assoc, hα₀, ePb₂.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hβSymm : SSet.yonedaEquiv.symm β.edge = stdSimplex.δ (2 : Fin 3) ≫ α :=
    Equiv.symm_apply_apply SSet.yonedaEquiv _
  have hβCart : IsCartesianHom p (SSet.HomotopyCategory.homMk β) := by
    have hCompα : SSet.HomotopyCategory.homMk β ≫ SSet.HomotopyCategory.homMk ePb₂ =
        SSet.HomotopyCategory.homMk k₁ :=
      SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv α)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hα₀, Equiv.apply_symm_apply])
        (by rw [← stdSimplex.yonedaEquiv_δ_comp, hα₁, Equiv.apply_symm_apply]))
    rw [← hCompα] at hCartk₁
    exact ((isCartesianHom_homMk_iff (p := p) ePb₂).2 hCart₂).comp_iff.1 hCartk₁
  have hβBase : (β.map p).edge = (α₀.map p).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      SSet.Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hβSymm, Category.assoc, hαBase,
      ← Category.assoc, hQR₂]
  have hIsoβ : IsIso (SSet.HomotopyCategory.homMk β) :=
    hβCart.isIso (by
      rw [SSet.mapHomotopyCategory_map_homMk]
      exact isIso_homMk_of_edge_eq _ _ hβBase.symm hIsoα₀1)
  have hPhiSq : SSet.HomotopyCategory.homMk φ₁ ≫ SSet.HomotopyCategory.homMk β =
      SSet.HomotopyCategory.homMk α₀ ≫ SSet.HomotopyCategory.homMk φ₂ := by
    rw [hψComp]
    exact homMk_comp_eq_of_isCartesianEdge_horn33 p hCart₂ α T₂' T₁'
      (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm hα₀ hα₁
      hT₂'₂ hT₂'₀ hT₂'₁ hT₁'₂ hT₁'₀ hT₁'₁ (hαBase.trans hT₂'Base.symm) hT₁'Base
  exact ⟨β, hIsoβ, hPhiSq⟩

/-- **Invariance of `π₀`-bijectivity of the pullback comparison under square equivalence.**
Let `s₁, s₂ : Δ[1] ⊗ Δ[1] ⟶ spaces.{u + 2}` be squares whose vertical edges in
`Ho(Fun(Δ[1], spaces.{u + 2}))` are conjugated by isomorphisms `α_top` and `α_bot`.
For any strict pullback comparison 2-simplices `T₁, T₂ : Δ[2] ⟶ Fun(Δ[1], spaces.{u + 2})` of
`s₁` and `s₂` over the degenerate bottom 2-simplices, their comparison edges `δ₂ T₁` and `δ₂ T₂`
induce bijections on `spacesπ₀` at `arrowEndpoint 0` simultaneously. -/
theorem bijective_spacesπ₀_pullbackComparison_of_equiv_squares
    (s₁ s₂ : (Δ[1] : SSet.{u + 3}) ⊗ Δ[1] ⟶ spaces.{u + 2})
    (α_top : SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2})
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ s₁)) ≅
      SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2})
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₀ ≫ s₂)))
    (α_bot : SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2})
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ s₁)) ≅
      SSet.HomotopyCategory.mk (X := (ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2})
        (SSet.functionSpaceVertexEquiv _ _ (SSet.ι₁ ≫ s₂)))
    (hConj : SSet.HomotopyCategory.homMk (squareVertEdge s₁) =
      α_top.hom ≫ SSet.HomotopyCategory.homMk (squareVertEdge s₂) ≫ α_bot.inv)
    {vB₁ vB₂ : ((ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2}) _⦋0⦌}
    (ePb₁ : ((ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2}).Edge vB₁
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₁)))
    (ePb₂ : ((ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2}).Edge vB₂
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 3}) ≫ s₂)))
    (hPb₁ : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ePb₁.edge)))
    (hPb₂ : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm ePb₂.edge)))
    (φ₁ : ((ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2}).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₁)) vB₁)
    (φ₂ : ((ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2}).Edge
      (SSet.functionSpaceVertexEquiv _ _ (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 3}) ≫ s₂)) vB₂)
    (T₁ T₂ : (Δ[2] : SSet.{u + 3}) ⟶ (ihom (Δ[1] : SSet.{u + 3})).obj spaces.{u + 2})
    (hT₁₂ : stdSimplex.δ (2 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm φ₁.edge)
    (hT₁₀ : stdSimplex.δ (0 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm ePb₁.edge)
    (hT₁₁ : stdSimplex.δ (1 : Fin 3) ≫ T₁ = SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge)
    (hT₁Base : T₁ ≫ arrowEndpoint spaces.{u + 2} 1 =
      stdSimplex.σ (0 : Fin 2) ≫
        (SSet.yonedaEquiv.symm (squareHorizEdge s₁).edge ≫ arrowEndpoint spaces.{u + 2} 1))
    (hT₂₂ : stdSimplex.δ (2 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm φ₂.edge)
    (hT₂₀ : stdSimplex.δ (0 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm ePb₂.edge)
    (hT₂₁ : stdSimplex.δ (1 : Fin 3) ≫ T₂ = SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge)
    (hT₂Base : T₂ ≫ arrowEndpoint spaces.{u + 2} 1 =
      stdSimplex.σ (0 : Fin 2) ≫
        (SSet.yonedaEquiv.symm (squareHorizEdge s₂).edge ≫ arrowEndpoint spaces.{u + 2} 1)) :
    Function.Bijective (spacesπ₀.map
      ((SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 2} 0)).map
        (SSet.HomotopyCategory.homMk φ₁))) ↔
    Function.Bijective (spacesπ₀.map
      ((SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 2} 0)).map
        (SSet.HomotopyCategory.homMk φ₂))) := by
  obtain ⟨Q_h, α₀, α₁, hQh_left, hQh_right, hQh_top, hQh_bot, hIsoα₀, hIsoα₁, hIsoα₀1⟩ :=
    exists_horizSquare_of_vertConj s₁ s₂ α_top α_bot hConj
  obtain ⟨β, hIsoβ, hPhiSq⟩ :=
    exists_iso_comparison_of_horizSquare s₁ s₂ Q_h α₀ α₁ hQh_left hQh_right hQh_top hQh_bot
      hIsoα₁ hIsoα₀1 ePb₁ ePb₂ hPb₁ hPb₂ φ₁ φ₂ T₁ T₂ hT₁₂ hT₁₀ hT₁₁ hT₁Base hT₂₂ hT₂₀ hT₂₁ hT₂Base
  let p0 := SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 2} 0)
  have hPi0Sq : spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk φ₁)) ≫
        spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk β)) =
      spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk α₀)) ≫
        spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk φ₂)) := by
    rw [← Functor.map_comp, ← p0.map_comp, ← Functor.map_comp, ← p0.map_comp, hPhiSq]
  have hBijα₀ : Function.Bijective (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk α₀))) :=
    (CategoryTheory.isIso_iff_bijective _).1 inferInstance
  have hBijβ : Function.Bijective (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk β))) :=
    (CategoryTheory.isIso_iff_bijective _).1 inferInstance
  have hCompEq : (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk β))) ∘
        (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk φ₁))) =
      (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk φ₂))) ∘
        (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk α₀))) := by
    funext x
    exact ConcreteCategory.congr_hom hPi0Sq x
  constructor
  · intro h1
    have hCompBij : Function.Bijective
        ((spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk φ₂))) ∘
          (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk α₀)))) :=
      hCompEq ▸ hBijβ.comp h1
    exact (Function.Bijective.of_comp_iff _ hBijα₀).1 hCompBij
  · intro h2
    have hCompBij : Function.Bijective
        ((spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk β))) ∘
          (spacesπ₀.map (p0.map (SSet.HomotopyCategory.homMk φ₁)))) :=
      hCompEq.symm ▸ h2.comp hBijα₀
    exact (Function.Bijective.of_comp_iff' hBijβ _).1 hCompBij

end

end HigherToposTheory.EtaleRepresentableUniversal
