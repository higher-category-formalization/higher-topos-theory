module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.PullbackSquaresOfColimits
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.YonedaPullbackDetection
import HigherToposTheory.Chapter6.ZeroTopoiLocales

/-!
# Colimit ascent and slice reduction for HTT Remark 6.3.5.26

This submodule provides Step 3 of the proof of
[HTT Remark 6.3.5.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(following `@Yonoha`'s blueprint on Hub `#3650`:
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8019730806>):

1. `isPullbackSquare_inducedLTopSquare_of_representable_baseChange`: reduces
   `IsPullbackSquare (inducedLTopSquare f α)` in `largeSheaves Q` to verifying representable
   base-change pullbacks along the `Ind_κ` density cone of `G_P` in `largeSheaves P = Ind_κ(P)`
   (using `largeSheaves_eq_indObjects`, `IsInfinityTopos.exists_isColimitDiagram_pullback`,
   `exists_fixedTargetArrowFiber_cone`, and `isCartesianEdge_apex_of_isColimitDiagram`).
2. `isUniversalLTopSheafMorphism_of_areHomotopic` and
   `isUniversalLTopSheafMorphism_of_isRepresentableByEtaleMorphism_of_slice`: reduce universality of
   any étale-representable morphism `α : Δ[1] ⟶ lTopSheaves.{u}` to slice geometric morphisms
   `π_slice : X_{/U} ⟶ X` via `exists_etale_slice_triangle` and HTT Remark 6.3.5.23.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev iv (i : Fin 2) : (Δ[1] : SSet.{u + 2}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem rightConeLeg_δ_one {K : SSet.{u + 2}} (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
      SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{u + 2}) := by
  dsimp only [rightConeLeg]
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  rw [h1, simplicialJoinInl_naturality]

private theorem rightConeLeg_δ_zero {K : SSet.{u + 2}} (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg k = simplicialJoinInr K (Δ[0] : SSet.{u + 2}) := by
  dsimp only [rightConeLeg]
  rw [← Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
  rw [h0, simplicialJoinInr_naturality, Category.id_comp]

private theorem arrowVertex_uncurry {X : SSet.{u + 2}} (f : (Δ[1] : SSet.{u + 2}) ⟶ X) :
    uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) X f)) =
      fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ f := by
  have h : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) X f) =
      curry (fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ f) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h, uncurry_curry]

/-- In a quasicategory `C`, any square `S : Δ[1] ⊗ Δ[1] ⟶ C` whose bottom side (`lift (const 1) id ≫ S`)
is constant at a vertex `c` yields a factorization `homMk eLeft = homMk eTop ≫ homMk eRight` in `Ho(C)`. -/
private theorem homMk_square_const_bottom {C : SSet.{u + 2}} [C.Quasicategory]
    (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C)
    {a b c : C _⦋0⦌}
    (eLeft : C.Edge a c) (eTop : C.Edge a b) (eRight : C.Edge b c)
    (hLeft : eLeft.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 0)) ≫ S))
    (hTop : eTop.edge = SSet.yonedaEquiv (lift (SSet.const (iv 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ S))
    (hRight : eRight.edge = SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 1)) ≫ S))
    (hBot : lift (SSet.const (iv 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ S = SSet.const c) :
    SSet.HomotopyCategory.homMk eLeft =
      SSet.HomotopyCategory.homMk eTop ≫ SSet.HomotopyCategory.homMk eRight := by
  have hsq := homMk_comp_eq_of_square (s := S) (xa := eLeft) (xb := eTop)
    (ac := SSet.Edge.id c) (bc := eRight)
    (by rw [hLeft, Equiv.symm_apply_apply])
    (by rw [hTop, Equiv.symm_apply_apply])
    (by
      rw [hBot]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change C.map (SimplexCategory.σ (0 : Fin 1)).op c =
        C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c
      have hσ : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
        ext i; fin_cases i <;> rfl
      rw [hσ])
    (by rw [hRight, Equiv.symm_apply_apply])
  rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hsq
  exact hsq

private theorem homMk_square_const_bottom_exists {C : SSet.{u + 2}} [C.Quasicategory]
    (S : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C)
    (eLeftMap eTopMap sqEdge : (Δ[1] : SSet.{u + 2}) ⟶ C) (z₀ : C _⦋0⦌)
    (hSk_left : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 0)) ≫ S = eLeftMap)
    (hSk_right : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 1)) ≫ S = sqEdge)
    (hSk_top : lift (SSet.const (iv 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ S = eTopMap)
    (hSk_bot : lift (SSet.const (iv 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ S = SSet.const z₀) :
    ∃ (a b c : C _⦋0⦌) (eTop : C.Edge a b) (eRight : C.Edge b c) (eQ : C.Edge a c),
      eTop.edge = SSet.yonedaEquiv eTopMap ∧
      eRight.edge = SSet.yonedaEquiv sqEdge ∧
      eQ.edge = SSet.yonedaEquiv eLeftMap ∧
      SSet.HomotopyCategory.homMk eQ =
        SSet.HomotopyCategory.homMk eTop ≫ SSet.HomotopyCategory.homMk eRight := by
  let eTop : C.Edge (C.δ 1 (SSet.yonedaEquiv eTopMap)) (C.δ 0 (SSet.yonedaEquiv eTopMap)) :=
    SSet.Edge.mk' (SSet.yonedaEquiv eTopMap)
  have hMid : C.δ 1 (SSet.yonedaEquiv sqEdge) = C.δ 0 (SSet.yonedaEquiv eTopMap) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← hSk_right, ← hSk_top, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun u : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ↦
      SSet.yonedaEquiv (u ≫ S)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const]
      exact stdSimplex.δ_one_eq_const
    · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id]
      exact stdSimplex.δ_zero_eq_const.symm
  have hSrcEq : C.δ 1 (SSet.yonedaEquiv eLeftMap) = C.δ 1 (SSet.yonedaEquiv eTopMap) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← hSk_left, ← hSk_top, ← Category.assoc, ← Category.assoc]
    refine congrArg (fun u : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ↦
      SSet.yonedaEquiv (u ≫ S)) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const]
      exact stdSimplex.δ_one_eq_const
    · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id]
      exact stdSimplex.δ_one_eq_const.symm
  have hTgtEq : C.δ 0 (SSet.yonedaEquiv eLeftMap) = z₀ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hSk_left, ← Category.assoc]
    have hpt : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (iv 0)) =
        stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const (iv 1)) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const]
        exact stdSimplex.δ_zero_eq_const
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id]
        exact stdSimplex.δ_one_eq_const.symm
    rw [hpt, Category.assoc, hSk_bot, SSet.comp_const, SSet.yonedaEquiv_const]
  have hRightTgt : C.δ 0 (SSet.yonedaEquiv sqEdge) = z₀ := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hSk_right, ← Category.assoc]
    have hpt : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const (iv 1)) =
        stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const (iv 1)) (𝟙 Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, lift_fst, SSet.comp_const]
        exact stdSimplex.δ_zero_eq_const
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.assoc, lift_snd, Category.comp_id]
        exact stdSimplex.δ_zero_eq_const.symm
    rw [hpt, Category.assoc, hSk_bot, SSet.comp_const, SSet.yonedaEquiv_const]
  let eRight : C.Edge (C.δ 0 (SSet.yonedaEquiv eTopMap)) z₀ :=
    SSet.Edge.mk (SSet.yonedaEquiv sqEdge) hMid hRightTgt
  let eQ : C.Edge (C.δ 1 (SSet.yonedaEquiv eTopMap)) z₀ :=
    SSet.Edge.mk (SSet.yonedaEquiv eLeftMap) hSrcEq hTgtEq
  exact ⟨_, _, _, eTop, eRight, eQ, rfl, rfl, rfl,
    homMk_square_const_bottom S eQ eTop eRight
      (congrArg SSet.yonedaEquiv hSk_left.symm)
      (congrArg SSet.yonedaEquiv hSk_top.symm)
      (congrArg SSet.yonedaEquiv hSk_right.symm) hSk_bot⟩

/-- Over a cone leg `rightConeLeg k : Δ[1] ⟶ K ⋆ Δ[0]`, evaluating a map
`F_Q : (K ⋆ Δ[0]) ⟶ Fun(Δ¹, C)` whose target endpoint is constant at `z` yields the factorization
`homMk eLeft = homMk eTop ≫ homMk eRight` in `Ho(C)`. -/
private theorem rightConeLeg_square_factor {K C : SSet.{u + 2}} [C.Quasicategory]
    (F_Q : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C)
    (q : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ C)
    (z : (Δ[0] : SSet.{u + 2}) ⟶ C)
    (sqEdge : (Δ[1] : SSet.{u + 2}) ⟶ C)
    (hFQ_src : lift (SSet.const (iv 0)) (𝟙 (simplicialJoin K (Δ[0] : SSet.{u + 2}))) ≫
      uncurry F_Q = q)
    (hFQ_tgt : lift (SSet.const (iv 1)) (𝟙 (simplicialJoin K (Δ[0] : SSet.{u + 2}))) ≫
      uncurry F_Q = stdSimplex.isTerminalObj₀.from (simplicialJoin K (Δ[0] : SSet.{u + 2})) ≫ z)
    (hFQ_apex : simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ F_Q =
      curry (fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ sqEdge))
    (k : K _⦋0⦌) :
    let eLeftMap : (Δ[1] : SSet.{u + 2}) ⟶ C :=
      lift (𝟙 (Δ[1] : SSet.{u + 2}))
        (SSet.const ((simplicialJoinInl K (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌) k)) ≫ uncurry F_Q
    let eTopMap : (Δ[1] : SSet.{u + 2}) ⟶ C := rightConeLeg k ≫ q
    ∃ (a b c : C _⦋0⦌) (eTop : C.Edge a b) (eRight : C.Edge b c) (eQ : C.Edge a c),
      eTop.edge = SSet.yonedaEquiv eTopMap ∧
      eRight.edge = SSet.yonedaEquiv sqEdge ∧
      eQ.edge = SSet.yonedaEquiv eLeftMap ∧
      SSet.HomotopyCategory.homMk eQ =
        SSet.HomotopyCategory.homMk eTop ≫ SSet.HomotopyCategory.homMk eRight := by
  intro eLeftMap eTopMap
  let Y := simplicialJoin K (Δ[0] : SSet.{u + 2})
  let S_k : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ C :=
    ((Δ[1] : SSet.{u + 2}) ◁ rightConeLeg k) ≫ uncurry F_Q
  have hConst0 : (SSet.const (iv 0) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hConst1 : (SSet.const (iv 1) : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hSk_left : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 0)) ≫ S_k = eLeftMap := by
    dsimp only [S_k, eLeftMap]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, hConst0, Category.assoc,
        rightConeLeg_δ_one, SSet.const_comp, SSet.comp_const]
  have hSk_right : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 1)) ≫ S_k = sqEdge := by
    dsimp only [S_k]
    rw [← Category.assoc]
    have h1 : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (iv 1)) ≫
        ((Δ[1] : SSet.{u + 2}) ◁ rightConeLeg k) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u + 2}) ◁ simplicialJoinInr K (Δ[0] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerLeft_fst, whiskerLeft_fst, lift_fst, lift_fst]
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerLeft_snd,
          lift_snd_assoc, lift_snd_assoc, hConst1, Category.assoc, rightConeLeg_δ_zero]
    rw [h1, Category.assoc, ← uncurry_natural_left, hFQ_apex, uncurry_curry,
      ← Category.assoc, lift_fst, Category.id_comp]
  have hSk_top : lift (SSet.const (iv 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ S_k = eTopMap := by
    dsimp only [S_k, eTopMap]
    rw [← Category.assoc]
    have h0 : lift (SSet.const (iv 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        ((Δ[1] : SSet.{u + 2}) ◁ rightConeLeg k) =
        rightConeLeg k ≫ lift (SSet.const (iv 0)) (𝟙 Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerLeft_fst, lift_fst, lift_fst, SSet.comp_const]
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
          Category.id_comp, Category.comp_id]
    rw [h0, Category.assoc, hFQ_src]
  have hSk_bot : lift (SSet.const (iv 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ S_k =
      SSet.const (SSet.yonedaEquiv z) := by
    dsimp only [S_k]
    rw [← Category.assoc]
    have h1 : lift (SSet.const (iv 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        ((Δ[1] : SSet.{u + 2}) ◁ rightConeLeg k) =
        rightConeLeg k ≫ lift (SSet.const (iv 1)) (𝟙 Y) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerLeft_fst, lift_fst, lift_fst, SSet.comp_const]
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd,
          Category.id_comp, Category.comp_id]
    rw [h1, Category.assoc, hFQ_tgt, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (rightConeLeg k ≫ stdSimplex.isTerminalObj₀.from Y)
        (stdSimplex.isTerminalObj₀.from Δ[1])]
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply z, SSet.yonedaEquiv_symm_zero]
    exact SSet.comp_const _ _
  exact homMk_square_const_bottom_exists S_k eLeftMap eTopMap sqEdge (SSet.yonedaEquiv z)
    hSk_left hSk_right hSk_top hSk_bot

/-- Lift the `Ind_κ` Yoneda density cone of a vertex `G` in `largeSheaves P` from
`indObjects P Cardinal.univ.{u, u + 1}` along `largeSheaves_eq_indObjects`. -/
private theorem exists_largeSheaves_densityCone
    {P : SSet.{u + 1}} [P.Quasicategory] (hP : IsInfinityTopos.{u, u + 1} P)
    (G : (largeSheaves.{u} P : SSet.{u + 2}) _⦋0⦌) :
    ∃ (K : SSet.{u + 2}) (_ : FunctorToTypes.Small.{u + 1} K)
      (cG : simplicialJoin K (Δ[0] : SSet.{u + 2}) ⟶ (largeSheaves.{u} P : SSet.{u + 2})),
      IsColimitDiagram cG ∧
      simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ cG = SSet.const G ∧
      ∀ k : K _⦋0⦌, ∃ V : P _⦋0⦌,
        ((simplicialJoinInl K (Δ[0] : SSet.{u + 2}) ≫ cG).app (op ⦋0⦌) k).1 = printedYonedaVertex V := by
  let hEq := largeSheaves_eq_indObjects hP.admitsSmallColimits
  let e : (indObjects P Cardinal.univ.{u, u + 1} : SSet.{u + 2}) ≅
      (largeSheaves.{u} P : SSet.{u + 2}) :=
    Subcomplex.eqToIso hEq.symm
  have he_ι : e.hom ≫ (largeSheaves.{u} P).ι = (indObjects P Cardinal.univ.{u, u + 1}).ι := by
    dsimp only [e]; simp
  let G_ind : (indObjects P Cardinal.univ.{u, u + 1} : SSet.{u + 2}) _⦋0⦌ :=
    e.inv.app (op ⦋0⦌) G
  have hG_val : G_ind.1 = G.1 := by
    change ((e.inv ≫ (indObjects P Cardinal.univ.{u, u + 1}).ι).app (op ⦋0⦌) G) = _
    have hi : e.inv ≫ (indObjects P Cardinal.univ.{u, u + 1}).ι = (largeSheaves.{u} P).ι := by
      dsimp only [e]; simp
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) G
  let K := printedYonedaDensityIndex P G_ind.1
  have hKSmall : FunctorToTypes.Small.{u + 1} K :=
    printedYonedaDensityIndex_degreewiseSmall P G_ind.1
  let cInd : simplicialRightCone K ⟶ (indObjects P Cardinal.univ.{u, u + 1} : SSet.{u + 2}) :=
    indYonedaDensityCone P Cardinal.univ.{u, u + 1} isRegular_univ G_ind
  let cG : simplicialRightCone K ⟶ (largeSheaves.{u} P : SSet.{u + 2}) := cInd ≫ e.hom
  have hcG_ι : cG ≫ (largeSheaves.{u} P).ι = printedYonedaDensityCone P G_ind.1 := by
    dsimp only [cG]
    rw [Category.assoc, he_ι]
    exact indYonedaDensityCone_ι P Cardinal.univ.{u, u + 1} isRegular_univ G_ind
  refine ⟨K, hKSmall, cG, ?_, ?_, ?_⟩
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) cInd).2
      (isColimitDiagram_indYonedaDensityCone P Cardinal.univ.{u, u + 1} isRegular_univ G_ind)
  · apply (cancel_mono (largeSheaves.{u} P).ι).1
    rw [Category.assoc, hcG_ι]
    change simplicialRightConePoint.app K ≫ printedYonedaDensityCone P G_ind.1 =
      SSet.const G ≫ (largeSheaves.{u} P).ι
    rw [printedYonedaDensityCone_apex, SSet.const_comp]
    exact congrArg SSet.const hG_val
  · intro k
    let x := (PointwiseKanExtension.linkProjection (printedYonedaEmbedding P)
      (SSet.const G_ind.1 : (Δ[0] : SSet.{u + 2}) ⟶ printedPresheaves P)).app (op ⦋0⦌) k
    refine ⟨x.down, ?_⟩
    have hdiag : (simplicialRightConeDiagram.app K ≫ cG) ≫ (largeSheaves.{u} P).ι =
        PointwiseKanExtension.linkProjection (printedYonedaEmbedding P)
          (SSet.const G_ind.1 : (Δ[0] : SSet.{u + 2}) ⟶ printedPresheaves P) ≫
          printedYonedaEmbedding P := by
      rw [Category.assoc, hcG_ι]
      exact printedYonedaDensityCone_diagram P G_ind.1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hdiag (op ⦋0⦌)) k

private def recurryConeFamily {Y ShQ : SSet.{u + 2}}
    (F_Q : Y ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ((ihom (Δ[1] : SSet.{u + 2})).obj ShQ)) :
    Y ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ShQ :=
  curry (lift (snd (Δ[1] : SSet.{u + 2}) (Y ⊗ Δ[1]) ≫ snd Y Δ[1])
      (lift (fst _ _) (snd _ _ ≫ fst Y Δ[1])) ≫
    uncurry (uncurry F_Q))

private theorem recurryConeFamily_target {Y ShQ : SSet.{u + 2}}
    (F_Q : Y ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ((ihom (Δ[1] : SSet.{u + 2})).obj ShQ))
    (αQ : (Δ[1] : SSet.{u + 2}) ⟶ ShQ)
    (hFQ_tgt : lift (SSet.const (iv 1)) (𝟙 Y) ≫ uncurry F_Q =
      stdSimplex.isTerminalObj₀.from Y ≫
        SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) ShQ αQ)) :
    recurryConeFamily F_Q ≫ arrowEndpoint ShQ 1 = snd Y (Δ[1] : SSet.{u + 2}) ≫ αQ := by
  dsimp only [recurryConeFamily]
  rw [curry_arrowEndpoint, ← Category.assoc]
  have harg : leftCylinderEndpoint 1 (Y ⊗ (Δ[1] : SSet.{u + 2})) ≫
      lift (snd (Δ[1] : SSet.{u + 2}) (Y ⊗ Δ[1]) ≫ snd Y Δ[1])
        (lift (fst _ _) (snd _ _ ≫ fst Y Δ[1])) =
      lift (snd Y (Δ[1] : SSet.{u + 2})) (fst Y (Δ[1] : SSet.{u + 2})) ≫
        ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (iv 1)) (𝟙 Y)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  rw [harg, Category.assoc, ← uncurry_natural_left, hFQ_tgt, uncurry_natural_left,
    arrowVertex_uncurry, ← Category.assoc, ← Category.assoc]
  have hcomp : (lift (snd Y (Δ[1] : SSet.{u + 2})) (fst Y (Δ[1] : SSet.{u + 2})) ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.isTerminalObj₀.from Y)) ≫
      fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) = snd Y (Δ[1] : SSet.{u + 2}) := by
    rw [Category.assoc, whiskerLeft_fst, lift_fst]
  rw [hcomp]

private theorem recurryConeFamily_top_side {Y ShQ : SSet.{u + 2}}
    (F_Q : Y ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ((ihom (Δ[1] : SSet.{u + 2})).obj ShQ))
    (q : Y ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ShQ)
    (hFQ_src : lift (SSet.const (iv 0)) (𝟙 Y) ≫ uncurry F_Q = q) (i : Fin 2) :
    lift (𝟙 Y) (SSet.const (iv i)) ≫ recurryConeFamily F_Q ≫ arrowEndpoint ShQ 0 =
      q ≫ arrowEndpoint ShQ i := by
  dsimp only [recurryConeFamily]
  rw [curry_arrowEndpoint, ← Category.assoc, ← Category.assoc]
  have harg : (lift (𝟙 Y) (SSet.const (iv i)) ≫ leftCylinderEndpoint 0 (Y ⊗ (Δ[1] : SSet.{u + 2}))) ≫
      lift (snd (Δ[1] : SSet.{u + 2}) (Y ⊗ Δ[1]) ≫ snd Y Δ[1])
        (lift (fst _ _) (snd _ _ ≫ fst Y Δ[1])) =
      leftCylinderEndpoint i Y ≫ ((Δ[1] : SSet.{u + 2}) ◁ lift (SSet.const (iv 0)) (𝟙 Y)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, SSet.comp_const]
  rw [harg, Category.assoc, ← uncurry_natural_left, hFQ_src, ← curry_arrowEndpoint i (uncurry q),
    curry_uncurry]

private theorem recurryConeFamily_edge {Y ShQ : SSet.{u + 2}}
    (F_Q : Y ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ((ihom (Δ[1] : SSet.{u + 2})).obj ShQ))
    (y : Y _⦋0⦌) :
    uncurry (IntervalCorrespondence.intervalEdge y ≫ recurryConeFamily F_Q) =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        uncurry (lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const y) ≫ uncurry F_Q) := by
  dsimp only [recurryConeFamily]
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  have harg : ((Δ[1] : SSet.{u + 2}) ◁ IntervalCorrespondence.intervalEdge y) ≫
      lift (snd (Δ[1] : SSet.{u + 2}) (Y ⊗ Δ[1]) ≫ snd Y Δ[1])
        (lift (fst _ _) (snd _ _ ≫ fst Y Δ[1])) =
      (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
        ((Δ[1] : SSet.{u + 2}) ◁ lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const y)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge]
      · simp [IntervalCorrespondence.intervalEdge, SSet.comp_const]
  rw [harg, Category.assoc, ← uncurry_natural_left]

/-- **Colimit ascent for `IsPullbackSquare (inducedLTopSquare f α)` (Step 3).**
If pullbacks of `α_P` along representable maps `j_P(V) ⟶ G_P` are carried to pullbacks of `α_Q`
by `f̂^*` composed with `inducedLTopSquare f α`, then `inducedLTopSquare f α` itself is a pullback
square in `largeSheaves Q`. -/
theorem isPullbackSquare_inducedLTopSquare_of_representable_baseChange
    {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hRepBaseChange :
      let : P.Quasicategory := f.targetTopos.quasicategory
      let : Q.Quasicategory := f.sourceTopos.quasicategory
      let fStar := (largeGeometricMorphism.{u} f).inverseImage
      let αP := α ≫ lTopSheafRestriction.{u} f.targetTopos
      let C := (ihom (Δ[1] : SSet.{u + 2})).obj (largeSheaves.{u} Q : SSet.{u + 2})
      ∀ (V : P _⦋0⦌)
        (eP : (Δ[1] : SSet.{u + 2}) ⟶
          (ihom (Δ[1] : SSet.{u + 2})).obj (largeSheaves.{u} P : SSet.{u + 2})),
        IsPullbackSquare (uncurry eP) →
        stdSimplex.δ (0 : Fin 2) ≫ eP =
          SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv _ _ αP) →
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eP ≫
          arrowEndpoint (largeSheaves.{u} P : SSet.{u + 2}) 1)).1 = printedYonedaVertex V →
        ∀ {a b c : C _⦋0⦌}
          (eTop : C.Edge a b) (eRight : C.Edge b c) (eQ : C.Edge a c),
          eTop.edge = SSet.yonedaEquiv (eP ≫ (ihom (Δ[1] : SSet.{u + 2})).map fStar) →
          eRight.edge = SSet.yonedaEquiv (curry (inducedLTopSquare.{u} f α)) →
          SSet.HomotopyCategory.homMk eQ =
            SSet.HomotopyCategory.homMk eTop ≫ SSet.HomotopyCategory.homMk eRight →
          IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm eQ.edge))) :
    IsPullbackSquare (inducedLTopSquare.{u} f α) := by
  let : P.Quasicategory := f.targetTopos.quasicategory
  let : Q.Quasicategory := f.sourceTopos.quasicategory
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let hShP : IsInfinityTopos.{u + 1, u + 2} ShP := isInfinityTopos_largeSheaves f.targetTopos
  let hShQ : IsInfinityTopos.{u + 1, u + 2} ShQ := isInfinityTopos_largeSheaves f.sourceTopos
  let fStar : ShP ⟶ ShQ := (largeGeometricMorphism.{u} f).inverseImage
  let αP : (Δ[1] : SSet.{u + 2}) ⟶ ShP := α ≫ lTopSheafRestriction.{u} f.targetTopos
  let αQ : (Δ[1] : SSet.{u + 2}) ⟶ ShQ := α ≫ lTopSheafRestriction.{u} f.sourceTopos
  let G_P : ShP _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ αP)
  obtain ⟨K, hKSmall, cG, hcG_colim, hcG_apex, hcG_rep⟩ :=
    exists_largeSheaves_densityCone f.targetTopos G_P
  let : FunctorToTypes.Small.{u + 1} K := hKSmall
  let Y := simplicialJoin K (Δ[0] : SSet.{u + 2})
  let αP_v : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ShP :=
    SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) ShP αP)
  have hαP_tgt : αP_v ≫ arrowEndpoint ShP 1 = simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ cG := by
    rw [hcG_apex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hev : αP_v ≫ arrowEndpoint ShP 1 = stdSimplex.δ (0 : Fin 2) ≫ αP := by
      rw [← curry_uncurry αP_v, curry_arrowEndpoint, arrowVertex_uncurry, ← Category.assoc,
        leftCylinderEndpoint, lift_fst, stdSimplex.δ_zero_eq_const]
    rw [hev]
  -- Pull back `cG` along `αP` in `largeSheaves P` using universal colimits (`IsInfinityTopos`).
  obtain ⟨β, hβ_cart, hβ_tgt, hβ_apex, hβ_src_colim⟩ :=
    hShP.exists_isColimitDiagram_pullback hcG_colim αP_v hαP_tgt
  -- Push forward `β` to `C = Fun(Δ¹, largeSheaves Q)`.
  let C := (ihom (Δ[1] : SSet.{u + 2})).obj ShQ
  let : C.Quasicategory := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 2}) ShQ
  let q : Y ⟶ C := β ≫ (ihom (Δ[1] : SSet.{u + 2})).map fStar
  let z : (Δ[0] : SSet.{u + 2}) ⟶ C :=
    SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 2}) ShQ αQ)
  let sqEdge : (Δ[1] : SSet.{u + 2}) ⟶ C := curry (inducedLTopSquare.{u} f α)
  let b_arrow : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C :=
    curry (fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ sqEdge)
  have hb_tgt : b_arrow ≫ arrowEndpoint C 1 = z := by
    dsimp only [b_arrow]
    rw [curry_arrowEndpoint]
    have h0 : leftCylinderEndpoint 1 (Δ[0] : SSet.{u + 2}) ≫
        fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) = stdSimplex.δ (0 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst, stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, h0]
    apply uncurry_injective
    dsimp only [sqEdge]
    rw [uncurry_natural_left, uncurry_curry, arrowVertex_uncurry]
    have h1 : (Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (0 : Fin 2) =
        fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h1, Category.assoc, inducedLTopSquare_bottom]
  have hb_src : b_arrow ≫ arrowEndpoint C 0 = simplicialRightConePoint.app K ≫ q := by
    change b_arrow ≫ arrowEndpoint C 0 = simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ q
    dsimp only [b_arrow, q]
    rw [curry_arrowEndpoint, ← Category.assoc (simplicialJoinInr K (Δ[0] : SSet.{u + 2})), hβ_apex]
    have h0 : leftCylinderEndpoint 0 (Δ[0] : SSet.{u + 2}) ≫
        fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) = stdSimplex.δ (1 : Fin 2) := by
      rw [leftCylinderEndpoint, lift_fst, stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, h0]
    apply uncurry_injective
    dsimp only [sqEdge]
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right, arrowVertex_uncurry,
      Category.assoc]
    have h1 : (Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ (1 : Fin 2) =
        fst (Δ[1] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2}) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [h1, Category.assoc, inducedLTopSquare_top]
    rfl
  let b : (Δ[0] : SSet.{u + 2}) ⟶ fixedTargetArrowFiber z :=
    pullback.lift b_arrow (𝟙 (Δ[0] : SSet.{u + 2})) (hb_tgt.trans (Category.id_comp z).symm)
  have hb_eq : b ≫ fixedTargetSource z = simplicialRightConePoint.app K ≫ q := by
    dsimp only [fixedTargetSource, b]
    rw [← Category.assoc, pullback.lift_fst, hb_src]
  -- Lift `q` to a cone `Q_cone` in `fixedTargetArrowFiber z` with apex `b`.
  obtain ⟨Q_cone, hQ_apex, hQ_src⟩ := exists_fixedTargetArrowFiber_cone z b q hb_eq
  let F_Q : Y ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj C :=
    Q_cone ≫ pullback.fst (arrowEndpoint C 1) z
  have hFQ_src : lift (SSet.const (iv 0)) (𝟙 Y) ≫ uncurry F_Q = q := by
    change leftCylinderEndpoint 0 Y ≫ uncurry F_Q = q
    rw [← curry_arrowEndpoint 0 (uncurry F_Q), curry_uncurry]
    exact hQ_src
  have hFQ_tgt : lift (SSet.const (iv 1)) (𝟙 Y) ≫ uncurry F_Q =
      stdSimplex.isTerminalObj₀.from Y ≫ z := by
    change leftCylinderEndpoint 1 Y ≫ uncurry F_Q = stdSimplex.isTerminalObj₀.from Y ≫ z
    rw [← curry_arrowEndpoint 1 (uncurry F_Q), curry_uncurry]
    dsimp only [F_Q]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFQ_apex : simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ F_Q = b_arrow := by
    dsimp only [F_Q]
    rw [← Category.assoc, show simplicialJoinInr K (Δ[0] : SSet.{u + 2}) ≫ Q_cone = b from hQ_apex]
    exact pullback.lift_fst _ _ _
  -- Re-curry `F_Q` into `T : Y ⊗ Δ[1] ⟶ Fun(Δ¹, ShQ)` matching `isCartesianEdge_apex_of_isColimitDiagram`.
  let T : Y ⊗ (Δ[1] : SSet.{u + 2}) ⟶ C := recurryConeFamily F_Q
  have hT_target : T ≫ arrowEndpoint ShQ 1 = snd Y (Δ[1] : SSet.{u + 2}) ≫ αQ :=
    recurryConeFamily_target F_Q αQ hFQ_tgt
  have hT_colim₀ : IsColimitDiagram (SSet.ι₀ ≫ T ≫ arrowEndpoint ShQ 0) := by
    change IsColimitDiagram (lift (𝟙 Y) (SSet.const (iv 0)) ≫ T ≫ arrowEndpoint ShQ 0)
    rw [recurryConeFamily_top_side F_Q q hFQ_src 0]
    dsimp only [q]
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc]
    exact (largeGeometricMorphism.{u} f).adjunction.isColimitDiagram_comp _ hβ_src_colim
  have hT_colim₁ : IsColimitDiagram (SSet.ι₁ ≫ T ≫ arrowEndpoint ShQ 0) := by
    change IsColimitDiagram (lift (𝟙 Y) (SSet.const (iv 1)) ≫ T ≫ arrowEndpoint ShQ 0)
    rw [recurryConeFamily_top_side F_Q q hFQ_src 1]
    dsimp only [q]
    rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, hβ_tgt]
    exact (largeGeometricMorphism.{u} f).adjunction.isColimitDiagram_comp _ hcG_colim
  -- Check that the square at every base vertex `k : K _⦋0⦌` is Cartesian via `hRepBaseChange`.
  have hT_base : ∀ k : K _⦋0⦌,
      IsCartesianEdge (arrowEndpoint ShQ 1)
        (IntervalCorrespondence.intervalEdge
          ((simplicialJoinInl K (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌) k) ≫ T) := by
    intro k
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, recurryConeFamily_edge, isPullbackSquare_swap]
    obtain ⟨V, hV⟩ := hcG_rep k
    let eP : (Δ[1] : SSet.{u + 2}) ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj ShP :=
      rightConeLeg k ≫ β
    have heP_pb : IsPullbackSquare (uncurry eP) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare eP).1
        ((isCartesianTransformation_iff_cartesianEdges β).1 hβ_cart (rightConeLeg k))
    have heP_tgt : stdSimplex.δ (0 : Fin 2) ≫ eP = αP_v := by
      dsimp only [eP]
      rw [← Category.assoc, rightConeLeg_δ_zero, hβ_apex]
    have heP_src_rep : (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ eP ≫
        arrowEndpoint ShP 1)).1 = printedYonedaVertex V := by
      dsimp only [eP]
      rw [Category.assoc, hβ_tgt, ← Category.assoc, rightConeLeg_δ_one, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact hV
    -- Factor the square over `rightConeLeg k` in `Ho(C)` and apply `hRepBaseChange`.
    obtain ⟨a, b, c, eTop, eRight, eQ, heTop, heRight, heQ, hFactor⟩ :=
      rightConeLeg_square_factor F_Q q z sqEdge hFQ_src hFQ_tgt hFQ_apex k
    have hpb := hRepBaseChange V eP heP_pb heP_tgt heP_src_rep eTop eRight eQ
      (heTop.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm)) heRight hFactor
    rw [heQ, Equiv.symm_apply_apply] at hpb
    exact hpb
  -- Apply `isCartesianEdge_apex_of_isColimitDiagram` in the `(u + 1)`-∞-topos `ShQ = largeSheaves Q`.
  have hApex := isCartesianEdge_apex_of_isColimitDiagram
    (hShQ.hasSmallUniversalColimits_anyUniverse K)
    (fun d ↦ by
      obtain ⟨c, hc, hcol⟩ := hShQ.admitsSmallColimits d
      exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c, hc⟩,
        by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩)
    T αQ hT_target hT_colim₀ hT_colim₁ hT_base
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, recurryConeFamily_edge,
    isPullbackSquare_swap] at hApex
  have hApexEq : lift (𝟙 (Δ[1] : SSet.{u + 2}))
      (SSet.const (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 2})))) ≫ uncurry F_Q =
      sqEdge := by
    have h1 : lift (𝟙 (Δ[1] : SSet.{u + 2}))
        (SSet.const (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 2})))) =
        lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((Δ[1] : SSet.{u + 2}) ◁ simplicialJoinInr K (Δ[0] : SSet.{u + 2})) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
        conv_rhs => rw [← SSet.yonedaEquiv.symm_apply_apply (simplicialJoinInr K (Δ[0] : SSet.{u + 2})),
          SSet.yonedaEquiv_symm_zero]
        exact (SSet.comp_const _ _).symm
    rw [h1, Category.assoc, ← uncurry_natural_left, hFQ_apex]
    dsimp only [b_arrow]
    rw [uncurry_curry, ← Category.assoc, lift_fst, Category.id_comp]
  rwa [hApexEq, uncurry_curry] at hApex

/-! ### Homotopy invariance and reduction from arbitrary étale morphisms to slices -/

/-- Universality in `Shv̂(LTopᵒᵖ)` is invariant under homotopy in `Fun(Δ¹, lTopSheaves.{u})`. -/
theorem isUniversalLTopSheafMorphism_of_areHomotopic
    {α β : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (h : AreHomotopic α β) (hβ : IsUniversalLTopSheafMorphism.{u} β) :
    IsUniversalLTopSheafMorphism.{u} α := by
  let : (functorSimplicialSet (Δ[1] : SSet.{u + 2}) (lTopSheaves.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨iso⟩ := h
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  let H : SSet.Homotopy α β := functorSimplicialSetEdgeEquiv α β e
  have hIsoE : IsIso (SSet.HomotopyCategory.homMk e) := by rw [he]; infer_instance
  have hsq : IsPullbackSquare H.h := by
    have hCart : IsCartesianEdge (arrowEndpoint (lTopSheaves.{u} : SSet.{u + 2}) 1)
        (curry H.h) := by
      have hIsoCurry : IsIso (SSet.HomotopyCategory.homMk
          (SSet.Edge.mk' (SSet.yonedaEquiv (curry H.h)))) := by
        refine isIso_homMk_of_edge_eq e _ ?_ hIsoE
        dsimp only [H]
        rw [SSet.Edge.mk'_edge]
        have h1 : (functorSimplicialSetEdgeEquiv α β e).h = uncurry (SSet.yonedaEquiv.symm e.edge) :=
          rfl
        rw [h1, curry_uncurry, Equiv.apply_symm_apply]
      have : InnerFibration (arrowEndpoint (lTopSheaves.{u} : SSet.{u + 2}) 1) :=
        arrowTarget_innerFibration
      exact (congrArg (IsCartesianEdge (arrowEndpoint (lTopSheaves.{u} : SSet.{u + 2}) 1))
        (Equiv.symm_apply_apply SSet.yonedaEquiv (curry H.h))).mp
        ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map
          (arrowEndpoint (lTopSheaves.{u} : SSet.{u + 2}) 1)
          (SSet.Edge.mk' (SSet.yonedaEquiv (curry H.h)))).1 hIsoCurry).1
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry] at hCart
    exact hCart
  have h0 : SSet.ι₀ ≫ H.h = α := H.h₀
  have h1 : SSet.ι₁ ≫ H.h = β := H.h₁
  rw [← h0]
  exact isUniversalLTopSheafMorphism_of_pullback hsq (h1.symm ▸ hβ)

/-- If a 2-simplex `σ : Δ[2] ⟶ lTopSheaves.{u}` has an equivalence as its first edge `δ₂ σ` and a
universal morphism as its composite edge `δ₁ σ`, then its second edge `δ₀ σ` is universal. -/
private theorem isUniversalLTopSheafMorphism_of_triangle_equiv_left
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hIso2 : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (h1 : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (1 : Fin 3) ≫ σ)) :
    IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (0 : Fin 3) ≫ σ) := by
  let s := SSet.yonedaEquiv σ
  have hFace (k : Fin 3) :
      SSet.yonedaEquiv (stdSimplex.δ k ≫ σ) = (lTopSheaves.{u} : SSet.{u + 2}).δ k s :=
    SSet.stdSimplex.yonedaEquiv_δ_comp σ k
  have hrel (a : ⦋0⦌ ⟶ ⦋1⦌) (b : ⦋1⦌ ⟶ ⦋2⦌) (c : ⦋0⦌ ⟶ ⦋1⦌) (d : ⦋1⦌ ⟶ ⦋2⦌) (h : a ≫ b = c ≫ d) :
      (lTopSheaves.{u} : SSet.{u + 2}).map a.op ((lTopSheaves.{u} : SSet.{u + 2}).map b.op s) =
        (lTopSheaves.{u} : SSet.{u + 2}).map c.op ((lTopSheaves.{u} : SSet.{u + 2}).map d.op s) := by
    change ((lTopSheaves.{u} : SSet.{u + 2}).map b.op ≫
        (lTopSheaves.{u} : SSet.{u + 2}).map a.op) s =
      ((lTopSheaves.{u} : SSet.{u + 2}).map d.op ≫
        (lTopSheaves.{u} : SSet.{u + 2}).map c.op) s
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  have hf11 := hrel (SimplexCategory.δ 1) (SimplexCategory.δ 1)
    (SimplexCategory.δ 1) (SimplexCategory.δ 2) (by ext i; fin_cases i; rfl)
  have hf10 := hrel (SimplexCategory.δ 1) (SimplexCategory.δ 0)
    (SimplexCategory.δ 0) (SimplexCategory.δ 2) (by ext i; fin_cases i; rfl)
  have hf01 := hrel (SimplexCategory.δ 0) (SimplexCategory.δ 1)
    (SimplexCategory.δ 0) (SimplexCategory.δ 0) (by ext i; fin_cases i; rfl)
  let e₂ : (lTopSheaves.{u} : SSet.{u + 2}).Edge _ _ :=
    SSet.Edge.mk ((lTopSheaves.{u} : SSet.{u + 2}).δ 2 s) rfl rfl
  let e₀ : (lTopSheaves.{u} : SSet.{u + 2}).Edge _ _ :=
    SSet.Edge.mk ((lTopSheaves.{u} : SSet.{u + 2}).δ 0 s) hf10 rfl
  let e₁ : (lTopSheaves.{u} : SSet.{u + 2}).Edge _ _ :=
    SSet.Edge.mk ((lTopSheaves.{u} : SSet.{u + 2}).δ 1 s) hf11 hf01
  have hComp : SSet.HomotopyCategory.homMk e₂ ≫ SSet.HomotopyCategory.homMk e₀ =
      SSet.HomotopyCategory.homMk e₁ :=
    SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk s rfl rfl rfl)
  have hIso2' : IsIso (SSet.HomotopyCategory.homMk e₂) :=
    isIso_homMk_of_edge_eq _ e₂ (by rw [SSet.Edge.mk'_edge, hFace 2]; rfl) hIso2
  obtain ⟨eInv, heInv⟩ := exists_edge_of_homotopyCategory_hom (inv (SSet.HomotopyCategory.homMk e₂))
  have hInvComp : SSet.HomotopyCategory.homMk eInv ≫ SSet.HomotopyCategory.homMk e₁ =
      SSet.HomotopyCategory.homMk e₀ := by
    rw [heInv, ← hComp, IsIso.inv_hom_id_assoc]
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    hInvComp
  let σ' : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
    SSet.yonedaEquiv.symm t.simplex
  have hσ'2 : stdSimplex.δ (2 : Fin 3) ≫ σ' = SSet.yonedaEquiv.symm eInv.edge := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact t.d₂
  have hσ'0 : stdSimplex.δ (0 : Fin 3) ≫ σ' = stdSimplex.δ (1 : Fin 3) ≫ σ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hFace 1]
    exact t.d₀
  have hσ'1 : stdSimplex.δ (1 : Fin 3) ≫ σ' = stdSimplex.δ (0 : Fin 3) ≫ σ := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hFace 0]
    exact t.d₁
  have hEquivInv : IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ') := by
    change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv
      (stdSimplex.δ (2 : Fin 3) ≫ σ'))))
    refine isIso_homMk_of_edge_eq eInv _ (by rw [SSet.Edge.mk'_edge, hσ'2, Equiv.apply_symm_apply]) ?_
    rw [heInv]
    infer_instance
  rw [← hσ'1]
  exact isUniversalLTopSheafMorphism_comp σ'
    (isUniversalLTopSheafMorphism_of_isEquivalence hEquivInv) (hσ'0.symm ▸ h1)

/-- Reduction of Condition (1) of HTT Remark 6.3.5.26 from any étale-representable morphism
`α : Δ[1] ⟶ lTopSheaves.{u}` to slice geometric morphisms `π_slice : X_{/U} ⟶ X`. -/
theorem isUniversalLTopSheafMorphism_of_isRepresentableByEtaleMorphism_of_slice
    (hSlice : ∀ (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
      (π_slice : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π_slice.inverseImage →
      IsUniversalLTopSheafMorphism.{u}
        (lTopRepresentableEdge (X := X) (Y := LTopStrict.of π_slice.sourceTopos)
          (.of_geometricMorphism π_slice)))
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism.{u} α) :
    IsUniversalLTopSheafMorphism.{u} α := by
  obtain ⟨X, Y, π, hπ, hHom⟩ := hα
  obtain ⟨U, π_slice, σ, hπ_slice, hIso2, hδ0, hδ1⟩ :=
    exists_etale_slice_triangle (X := LTopStrict.of π.targetTopos)
      (Y := LTopStrict.of π.sourceTopos) π hπ
  have hUnivSlice : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
    rw [hδ1]
    exact hSlice (LTopStrict.of π.targetTopos) U π_slice hπ_slice
  have hUnivPi : IsUniversalLTopSheafMorphism.{u}
      (lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π)) := by
    rw [← hδ0]
    exact isUniversalLTopSheafMorphism_of_triangle_equiv_left σ hIso2 hUnivSlice
  exact isUniversalLTopSheafMorphism_of_areHomotopic hHom hUnivPi

end

end HigherToposTheory.EtaleRepresentableUniversal
