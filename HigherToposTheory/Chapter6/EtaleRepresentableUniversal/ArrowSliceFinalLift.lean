module

public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceData
public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraighteningFunctor
import all HigherToposTheory.Chapter6.ArrowSquares
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.LTopSimplexTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.FiberStraighteningFunctor
import HigherToposTheory.Chapter6.LTopCoherentNerve

/-!
# Final-target relative arrow homotopy lifts and degenerate-base straightened triangles

This module provides three focused infrastructure lemmas for `EtaleSliceStraightening`:

1. `arrowHom_ext_of_isFinal_over`: given two edges `e₁, e₂ : v ⟶ w` in `Fun(Δ¹, Z)` lying over the
   same base edge `w_base` under `targetEval Z`, where `w` has final target in `Z`, if `e₁` and `e₂`
   have the same class under `arrowEndpoint Z 0` in `Ho(Z)`, then there exists a 2-simplex
   `τ : Δ[2] ⟶ Fun(Δ¹, Z)` witnessing `Edge.id v ≫ e₂ = e₁` whose `targetEval Z` projection is
   literally `stdSimplex.σ (0 : Fin 2) ≫ w_base`.
2. `homMk_straightenedEdge_of_σ0_base`: for any 2-simplex `τ : Δ[2] ⟶ ambientUniversalProjection.left`
   whose base projection factors as `stdSimplex.σ (0 : Fin 2) ≫ σ_base`, the straightened edges satisfy
   `homMk (straightenedEdge (δ₁ τ)) = homMk (straightenedEdge (δ₂ τ)) ≫ homMk (straightenedEdge (δ₀ τ))`.
3. `δ0_comp_straightenedEdge_of_lTopEdge`: for any 1-simplex `e : Δ[1] ⟶ ambientUniversalProjection.left`
   over the opposite of an `LTop` edge `lTopEdge hf : X ⟶ Y`, the target endpoint of `straightenedEdge e`
   is `U₂(f)` applied to `straightenedVertex (δ 0 ≫ e)`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open SimplicialThickening
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Relative arrow homotopy lift with prescribed `targetEval` -/

/-- Helper: every simplex of `∂Δ[1]` is constant `0` or constant `1`. -/
private theorem boundaryOne_const {d : SimplexCategoryᵒᵖ}
    (x : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.obj d) :
    (∀ i, SSet.stdSimplex.asOrderHom x.1 i = 0) ∨
    (∀ i, SSet.stdSimplex.asOrderHom x.1 i = 1) := by
  have hnot : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x.1) := x.2
  have hcases : (∀ i, SSet.stdSimplex.asOrderHom x.1 i ≠ 1) ∨
      (∀ i, SSet.stdSimplex.asOrderHom x.1 i ≠ 0) := by
    by_contra h
    push Not at h
    obtain ⟨⟨i₁, hi₁⟩, ⟨i₀, hi₀⟩⟩ := h
    refine hnot fun k ↦ ?_
    fin_cases k
    · exact ⟨i₀, hi₀⟩
    · exact ⟨i₁, hi₁⟩
  rcases hcases with h0 | h1
  · left; intro i
    have hi := h0 i
    generalize SSet.stdSimplex.asOrderHom x.1 i = v at hi ⊢
    fin_cases v
    · rfl
    · exact absurd rfl hi
  · right; intro i
    have hi := h1 i
    generalize SSet.stdSimplex.asOrderHom x.1 i = v at hi ⊢
    fin_cases v
    · exact absurd rfl hi
    · rfl

/-- Helper: map `∂Δ[1] ⊗ Δ[m] ⟶ C` equal to `σ₀` on `{0} × Δ[m]` and `σ₁` on `{1} × Δ[m]`. -/
private def boundaryOneProdMap {C : SSet.{u}} {m : ℕ}
    (σ₀ σ₁ : (Δ[m] : SSet.{u}) ⟶ C) :
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet ⊗ (Δ[m] : SSet.{u}) ⟶ C where
  app d := TypeCat.ofHom fun q ↦
    if SSet.stdSimplex.asOrderHom q.1.1 0 = 0 then σ₀.app d q.2 else σ₁.app d q.2
  naturality d₁ d₂ f := by
    ext ⟨x, y⟩
    have hEq : SSet.stdSimplex.asOrderHom ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.map f x).1 0 =
        SSet.stdSimplex.asOrderHom x.1 0 := by
      rcases boundaryOne_const x with h0 | h1
      · exact (h0 _).trans (h0 0).symm
      · exact (h1 _).trans (h1 0).symm
    change (if SSet.stdSimplex.asOrderHom ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet.map f x).1 0 = 0 then
        σ₀.app d₂ ((Δ[m] : SSet.{u}).map f y) else σ₁.app d₂ ((Δ[m] : SSet.{u}).map f y)) =
      C.map f (if SSet.stdSimplex.asOrderHom x.1 0 = 0 then σ₀.app d₁ y else σ₁.app d₁ y)
    rw [hEq]
    split_ifs
    · exact ConcreteCategory.congr_hom (σ₀.naturality f) y
    · exact ConcreteCategory.congr_hom (σ₁.naturality f) y

/-- The `k`-th endpoint vertex `Δ[0] ⟶ ∂Δ[1]` (`k ∈ {0, 1}`). -/
private def boundaryOneEndpoint (k : Fin 2) :
    (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet :=
  SSet.const ⟨stdSimplex.obj₀Equiv.symm k, fun hsurj ↦ by
    fin_cases k
    · obtain ⟨i, hi⟩ := hsurj 1; exact Fin.zero_ne_one hi
    · obtain ⟨i, hi⟩ := hsurj 0; exact Fin.zero_ne_one hi.symm⟩

private theorem boundaryOneEndpoint_ι (k : Fin 2) :
    boundaryOneEndpoint.{u} k ≫ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι =
      SSet.const (stdSimplex.obj₀Equiv.symm k) := rfl

private theorem boundaryOneProdMap_comp_endpoint {C : SSet.{u}} {m : ℕ}
    (σ₀ σ₁ : (Δ[m] : SSet.{u}) ⟶ C) (k : Fin 2) :
    lift (stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ boundaryOneEndpoint k)
        (𝟙 (Δ[m] : SSet.{u})) ≫ boundaryOneProdMap σ₀ σ₁ =
      if k = 0 then σ₀ else σ₁ := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
  fin_cases k <;> rfl

private theorem lift_const_eq_unionProd_ι₂ {m : ℕ} (k : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 (Δ[m] : SSet.{u})) =
      lift (stdSimplex.isTerminalObj₀.from (Δ[m] : SSet.{u}) ≫ boundaryOneEndpoint k)
        (𝟙 (Δ[m] : SSet.{u})) ≫
      Subcomplex.unionProd.ι₂ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) ≫
      (Subcomplex.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
        (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)).ι := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro y
  apply Prod.ext
  · change (SSet.const (stdSimplex.obj₀Equiv.symm k) : (Δ[m] : SSet.{u}) ⟶ Δ[1]).app d y = _
    rfl
  · rfl

/-- Relative lifting for `∂Δ[n + 2] ⟶ Fun(Δ¹, C)` with BOTH `sourceEval` (`σ₀`) AND `targetEval`
(`σ₁`) prescribed, whenever the last vertex of the target boundary is final in `C`. -/
private theorem exists_lift_of_isFinal_target_rel_both {C : SSet.{u}} {n : ℕ}
    (b : (∂Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hb : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) (b.app (op ⦋0⦌) (boundaryLastVertex _))))
    (σ₀ σ₁ : (Δ[n + 2] : SSet.{u}) ⟶ C)
    (hσ₀ : ∂Δ[n + 2].ι ≫ σ₀ = b ≫ arrowEndpoint C 0)
    (hσ₁ : ∂Δ[n + 2].ι ≫ σ₁ = b ≫ arrowEndpoint C 1) :
    ∃ τ : (Δ[n + 2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      ∂Δ[n + 2].ι ≫ τ = b ∧ τ ≫ arrowEndpoint C 0 = σ₀ ∧ τ ≫ arrowEndpoint C 1 = σ₁ := by
  let P : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let T : (Δ[n + 2] : SSet.{u}).Subcomplex := ∂Δ[n + 2]
  have hev {K : SSet.{u}} (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C) (i : Fin 2) :
      e ≫ arrowEndpoint C i = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ uncurry e :=
    comp_evalAtVertex _ e
  let σBdry : P.toSSet ⊗ (Δ[n + 2] : SSet.{u}) ⟶ C := boundaryOneProdMap σ₀ σ₁
  let U := Subcomplex.unionProd P T
  let H := Subcomplex.unionProd.isPushout P T
  have hc : P.ι ▷ T.toSSet ≫ uncurry b = P.toSSet ◁ T.ι ≫ σBdry := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
    rcases boundaryOne_const x with h0 | h1
    · have hx : x.1 = (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
          (Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app d (T.ι.app d y) := by
        apply stdSimplex.ext; intro i; exact h0 i
      have hLHS : (P.ι ▷ T.toSSet ≫ uncurry b).app d (x, y) =
          (b ≫ arrowEndpoint C 0).app d y := by
        rw [hev b 0]
        exact congrArg (fun a ↦ (uncurry b).app d (a, y)) hx
      have hRHS : (P.toSSet ◁ T.ι ≫ σBdry).app d (x, y) = (∂Δ[n + 2].ι ≫ σ₀).app d y := by
        change (if SSet.stdSimplex.asOrderHom x.1 0 = 0 then σ₀.app d (T.ι.app d y)
          else σ₁.app d (T.ι.app d y)) = _
        rw [h0 0]; rfl
      rw [hLHS, hRHS, hσ₀]
    · have hx : x.1 = (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          (Δ[n + 2] : SSet.{u}) ⟶ Δ[1]).app d (T.ι.app d y) := by
        apply stdSimplex.ext; intro i; exact h1 i
      have hLHS : (P.ι ▷ T.toSSet ≫ uncurry b).app d (x, y) =
          (b ≫ arrowEndpoint C 1).app d y := by
        rw [hev b 1]
        exact congrArg (fun a ↦ (uncurry b).app d (a, y)) hx
      have hRHS : (P.toSSet ◁ T.ι ≫ σBdry).app d (x, y) = (∂Δ[n + 2].ι ≫ σ₁).app d y := by
        change (if SSet.stdSimplex.asOrderHom x.1 0 = 0 then σ₀.app d (T.ι.app d y)
          else σ₁.app d (T.ι.app d y)) = _
        rw [h1 0]; rfl
      rw [hLHS, hRHS, hσ₁]
  let φ : U.toSSet ⟶ C := H.desc (uncurry b) σBdry hc
  have hφ₁ : Subcomplex.unionProd.ι₁ P T ≫ φ = uncurry b := H.inl_desc _ _ _
  have hφ₂ : Subcomplex.unionProd.ι₂ P T ≫ φ = σBdry := H.inr_desc _ _ _
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have onto : Function.Surjective (U.ι.app (op ⦋0⦌)) := by
    intro a
    refine ⟨⟨a, (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)⟩, rfl⟩
    rw [SSet.boundary_obj_eq_univ 0 (n + 2) (by omega)]
    exact Set.mem_univ _
  obtain ⟨h, hh⟩ := hb.exists_extension_of_mono U.ι φ onto (by
    intro d c
    obtain ⟨x, hx⟩ := onto (((Δ[1] : SSet.{u}) ⊗ Δ[n + 2]).map
      (SimplexCategory.const ⦋0⦌ ⦋d + 1⦌ (Fin.last (d + 1))).op c.simplex)
    have hs2 : Function.Surjective (SSet.stdSimplex.asOrderHom c.simplex.2) := by
      by_contra hn
      exact c.notMem ⟨⟨c.simplex, (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hn)⟩, rfl⟩
    have hs1 : Function.Surjective (SSet.stdSimplex.asOrderHom c.simplex.1) := by
      by_contra hn
      exact c.notMem ⟨⟨c.simplex, (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hn)⟩, rfl⟩
    have hlast : SSet.stdSimplex.asOrderHom c.simplex.2 (Fin.last (d + 1)) = Fin.last _ := by
      obtain ⟨k, hk⟩ := hs2 (Fin.last _)
      apply le_antisymm (Fin.le_last _)
      rw [← hk]
      exact (SSet.stdSimplex.asOrderHom c.simplex.2).monotone (Fin.le_last k)
    have hone : SSet.stdSimplex.asOrderHom c.simplex.1 (Fin.last (d + 1)) = 1 := by
      obtain ⟨k, hk⟩ := hs1 1
      apply le_antisymm (Fin.le_last _)
      change (1 : Fin 2) ≤ _
      rw [← hk]
      exact (SSet.stdSimplex.asOrderHom c.simplex.1).monotone (Fin.le_last k)
    refine ⟨x, hx, ?_⟩
    have hx' : x = (Subcomplex.unionProd.ι₁ P T).app (op ⦋0⦌) (z, boundaryLastVertex _) := by
      apply Subtype.ext
      refine hx.trans (Prod.ext ?_ ?_)
      · apply SSet.stdSimplex.ext; intro j; exact hone
      · apply SSet.stdSimplex.ext; intro j; exact hlast
    have h₁ : φ.app (op ⦋0⦌) ((Subcomplex.unionProd.ι₁ P T).app (op ⦋0⦌)
        (z, boundaryLastVertex _)) = (uncurry b).app (op ⦋0⦌) (z, boundaryLastVertex _) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hφ₁ (op ⦋0⦌)) _
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hev b 1) (op ⦋0⦌))
      (boundaryLastVertex _)
    rw [hx']
    exact h₁.trans h₂.symm)
  refine ⟨curry h, ?_, ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← hφ₁, ← hh, ← Category.assoc]
    rfl
  · rw [hev, uncurry_curry]
    rw [lift_const_eq_unionProd_ι₂ (m := n + 2) 0, Category.assoc, Category.assoc, hh, hφ₂]
    exact boundaryOneProdMap_comp_endpoint σ₀ σ₁ 0
  · rw [hev, uncurry_curry]
    rw [lift_const_eq_unionProd_ι₂ (m := n + 2) 1, Category.assoc, Category.assoc, hh, hφ₂]
    exact boundaryOneProdMap_comp_endpoint σ₀ σ₁ 1

private theorem σ0_comp_const_map {A B : SSet.{u}} (F : A ⟶ B) (v : A _⦋0⦌) :
    stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm v ≫ F =
      SSet.yonedaEquiv.symm (SSet.Edge.id v).edge ≫ F := by
  rw [← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  exact (stdSimplex.yonedaEquiv_σ_comp (SSet.yonedaEquiv.symm v) 0).trans
    (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)

/-- **Relative final-target arrow homotopy uniqueness.**
Let `e₁, e₂ : v ⟶ w` be two edges of `Fun(Δ¹, C)` lying over the same edge `w_base` under
`targetEval C`, where `w` has final target in `C`. If `e₁` and `e₂` induce the same morphism in
`Ho(C)` under `arrowEndpoint C 0`, then there exists a 2-simplex `τ : Δ[2] ⟶ Fun(Δ¹, C)` with
`δ₂ τ = Edge.id v`, `δ₀ τ = e₂`, `δ₁ τ = e₁`, and `τ ≫ targetEval C = stdSimplex.σ (0 : Fin 2) ≫ w_base`. -/
theorem arrowHom_ext_of_isFinal_over {C : SSet.{u}} [C.Quasicategory]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hw : IsFinal C ((arrowEndpoint C 1).app (op ⦋0⦌) w))
    (e₁ e₂ : ((ihom (Δ[1] : SSet.{u})).obj C).Edge v w)
    (w_base : (Δ[1] : SSet.{u}) ⟶ C)
    (he₁ : SSet.yonedaEquiv.symm e₁.edge ≫ arrowEndpoint C 1 = w_base)
    (he₂ : SSet.yonedaEquiv.symm e₂.edge ≫ arrowEndpoint C 1 = w_base)
    (hsrc : SSet.HomotopyCategory.homMk (e₁.map (arrowEndpoint C 0)) =
      SSet.HomotopyCategory.homMk (e₂.map (arrowEndpoint C 0))) :
    ∃ τ : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
      stdSimplex.δ (2 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm (SSet.Edge.id v).edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₂.edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm e₁.edge ∧
      τ ≫ arrowEndpoint C 1 = stdSimplex.σ (0 : Fin 2) ≫ w_base := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq
    (show SSet.HomotopyCategory.homMk (SSet.Edge.id ((arrowEndpoint C 0).app (op ⦋0⦌) v)) ≫
        SSet.HomotopyCategory.homMk (e₂.map (arrowEndpoint C 0)) =
        SSet.HomotopyCategory.homMk (e₁.map (arrowEndpoint C 0))
      by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp, hsrc])
  let T : Fin 3 → ((Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C) :=
    ![SSet.yonedaEquiv.symm e₂.edge, SSet.yonedaEquiv.symm e₁.edge,
      SSet.yonedaEquiv.symm (SSet.Edge.id v).edge]
  obtain ⟨b, hb⟩ := exists_boundary_of_faces T (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact e₁.δ_zero_yonedaEquiv_symm.trans e₂.δ_zero_yonedaEquiv_symm.symm
    · exact (SSet.Edge.id v).δ_zero_yonedaEquiv_symm.trans e₂.δ_one_yonedaEquiv_symm.symm
    · exact absurd hij (by decide)
    · exact (SSet.Edge.id v).δ_one_yonedaEquiv_symm.trans e₁.δ_one_yonedaEquiv_symm.symm)
  have hb₀ : boundary.ι (0 : Fin 3) ≫ b = SSet.yonedaEquiv.symm e₂.edge := hb 0
  have hb₁ : boundary.ι (1 : Fin 3) ≫ b = SSet.yonedaEquiv.symm e₁.edge := hb 1
  have hb₂ : boundary.ι (2 : Fin 3) ≫ b = SSet.yonedaEquiv.symm (SSet.Edge.id v).edge := hb 2
  have hlast : b.app (op ⦋0⦌) (boundaryLastVertex 1) = w := by
    have h₁ : SSet.yonedaEquiv.symm (boundaryLastVertex.{u} 1) =
        stdSimplex.δ (0 : Fin 2) ≫ boundary.ι (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply SSet.stdSimplex.ext
      intro i; fin_cases i; rfl
    have h₂ : SSet.yonedaEquiv.symm (boundaryLastVertex.{u} 1) ≫ b = SSet.yonedaEquiv.symm w := by
      rw [h₁, Category.assoc, hb₀]; exact e₂.δ_zero_yonedaEquiv_symm
    rw [SSet.yonedaEquiv_symm_comp] at h₂
    exact SSet.yonedaEquiv.symm.injective h₂
  have hid0 : (SSet.Edge.id ((arrowEndpoint C 0).app (op ⦋0⦌) v)).edge =
      ((SSet.Edge.id v).map (arrowEndpoint C 0)).edge :=
    (NatTrans.naturality_apply (arrowEndpoint C 0) (SimplexCategory.σ 0).op v).symm
  have hσ₀ : ∂Δ[2].ι ≫ SSet.yonedaEquiv.symm t.simplex = b ≫ arrowEndpoint C 0 := by
    apply boundary.hom_ext; intro i
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, hb i]
    fin_cases i
    · change SSet.yonedaEquiv.symm (C.δ 0 t.simplex) = SSet.yonedaEquiv.symm e₂.edge ≫ arrowEndpoint C 0
      rw [SSet.yonedaEquiv_symm_comp, t.d₀]; rfl
    · change SSet.yonedaEquiv.symm (C.δ 1 t.simplex) = SSet.yonedaEquiv.symm e₁.edge ≫ arrowEndpoint C 0
      rw [SSet.yonedaEquiv_symm_comp, t.d₁]; rfl
    · change SSet.yonedaEquiv.symm (C.δ 2 t.simplex) = SSet.yonedaEquiv.symm (SSet.Edge.id v).edge ≫ arrowEndpoint C 0
      rw [SSet.yonedaEquiv_symm_comp, t.d₂, hid0]; rfl
  have hσ₁ : ∂Δ[2].ι ≫ (stdSimplex.σ (0 : Fin 2) ≫ w_base) = b ≫ arrowEndpoint C 1 := by
    apply boundary.hom_ext; intro i
    rw [← Category.assoc, ← Category.assoc, boundary.ι_ι, ← Category.assoc (boundary.ι i), hb i]
    fin_cases i
    · change (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) ≫ w_base =
        SSet.yonedaEquiv.symm e₂.edge ≫ arrowEndpoint C 1
      rw [show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) from by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
          𝟙 ⦋1⦌ from by ext k; fin_cases k <;> rfl, CategoryTheory.Functor.map_id],
        Category.id_comp]
      exact he₂.symm
    · change (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) ≫ w_base =
        SSet.yonedaEquiv.symm e₁.edge ≫ arrowEndpoint C 1
      rw [show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) from by
        change stdSimplex.map _ ≫ stdSimplex.map _ = _
        rw [← stdSimplex.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
          𝟙 ⦋1⦌ from by ext k; fin_cases k <;> rfl, CategoryTheory.Functor.map_id],
        Category.id_comp]
      exact he₁.symm
    · change (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) ≫ w_base =
        SSet.yonedaEquiv.symm (SSet.Edge.id v).edge ≫ arrowEndpoint C 1
      have h20 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
          stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
        change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
        rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
      rw [h20, Category.assoc, ← he₁, ← Category.assoc (stdSimplex.δ 1), e₁.δ_one_yonedaEquiv_symm]
      exact σ0_comp_const_map (arrowEndpoint C 1) v
  obtain ⟨τ, hτ, -, hτ₁⟩ := exists_lift_of_isFinal_target_rel_both b (by rwa [hlast])
    (SSet.yonedaEquiv.symm t.simplex) (stdSimplex.σ (0 : Fin 2) ≫ w_base) hσ₀ hσ₁
  refine ⟨τ, ?_, ?_, ?_, hτ₁⟩
  · rw [← boundary.ι_ι (2 : Fin 3), Category.assoc, hτ, hb₂]
  · rw [← boundary.ι_ι (0 : Fin 3), Category.assoc, hτ, hb₀]
  · rw [← boundary.ι_ι (1 : Fin 3), Category.assoc, hτ, hb₁]

/-! ### Section 2: Target endpoint of `straightenedEdge` over an `LTop` edge -/

private abbrev ambHom (p q : ambientOppositeQuasicategories.{u + 1}) : SSet.{u + 2} :=
  p ⟶[SSet.{u + 2}] q

private abbrev ambVal (b : ambientOppositeQuasicategories.{u + 1}) : SSet.{u + 2} :=
  (ambientMarkedValue b).obj

/-- Helper: `cosimplicialThickening.map (SimplexCategory.δ 2)` sends the `0 ⟶ 1` endpoint path
of `⦋1⦌` to the `0 ⟶ 1` endpoint path of `⦋2⦌`. -/
private theorem thickening_δ2_endpointPath01 :
    thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (2 : Fin 3))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) := by
  apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; apply SimplicialThickening.Path.ext
  ext ⟨t⟩
  simp only [thickeningVertexOfPath, thickeningEndpointPath, cosimplicialThickening,
    SimplicialThickening.functor, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    CategoryTheory.nerveMap]
  change (⟨t⟩ : ULift.{u + 2} (Fin 3)) ∈
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom.uliftMap ''
        ({⟨0⟩, ⟨1⟩} : Set (ULift.{u + 2} (Fin 2)))) ↔
    (⟨t⟩ : ULift.{u + 2} (Fin 3)) ∈ ({⟨0⟩, ⟨1⟩} : Set (ULift.{u + 2} (Fin 3)))
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s⟩, hs | hs, ht⟩
    · have hs' : s = 0 := congrArg ULift.down hs; subst hs'
      exact Or.inl (congrArg ULift.up (congrArg ULift.down ht).symm)
    · have hs' : s = 1 := congrArg ULift.down hs; subst hs'
      exact Or.inr (congrArg ULift.up (congrArg ULift.down ht).symm)
  · rintro (ht | ht)
    · have ht' : t = 0 := congrArg ULift.down ht; subst ht'
      exact ⟨⟨0⟩, Or.inl rfl, rfl⟩
    · have ht' : t = 1 := congrArg ULift.down ht; subst ht'
      exact ⟨⟨1⟩, Or.inr rfl, rfl⟩

/-- Helper: `cosimplicialThickening.map (SimplexCategory.σ 0)` sends the `0 ⟶ 1` endpoint path
of `⦋2⦌` to the identity at `0` in `⦋1⦌`. -/
private theorem thickening_σ0_endpointPath01 :
    thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2))).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ =
      ptToUnit.{u + 1} ≫ eId SSet.{u + 2}
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) := by
  apply SSet.yonedaEquiv.injective; apply ComposableArrows.ext₀; apply SimplicialThickening.Path.ext
  ext ⟨t⟩
  simp only [thickeningVertexOfPath, thickeningEndpointPath, cosimplicialThickening,
    SimplicialThickening.functor, eId, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    CategoryTheory.nerveMap]
  change (⟨t⟩ : ULift.{u + 2} (Fin 2)) ∈
      ((SimplexCategory.σ (0 : Fin 2)).toOrderHom.uliftMap ''
        ({⟨0⟩, ⟨1⟩} : Set (ULift.{u + 2} (Fin 3)))) ↔
    (⟨t⟩ : ULift.{u + 2} (Fin 2)) ∈ ({⟨0⟩} : Set (ULift.{u + 2} (Fin 2)))
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨s⟩, hs | hs, ht⟩
    · have hs' : s = 0 := congrArg ULift.down hs; subst hs'
      exact congrArg ULift.up (congrArg ULift.down ht).symm
    · have hs' : s = 1 := congrArg ULift.down hs; subst hs'
      exact congrArg ULift.up (congrArg ULift.down ht).symm
  · intro ht
    have ht' : t = 0 := congrArg ULift.down ht; subst ht'
    exact ⟨⟨0⟩, Or.inl rfl, rfl⟩

/-- Helper: the opposite of an `LTop` edge `lTopEdge hf : X ⟶ Y` has `0 ⟶ 1` morphism equal to
`(catInfinity.homVertexEquiv X.val Y.val).symm f`. -/
private theorem opLTopEdge_map_vertex {X Y : LTopStrict.{u}}
    {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f)
    (σ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hBase : σ = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge ≫ LTop.{u}.ι) ≫
      catInfinity.oppositeIso.hom)
    (hb₀ : (SSet.yonedaEquiv σ).obj ⟨⟨0⟩⟩ = op Y.val)
    (hb₁ : (SSet.yonedaEquiv σ).obj ⟨⟨1⟩⟩ = op X.val) :
    thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (SSet.yonedaEquiv σ).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
      eqToHom (congrArg₂ ambHom hb₀ hb₁) =
      SSet.yonedaEquiv.symm ((catInfinity.homVertexEquiv X.val Y.val).symm f) := by
  have : X.val.1.Quasicategory := X.val.2
  have hIdInv : IsInverseImageFunctor (𝟙 X.val.1) :=
    (isInverseImageFunctor_iff_isLTopMorphism X.property (𝟙 X.val.1)).2
      (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.id_mem _))
  have hIdEdge : lTopEdge (X := X) (Y := X) hIdInv = SSet.Edge.id (lTopVertex X) := by
    apply SSet.Edge.ext
    change (lTopNerveIso.{u}.hom.app (op ⦋1⦌)) (simplicialNerveEdge (LTopStrict.hom hIdInv)).edge = _
    rw [LTopStrict.hom_id X hIdInv, simplicialNerveEdge_id]
    exact (NatTrans.naturality_apply lTopNerveIso.{u}.hom (SimplexCategory.σ 0).op
      (simplicialNerveVertex X)).symm
  let Δ_L : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
    stdSimplex.σ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm (lTopEdge hf).edge
  have hΔ2 : stdSimplex.δ (2 : Fin 3) ≫ Δ_L =
      SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := X) hIdInv).edge := by
    dsimp only [Δ_L]
    rw [← Category.assoc, hIdEdge]
    have h20 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
      change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_comp]; congr 1; ext k; fin_cases k <;> rfl
    rw [h20, Category.assoc, (lTopEdge hf).δ_one_yonedaEquiv_symm,
      stdSimplex.σ_comp_yonedaEquiv_symm]; rfl
  have hΔ0 : stdSimplex.δ (0 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hf).edge := by
    dsimp only [Δ_L]
    rw [← Category.assoc, show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] from by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← stdSimplex.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌ from by ext k; fin_cases k <;> rfl, CategoryTheory.Functor.map_id], Category.id_comp]
  have hΔ1 : stdSimplex.δ (1 : Fin 3) ≫ Δ_L = SSet.yonedaEquiv.symm (lTopEdge hf).edge := by
    dsimp only [Δ_L]
    rw [← Category.assoc, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 Δ[1] from by
      change stdSimplex.map _ ≫ stdSimplex.map _ = _
      rw [← stdSimplex.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        𝟙 ⦋1⦌ from by ext k; fin_cases k <;> rfl, CategoryTheory.Functor.map_id], Category.id_comp]
  let σ_pt := lTopUnderPointOfTwoSimplex Δ_L hΔ2 hΔ0 hΔ1
  have hHas := lTopUnderPointOfTwoSimplex_hasFunctor Δ_L hΔ2 hΔ0 hΔ1
  have hVtx := lTopUnderPointAmbientSimplex_edge01_vertex σ_pt hHas
  have hFace2 : stdSimplex.δ (2 : Fin 3) ≫ lTopUnderPointAmbientSimplex σ_pt = σ := by
    dsimp only [lTopUnderPointAmbientSimplex, σ_pt]
    rw [leftMappingSpaceTriangle_lTopUnderPointOfTwoSimplex, ← Category.assoc]
    have hOp2 : stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 3)) := by
      have h := stdSimplex_opIso_inv_naturality.{u + 2} (SimplexCategory.δ (2 : Fin 3))
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) =
          SimplexCategory.δ (0 : Fin 3) := by ext i; fin_cases i <;> rfl
      rwa [hrev] at h
    rw [hOp2, Category.assoc, ← SSet.opFunctor.map_comp_assoc, ← Category.assoc (stdSimplex.δ 0),
      hΔ0]
    exact hBase.symm
  have hG2 : SSet.yonedaEquiv σ = cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ_pt) := by
    rw [← hFace2]; exact yonedaEquiv_precomp (SimplexCategory.δ (2 : Fin 3)) _
  have hSub : ∀ (F₁ F₂ : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶
        ambientOppositeQuasicategories.{u + 1}) (hF : F₁ = F₂)
      (h0 : F₁.obj ⟨⟨0⟩⟩ = op Y.val) (h1 : F₁.obj ⟨⟨1⟩⟩ = op X.val)
      (h0' : F₂.obj ⟨⟨0⟩⟩ = op Y.val) (h1' : F₂.obj ⟨⟨1⟩⟩ = op X.val),
      F₁.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHom h0 h1) =
      F₂.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHom h0' h1') := by
    rintro _ _ rfl _ _ _ _; rfl
  have h0' : (cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ_pt)).obj ⟨⟨0⟩⟩ = op Y.val :=
    lTopUnderPointAmbientSimplex_obj_zero σ_pt
  have h1' : (cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (2 : Fin 3)) ≫
      SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ_pt)).obj ⟨⟨1⟩⟩ = op X.val :=
    lTopUnderPointAmbientSimplex_obj_one σ_pt
  refine (congrArg (_ ≫ ·) (hSub _ _ hG2 hb₀ hb₁ h0' h1')).trans ?_
  have hCompM : thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      ((cosimplicialThickening.{u + 2}.map (SimplexCategory.δ (2 : Fin 3)) ≫
        SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ_pt)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
        eqToHom (congrArg₂ ambHom h0' h1')) =
      (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        (SSet.yonedaEquiv (lTopUnderPointAmbientSimplex σ_pt)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
        eqToHom (congrArg₂ ambHom h0' h1') := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) thickening_δ2_endpointPath01)
  refine hCompM.trans ?_
  apply SSet.yonedaEquiv.injective
  have hRhs : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      ((catInfinity.homVertexEquiv X.val Y.val).symm f)) =
      (catInfinity.homVertexEquiv X.val Y.val).symm f := Equiv.apply_symm_apply _ _
  refine Eq.trans ?_ hRhs.symm
  simpa only [homMap, Category.assoc] using hVtx

/-- Helper: on a `σ₀`-degenerate 2-simplex `s = stdSimplex.σ 0 ≫ σ_base`, the `0 ⟶ 1` transition
map is the identity on `(ambientMarkedValue b₀).obj`. -/
private theorem σ0_base_edge01_id
    (σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (b₀ : ambientOppositeQuasicategories.{u + 1})
    (hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = b₀)
    (s : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hs : s = stdSimplex.σ (0 : Fin 2) ≫ σ_base)
    (hc₀ : (SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩ = b₀)
    (hc₁ : (SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩ = b₀) :
    (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homVertexEquiv
      ((SSet.yonedaEquiv s).obj ⟨⟨1⟩⟩).unop ((SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩).unop
      (SSet.yonedaEquiv (thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        (SSet.yonedaEquiv s).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩))) ≫
      eqToHom (congrArg ambVal hc₀) = eqToHom (congrArg ambVal hc₁) := by
  have hG : SSet.yonedaEquiv s =
      cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2)) ≫
        SSet.yonedaEquiv σ_base := by
    rw [hs]; exact yonedaEquiv_precomp (SimplexCategory.σ (0 : Fin 2)) σ_base
  have hSubG : ∀ (F₁ F₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶
        ambientOppositeQuasicategories.{u + 1}) (hF : F₁ = F₂)
      (h0 : F₁.obj ⟨⟨0⟩⟩ = b₀) (h1 : F₁.obj ⟨⟨1⟩⟩ = b₀)
      (h0' : F₂.obj ⟨⟨0⟩⟩ = b₀) (h1' : F₂.obj ⟨⟨1⟩⟩ = b₀),
      F₁.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHom h0 h1) =
      F₂.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHom h0' h1') := by
    rintro _ _ rfl _ _ _ _; rfl
  have hg01 : thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (SSet.yonedaEquiv s).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (congrArg₂ ambHom hc₀ hc₁) =
      ptToUnit.{u + 1} ≫ eId SSet.{u + 2} b₀ := by
    refine (congrArg (_ ≫ ·) (hSubG _ _ hG hc₀ hc₁ hb₀ hb₀)).trans ?_
    have hStep1 : thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 3)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌) ⟶ ⟨⟨1⟩⟩) ≫
        ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2)) ≫
          SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
          eqToHom (congrArg₂ ambHom hb₀ hb₀)) =
        ((ptToUnit.{u + 1} ≫ eId SSet.{u + 2}
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌)) ≫
          (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩) ≫
          eqToHom (congrArg₂ ambHom hb₀ hb₀) := by
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) thickening_σ0_endpointPath01)
    refine hStep1.trans ?_
    rw [Category.assoc, Category.assoc, ← Category.assoc (eId _ _),
      (SSet.yonedaEquiv σ_base).map_id ⟨⟨0⟩⟩]
    have hIdCast : ∀ {k₁ k₂ : ambientOppositeQuasicategories.{u + 1}} (hk : k₁ = k₂),
        eId SSet.{u + 2} k₁ ≫ eqToHom (congrArg₂ ambHom hk hk) = eId SSet.{u + 2} k₂ := by
      rintro _ _ rfl; exact Category.comp_id _
    rw [hIdCast hb₀]
  have hSub : ∀ (k₀ k₁ : ambientOppositeQuasicategories.{u + 1}) (hk₀ : k₀ = b₀) (hk₁ : k₁ = b₀)
      (g : (Δ[0] : SSet.{u + 2}) ⟶ ambHom k₀ k₁),
      g ≫ eqToHom (congrArg₂ ambHom hk₀ hk₁) = ptToUnit.{u + 1} ≫ eId SSet.{u + 2} b₀ →
      (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homVertexEquiv k₁.unop k₀.unop
        (SSet.yonedaEquiv g)) ≫ eqToHom (congrArg ambVal hk₀) = eqToHom (congrArg ambVal hk₁) := by
        rintro k₀ k₁ hk₀ hk₁ g hg
        cases hk₀; cases hk₁
        rw [eqToHom_refl, Category.comp_id] at hg ⊢
        rw [hg]
        exact (congrArg (SSet.uliftFunctor.{u + 2, u + 1}).map (homVertexEquiv_ptToUnit_eId b₀)).trans
          (SSet.uliftFunctor.{u + 2, u + 1}.map_id b₀.unop.1)
  exact hSub _ _ hc₀ hc₁ _ (by rw [Category.assoc]; exact hg01)

/-- Helper: on a `σ₀`-degenerate 2-simplex `s = stdSimplex.σ 0 ≫ σ_base`, the `triangleHomotopy`
is constant at the `0 ⟶ 1` morphism of `σ_base`. -/
private theorem σ0_base_triangleHomotopy
    (σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (b₀ : ambientOppositeQuasicategories.{u + 1})
    (hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = b₀)
    (s : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hs : s = stdSimplex.σ (0 : Fin 2) ≫ σ_base)
    (hc₀ : (SSet.yonedaEquiv s).obj ⟨⟨0⟩⟩ = b₀)
    (hc₂ : (SSet.yonedaEquiv s).obj ⟨⟨2⟩⟩ = (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩) :
    triangleHomotopy (SSet.yonedaEquiv s) rfl rfl ≫
        eqToHom (congrArg₂ ambHom hc₀ hc₂) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
        (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
        eqToHom (congrArg₂ ambHom hb₀ rfl) := by
  let b₂ := (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩
  have hG : SSet.yonedaEquiv s =
      cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2)) ≫
        SSet.yonedaEquiv σ_base := by
    rw [hs]; exact yonedaEquiv_precomp (SimplexCategory.σ (0 : Fin 2)) σ_base
  have hEdgeDeg : thickeningTriangleEdge
      (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌))
      (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
      (cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2))).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) := by
    have hNat := thickeningTriangleEdge_naturality
      (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌))
      (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (SimplexCategory.σ (0 : Fin 2)).toOrderHom.uliftMap
      (show (⟨0⟩ : ULift.{u + 2} (Fin 3)) ≤ ⟨1⟩ by decide)
      (show (⟨1⟩ : ULift.{u + 2} (Fin 3)) ≤ ⟨2⟩ by decide)
    refine hNat.trans ?_
    refine (thickeningTriangleEdge_degenerate _ _ (Or.inl rfl)).trans ?_
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hSub : ∀ (F₁ F₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶
        ambientOppositeQuasicategories.{u + 1}) (hF : F₁ = F₂)
      (h0 : F₁.obj ⟨⟨0⟩⟩ = b₀) (h2 : F₁.obj ⟨⟨2⟩⟩ = b₂)
      (h0' : F₂.obj ⟨⟨0⟩⟩ = b₀) (h2' : F₂.obj ⟨⟨2⟩⟩ = b₂),
      triangleHomotopy F₁ rfl rfl ≫ eqToHom (congrArg₂ ambHom h0 h2) =
      triangleHomotopy F₂ rfl rfl ≫ eqToHom (congrArg₂ ambHom h0' h2') := by
    rintro _ _ rfl _ _ _ _; rfl
  refine (hSub _ _ hG hc₀ hc₂ hb₀ rfl).trans ?_
  have hStep : (thickeningTriangleEdge
        (x := (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋2⦌))
        (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
        ((cosimplicialThickening.{u + 2}.map (SimplexCategory.σ (0 : Fin 2)) ≫
          SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)) ≫
        eqToHom (congrArg₂ ambHom hb₀ rfl) =
      ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          thickeningVertexOfPath (thickeningEndpointPath
            (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
            (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩)) ≫
        (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
        eqToHom (congrArg₂ ambHom hb₀ rfl) := by
    refine congrArg (· ≫ eqToHom _) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hEdgeDeg)
  exact hStep.trans (by simp only [Category.assoc])

/-- For any 1-simplex `e : Δ[1] ⟶ ambientUniversalProjection.{u + 1}.left` whose base projection is
the opposite of an `LTop` edge `lTopEdge hf : X ⟶ Y`, the target endpoint (`δ 0`) of
`straightenedEdge e` equals `straightenedVertex (δ 0 ≫ e)` transported along `U₂(f)`. -/
theorem δ0_comp_straightenedEdge_of_lTopEdge {X Y : LTopStrict.{u}}
    {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left)
    (hBase : e ≫ ambientUniversalProjection.{u + 1}.hom =
      (stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge ≫ LTop.{u}.ι) ≫
        catInfinity.oppositeIso.hom) :
    let σ := e ≫ ambientUniversalProjection.{u + 1}.hom
    let v₁ := stdSimplex.δ (0 : Fin 2) ≫ e
    have hb₀ : (SSet.yonedaEquiv σ).obj ⟨⟨0⟩⟩ = op Y.val := by
      dsimp only [σ]; rw [hBase]
      have h0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
          (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
          SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge ≫ LTop.{u}.ι) ≫
          catInfinity.oppositeIso.hom =
          SSet.const ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
            (op Y.val)) := by
        have hδ : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) = stdSimplex.δ (1 : Fin 2) := by
          congr 1; ext i; fin_cases i; rfl
        rw [hδ, ← Category.assoc, ← Category.assoc]
        have hOp : stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
            (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
          have h := stdSimplex_opIso_inv_naturality.{u + 2} (SimplexCategory.δ (1 : Fin 2))
          have hrev : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) =
              SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i; rfl
          rwa [hrev] at h
        rw [hOp, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
          ← Category.assoc (stdSimplex.δ 0), (lTopEdge hf).δ_zero_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        have hConstOp : (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.const (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex Y))) =
            SSet.const (SSet.opObjEquiv.symm (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex Y))) := by
          apply SSet.yonedaEquiv.injective; rfl
        rw [← Category.assoc, hConstOp, SSet.const_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
        exact (Equiv.eq_symm_apply _).2
          ((catInfinity.oppositeIso_vertex (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex Y))).trans
            (congrArg Opposite.op (vertexEquiv_lTopVertex Y)))
      exact (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) _ 0).symm.trans (by
        rw [h0, SSet.yonedaEquiv_const]
        exact (coherentNerveVertexEquiv_eval _).symm.trans
          ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).apply_symm_apply
            (op Y.val)))
    have hb₁ : (SSet.yonedaEquiv (v₁ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ =
        op X.val := by
      dsimp only [v₁]
      rw [Category.assoc, hBase]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
          SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge ≫ LTop.{u}.ι) ≫
          catInfinity.oppositeIso.hom =
          SSet.const ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
            (op X.val)) := by
        rw [← Category.assoc, ← Category.assoc]
        have hOp : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
            (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
          have h := stdSimplex_opIso_inv_naturality.{u + 2} (SimplexCategory.δ (0 : Fin 2))
          have hrev : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) =
              SimplexCategory.δ (1 : Fin 2) := by ext i; fin_cases i; rfl
          rwa [hrev] at h
        rw [hOp, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
          ← Category.assoc (stdSimplex.δ 1), (lTopEdge hf).δ_one_yonedaEquiv_symm,
          SSet.yonedaEquiv_symm_zero, SSet.const_comp]
        have hConstOp : (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.const (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex X))) =
            SSet.const (SSet.opObjEquiv.symm (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex X))) := by
          apply SSet.yonedaEquiv.injective; rfl
        rw [← Category.assoc, hConstOp, SSet.const_comp]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
        exact (Equiv.eq_symm_apply _).2
          ((catInfinity.oppositeIso_vertex (LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex X))).trans
            (congrArg Opposite.op (vertexEquiv_lTopVertex X)))
      rw [h1, SSet.yonedaEquiv_const]
      exact (coherentNerveVertexEquiv_eval _).symm.trans
        ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).apply_symm_apply
          (op X.val))
    stdSimplex.δ (0 : Fin 2) ≫ straightenedEdge e ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hb₀) =
      (straightenedVertex v₁ ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hb₁)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map f := by
  intro σ v₁ hb₀ hb₁
  let G := SSet.yonedaEquiv σ
  let b₀ := G.obj ⟨⟨0⟩⟩
  let b₁ := G.obj ⟨⟨1⟩⟩
  have hSrc := δ0_comp_straightenedEdge_action e
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hSrc).trans ?_)
  have hb₁' : b₁ = op X.val :=
    (yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 2)) σ 0).symm.trans
      (by rwa [Category.assoc] at hb₁)
  -- Identify the edge `0 ⟶ 1` of `G` with `(catInfinity.homVertexEquiv X.val Y.val).symm f`.
  have hEdgeF := opLTopEdge_map_vertex hf σ hBase hb₀ hb₁'
  have hAct : ∀ (c₀ c₁ : ambientOppositeQuasicategories.{u + 1})
      (hc₀ : c₀ = op Y.val) (hc₁ : c₁ = op X.val)
      (g : (Δ[0] : SSet.{u + 2}) ⟶ (c₀ ⟶[SSet.{u + 2}] c₁))
      (hg : g ≫ eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u + 1} ↦
        (p ⟶[SSet.{u + 2}] q)) hc₀ hc₁) =
        SSet.yonedaEquiv.symm ((catInfinity.homVertexEquiv X.val Y.val).symm f))
      (w : (Δ[0] : SSet.{u + 2}) ⟶ (ambientMarkedValue c₁).obj),
      lift g (w ≫ eqToHom (ambientMarkedEvaluation_value_eq c₁).symm) ≫
        ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action c₀ c₁ ≫
        eqToHom (ambientMarkedEvaluation_value_eq c₀) ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hc₀) =
      (w ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hc₁)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map f := by
    rintro _ _ rfl rfl g hg w
    simp only [eqToHom_refl, Category.comp_id] at hg ⊢
    rw [hg]
    have hAct1 := congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·)
      (ambientMarkedEvaluation_action_vertex (x := op Y.val) (y := op X.val)
        (SSet.yonedaEquiv.symm ((catInfinity.homVertexEquiv X.val Y.val).symm f))
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ w))
    have hδ0t : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) =
        𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hLift : stdSimplex.δ (0 : Fin 2) ≫
        lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
            SSet.yonedaEquiv.symm ((catInfinity.homVertexEquiv X.val Y.val).symm f))
          (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ w) =
        lift (SSet.yonedaEquiv.symm ((catInfinity.homVertexEquiv X.val Y.val).symm f)) w := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, hδ0t, Category.id_comp]
      · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc, hδ0t, Category.id_comp]
    rw [← hLift, Category.assoc]
    refine hAct1.trans ?_
    rw [← Category.assoc, ← Category.assoc, hδ0t, Category.id_comp]
    have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
        ((catInfinity.homVertexEquiv X.val Y.val).symm f)) =
        (catInfinity.homVertexEquiv X.val Y.val).symm f := Equiv.apply_symm_apply _ _
    exact congrArg (fun u ↦ w ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map u)
      ((congrArg (catInfinity.homVertexEquiv X.val Y.val) hY).trans (Equiv.apply_symm_apply _ f))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  refine (hAct b₀ b₁ hb₀ hb₁' _ ((Category.assoc _ _ _).trans hEdgeF) _).trans ?_
  exact congrArg (· ≫ _) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))

/-! ### Section 3: Straightened composition over a `σ₀`-degenerate base 2-simplex -/

/-- For any 2-simplex `τ : Δ[2] ⟶ ambientUniversalProjection.{u + 1}.left` whose base projection
factors as `stdSimplex.σ (0 : Fin 2) ≫ σ_base`, the straightened edges in `(ambientMarkedValue b₀).obj`
satisfy `homMk E₀₁ ≫ homMk E₁₂ = homMk E₀₂`. -/
theorem homMk_straightenedEdge_of_σ0_base
    (σ_base : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (b₀ : ambientOppositeQuasicategories.{u + 1})
    (hb₀ : (SSet.yonedaEquiv σ_base).obj ⟨⟨0⟩⟩ = b₀)
    (τ : (Δ[2] : SSet.{u + 2}) ⟶ ambientUniversalProjection.{u + 1}.left)
    (hτ : τ ≫ ambientUniversalProjection.{u + 1}.hom = stdSimplex.σ (0 : Fin 2) ≫ σ_base)
    {a c d : (ambientMarkedValue b₀).obj _⦋0⦌}
    (E₀₁ : (ambientMarkedValue b₀).obj.Edge a c)
    (E₁₂ : (ambientMarkedValue b₀).obj.Edge c d)
    (E₀₂ : (ambientMarkedValue b₀).obj.Edge a d)
    (h₀₁ : straightenedEdge (stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show (SSet.yonedaEquiv ((stdSimplex.δ (2 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = b₀ by
            rw [Category.assoc, hτ, ← Category.assoc]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ 0)
              σ_base 0).trans hb₀)) = SSet.yonedaEquiv.symm E₀₁.edge)
    (h₁₂ : straightenedEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = b₀ by
            rw [Category.assoc, hτ, ← Category.assoc]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ 0)
              σ_base 0).trans hb₀)) = SSet.yonedaEquiv.symm E₁₂.edge)
    (h₀₂ : straightenedEdge (stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
          (show (SSet.yonedaEquiv ((stdSimplex.δ (1 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = b₀ by
            rw [Category.assoc, hτ, ← Category.assoc]
            exact (yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ 0)
              σ_base 0).trans hb₀)) = SSet.yonedaEquiv.symm E₀₂.edge) :
    SSet.HomotopyCategory.homMk E₀₁ ≫ SSet.HomotopyCategory.homMk E₁₂ =
      SSet.HomotopyCategory.homMk E₀₂ := by
  let b₂ := (SSet.yonedaEquiv σ_base).obj ⟨⟨1⟩⟩
  obtain ⟨a', c₁', c₂', d', F₀₂, Fα, F₀₁, F₁₂, hF₀₂, hFα, hF₀₁, hF₁₂, hSq⟩ :=
    ambientUniversal_twoSimplex_square τ
  let c₀ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩
  let c₁ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨1⟩⟩
  let c₂ := (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨2⟩⟩
  have hc₀ : c₀ = b₀ := by
    dsimp only [c₀]; rw [hτ]; exact (yonedaEquiv_precomp_obj (SimplexCategory.σ (0 : Fin 2)) σ_base 0).trans hb₀
  have hc₁ : c₁ = b₀ := by
    dsimp only [c₁]; rw [hτ]; exact (yonedaEquiv_precomp_obj (SimplexCategory.σ (0 : Fin 2)) σ_base 1).trans hb₀
  have hc₂ : c₂ = b₂ := by
    dsimp only [c₂]; rw [hτ]; exact yonedaEquiv_precomp_obj (SimplexCategory.σ (0 : Fin 2)) σ_base 2
  have hCast : ∀ (k : ambientOppositeQuasicategories.{u + 1}) (hk : k = b₀)
      {p q₁ q₂ r : (ambientMarkedValue k).obj _⦋0⦌}
      (G₀₂ : (ambientMarkedValue k).obj.Edge p q₂)
      (Gα : (ambientMarkedValue k).obj.Edge q₂ r)
      (G₀₁ : (ambientMarkedValue k).obj.Edge p q₁)
      (G₁₂ : (ambientMarkedValue k).obj.Edge q₁ r),
      SSet.HomotopyCategory.homMk G₀₂ ≫ SSet.HomotopyCategory.homMk Gα =
        SSet.HomotopyCategory.homMk G₀₁ ≫ SSet.HomotopyCategory.homMk G₁₂ →
      (G₀₂.map (eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hk))).edge = E₀₂.edge →
      (G₀₁.map (eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hk))).edge = E₀₁.edge →
      (G₁₂.map (eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hk))).edge = E₁₂.edge →
      (∃ w, (Gα.map (eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hk))).edge =
        (SSet.Edge.id w).edge) →
      SSet.HomotopyCategory.homMk E₀₁ ≫ SSet.HomotopyCategory.homMk E₁₂ =
        SSet.HomotopyCategory.homMk E₀₂ := by
    rintro k hk p q₁ q₂ r G₀₂ Gα G₀₁ G₁₂ hSq' h2 h01 h12 ⟨w, hw⟩
    subst hk
    have hw' : Gα.edge = (SSet.Edge.id w).edge := by simpa using hw
    have hSrcW : q₂ = w := Gα.src_eq.symm.trans ((congrArg ((ambientMarkedValue k).obj.δ 1) hw').trans
      (SSet.Edge.id w).src_eq)
    have hTgtW : r = w := Gα.tgt_eq.symm.trans ((congrArg ((ambientMarkedValue k).obj.δ 0) hw').trans
      (SSet.Edge.id w).tgt_eq)
    subst hSrcW; subst hTgtW
    have hIdα : Gα = SSet.Edge.id r := by cases Gα; cases hw'; rfl
    subst hIdα
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hSq'
    have h2' : G₀₂.edge = E₀₂.edge := by simpa using h2
    have h01' : G₀₁.edge = E₀₁.edge := by simpa using h01
    have h12' : G₁₂.edge = E₁₂.edge := by simpa using h12
    have hp : p = a := G₀₂.src_eq.symm.trans ((congrArg ((ambientMarkedValue k).obj.δ 1) h2').trans E₀₂.src_eq)
    have hr : r = d := G₀₂.tgt_eq.symm.trans ((congrArg ((ambientMarkedValue k).obj.δ 0) h2').trans E₀₂.tgt_eq)
    have hq1 : q₁ = c := G₀₁.tgt_eq.symm.trans ((congrArg ((ambientMarkedValue k).obj.δ 0) h01').trans E₀₁.tgt_eq)
    subst hp; subst hr; subst hq1
    have he2 : G₀₂ = E₀₂ := by cases G₀₂; cases E₀₂; cases h2'; rfl
    have he01 : G₀₁ = E₀₁ := by cases G₀₁; cases E₀₁; cases h01'; rfl
    have he12 : G₁₂ = E₁₂ := by cases G₁₂; cases E₁₂; cases h12'; rfl
    rw [← he01, ← he12, ← he2]; exact hSq'.symm
  refine hCast c₀ hc₀ F₀₂ Fα F₀₁ F₁₂ hSq ?_ ?_ ?_ ?_
  · rw [SSet.Edge.map_edge, hF₀₂, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans, h₀₂,
      Equiv.apply_symm_apply]
  · rw [SSet.Edge.map_edge, hF₀₁, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans, h₀₁,
      Equiv.apply_symm_apply]
  · rw [SSet.Edge.map_edge, hF₁₂, ← SSet.yonedaEquiv_comp, Category.assoc]
    have hF01Id := σ0_base_edge01_id σ_base b₀ hb₀ (τ ≫ ambientUniversalProjection.{u + 1}.hom) hτ
      hc₀ hc₁
    have hTrans12 : (straightenedEdge (stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
        eqToHom (congrArg ambVal
          (show (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 3) ≫ τ) ≫
              ambientUniversalProjection.{u + 1}.hom)).obj ⟨⟨0⟩⟩ = c₁ by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.δ (0 : Fin 3))
              (τ ≫ ambientUniversalProjection.{u + 1}.hom) 0))) ≫
        eqToHom (congrArg ambVal hc₁) =
        SSet.yonedaEquiv.symm E₁₂.edge := by
      rw [Category.assoc, eqToHom_trans]; exact h₁₂
    exact (congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) hF01Id).trans hTrans12)).trans
      (Equiv.apply_symm_apply _ _)
  · -- `triangleHomotopy` of `stdSimplex.σ 0 ≫ σ_base` is degenerate (`stdSimplex.σ 0 ≫ v₀₁`),
    -- so `Fα` is a degenerate edge (`Edge.id w`)!
    let v₀₁ : (Δ[0] : SSet.{u + 2}) ⟶ (b₀ ⟶[SSet.{u + 2}] b₂) :=
      thickeningVertexOfPath (thickeningEndpointPath
        (⟨0⟩ : ULift.{u + 2} (Fin 2)) ⟨1⟩ (by decide) :
        (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 2}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) ≫
      (SSet.yonedaEquiv σ_base).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
      eqToHom (congrArg₂ (fun p q : ambientOppositeQuasicategories.{u + 1} ↦
        (p ⟶[SSet.{u + 2}] q)) hb₀ rfl)
    let x₂ : (Δ[0] : SSet.{u + 2}) ⟶ (ambientMarkedValue c₂).obj :=
      straightenedVertex (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫ τ) ≫
        eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj)
          (by
            rw [Category.assoc]
            exact yonedaEquiv_precomp_obj (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
              (τ ≫ ambientUniversalProjection.{u + 1}.hom) 0))
    let z : (ambientMarkedValue b₀).obj _⦋0⦌ :=
      SSet.yonedaEquiv ((x₂ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hc₂)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (catInfinity.homVertexEquiv b₂.unop b₀.unop (SSet.yonedaEquiv v₀₁)))
    refine ⟨z, ?_⟩
    rw [SSet.Edge.map_edge, hFα, ← SSet.yonedaEquiv_comp]
    have hTri : triangleHomotopy (SSet.yonedaEquiv (τ ≫ ambientUniversalProjection.{u + 1}.hom)) rfl rfl ≫
        eqToHom (congrArg₂ ambHom hc₀ hc₂) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ v₀₁ :=
      σ0_base_triangleHomotopy σ_base b₀ hb₀ (τ ≫ ambientUniversalProjection.{u + 1}.hom) hτ hc₀ hc₂
    have hActDeg : ∀ (k₀ k₂ : ambientOppositeQuasicategories.{u + 1}) (hk₀ : k₀ = b₀) (hk₂ : k₂ = b₂)
        (g : (Δ[1] : SSet.{u + 2}) ⟶ ambHom k₀ k₂),
        g ≫ eqToHom (congrArg₂ ambHom hk₀ hk₂) =
          stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ v₀₁ →
        ∀ (w : (Δ[0] : SSet.{u + 2}) ⟶ ambVal k₂),
        (lift g (stdSimplex.isTerminalObj₀.from Δ[1] ≫ w ≫
            eqToHom (ambientMarkedEvaluation_value_eq k₂).symm) ≫
          ambientMarkedEvaluation.{u + 1}.diagram.presheaf.action k₀ k₂ ≫
          eqToHom (ambientMarkedEvaluation_value_eq k₀)) ≫
          eqToHom (congrArg ambVal hk₀) =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫
          (w ≫ eqToHom (congrArg ambVal hk₂)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (catInfinity.homVertexEquiv b₂.unop b₀.unop (SSet.yonedaEquiv v₀₁)) := by
      rintro k₀ k₂ hk₀ hk₂ g hg w
      cases hk₀; cases hk₂
      simp only [eqToHom_refl, Category.comp_id] at hg ⊢
      rw [hg]
      have hAct := ambientMarkedEvaluation_action_vertex (x := b₀) (y := b₂) v₀₁
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) ≫ w)
      simpa only [eqToHom_refl, Category.comp_id, Category.assoc] using hAct
    rw [hActDeg c₀ c₂ hc₀ hc₂ _ hTri x₂]
    have hσ0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 2}) = stdSimplex.σ (0 : Fin 1) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hz : ((x₂ ≫ eqToHom (congrArg (fun k ↦ (ambientMarkedValue k).obj) hc₂)) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map
          (catInfinity.homVertexEquiv b₂.unop b₀.unop (SSet.yonedaEquiv v₀₁))) =
        SSet.yonedaEquiv.symm z := (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    rw [hσ0, hz]
    exact (stdSimplex.yonedaEquiv_σ_comp (SSet.yonedaEquiv.symm z) 0).trans
      (congrArg ((ambientMarkedValue b₀).obj.σ 0) (Equiv.apply_symm_apply _ z))

end

end HigherToposTheory.EtaleRepresentableUniversal
