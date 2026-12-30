module

import all HigherToposTheory.Chapter6.ArrowPullbacks
import LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne
import HigherToposTheory.Chapter1.SimplicialJoin
import HigherToposTheory.Chapter1.SimplicialOvercategories
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter7.YonedaPathComponents
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonTriangleTetrahedra
import all HigherToposTheory.Chapter6.SquareCorners
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter7.PullbackSquareFibres
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

section
/-!
The three-tetrahedron prism gluing helper `prismGlue` adapts `TrianglePrismGluing` over
Joël Riou's `prodStdSimplex₁` filtration (`Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplexOne`,
Apache-2.0).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open scoped Simplicial

universe v

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Arr (C : SSet.{v}) := (ihom Δ[1]).obj C

local notation "I" => Δ[1]
private theorem swapTurnTriangle (i : Fin 2) :
    squareTriangle.{v} i ≫ (β_ I I).hom = squareTriangle (1 - i) := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Three-tetrahedron gluing on `Δ[2] ⊗ Δ[1]` -/

section PrismGlue
open prodStdSimplex₁

private def prismCell (i : Fin 3) : (Δ[3] : SSet.{v}) ⟶ (Δ[2] : SSet.{v}) ⊗ Δ[1] :=
  SSet.yonedaEquiv.symm (nonDegenerateEquiv (p := 2) i).val

private theorem prismCover {n : SimplexCategoryᵒᵖ} (z : ((Δ[2] : SSet.{v}) ⊗ Δ[1]).obj n) :
    ∃ (i : Fin 3) (x : (Δ[3] : SSet.{v}).obj n), (prismCell i).app n x = z := by
  have h : z ∈ (filtration (Fin.last 2)).obj n := by rw [filtration_last]; trivial
  simp only [filtration, Subfunctor.iSup_obj, Set.mem_iUnion] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i.val, ?_⟩
  change z ∈ (Subcomplex.range (prismCell i.val)).obj n
  rwa [prismCell, Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]

private def prismCoord (i : Fin 3) (k : Fin 4) : Fin 3 × Fin 2 :=
  ((SimplexCategory.σ i).toOrderHom k, SSet.stdSimplex.objMk₁.{0} (n := 3) i.succ.castSucc k)

private theorem prismAtVertex {n : ℕ} (i : Fin 3) (x : (Δ[3] : SSet.{v}) _⦋n⦌)
    (k : Fin (n + 1)) :
    (((prismCell i).app _ x).1 k, ((prismCell i).app _ x).2 k) = prismCoord i (x k) :=
  rfl

private theorem prismSame {n : ℕ} {i j : Fin 3} {x y : (Δ[3] : SSet.{v}) _⦋n⦌}
    (h : (prismCell i).app _ x = (prismCell j).app _ y) : x = y := by
  have hcoord : ∀ (i j : Fin 3) (a b : Fin 4), prismCoord i a = prismCoord j b → a = b := by
    decide
  exact SSet.stdSimplex.ext _ _ fun k ↦
    hcoord i j _ _ (by rw [← prismAtVertex, ← prismAtVertex, h])

private theorem prismAcross {X : SSet.{v}} (t : Fin 3 → ((Δ[3] : SSet.{v}) ⟶ X))
    {n : ℕ} {i j : Fin 3} {x : (Δ[3] : SSet.{v}) _⦋n⦌}
    (h : (prismCell i).app _ x = (prismCell j).app _ x) (d : Fin 4)
    (hd : ∀ k, prismCoord i k = prismCoord j k →
      (SimplexCategory.δ d).toOrderHom (prismCoord i k).1 = k)
    {a b : Fin 3} (e : stdSimplex.δ d ≫ t a = stdSimplex.δ d ≫ t b) :
    (t a).app _ x = (t b).app _ x := by
  let y := ((prismCell i).app _ x).1
  have hy : (stdSimplex.δ d).app _ y = x := by
    apply SSet.stdSimplex.ext
    intro k
    exact hd (x k) (by rw [← prismAtVertex, ← prismAtVertex, h])
  rw [← hy]
  exact congrArg (fun f ↦ f.app _ y) e

private theorem prismGlue {X : SSet.{v}} (t : Fin 3 → ((Δ[3] : SSet.{v}) ⟶ X))
    (h₁ : stdSimplex.δ 1 ≫ t 0 = stdSimplex.δ 1 ≫ t 1)
    (h₂ : stdSimplex.δ 2 ≫ t 1 = stdSimplex.δ 2 ≫ t 2) :
    ∃ f : (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ X, ∀ i, prismCell i ≫ f = t i := by
  have compat {n : ℕ} {i j : Fin 3} {x y : (Δ[3] : SSet.{v}) _⦋n⦌}
      (h : (prismCell i).app _ x = (prismCell j).app _ y) : (t i).app _ x = (t j).app _ y := by
    obtain rfl := prismSame h
    have ordered (a b : Fin 3) (hab : a ≤ b)
        (he : (prismCell a).app _ x = (prismCell b).app _ x) :
        (t a).app _ x = (t b).app _ x := by
      obtain rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
          a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 0 ∧ b = 2 := by omega
      · rfl
      · exact prismAcross t he 1 (by decide) h₁
      · exact prismAcross t he 2 (by decide) h₂
      · exact (prismAcross t he 1 (by decide) h₁).trans (prismAcross t he 2 (by decide) h₂)
    rcases le_total i j with e | e
    · exact ordered i j e h
    · exact (ordered j i e h.symm).symm
  choose idx sx hsx using @prismCover.{v}
  let val (n : SimplexCategoryᵒᵖ) (z : ((Δ[2] : SSet.{v}) ⊗ Δ[1]).obj n) :=
    (t (idx z)).app n (sx z)
  have eval (n : SimplexCategoryᵒᵖ) (j : Fin 3) (y : (Δ[3] : SSet.{v}).obj n) :
      val n ((prismCell j).app n y) = (t j).app n y :=
    compat (n := n.unop.len) (hsx _)
  refine ⟨{ app := fun n ↦ TypeCat.ofHom (val n)
            naturality := fun n m a ↦ by
              ext z
              change val m (((Δ[2] : SSet.{v}) ⊗ Δ[1]).map a z) = X.map a (val n z)
              obtain ⟨j, y, rfl⟩ := prismCover z
              rw [← (prismCell j).naturality_apply a y, eval, eval,
                (t j).naturality_apply] },
    fun j ↦ by ext n y; exact eval _ j y⟩

private theorem prismGlue3 {X : SSet.{v}} (C₀ C₁ C₂ : (Δ[3] : SSet.{v}) ⟶ X)
    (h₁ : stdSimplex.δ 1 ≫ C₀ = stdSimplex.δ 1 ≫ C₁)
    (h₂ : stdSimplex.δ 2 ≫ C₁ = stdSimplex.δ 2 ≫ C₂) :
    ∃ P : (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ X,
      prismCell 0 ≫ P = C₀ ∧ prismCell 1 ≫ P = C₁ ∧ prismCell 2 ≫ P = C₂ := by
  let t : Fin 3 → ((Δ[3] : SSet.{v}) ⟶ X) := fun i ↦
    if i = 0 then C₀ else if i = 1 then C₁ else C₂
  obtain ⟨P, hP⟩ := prismGlue t h₁ h₂
  exact ⟨P, hP 0, hP 1, hP 2⟩

private theorem prismCell_top : stdSimplex.δ 0 ≫ prismCell.{v} 0 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> decide

private theorem prismCell_side01 :
    stdSimplex.δ 3 ≫ prismCell.{v} 0 = triangle01 ≫ stdSimplex.δ 2 ▷ Δ[1] ∧
    stdSimplex.δ 3 ≫ prismCell.{v} 1 = triangle10 ≫ stdSimplex.δ 2 ▷ Δ[1] := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext <;> decide

private theorem prismCell_side12 :
    stdSimplex.δ 0 ≫ prismCell.{v} 1 = triangle01 ≫ stdSimplex.δ 0 ▷ Δ[1] ∧
    stdSimplex.δ 0 ≫ prismCell.{v} 2 = triangle10 ≫ stdSimplex.δ 0 ▷ Δ[1] := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext <;> decide

private theorem prismCell_side02 :
    stdSimplex.δ 2 ≫ prismCell.{v} 0 = triangle01 ≫ stdSimplex.δ 1 ▷ Δ[1] ∧
    stdSimplex.δ 1 ≫ prismCell.{v} 2 = triangle10 ≫ stdSimplex.δ 1 ▷ Δ[1] := by
  constructor <;> apply CartesianMonoidalCategory.hom_ext <;> decide

end PrismGlue

private theorem squareTriangle_zero_eq :
    squareTriangle.{v} 0 = triangle01 := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem squareTriangle_one_eq :
    squareTriangle.{v} 1 = triangle10 := by
  apply SSet.yonedaEquiv.injective
  apply prodStdSimplex.objEquiv.injective
  apply DFunLike.ext
  intro j
  fin_cases j <;> rfl

private theorem triangle10_braiding :
    triangle10.{v} ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = triangle01 := by
  rw [← squareTriangle_one_eq, swapTurnTriangle 1,
    show (1 : Fin 2) - 1 = 0 from rfl, squareTriangle_zero_eq]

private theorem triangle01_braiding :
    triangle01.{v} ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = triangle10 := by
  rw [← squareTriangle_zero_eq, swapTurnTriangle 0,
    show (1 : Fin 2) - 0 = 1 from rfl, squareTriangle_one_eq]

private theorem prismSwappedFace {C : SSet.{v}} (P : (Δ[2] : SSet.{v}) ⊗ Δ[1] ⟶ C)
    (k : Fin 3) {a b : (Arr C) _⦋0⦌} (E : Edge a b)
    (h10 : triangle10 ≫ (stdSimplex.δ k ▷ Δ[1]) ≫ P =
      triangle01 ≫ uncurry (SSet.yonedaEquiv.symm E.edge))
    (h01 : triangle01 ≫ (stdSimplex.δ k ▷ Δ[1]) ≫ P =
      triangle10 ≫ uncurry (SSet.yonedaEquiv.symm E.edge)) :
    (Arr C).δ k (SSet.yonedaEquiv (curry ((β_ (Δ[1] : SSet.{v}) Δ[2]).hom ≫ P))) = E.edge := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, BraidedCategory.braiding_naturality_right_assoc]
  apply SimplicialSquareGluing.isPushout.hom_ext
  · rw [← Category.assoc, triangle10_braiding]
    exact h01
  · rw [← Category.assoc, triangle01_braiding]
    exact h10

/-- Glue three 3-simplices `(C₀, C₁, C₂)` in `C` into a composition 2-simplex in `Arr C` with
prescribed target-endpoint 2-simplex `δ 0 ≫ C₀`. -/
private theorem arrowComp_of_threeTetrahedra {C : SSet.{v}}
    {v₀ v₁ v₂ : (Arr C) _⦋0⦌} (F : Edge v₀ v₁) (G : Edge v₁ v₂) (K : Edge v₀ v₂)
    (C₀ C₁ C₂ : (Δ[3] : SSet.{v}) ⟶ C)
    (h01 : stdSimplex.δ 1 ≫ C₀ = stdSimplex.δ 1 ≫ C₁)
    (h12 : stdSimplex.δ 2 ≫ C₁ = stdSimplex.δ 2 ≫ C₂)
    (hF10 : stdSimplex.δ 3 ≫ C₀ = triangle10 ≫ uncurry (SSet.yonedaEquiv.symm F.edge))
    (hF01 : stdSimplex.δ 3 ≫ C₁ = triangle01 ≫ uncurry (SSet.yonedaEquiv.symm F.edge))
    (hG10 : stdSimplex.δ 0 ≫ C₁ = triangle10 ≫ uncurry (SSet.yonedaEquiv.symm G.edge))
    (hG01 : stdSimplex.δ 0 ≫ C₂ = triangle01 ≫ uncurry (SSet.yonedaEquiv.symm G.edge))
    (hK10 : stdSimplex.δ 2 ≫ C₀ = triangle10 ≫ uncurry (SSet.yonedaEquiv.symm K.edge))
    (hK01 : stdSimplex.δ 1 ≫ C₂ = triangle01 ≫ uncurry (SSet.yonedaEquiv.symm K.edge)) :
    ∃ τ : Edge.CompStruct F G K,
      SSet.yonedaEquiv.symm (τ.map (arrowEndpoint C 1)).simplex = stdSimplex.δ 0 ≫ C₀ := by
  obtain ⟨P, hP₀, hP₁, hP₂⟩ := prismGlue3 C₀ C₁ C₂ h01 h12
  generalize hQ : curry ((β_ (Δ[1] : SSet.{v}) Δ[2]).hom ≫ P) = Q
  have hd₂ : (Arr C).δ 2 (SSet.yonedaEquiv Q) = F.edge := by
    rw [← hQ]
    exact prismSwappedFace P 2 F
      (by rw [← Category.assoc, ← prismCell_side01.2, Category.assoc, hP₁, hF01])
      (by rw [← Category.assoc, ← prismCell_side01.1, Category.assoc, hP₀, hF10])
  have hd₀ : (Arr C).δ 0 (SSet.yonedaEquiv Q) = G.edge := by
    rw [← hQ]
    exact prismSwappedFace P 0 G
      (by rw [← Category.assoc, ← prismCell_side12.2, Category.assoc, hP₂, hG01])
      (by rw [← Category.assoc, ← prismCell_side12.1, Category.assoc, hP₁, hG10])
  have hd₁ : (Arr C).δ 1 (SSet.yonedaEquiv Q) = K.edge := by
    rw [← hQ]
    exact prismSwappedFace P 1 K
      (by rw [← Category.assoc, ← prismCell_side02.2, Category.assoc, hP₂, hK01])
      (by rw [← Category.assoc, ← prismCell_side02.1, Category.assoc, hP₀, hK10])
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv Q) hd₂ hd₀ hd₁, ?_⟩
  change SSet.yonedaEquiv.symm ((arrowEndpoint C 1).app (op ⦋2⦌) (SSet.yonedaEquiv Q)) = _
  rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, ← hQ,
    curry_arrowEndpoint, ← Category.assoc, ← ι₁_braiding_eq_leftCylinderEndpoint,
    Category.assoc, Category.assoc, SymmetricCategory.symmetry_assoc, ← prismCell_top,
    Category.assoc, hP₀]

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section

/-- The join construction from YonedaPathComponents with the actual 2-simplex retained. -/
private theorem exists_underEdge_exact {C : SSet.{u}} {x y z : C _⦋0⦌} {a : Edge x y}
    {r : Edge y z} {b : Edge x z} (t : Edge.CompStruct a r b) :
    ∃ l : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) x),
      l ≫ underProjection x = SSet.yonedaEquiv.symm r.edge ∧
        stdSimplex.δ (1 : Fin 2) ≫ l = underPointOfEdge a ∧
        stdSimplex.δ (0 : Fin 2) ≫ l = underPointOfEdge b ∧
        (underJoin x _ l).val = (simplicialJoinStdIso 0 1).hom ≫ SSet.yonedaEquiv.symm t.simplex := by
  let T := (simplicialJoinStdIso.{u} 0 1).hom ≫ SSet.yonedaEquiv.symm t.simplex
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ T = SSet.const x := by
    have h : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso.{u} 0 1).hom =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [HigherToposTheory.simplicialJoinStdIso_inl]
      exact (congrArg stdSimplex.map (by decide)).trans (Functor.map_comp _ _ _)
    dsimp only [T]
    rw [← Category.assoc, h, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂,
      stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq, SSet.yonedaEquiv_symm_zero]
  have hface (i : Fin 2) {w : C _⦋0⦌} (e : Edge x w) (he : C.δ i.succ t.simplex = e.edge) :
      stdSimplex.δ i ≫ (underJoin x Δ[1]).symm ⟨T, hinl⟩ = underPointOfEdge e := by
    apply (underJoin x _).injective
    apply Subtype.ext
    rw [underPointOfEdge, Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_naturality,
      Equiv.apply_symm_apply]
    have h := prefixedPointCoface.{u} i
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h
    dsimp only [T]
    rw [← Category.assoc, ← h, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, he]
  refine ⟨(underJoin x Δ[1]).symm ⟨T, hinl⟩, ?_, hface 1 a t.d₂, hface 0 b t.d₁,
    congrArg Subtype.val ((underJoin x _).apply_symm_apply ⟨T, hinl⟩)⟩
  rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← prefixedPointFreeEdge]
  dsimp only [T]
  rw [Category.assoc, Iso.inv_hom_id_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]

set_option backward.isDefEq.respectTransparency false

private def commaArrow {C D : SSet.{v}} (q : D ⟶ C) (x : C _⦋0⦌)
    (w : (pullback (underProjection x) q) _⦋0⦌) :
    Edge x (q.app (op ⦋0⦌) ((pullback.snd (underProjection x) q).app (op ⦋0⦌) w)) :=
  underArrow (SSet.const w ≫ pullback.fst (underProjection x) q)
    (by rw [Category.assoc, pullback.condition, SSet.const_comp]; rfl)

theorem comma_edge_homMk {C D : SSet.{v}} [C.Quasicategory] (q : D ⟶ C) (x : C _⦋0⦌)
    {w w' : (pullback (underProjection x) q) _⦋0⦌} (e : Edge w w') :
    homMk (commaArrow q x w) ≫ homMk ((e.map (pullback.snd (underProjection x) q)).map q) =
      homMk (commaArrow q x w') := by
  let fs := pullback.fst (underProjection x) q
  let pr := pullback.snd (underProjection x) q
  let l := SSet.yonedaEquiv.symm e.edge ≫ fs
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const w ≫ fs := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const w' ≫ fs := by
    rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hpt (z : (pullback (underProjection x) q) _⦋0⦌) :
      (SSet.const z ≫ fs : (Δ[0] : SSet.{v}) ⟶ _) ≫ underProjection x =
        SSet.const (q.app (op ⦋0⦌) (pr.app (op ⦋0⦌) z)) := by
    rw [Category.assoc, pullback.condition, SSet.const_comp]; rfl
  have t := underArrow_triangle l ((e.map pr).map q)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [h₀, hpt]) (by rw [h₁, hpt])
  have eq := HomotopyCategory.homMk_comp_homMk t
  simpa only [commaArrow, h₀, h₁] using eq

private theorem commaArrow_comp_proj {S M : SSet.{v}} [S.Quasicategory] [M.Quasicategory]
    (R : S ⟶ M) (H : S _⦋0⦌) (jU : M _⦋0⦌)
    {w w' : ((Over.pullback R).obj (Over.mk (underProjection jU))).left _⦋0⦌}
    (e : Edge w w')
    (hw : ((Over.pullback R).obj (Over.mk (underProjection jU))).hom.app (op ⦋0⦌) w = H)
    (hw' : ((Over.pullback R).obj (Over.mk (underProjection jU))).hom.app (op ⦋0⦌) w' = H)
    (g : Edge H H)
    (hg : (e.map ((Over.pullback R).obj (Over.mk (underProjection jU))).hom).edge = g.edge) :
    homMk ((commaArrow R jU w).ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw)) ≫
        (mapHomotopyCategory R).map (homMk g) =
      homMk ((commaArrow R jU w').ofEq rfl (congrArg (R.app (op ⦋0⦌)) hw')) := by
  have hcomma := comma_edge_homMk R jU e
  have hproj : ((e.map (pullback.snd (underProjection jU) R)).map R).edge = (g.map R).edge := by
    simp only [Edge.map_edge]
    exact congrArg (R.app (op ⦋1⦌)) hg
  have aux {p1 p2 q1 q2 : M _⦋0⦌}
      {x1 : Edge jU p1} {x2 : Edge p1 q1} {x3 : Edge jU q1}
      (h : homMk x1 ≫ homMk x2 = homMk x3) (hp : p1 = p2) (hq : q1 = q2)
      (x2' : Edge p2 q2) (hx2 : x2.edge = x2'.edge) :
      homMk (x1.ofEq rfl hp) ≫ homMk x2' = homMk (x3.ofEq rfl hq) := by
    subst hp; subst hq
    obtain rfl : x2 = x2' := Edge.ext hx2
    exact h
  exact (mapHomotopyCategory_map_homMk R g ▸
    aux hcomma (congrArg (R.app (op ⦋0⦌)) hw) (congrArg (R.app (op ⦋0⦌)) hw') (g.map R) hproj)

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialSquareGluing
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe v

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- From `PathFaces`: the two composition witnesses are the restrictions of the given square
through `triangle01` and `triangle10`, respectively, with their common diagonal edge. -/
private theorem exists_squareTriangles_faces {C : SSet.{v}} {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C}
    {x a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsSquareWithSides s xa xb ac bc) :
    ∃ (diag : Edge x c) (upper : Edge.CompStruct xb bc diag) (lower : Edge.CompStruct xa ac diag),
      SSet.yonedaEquiv.symm upper.simplex = triangle01 ≫ s ∧
      SSet.yonedaEquiv.symm lower.simplex = triangle10 ≫ s := by
  let l := triangle10 ≫ s
  let u := triangle01 ≫ s
  have h : stdSimplex.δ 1 ≫ l = stdSimplex.δ 1 ≫ u :=
    (δ₁_triangle10_assoc s).trans (δ₁_triangle01_assoc s).symm
  have hs' := glue_unique l u h s rfl rfl
  have h₂l : C.δ 2 (SSet.yonedaEquiv l) = xa.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horizontal0_glue l u h, ← hs']
    exact (congrArg SSet.yonedaEquiv hs.left.symm).trans (Equiv.apply_symm_apply _ _)
  have h₀l : C.δ 0 (SSet.yonedaEquiv l) = ac.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← vertical1_glue l u h, ← hs']
    exact (congrArg SSet.yonedaEquiv hs.bottom.symm).trans (Equiv.apply_symm_apply _ _)
  have h₂u : C.δ 2 (SSet.yonedaEquiv u) = xb.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← vertical0_glue l u h, ← hs']
    exact (congrArg SSet.yonedaEquiv hs.top.symm).trans (Equiv.apply_symm_apply _ _)
  have h₀u : C.δ 0 (SSet.yonedaEquiv u) = bc.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horizontal1_glue l u h, ← hs']
    exact (congrArg SSet.yonedaEquiv hs.right.symm).trans (Equiv.apply_symm_apply _ _)
  have h₁ : C.δ 1 (SSet.yonedaEquiv u) = C.δ 1 (SSet.yonedaEquiv l) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, h]
  let diag : Edge x c := Edge.mk (C.δ 1 (SSet.yonedaEquiv l))
    ((SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) _).trans (h₂l ▸ xa.src_eq))
    ((SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) _).symm.trans (h₀l ▸ ac.tgt_eq))
  exact ⟨diag, Edge.CompStruct.mk _ h₂u h₀u h₁, Edge.CompStruct.mk _ h₂l h₀l rfl,
    SSet.yonedaEquiv.symm_apply_apply u, SSet.yonedaEquiv.symm_apply_apply l⟩



/-! For HTT 6.3.5.25 (pp. 630–631), lift the chosen square, including the
path at the tautological point. The two initial objects are in the actual
comma categories of the restriction, one at each endpoint. -/

namespace GenericLift

variable {C D : SSet.{v}} (R : C ⟶ D) {j : D _⦋0⦌} {H K F G : C _⦋0⦌}

private abbrev Q (j : D _⦋0⦌) := pullback (underProjection j) R

/-- The object of (j ↓ R) specified by the actual edge k. -/
def point (k : Edge j (R.app (op ⦋0⦌) H)) : (Q R j) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (underPointOfEdge k) (SSet.const H)
    ((underPointOfEdge_projection k).trans (SSet.const_comp H R).symm))

private theorem point_proj (k : Edge j (R.app (op ⦋0⦌) H)) :
    (pullback.snd (underProjection j) R).app (op ⦋0⦌) (point R k) = H := by
  rw [point, ← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]

private theorem point_fst (k : Edge j (R.app (op ⦋0⦌) H)) :
    SSet.const (X := Δ[0]) (point R k) ≫ pullback.fst (underProjection j) R =
      underPointOfEdge k := by
  rw [← SSet.yonedaEquiv_symm_zero (point R k), point, Equiv.symm_apply_apply, pullback.lift_fst]

variable {a : Edge j (R.app (op ⦋0⦌) H)} {b : Edge j (R.app (op ⦋0⦌) K)}

/-- Record both projections of a comma edge. The first remembers the whole
triangle, including the path between the two composites. -/
private theorem liftTriangle {r : Edge H K} (t : Edge.CompStruct a (r.map R) b) :
    ∃ l : Edge (point R a) (point R b),
      (l.map (pullback.snd (underProjection j) R)).edge = r.edge ∧
      (simplicialJoinStdIso 0 1).inv ≫
        (underJoin j _ (SSet.yonedaEquiv.symm l.edge ≫ pullback.fst (underProjection j) R)).val =
          SSet.yonedaEquiv.symm t.simplex := by
  obtain ⟨u, hu, hu₁, hu₀, ht⟩ := exists_underEdge_exact t
  let m : (Δ[1] : SSet.{v}) ⟶ Q R j :=
    pullback.lift u (SSet.yonedaEquiv.symm r.edge)
      (hu.trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  have src : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.yonedaEquiv.symm (point R a) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show m ≫ pullback.fst _ _ = u from pullback.lift_fst _ _ _,
        hu₁, SSet.yonedaEquiv_symm_zero, point_fst]
    · rw [Category.assoc, show m ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
        r.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, point_proj,
        SSet.yonedaEquiv_symm_zero]
  have tgt : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.yonedaEquiv.symm (point R b) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show m ≫ pullback.fst _ _ = u from pullback.lift_fst _ _ _,
        hu₀, SSet.yonedaEquiv_symm_zero, point_fst]
    · rw [Category.assoc, show m ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
        r.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp, point_proj,
        SSet.yonedaEquiv_symm_zero]
  let l : Edge (point R a) (point R b) := Edge.mk (SSet.yonedaEquiv m)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, src, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, tgt, Equiv.apply_symm_apply])
  refine ⟨l, ?_, ?_⟩
  · change (pullback.snd (underProjection j) R).app _ (SSet.yonedaEquiv m) = _
    rw [← SSet.yonedaEquiv_comp, show m ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
      Equiv.apply_symm_apply]
  · have hl : SSet.yonedaEquiv.symm l.edge = m := Equiv.symm_apply_apply _ _
    rw [hl, show m ≫ pullback.fst _ _ = u from pullback.lift_fst _ _ _, ht, Iso.inv_hom_id_assoc]

/-- The base edge of a morphism between specified points. -/
private def proj (l : Edge (point R a) (point R b)) : Edge H K :=
  (l.map (pullback.snd (underProjection j) R)).ofEq (point_proj R a) (point_proj R b)

/-- For the lower component only, passing to its triangle suffices. -/
private theorem lower (ha : IsInitial _ (point R a)) (b : Edge j (R.app (op ⦋0⦌) K)) :
    ∃ g : Edge H K, Nonempty (Edge.CompStruct a (g.map R) b) := by
  obtain ⟨l, h₁, h₀⟩ := ha.exists_hom (point R b)
  let e : Edge (point R a) (point R b) := ⟨l, h₁, h₀⟩
  let u := SSet.yonedaEquiv.symm e.edge ≫ pullback.fst (underProjection j) R
  have u₁ : stdSimplex.δ (1 : Fin 2) ≫ u = underPointOfEdge a := by
    unfold u
    rw [← Category.assoc, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, point_fst]
  have u₀ : stdSimplex.δ (0 : Fin 2) ≫ u = underPointOfEdge b := by
    unfold u
    rw [← Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, point_fst]
  have hu : u ≫ underProjection j = SSet.yonedaEquiv.symm ((proj R e).map R).edge := by
    dsimp only [u]
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    rfl
  have t := underArrow_triangle u ((proj R e).map R) hu
    (by rw [u₁, underPointOfEdge_projection]) (by rw [u₀, underPointOfEdge_projection])
  refine ⟨proj R e, ?_⟩
  simpa only [u₁, u₀, underArrow_pointOfEdge] using Nonempty.intro t

/-- The long comma edge is chosen once, and used literally by both triangles. -/
private theorem fill [C.Quasicategory] [D.Quasicategory]
    {w : Edge j (R.app (op ⦋0⦌) F)} {z : Edge j (R.app (op ⦋0⦌) G)}
    (ha : IsInitial _ (point R a))
    (ab : Edge (point R a) (point R b)) (bz : Edge (point R b) (point R z))
    (wz : Edge (point R w) (point R z)) :
    ∃ (aw : Edge (point R a) (point R w)) (az : Edge (point R a) (point R z)),
      Nonempty (Edge.CompStruct ab bz az) ∧ Nonempty (Edge.CompStruct aw wz az) := by
  have : (Q R j).Quasicategory := quasicategory_of_leftFibrations
    (leftFibrations.pullback_snd _ R ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) j))))
  obtain ⟨l, h₁, h₀⟩ := ha.exists_hom (point R w)
  let aw : Edge (point R a) (point R w) := ⟨l, h₁, h₀⟩
  obtain ⟨az, haz⟩ := exists_edge_of_homotopyCategory_hom (homMk ab ≫ homMk bz)
  obtain ⟨hi⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 ha).isInitial_homotopyCategory
  exact ⟨aw, az, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq haz.symm,
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (hi.hom_ext _ _)⟩


/-- Reading a face through the cone point just shifts the coface by one. -/
private theorem coneFace (u : (Δ[2] : SSet.{v}) ⟶
    simplicialUndercategory (SSet.const (X := Δ[0]) j)) (i : Fin 3) :
    stdSimplex.δ i.succ ≫ (simplicialJoinStdIso 0 2).inv ≫ (underJoin j _ u).val =
      (simplicialJoinStdIso 0 1).inv ≫ (underJoin j _ (stdSimplex.δ i ≫ u)).val := by
  have hi : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i) =
      SimplexCategory.δ i.succ := by fin_cases i <;> decide
  have he := HigherToposTheory.simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
  rw [CategoryTheory.Functor.map_id, hi] at he
  change simplicialJoinBifunctor.map (CategoryTheory.Prod.mkHom (𝟙 (Δ[0] : SSet.{v}))
    (stdSimplex.δ i)) ≫ (simplicialJoinStdIso 0 2).hom =
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.δ i.succ at he
  rw [simplicialUndercategoryHomEquiv_naturality, Iso.eq_inv_comp, ← Category.assoc, ← he,
    Category.assoc, Iso.hom_inv_id_assoc]

private def cone {n : ℕ} (x : (Q R j) _⦋n⦌) : (Δ[0 + n + 1] : SSet.{v}) ⟶ D :=
  (simplicialJoinStdIso 0 n).inv ≫
    (underJoin j _ (SSet.yonedaEquiv.symm x ≫ pullback.fst (underProjection j) R)).val

private theorem cone_side (x : (Q R j) _⦋2⦌) (i : Fin 3) :
    stdSimplex.δ i.succ ≫ cone R x = cone R ((Q R j).δ i x) := by
  unfold cone
  rw [coneFace, ← Category.assoc (stdSimplex.δ i), stdSimplex.δ_comp_yonedaEquiv_symm]

private theorem cone_base (x : (Q R j) _⦋2⦌) :
    stdSimplex.δ (0 : Fin 4) ≫ cone R x =
      SSet.yonedaEquiv.symm ((pullback.snd (underProjection j) R).app (op ⦋2⦌) x) ≫ R := by
  have h : stdSimplex.δ (0 : Fin 4) ≫ (simplicialJoinStdIso.{v} 0 2).inv =
      simplicialJoinInr (Δ[0] : SSet.{v}) Δ[2] := by
    rw [Iso.comp_inv_eq, HigherToposTheory.simplicialJoinStdIso_inr]
    exact congrArg SSet.stdSimplex.map (by decide)
  rw [cone, ← Category.assoc, h, ← simplicialUndercategoryProjection_homEquiv,
    Category.assoc, pullback.condition, ← Category.assoc, SSet.yonedaEquiv_symm_comp]

/-- Project a comma triangle with the endpoints and the two short edges
specified in the original category. -/
private def projected {z : Edge j (R.app (op ⦋0⦌) G)}
    {ab : Edge (point R a) (point R b)} {bz : Edge (point R b) (point R z)}
    {az : Edge (point R a) (point R z)}
    (t : Edge.CompStruct ab bz az) {r : Edge H K} {g : Edge K G}
    (hr : (ab.map (pullback.snd (underProjection j) R)).edge = r.edge)
    (hg : (bz.map (pullback.snd (underProjection j) R)).edge = g.edge) :
    Edge.CompStruct r g (proj R az) :=
  let t' := t.map (pullback.snd (underProjection j) R)
  ⟨t'.simplex, t'.d₂.trans hr, t'.d₀.trans hg, t'.d₁⟩


/-- The canonical point has exactly the given edge in the coordinates used
by the initiality criterion for the tautological component. -/
theorem point_arrow (k : Edge j (R.app (op ⦋0⦌) H)) :
    (commaArrow R j (point R k)).ofEq rfl
      (congrArg (R.app (op ⦋0⦌)) (point_proj R k)) = k := by
  apply Edge.ext
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 0 0).inv ≫
    (underJoin j _ (SSet.const (point R k) ≫ pullback.fst (underProjection j) R)).val) = k.edge
  rw [point_fst, underPointOfEdge, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc,
    Equiv.apply_symm_apply]


private abbrev Ar (C : SSet.{v}) := (ihom (Δ[1] : SSet.{v})).obj C
private abbrev post := (ihom (Δ[1] : SSet.{v})).map R
private abbrev ev {C : SSet.{v}} (u : (Ar C) _⦋0⦌) (i : Fin 2) :=
  (arrowEndpoint C i).app (op ⦋0⦌) u

variable {p : (Ar D) _⦋0⦌} {ρ α : (Ar C) _⦋0⦌}

/-- A component at the actual restricted vertex, with no change to its edge. -/
def component (c : Edge p ((post R).app (op ⦋0⦌) ρ)) (i : Fin 2) :
    Edge (ev p i) (R.app (op ⦋0⦌) (ev ρ i)) :=
  (c.map (arrowEndpoint D i)).ofEq rfl
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (LeanFormalizations.Quasicategories.arrowEndpoint_postcomp i R) (op ⦋0⦌)) ρ)

private theorem sides (c : Edge p ((post R).app (op ⦋0⦌) ρ)) :
    IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm c.edge)) (arrowVertexEdge p)
      (component R c 0) (component R c 1) ((arrowVertexEdge ρ).map R) := by
  refine HigherToposTheory.isSquareWithSides_uncurry c (xa := arrowVertexEdge p)
    (xb := component R c 0) (ac := component R c 1) (bc := (arrowVertexEdge ρ).map R)
    rfl rfl rfl ?_
  change R.app (op ⦋1⦌) (SSet.yonedaEquiv (edgeOfArrowVertex ρ)) =
    SSet.yonedaEquiv (edgeOfArrowVertex ((post R).app (op ⦋0⦌) ρ))
  rw [← SSet.yonedaEquiv_comp, edgeOfArrowVertex, edgeOfArrowVertex,
    ← SSet.yonedaEquiv_symm_comp, post, uncurry_natural_right, Category.assoc]

/-- Glue the two projected triangles without replacing either by a
representative of the same homotopy class. -/
private theorem square {β : Edge (ev ρ 0) (ev α 0)} {g : Edge (ev ρ 1) (ev α 1)}
    {d : Edge (ev ρ 0) (ev α 1)}
    (l : Edge.CompStruct (arrowVertexEdge ρ) g d)
    (r : Edge.CompStruct β (arrowVertexEdge α) d) :
    ∃ B : Edge ρ α, (B.map (arrowEndpoint C 1)).edge = g.edge ∧
      triangle10 ≫ uncurry (SSet.yonedaEquiv.symm B.edge) = SSet.yonedaEquiv.symm l.simplex ∧
      triangle01 ≫ uncurry (SSet.yonedaEquiv.symm B.edge) = SSet.yonedaEquiv.symm r.simplex := by
  let L := SSet.yonedaEquiv.symm l.simplex
  let U := SSet.yonedaEquiv.symm r.simplex
  have h : stdSimplex.δ (1 : Fin 3) ≫ L = stdSimplex.δ 1 ≫ U := by
    unfold L U
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, l.d₁, r.d₁]
  have hs : IsSquareWithSides (glue L U h) (arrowVertexEdge ρ) β g (arrowVertexEdge α) := by
    constructor
    · exact ((horizontal0_glue L U h).trans (by
        unfold L
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, l.d₂])).symm
    · exact ((vertical0_glue L U h).trans (by
        unfold U
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, r.d₂])).symm
    · exact ((vertical1_glue L U h).trans (by
        unfold L
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, l.d₀])).symm
    · exact ((horizontal1_glue L U h).trans (by
        unfold U
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, r.d₀])).symm
  obtain ⟨v, w, B, hB, hv, _, hg, hw⟩ :=
    HigherToposTheory.exists_edge_of_square hs.left hs.top hs.bottom hs.right
  obtain rfl : ρ = v := HigherToposTheory.arrowVertex_ext hv
  obtain rfl : α = w := HigherToposTheory.arrowVertex_ext hw
  refine ⟨B, hg.symm, ?_⟩
  rw [hB, uncurry_curry]
  exact ⟨triangle10_glue _ _ _, triangle01_glue _ _ _⟩


/-- The lower edge and its comparison triangle may be fixed in advance.
In particular the bottom equivalence classifying the original point can be
chosen before taking the fiber. -/
theorem withBottom [C.Quasicategory] [D.Quasicategory]
    (c : Edge p ((post R).app (op ⦋0⦌) ρ)) (s : Edge p ((post R).app (op ⦋0⦌) α))
    (ha : IsInitial _ (point R (component R c 0)))
    (g : Edge (ev ρ 1) (ev α 1))
    (η : Edge.CompStruct (component R c 1) (g.map R) (component R s 1)) :
    ∃ (B : Edge ρ α) (τ : Edge.CompStruct c (B.map (post R)) s),
      B.map (arrowEndpoint C 1) = g ∧ (τ.map (arrowEndpoint D 1)).simplex = η.simplex := by
  obtain ⟨b, top, bot, htop, hbot⟩ := exists_squareTriangles_faces (sides R c)
  obtain ⟨z, top', bot', htop', hbot'⟩ := exists_squareTriangles_faces (sides R s)
  obtain ⟨t, T, h₀, h₁, h₂, h₃⟩ := HigherToposTheory.RelativeHomotopyBoundary.fillTriangularComparison bot η bot'
  obtain ⟨ab, hab, fab⟩ := liftTriangle R top
  obtain ⟨bz, hbz, fbz⟩ := liftTriangle R t
  obtain ⟨wz, hwz, fwz⟩ := liftTriangle R top'
  obtain ⟨aw, az, ⟨l⟩, ⟨r⟩⟩ := fill R ha ab bz wz
  let L := projected R l hab hbz
  let U := projected R r (r := proj R aw) rfl hwz
  obtain ⟨B, hB, hL, hU⟩ := square L U
  have mapB : uncurry (SSet.yonedaEquiv.symm (B.map (post R)).edge) =
      uncurry (SSet.yonedaEquiv.symm B.edge) ≫ R := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, post, uncurry_natural_right]
  have left : stdSimplex.δ (0 : Fin 4) ≫ cone R l.simplex =
      triangle10 ≫ uncurry (SSet.yonedaEquiv.symm (B.map (post R)).edge) := by
    rw [mapB, ← Category.assoc, hL, cone_base]
    rfl
  have right : stdSimplex.δ (0 : Fin 4) ≫ cone R r.simplex =
      triangle01 ≫ uncurry (SSet.yonedaEquiv.symm (B.map (post R)).edge) := by
    rw [mapB, ← Category.assoc, hU, cone_base]
    rfl
  obtain ⟨τ, hτ⟩ := arrowComp_of_threeTetrahedra c (B.map (post R)) s T
    (cone R l.simplex) (cone R r.simplex)
    (h₁.trans ((cone_side R l.simplex 0).trans
      ((congrArg (cone R) l.d₀).trans fbz)).symm)
    (((cone_side R l.simplex 1).trans (congrArg (cone R) l.d₁)).trans
      ((cone_side R r.simplex 1).trans (congrArg (cone R) r.d₁)).symm)
    (h₃.trans hbot)
    ((cone_side R l.simplex 2).trans ((congrArg (cone R) l.d₂).trans (fab.trans htop)))
    left right (h₂.trans hbot')
    ((cone_side R r.simplex 0).trans ((congrArg (cone R) r.d₀).trans (fwz.trans htop')))
  exact ⟨B, τ, Edge.ext hB, SSet.yonedaEquiv.symm.injective (hτ.trans h₀)⟩

/-- Lift the square with its specified homotopy, using initiality at both endpoints. -/
theorem lift [C.Quasicategory] [D.Quasicategory]
    (c : Edge p ((post R).app (op ⦋0⦌) ρ)) (s : Edge p ((post R).app (op ⦋0⦌) α))
    (ha : IsInitial _ (point R (component R c 0)))
    (hb : IsInitial _ (point R (component R c 1))) :
    ∃ B : Edge ρ α, Nonempty (Edge.CompStruct c (B.map (post R)) s) := by
  obtain ⟨g, ⟨η⟩⟩ := lower R hb (component R s 1)
  obtain ⟨B, τ, _, _⟩ := withBottom R c s ha g η
  exact ⟨B, ⟨τ⟩⟩

/-- The equation in the homotopy category of arrows used for transport. -/
theorem lift_homMk [C.Quasicategory] [D.Quasicategory]
    (c : Edge p ((post R).app (op ⦋0⦌) ρ)) (s : Edge p ((post R).app (op ⦋0⦌) α))
    (ha : IsInitial _ (point R (component R c 0)))
    (hb : IsInitial _ (point R (component R c 1))) :
    ∃ B : Edge ρ α, homMk c ≫ homMk (B.map (post R)) = homMk s := by
  obtain ⟨B, ⟨τ⟩⟩ := lift R c s ha hb
  exact ⟨B, HomotopyCategory.homMk_comp_homMk τ⟩


end GenericLift
end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
