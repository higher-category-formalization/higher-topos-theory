module

import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport

/-! # Projecting an arrow triangle over a repeated base edge -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

private def castVertex {A B : SSet.{u + 1}} (K : A ⟶ B) {x y : A _⦋0⦌} (h : x = y) :
    HomotopyCategory.mk (K.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (K.app (op ⦋0⦌) y) :=
  eqToHom (congrArg HomotopyCategory.mk (congrArg (K.app (op ⦋0⦌) ·) h))

private def castVertexOfMapEq {A B : SSet.{u + 1}} {K L : A ⟶ B} (h : K = L)
    (v : A _⦋0⦌) :
    HomotopyCategory.mk (K.app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk (L.app (op ⦋0⦌) v) :=
  eqToHom (congrArg HomotopyCategory.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v))

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Project the triangle with base edges `id, e, e` and transport its slice vertices. -/
private theorem projected_arrowTriangle_comp
    {X : SSet.{u + 1}} [X.Quasicategory] {S Y : X _⦋0⦌} {e : Edge S Y}
    (α : Edge.CompStruct (Edge.id S) e e)
    (p : ArrowsOverTriangle α ⟶ ArrowsOver e)
    (hp₀ : ArrowsOverTriangle.ofVertex₀ α ≫ p = ArrowsOver.ofSource e)
    (hp₁ : ArrowsOverTriangle.ofVertex₁ α ≫ p = ArrowsOver.ofSource e)
    (hp₂ : ArrowsOverTriangle.ofVertex₂ α ≫ p = ArrowsOver.ofTarget e)
    (hp₁₂ : ArrowsOverTriangle.ofEdge₁₂ α ≫ p = 𝟙 (ArrowsOver e))
    (hp₀₂ : ArrowsOverTriangle.ofEdge₀₂ α ≫ p = 𝟙 (ArrowsOver e))
    {x₀ x₁ x₁' x₀' : (sliceAt X S) _⦋0⦌} {y₂ y₂' : (sliceAt X Y) _⦋0⦌}
    (hx₀ : x₀ = x₀') (hx₁ : x₁ = x₁') (hy₂ : y₂ = y₂')
    (a : HomotopyCategory.mk ((ArrowsOver.ofSource (Edge.id S)).app (op ⦋0⦌) x₀) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget (Edge.id S)).app (op ⦋0⦌) x₁))
    (b : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) x₁') ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) y₂))
    (c : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) x₀') ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) y₂'))
    (h : ArrowsOverTriangle.map₀₁ α a ≫ castVertex (ArrowsOverTriangle.ofVertex₁ α) hx₁ ≫
        ArrowsOverTriangle.map₁₂ α b = castVertex (ArrowsOverTriangle.ofVertex₀ α) hx₀ ≫
          ArrowsOverTriangle.map₀₂ α c ≫ castVertex (ArrowsOverTriangle.ofVertex₂ α) hy₂.symm) :
    let hs₀ := (Category.assoc (ArrowsOver.ofSource (Edge.id S)) _ p).symm.trans
      ((congrArg (· ≫ p) (ArrowsOverTriangle.ofSource_comp_ofEdge₀₁ α)).trans hp₀)
    let hs₁ := (Category.assoc (ArrowsOver.ofTarget (Edge.id S)) _ p).symm.trans
      ((congrArg (· ≫ p) (ArrowsOverTriangle.ofTarget_comp_ofEdge₀₁ α)).trans hp₁)
    (castVertexOfMapEq hs₀.symm x₀ ≫ homotopyCategoryMap (ArrowsOverTriangle.ofEdge₀₁ α ≫ p) a ≫
        castVertexOfMapEq hs₁ x₁) ≫ castVertex (ArrowsOver.ofSource e) hx₁ ≫ b =
      castVertex (ArrowsOver.ofSource e) hx₀ ≫ c ≫ castVertex (ArrowsOver.ofTarget e) hy₂.symm := by
  intro hs₀ hs₁
  subst x₀' x₁' y₂'
  simp only [castVertex, eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  have hMapEq {A B : SSet.{u + 1}} (F : A ⟶ B) {v w : A _⦋0⦌}
      (hv : HomotopyCategory.mk v = HomotopyCategory.mk w) :
      homotopyCategoryMap F (eqToHom hv) =
        eqToHom (congrArg (SSet.mapHomotopyCategory F).obj hv) :=
    eqToHom_map (SSet.mapHomotopyCategory F) hv
  have hId (F : ArrowsOver e ⟶ ArrowsOver e) (hF : F = 𝟙 _)
      {x y : (ArrowsOver e) _⦋0⦌} (z : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
      homotopyCategoryMap F z =
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) x)) ≫ z ≫
          eqToHom (congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) y).symm) := by
    subst F
    obtain ⟨edge, rfl⟩ := exists_edge_of_homotopyCategory_hom z
    simp only [homotopyCategoryMap_homMk, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact congrArg homMk (Edge.ext rfl)
  have ha : homotopyCategoryMap p (ArrowsOverTriangle.map₀₁ α a) =
      castVertexOfMapEq hp₀ x₀ ≫
        (castVertexOfMapEq hs₀.symm x₀ ≫ homotopyCategoryMap (ArrowsOverTriangle.ofEdge₀₁ α ≫ p) a ≫
          castVertexOfMapEq hs₁ x₁) ≫ castVertexOfMapEq hp₁.symm x₁ := by
    dsimp only [ArrowsOverTriangle.map₀₁]
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, hMapEq, hMapEq,
      homotopyCategoryMap_comp_law]
    simp only [castVertexOfMapEq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hb : homotopyCategoryMap p (ArrowsOverTriangle.map₁₂ α b) =
      castVertexOfMapEq hp₁ x₁ ≫ b ≫ castVertexOfMapEq hp₂.symm y₂ := by
    dsimp only [ArrowsOverTriangle.map₁₂]
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, hMapEq, hMapEq,
      homotopyCategoryMap_comp_cast hp₁₂, hId _ rfl]
    simp only [castVertexOfMapEq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hc : homotopyCategoryMap p (ArrowsOverTriangle.map₀₂ α c) =
      castVertexOfMapEq hp₀ x₀ ≫ c ≫ castVertexOfMapEq hp₂.symm y₂ := by
    dsimp only [ArrowsOverTriangle.map₀₂]
    rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp, hMapEq, hMapEq,
      homotopyCategoryMap_comp_cast hp₀₂, hId _ rfl]
    simp only [castVertexOfMapEq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hMap := congrArg (homotopyCategoryMap p) h
  rw [homotopyCategoryMap_comp, ha, hb, hc] at hMap
  have hS := congrArg (fun k ↦ castVertexOfMapEq hp₀.symm x₀ ≫ k ≫ castVertexOfMapEq hp₂ y₂) hMap
  simpa only [castVertexOfMapEq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using hS

end

end HigherToposTheory.RelativeBandFunctor
