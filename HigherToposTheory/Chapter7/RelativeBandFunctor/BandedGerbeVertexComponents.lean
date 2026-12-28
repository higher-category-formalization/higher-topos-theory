module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices

/-! # The marking criterion on the component of a specified edge -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem markingEquation_iff_of_transport {C B : Type*} [Category* C] [Category* B]
    (F : C ⥤ B) {c : B} {x y x' y' : C} (h₀ : x' = x) (h₁ : y' = y)
    (f : x ⟶ y) (μ : F.obj x ⟶ c) (ν : F.obj y ⟶ c)
    {a b : Over c} (ha : a = Over.mk μ) (hb : b = Over.mk ν)
    (ha' : F.obj x' = a.left) (hb' : F.obj y' = b.left) :
    eqToHom ha'.symm ≫ F.map (eqToHom h₀ ≫ f ≫ eqToHom h₁.symm) ≫
        eqToHom hb' ≫ b.hom = a.hom ↔
      F.map f ≫ ν = μ := by
  subst x' y' a b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isFixedBandComponent_of_markedVertices_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B] {c₀ : B}
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ c₀)
    (ν : (functorOfMapToNerve χ).obj (HomotopyCategory.mk g) ⟶ c₀) :
    letI : InnerFibration (unbandedGerbesTarget X n) :=
      ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
        (isRightFibration_unbandedGerbesTarget hX n)).1.innerFibration
    letI : (unbandedGerbes X n : SSet.{u + 1}).Quasicategory :=
      quasicategory_of_innerFibration (unbandedGerbesTarget X n)
    let a := bandedGerbeVertexOfMark χ f μ
    let b := bandedGerbeVertexOfMark χ g ν
    let f' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) a
    let g' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) b
    let hf := bandedGerbeVertexOfMark_fst χ f μ
    let hg := bandedGerbeVertexOfMark_fst χ g ν
    ∀ c : π₀ (leftMappingSpace f' g'),
      leftMappingSpaceComponentsEquiv f' g' c =
        eqToHom (congrArg HomotopyCategory.mk hf) ≫ homMk s ≫ eqToHom (congrArg HomotopyCategory.mk hg.symm) →
      (isFixedBandComponent n χ (Over.forget c₀) a b c ↔ (functorOfMapToNerve χ).map (homMk s) ≫ ν = μ) := by
  intro a b f' g' hf hg c hClass
  refine (isFixedBandComponent_over_iff hX n c₀ χ a b c).trans ?_
  dsimp only
  rw [hClass]
  have hEq (v : (bandedGerbesPullback n χ (Over.forget c₀)) _⦋0⦌) :
      (functorOfMapToNerve χ).obj
        (HomotopyCategory.mk ((pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) v)) =
      (((pullback.snd χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) v).obj 0).left :=
    congrArg (fun x : (nerve B) _⦋0⦌ ↦ x.obj 0)
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := χ) (g := nerveMap (Over.forget c₀))) (op ⦋0⦌)) v)
  exact markingEquation_iff_of_transport (functorOfMapToNerve χ)
    (congrArg HomotopyCategory.mk hf) (congrArg HomotopyCategory.mk hg) (homMk s) μ ν
    (bandedGerbeVertexOfMark_snd χ f μ) (bandedGerbeVertexOfMark_snd χ g ν) (hEq a) (hEq b)

end HigherToposTheory.RelativeBandFunctor
