module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Classifier
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.MarkedAmbientComponents

/-! # The marked vertices of the canonical relative classifier -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem markingEquation_iff_of_functorEq {C B : Type*} [Category* C] [Category* B]
    {F G : C ⥤ B} (h : F = G) {x y : C} {c : B} (k : x ⟶ y)
    (μ : G.obj x ⟶ c) (ν : G.obj y ⟶ c) :
    F.map k ≫ (eqToHom (congrArg (fun H : C ⥤ B ↦ H.obj y) h) ≫ ν) =
        eqToHom (congrArg (fun H : C ⥤ B ↦ H.obj x) h) ≫ μ ↔
      G.map k ≫ ν = μ := by
  subst G
  simp only [eqToHom_refl, Category.id_comp]

private noncomputable def classifierVertexOfMark
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {c : RelativeBand hX} (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌)
    (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c) :
    (bandedGerbesPullback (m + 2) (relativeBandFunctor hX m) (Over.forget c)) _⦋0⦌ :=
  bandedGerbeVertexOfMark (relativeBandFunctor hX m) f
    (eqToHom (congrArg (fun F ↦ F.obj (HomotopyCategory.mk f)) (functorOfMapToNerve_relativeBandFunctor hX m)) ≫ μ)

private theorem classifierVertexOfMark_fst
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {c : RelativeBand hX} (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌)
    (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c) :
    (pullback.fst (relativeBandFunctor hX m) (nerveMap (Over.forget c))).app (op ⦋0⦌)
      (classifierVertexOfMark hX m f μ) = f :=
  bandedGerbeVertexOfMark_fst _ _ _

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isFixedBandComponent_classifierVertex_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    {c₀ : RelativeBand hX} {f g : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌}
    (s : Edge f g)
    (μ : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk f) ⟶ c₀)
    (ν : (relativeBandHomotopyFunctor hX m).obj (HomotopyCategory.mk g) ⟶ c₀) :
    let χ := relativeBandFunctor hX m
    let a := classifierVertexOfMark hX m f μ
    let b := classifierVertexOfMark hX m g ν
    let f' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) a
    let g' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) b
    let s' : Edge f' g' := s.ofEq (classifierVertexOfMark_fst hX m f μ).symm
      (classifierVertexOfMark_fst hX m g ν).symm
    ∀ c : π₀ (leftMappingSpace f' g'),
      mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X (m + 2)) f' g') c =
        (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map (unbandedGerbesIncl X (m + 2)))) →
      (isFixedBandComponent (m + 2) χ (Over.forget c₀) a b c ↔
        (relativeBandHomotopyFunctor hX m).map (homMk s) ≫ ν = μ) := by
  intro χ a b f' g' s' c h
  exact (isFixedBandComponent_of_ambientRepresentative_iff hX χ s _ _ c h).trans
    (markingEquation_iff_of_functorEq (functorOfMapToNerve_relativeBandFunctor hX m) (homMk s) μ ν)

end HigherToposTheory.RelativeBandFunctor
