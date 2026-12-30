module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertexComponents
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeComponentRepresentative
import all HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # The marking equation for an ambient arrow representative -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isFixedBandComponent_of_ambientRepresentative_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {n : ℕ} {B : Type (u + 1)} [Category.{u + 1} B] {c₀ : B}
    (χ : (unbandedGerbes X n : SSet.{u + 1}) ⟶ nerve B)
    {f g : (unbandedGerbes X n : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (μ : (functorOfMapToNerve χ).obj (HomotopyCategory.mk f) ⟶ c₀)
    (ν : (functorOfMapToNerve χ).obj (HomotopyCategory.mk g) ⟶ c₀) :
    let a := bandedGerbeVertexOfMark χ f μ
    let b := bandedGerbeVertexOfMark χ g ν
    let f' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) a
    let g' := (pullback.fst χ (nerveMap (Over.forget c₀))).app (op ⦋0⦌) b
    let s' : Edge f' g' := s.ofEq (bandedGerbeVertexOfMark_fst χ f μ).symm
      (bandedGerbeVertexOfMark_fst χ g ν).symm
    ∀ c : π₀ (leftMappingSpace f' g'),
      mapπ₀ (leftMappingSpaceMap (unbandedGerbesIncl X n) f' g') c =
        (leftMappingSpaceComponentsEquiv _ _).symm (homMk (s'.map (unbandedGerbesIncl X n))) →
      (isFixedBandComponent n χ (Over.forget c₀) a b c ↔ (functorOfMapToNerve χ).map (homMk s) ≫ ν = μ) := by
  intro a b f' g' s' c h
  refine isFixedBandComponent_of_markedVertices_iff hX χ s μ ν c ?_
  exact (leftMappingSpaceComponentsEquiv_unbanded_of_ambient hX s' c h).trans
    (homMk_ofEq_aux s _ _)

end HigherToposTheory.RelativeBandFunctor
