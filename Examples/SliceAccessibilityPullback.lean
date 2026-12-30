module

import HigherToposTheory.Chapter1.NerveEdgeLocalization
import HigherToposTheory.Chapter5.SliceAccessibilityPullback
import HigherToposTheory.Chapter6.OvercategoryAccessibility

/-!
# Witness for HTT Remark 5.4.5.1 (`SliceAccessibilityPullback`)

Instantiates the symmetric two-endpoint homotopy-pullback reduction of
`HigherToposTheory.Chapter5.SliceAccessibilityPullback` on a concrete nonconstant diagram
`p : Δ[1] ⟶ spaces.{0}` sending `0 ↦ ∅` and `1 ↦ *`.

Demonstrates:
1. Non-constancy of `p`: `p(0)` and `p(1)` are not isomorphic in the homotopy category of
   `spaces.{0}` (in fact there is no morphism `p(1) ⟶ p(0)` in `spaces.{0}.HomotopyCategory`).
2. Unconditional homotopy-Cartesian cospan properties: `fatSliceEndpointRestrictions` is a
   categorical fibration, all three cospan corners (`spaces.{0}`, `Fun(Δ[1] ⊗ Δ[1], spaces.{0})`,
   `Fun(Δ[1], spaces.{0}) ⊗ Fun(Δ[1], spaces.{0})`) are accessible (`IsIndAccessible`), and all
   three cospan legs are `ℵ₀`-continuous and accessible functors.
3. Both the conditional §5.4.6 pullback conclusions (given `AccessiblePullbackPrinciple.{0}`) and
   the unconditional accessibility of `simplicialOvercategory p` (Corollary 5.4.6.7) and
   `simplicialUndercategory p` (Corollary 5.4.5.16).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.SliceAccessibilityPullback
open scoped Simplicial

noncomputable section

private def emptyKan : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj PEmpty)
private def unitKan : KanCat.{0} := KanCat.of ((SimplicialObject.const (Type 0)).obj PUnit)

private def emptyToUnitKan : emptyKan ⟶ unitKan :=
  ObjectProperty.homMk
    { app := fun _ ↦ TypeCat.ofHom PEmpty.elim
      naturality := fun _ _ _ ↦ by ext x; exact x.elim }

/-- Nonconstant diagram `p : Δ[1] ⟶ spaces.{0}` picking out the unique map `∅ ⟶ *`. -/
private def emptyToUnitDiagram : (Δ[1] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.yonedaEquiv.symm (nerveEdgeOfHom emptyToUnitKan).edge

/-- Non-constancy witness: there is no morphism from `p(1) = *` to `p(0) = ∅` in
`spaces.{0}.HomotopyCategory`, so `p(0)` and `p(1)` are not equivalent in `spaces.{0}`. -/
example :
    IsEmpty (HomotopyCategory.mk (spaces.ofKan unitKan) ⟶
      HomotopyCategory.mk (spaces.ofKan emptyKan)) := by
  refine ⟨fun gHo ↦ ?_⟩
  have hExistEdge : ∀ {a b : spaces.{0}.HomotopyCategory}, (a ⟶ b) →
      Nonempty (Edge (HomotopyCategory.objEquiv a) (HomotopyCategory.objEquiv b)) := by
    intro a b m
    induction m using SSet.HomotopyCategory.hom_rec with
    | homMk e => exact ⟨e⟩
    | comp _ _ hm₁ hm₂ =>
      obtain ⟨e₁⟩ := hm₁
      obtain ⟨e₂⟩ := hm₂
      obtain ⟨⟨p, _⟩⟩ := Truncated.Quasicategory₂.fill21 e₁.toTruncated e₂.toTruncated
      exact ⟨Edge.ofTruncated p⟩
  obtain ⟨eInv⟩ := hExistEdge gHo
  exact ((homOfNerveEdge eInv).hom.app (op ⦋0⦌) PUnit.unit).elim

/-- The diagram `emptyToUnitDiagram` has distinct endpoints `∅` and `*`. -/
example :
    emptyToUnitDiagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = spaces.ofKan emptyKan ∧
    emptyToUnitDiagram.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = spaces.ofKan unitKan := by
  have hSrc := (nerveEdgeOfHom emptyToUnitKan).src_eq
  have hTgt := (nerveEdgeOfHom emptyToUnitKan).tgt_eq
  constructor
  · have hδ : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌) =
        stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [emptyToUnitDiagram, hδ]
    exact hSrc
  · have hδ : (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌) =
        stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
      apply stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [emptyToUnitDiagram, hδ]
    exact hTgt

/-- All unconditional homotopy-Cartesian cospan hypotheses hold for `emptyToUnitDiagram`:
categorical fibration, accessibility of all corners, and `ℵ₀`-continuity / accessibility of all
three cospan legs. -/
example :
    categoricalFibrations (fatSliceEndpointRestrictions (Δ[1] : SSet.{1}) spaces.{0}) ∧
    (letI : ((ihom ((Δ[1] : SSet.{1}) ⊗ Δ[1])).obj spaces.{0}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
     IsIndAccessible.{0} ((ihom ((Δ[1] : SSet.{1}) ⊗ Δ[1])).obj spaces.{0})) ∧
    (letI : ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
     letI : (((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) ⊗
        ((ihom (Δ[1] : SSet.{1})).obj spaces.{0})).Quasicategory :=
      quasicategory_of_innerFibration
        (CartesianMonoidalCategory.snd _ _)
     IsIndAccessible.{0} (((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) ⊗
        ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}))) ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0}
      (fatSliceEndpointRestrictions (Δ[1] : SSet.{1}) spaces.{0}) ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0}
      (fatOvercategoryEndpointValues emptyToUnitDiagram) ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{0}
      (fatUndercategoryEndpointValues emptyToUnitDiagram) :=
  ⟨categoricalFibrations_fatSliceEndpointRestrictions (Δ[1] : SSet.{1}) spaces.{0},
    isIndAccessible_functorQuasicategory_cylinder isIndAccessible_spaces.{0},
    isIndAccessible_functorQuasicategory_prod isIndAccessible_spaces.{0},
    isAccessibleFunctor_fatSliceEndpointRestrictions isIndAccessible_spaces.{0},
    isAccessibleFunctor_fatOvercategoryEndpointValues isIndAccessible_spaces.{0}
      emptyToUnitDiagram,
    isAccessibleFunctor_fatUndercategoryEndpointValues isIndAccessible_spaces.{0}
      emptyToUnitDiagram⟩

/-- Both the symmetric pullback reduction (given Proposition 5.4.6.6) and unconditional
accessibility hold for `spaces.{0}_{/p}` and `spaces.{0}_{p/}` on `p = emptyToUnitDiagram`. -/
example (hPullback : AccessiblePullbackPrinciple.{0}) :
    letI : (simplicialOvercategory emptyToUnitDiagram).Quasicategory :=
      quasicategory_simplicialOvercategory emptyToUnitDiagram
    letI : (simplicialUndercategory emptyToUnitDiagram).Quasicategory :=
      quasicategory_simplicialUndercategory emptyToUnitDiagram
    IsIndAccessible.{0} (simplicialOvercategory emptyToUnitDiagram) ∧
    IsIndAccessible.{0} (simplicialUndercategory emptyToUnitDiagram) :=
  ⟨isIndAccessible_simplicialOvercategory_of_pullbackPrinciple hPullback
      isIndAccessible_spaces.{0} emptyToUnitDiagram,
    isIndAccessible_simplicialUndercategory_of_pullbackPrinciple hPullback
      isIndAccessible_spaces.{0} emptyToUnitDiagram⟩

/-- Unconditional accessibility of `spaces.{0}_{/p}` (Corollary 5.4.6.7) and `spaces.{0}_{p/}`
(Corollary 5.4.5.16) on the nonconstant diagram `p = emptyToUnitDiagram`. -/
example :
    letI : (simplicialOvercategory emptyToUnitDiagram).Quasicategory :=
      quasicategory_simplicialOvercategory emptyToUnitDiagram
    letI : (simplicialUndercategory emptyToUnitDiagram).Quasicategory :=
      quasicategory_simplicialUndercategory emptyToUnitDiagram
    IsIndAccessible.{0} (simplicialOvercategory emptyToUnitDiagram) ∧
    IsIndAccessible.{0} (simplicialUndercategory emptyToUnitDiagram) :=
  ⟨isIndAccessible_spaces.{0}.simplicialOvercategory emptyToUnitDiagram,
    isIndAccessible_spaces.{0}.simplicialUndercategory emptyToUnitDiagram⟩

end
