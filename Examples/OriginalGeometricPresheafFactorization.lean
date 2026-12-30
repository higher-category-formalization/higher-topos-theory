module

import HigherToposTheory.Chapter6.OriginalGeometricPresheafFactorization
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter4.NecklaceCubes
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.PresheafAmbient
import Mathlib.Order.Hom.CompleteLattice

/-!
The four-element lattice of subsets of Bool has all limits. Its involution
exchanges the two atoms. Restriction acts nontrivially on an original
presheaf with empty and singleton values. The factorization retains that
restriction as the long edge in ambient universe 2.
-/

open CategoryTheory HigherToposTheory SSet Opposite
open HigherToposTheory.GeometricPresheafFactorization
open HigherToposTheory.NecklaceCubes (nerveIsoOfOrderIso)
open LeanFormalizations.Quasicategories (quasicategory_op)
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalGeometricPresheafFactorization

noncomputable section

private abbrev C : SSet.{0} := nerve (Set Bool)
private abbrev P : SSet.{2} := PresheafAmbient.presheaves.{0,2} C

private instance : C.Quasicategory := inferInstanceAs (nerve (Set Bool)).Quasicategory
private instance : P.Quasicategory := PresheafAmbient.presheaves_quasicategory C

private theorem finiteLimits (K : SSet.{0}) [K.Finite] (d : K ⟶ C) :
    ∃ c, IsInfinityLimit d c := by
  let U := Set Bool
  let a : U := sInf (Set.range (posetNerveEval d))
  let point : (Δ[0] : SSet.{0}) ⟶ C := SSet.const (ComposableArrows.mk₀ a)
  have h : IsGLB (Set.range (posetNerveEval d)) a := isGLB_sInf _
  let q := (nervePosetJoinHomEquiv Δ[0] K U).symm
    ⟨(point, d), fun _ k ↦ h.1 ⟨k, rfl⟩⟩
  have hq : simplicialJoinInr Δ[0] K ≫ q = d := nervePosetJoinHomEquiv_symm_inr _
  have hLeft : simplicialJoinInl Δ[0] K ≫ q = point := nervePosetJoinHomEquiv_symm_inl _
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  rw [Equiv.apply_symm_apply, isLimitDiagram_nerve_iff, hq]
  have hApex : leftConeApex q = a := by
    change posetNerveEval (simplicialJoinInl Δ[0] K ≫ q) (stdSimplex.obj₀Equiv.symm 0) = a
    rw [hLeft]
    rfl
  rwa [hApex]

private def swapAtoms : C ≅ C :=
  nerveIsoOfOrderIso (Equiv.swap false true).toOrderIsoSet

private def pushforward : P ⟶ P := restrict.{0,2} swapAtoms.hom

private def inverseImage : P ⟶ P := restrict.{0,2} swapAtoms.inv

private instance : IsIso pushforward := inferInstanceAs (IsIso (restrict swapAtoms.hom))
private instance : IsIso inverseImage := inferInstanceAs (IsIso (restrict swapAtoms.inv))

private def geometricMap : GeometricMorphism.{0,2} P P where
  sourceTopos := presheaves_isInfinityTopos C
  targetTopos := presheaves_isInfinityTopos C
  pushforward := pushforward
  inverseImage := inverseImage
  adjunction := adjunction_of_equivalence_and_inverse
    (categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso pushforward))
    (by
      have h : inverseImage ≫ pushforward = 𝟙 P := by
        rw [inverseImage, pushforward, ← restrict_comp, swapAtoms.hom_inv_id, restrict_id]
      rw [h]
      exact .refl _)
  leftExact := by
    let : P.op.Quasicategory := quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _)

private def values : (Set Bool)ᵒᵖ ⥤ Type where
  obj s := Subtype (fun _ : Unit ↦ true ∉ s.unop)
  map f := ↾fun t ↦ ⟨t.val, fun ha ↦ t.property ((leOfHom f.unop) ha)⟩

private def valuesOnSimplices :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Set Bool)ᵒᵖ) ⟶ nerve (Type 0) where
  app _ := ↾fun σ ↦ σ.down ⋙ values
  naturality _ _ _ := rfl

private def movingPresheafDiagram : (SSet.uliftFunctor.{1,0}).obj C.op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}).map (nerveOpIso (Set Bool)).inv ≫ valuesOnSimplices ≫ discreteSpaces

private def movingPresheaf : P _⦋0⦌ :=
  ULift.up (functionSpaceVertexEquiv _ _ movingPresheafDiagram)

private def siteVertex (s : Set Bool) : ((SSet.uliftFunctor.{1,0}).obj C.op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (ComposableArrows.mk₀ s))

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_moves :
    pushforward.app (op ⦋0⦌) movingPresheaf ≠ movingPresheaf := by
  intro h
  change (restrict.{0,2} swapAtoms.hom).app (op ⦋0⦌)
    (ULift.up (functionSpaceVertexEquiv _ _ movingPresheafDiagram)) = _ at h
  rw [restrict_vertex] at h
  have hd := (functionSpaceVertexEquiv _ _).injective (ULift.up_injective h)
  let a := siteVertex {false}
  have ha := ConcreteCategory.congr_hom (congr_app hd (op ⦋0⦌)) a
  have hSwap : (Equiv.swap false true).toOrderIsoSet ({false} : Set Bool) = {true} := by
    simp [Equiv.toOrderIsoSet]
  have hAtom : ((SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map swapAtoms.hom)).app (op ⦋0⦌) a =
      siteVertex {true} := by
    change ULift.up (opObjEquiv.symm
      (swapAtoms.hom.app (op ⦋0⦌) (ComposableArrows.mk₀ ({false} : Set Bool)))) = _
    rw [swapAtoms, NecklaceCubes.nerveIsoOfOrderIso_hom, nerveMap_app_mk₀]
    exact congrArg siteVertex hSwap
  have hEval (s : Set Bool) :
      movingPresheafDiagram.app (op ⦋0⦌) (siteVertex s) =
        discreteSpaces.app (op ⦋0⦌) (nerveEquiv.symm (values.obj (op s))) := by
    change discreteSpaces.app (op ⦋0⦌)
      (((nerveOpIso (Set Bool)).inv.app (op ⦋0⦌)
        (opObjEquiv.symm (ComposableArrows.mk₀ s))) ⋙ values) = _
    rw [nerveOpIso_inv_app]
    exact congrArg (discreteSpaces.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  change movingPresheafDiagram.app (op ⦋0⦌)
    (((SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map swapAtoms.hom)).app (op ⦋0⦌) a) =
      movingPresheafDiagram.app (op ⦋0⦌) a at ha
  rw [hAtom] at ha
  change _ = movingPresheafDiagram.app (op ⦋0⦌) (siteVertex {false}) at ha
  rw [hEval, hEval, discreteSpaces_vertex, discreteSpaces_vertex] at ha
  have hKan := congrArg spaces.vertexEquiv ha
  rw [spaces.vertexEquiv_ofKan, spaces.vertexEquiv_ofKan] at hKan
  have hType := congrArg (fun X : KanCat.{0} ↦ X.obj.obj (op ⦋0⦌)) hKan
  let t : Subtype (fun _ : Unit ↦ true ∉ ({false} : Set Bool)) := ⟨(), by simp⟩
  exact (cast hType.symm t).property (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- The conclusion retains the geometric automorphism on a presheaf
that it moves. The two short edges are the supplied compact-site embedding
and the original restriction. -/
example : ∃ (τ : Cardinal.{0}) (Q : CompactSitePresentation.{0,2} P τ) (g : C ⟶ Q.site),
    let P₀ : SmallQuasicategory.{2} := ⟨P, inferInstance⟩
    let Q₀ : SmallQuasicategory.{2} := ⟨PresheafAmbient.presheaves.{0,2} Q.site, Q.leftExact.1⟩
    ∃ σ : (Δ[2] : SSet.{3}) ⟶ catInfinity.{2},
      stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv P₀ Q₀).symm Q.embedding).val ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv Q₀ P₀).symm (restrict g)).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv P₀ P₀).symm pushforward).val ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ ≠ ((catInfinity.edgeEquiv P₀ P₀).symm (𝟙 P)).val := by
  obtain ⟨τ, Q, g, _, _, _, _, _, _, _, _, σ, h₀₁, h₁₂, h₀₂⟩ :=
    exists_geometricTriangle finiteLimits geometricMap
  refine ⟨τ, Q, g, σ, h₀₁, h₁₂, h₀₂, ?_⟩
  intro hid
  have heq : pushforward = 𝟙 P :=
    (catInfinity.edgeEquiv _ _).symm.injective (Subtype.ext (h₀₂.symm.trans hid))
  exact pushforward_moves (congrArg (fun k : P ⟶ P ↦ k.app (op ⦋0⦌) movingPresheaf) heq)

end

end HigherToposTheory.Examples.OriginalGeometricPresheafFactorization
