module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SmallKanModel
public import HigherToposTheory.Chapter6.CompactSubobjectStability.SliceLiftCofinality
public import HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.SmallCartesianTotal
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion

import HigherToposTheory.Chapter1.CGGeometricRealization
import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.RightMappingQuillenEquivalence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.KappaContinuity
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FilteredUniverse
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.MappingSpaceDuality
import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Accessibility rank raising, compact object characterization, and limit stability

This module establishes the Chapter 5 accessibility and compactness results needed for
[HTT Lemma 6.4.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663) (printed pp. 645–646):

* `isEssentiallyCardinalSmallSpace_rightMappingSpace_of_isLimitDiagram`: for any `κ`-small limit
  diagram `c : K◁ ⟶ X` in a quasicategory `X` and `τ` sharply above `κ` (`ℵ₀ < τ`), if every
  `Hom^R_X(x, c(k))` is essentially `τ`-small, then so is `Hom^R_X(x, lim c)` (via the printed
  Yoneda embedding and HTT Lemma 5.4.7.6).
* `locallySmall_of_isKappaAccessible`: every `κ`-accessible quasicategory `X : SSet.{u + 1}` is
  locally `u`-small.
* `IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound` (**HTT Proposition 5.4.2.9**): if `X`
  is `κ`-accessible and `τ` is a regular cardinal with `HasSharpCardinalBound κ τ`, then `X` is
  `τ`-accessible.
* `isKappaCompactObject_iff_essentiallyCardinalSmallSpace` (**HTT Lemma 5.4.7.5**): for a
  `κ`-accessible quasicategory `X` witnessed by `f : B ⟶ X` and a regular cardinal `τ` with
  `ℵ₀ < τ`, `HasSharpCardinalBound κ τ`, and `IsKappaSmall B τ`, an object `y` of `X` is
  `τ`-compact if and only if `Hom^R_X(f(b), y)` is essentially `τ`-small for every `b : B _⦋0⦌`.
* `IsKappaCompactObject.of_isLimitDiagram_kappaSmall` (**HTT Proposition 5.4.7.4**): under the
  same hypotheses on `τ`, the full subcategory `X^τ` of `τ`-compact objects is stable under
  `κ`-small limits (in particular finite limits).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
  IsWeaklyContractible
open scoped Cardinal Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section MappingSpaceHelpers

/-- Extract representative edges and a witnessing 2-simplex from a retract in `X.HomotopyCategory`. -/
private theorem exists_edge_retract_witness {X : SSet.{u}} [X.Quasicategory]
    {y₁ y₂ : X _⦋0⦌}
    (i : SSet.HomotopyCategory.mk y₁ ⟶ SSet.HomotopyCategory.mk y₂)
    (r : SSet.HomotopyCategory.mk y₂ ⟶ SSet.HomotopyCategory.mk y₁)
    (hir : i ≫ r = 𝟙 _) :
    ∃ (f : SSet.Edge y₁ y₂) (g : SSet.Edge y₂ y₁),
      Nonempty (SSet.Edge.CompStruct f g (SSet.Edge.id y₁)) := by
  let E := homotopyCategoryIsoEdgeHomotopyCategory X
  let iE := E.hom.toFunctor.map i
  let rE := E.hom.toFunctor.map r
  obtain ⟨fT, hfT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective iE
  obtain ⟨gT, hgT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective rE
  have hcomp : SSet.Truncated.HomotopyCategory₂.homMk fT ≫
      SSet.Truncated.HomotopyCategory₂.homMk gT =
      SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id y₁).toTruncated := by
    rw [hfT, hgT]
    change E.hom.toFunctor.map i ≫ E.hom.toFunctor.map r = _
    rw [← Functor.map_comp, hir, CategoryTheory.Functor.map_id]
    exact (SSet.Truncated.HomotopyCategory₂.homMk_id _).symm
  let t := SSet.Edge.CompStruct.ofTruncated
    (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hcomp)
  exact ⟨SSet.Edge.ofTruncated fT, SSet.Edge.ofTruncated gT, ⟨t⟩⟩

/-- Extract representative edges and both witnessing 2-simplices from an isomorphism in
`X.HomotopyCategory`. -/
private theorem exists_edge_iso_witness {X : SSet.{u}} [X.Quasicategory]
    {y₁ y₂ : X _⦋0⦌}
    (e : SSet.HomotopyCategory.mk y₁ ≅ SSet.HomotopyCategory.mk y₂) :
    ∃ (f : SSet.Edge y₁ y₂) (g : SSet.Edge y₂ y₁),
      Nonempty (SSet.Edge.CompStruct f g (SSet.Edge.id y₁)) ∧
      Nonempty (SSet.Edge.CompStruct g f (SSet.Edge.id y₂)) := by
  let E := homotopyCategoryIsoEdgeHomotopyCategory X
  let iE := E.hom.toFunctor.map e.hom
  let rE := E.hom.toFunctor.map e.inv
  obtain ⟨fT, hfT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective iE
  obtain ⟨gT, hgT⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective rE
  have hfg : SSet.Truncated.HomotopyCategory₂.homMk fT ≫
      SSet.Truncated.HomotopyCategory₂.homMk gT =
      SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id y₁).toTruncated := by
    rw [hfT, hgT]
    change E.hom.toFunctor.map e.hom ≫ E.hom.toFunctor.map e.inv = _
    rw [← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (SSet.Truncated.HomotopyCategory₂.homMk_id _).symm
  have hgf : SSet.Truncated.HomotopyCategory₂.homMk gT ≫
      SSet.Truncated.HomotopyCategory₂.homMk fT =
      SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id y₂).toTruncated := by
    rw [hfT, hgT]
    change E.hom.toFunctor.map e.inv ≫ E.hom.toFunctor.map e.hom = _
    rw [← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
    exact (SSet.Truncated.HomotopyCategory₂.homMk_id _).symm
  exact ⟨SSet.Edge.ofTruncated fT, SSet.Edge.ofTruncated gT,
    ⟨SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hfg)⟩,
    ⟨SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hgf)⟩⟩

/-- Opposite of an edge in `X`, viewed as an edge in `X.op`. -/
private def opEdgeLocal {X : SSet.{u}} {a b : X _⦋0⦌} (f : SSet.Edge a b) :
    SSet.Edge (X := X.op) (opObjEquiv.symm b) (opObjEquiv.symm a) :=
  SSet.Edge.mk (opObjEquiv.symm f.edge)
    (by
      change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op f.edge) = _
      have h : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ (0 : Fin 2) := by
        ext i; fin_cases i; rfl
      rw [h]
      exact congrArg opObjEquiv.symm f.tgt_eq)
    (by
      change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op f.edge) = _
      have h : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ (1 : Fin 2) := by
        ext i; fin_cases i; rfl
      rw [h]
      exact congrArg opObjEquiv.symm f.src_eq)

/-- Opposite of a 2-simplex `CompStruct` in `X`. -/
private def opCompStructLocal {X : SSet.{u}} {a b c : X _⦋0⦌}
    {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}
    (τ : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (opEdgeLocal g) (opEdgeLocal f) (opEdgeLocal h) :=
  SSet.Edge.CompStruct.mk (opObjEquiv.symm τ.simplex)
    (by
      change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 2)).op τ.simplex) =
        opObjEquiv.symm g.edge
      have h2 : SimplexCategory.rev.map (SimplexCategory.δ (2 : Fin 3)) = SimplexCategory.δ (0 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h2]
      exact congrArg opObjEquiv.symm τ.d₀)
    (by
      change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op τ.simplex) =
        opObjEquiv.symm f.edge
      have h0 : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 3)) = SimplexCategory.δ (2 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h0]
      exact congrArg opObjEquiv.symm τ.d₂)
    (by
      change opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op τ.simplex) =
        opObjEquiv.symm h.edge
      have h1 : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 3)) = SimplexCategory.δ (1 : Fin 3) := by
        ext i; fin_cases i <;> rfl
      rw [h1]
      exact congrArg opObjEquiv.symm τ.d₁)

private theorem opEdgeLocal_id {X : SSet.{u}} (a : X _⦋0⦌) :
    opEdgeLocal (SSet.Edge.id a) = SSet.Edge.id (X := X.op) (opObjEquiv.symm a) := by
  apply SSet.Edge.ext
  change opObjEquiv.symm (X.σ 0 a) =
    opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.σ 0)).op a)
  congr 2
  have h : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ (0 : Fin 1) := by
    ext i; fin_cases i <;> rfl
  rw [h]; rfl

/-- An isomorphism in `X.HomotopyCategory` induces an isomorphism between the opposite vertices in
`X.op.HomotopyCategory`. -/
private theorem nonempty_iso_op_of_iso {X : SSet.{u}} [X.Quasicategory]
    {a b : X _⦋0⦌} (e : SSet.HomotopyCategory.mk a ≅ SSet.HomotopyCategory.mk b) :
    Nonempty (SSet.HomotopyCategory.mk (X := X.op) (opObjEquiv.symm b) ≅
      SSet.HomotopyCategory.mk (X := X.op) (opObjEquiv.symm a)) := by
  obtain ⟨f, g, ⟨τ₁⟩, ⟨τ₂⟩⟩ := exists_edge_iso_witness e
  have h₁ : SSet.HomotopyCategory.homMk (opEdgeLocal g) ≫
      SSet.HomotopyCategory.homMk (opEdgeLocal f) = 𝟙 _ := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk (opCompStructLocal τ₁),
      opEdgeLocal_id, SSet.HomotopyCategory.homMk_id]
  have h₂ : SSet.HomotopyCategory.homMk (opEdgeLocal f) ≫
      SSet.HomotopyCategory.homMk (opEdgeLocal g) = 𝟙 _ := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk (opCompStructLocal τ₂),
      opEdgeLocal_id, SSet.HomotopyCategory.homMk_id]
  exact ⟨⟨SSet.HomotopyCategory.homMk (opEdgeLocal f),
    SSet.HomotopyCategory.homMk (opEdgeLocal g), h₂, h₁⟩⟩

/-- Converse: an isomorphism in `X.op.HomotopyCategory` yields an isomorphism in
`X.HomotopyCategory`. -/
private theorem nonempty_iso_of_iso_op {X : SSet.{u}} [X.Quasicategory]
    {a b : X _⦋0⦌}
    (e : SSet.HomotopyCategory.mk (X := X.op) (opObjEquiv.symm b) ≅
      SSet.HomotopyCategory.mk (X := X.op) (opObjEquiv.symm a)) :
    Nonempty (SSet.HomotopyCategory.mk a ≅ SSet.HomotopyCategory.mk b) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨eOpOp⟩ := nonempty_iso_op_of_iso e
  let eIso := (SSet.mapHomotopyCategory (opFunctorCompOpFunctorIso.app X).hom).mapIso eOpOp
  exact ⟨eIso⟩

/-- Postcomposition along an isomorphism in the homotopy category induces an isomorphism of
right mapping spaces in `KanHomotopyCategory`. -/
theorem kanIso_rightMappingSpace_of_iso {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y₁ y₂ : X _⦋0⦌}
    (e : SSet.HomotopyCategory.mk y₁ ≅ SSet.HomotopyCategory.mk y₂) :
    Nonempty (toKanHomotopyCategory.{u}.obj (rightMappingSpace x y₁) ≅
      toKanHomotopyCategory.{u}.obj (rightMappingSpace x y₂)) := by
  let K := toKanHomotopyCategory.{u}
  obtain ⟨f, g, ⟨τ₁⟩, ⟨τ₂⟩⟩ := exists_edge_iso_witness e
  let isoShared : K.obj (LeanFormalizations.Quasicategories.rightMappingSpace x y₁) ≅
      K.obj (LeanFormalizations.Quasicategories.rightMappingSpace x y₂) :=
    { hom := K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x f)
      inv := K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x g)
      hom_inv_id := (rightMappingSpacePostcompose_comp_in_homotopyCategory x τ₁).trans
        (rightMappingSpacePostcompose_id_in_homotopyCategory x y₁)
      inv_hom_id := (rightMappingSpacePostcompose_comp_in_homotopyCategory x τ₂).trans
        (rightMappingSpacePostcompose_id_in_homotopyCategory x y₂) }
  exact ⟨K.mapIso (rightMappingSpaceIso x y₁) ≪≫ isoShared ≪≫
    (K.mapIso (rightMappingSpaceIso x y₂)).symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem evalAtVertex_app_zero_local {T C : SSet.{v}} (t : T _⦋0⦌)
    (z : ((ihom T).obj C) _⦋0⦌) :
    (evalAtVertex t C).app (op ⦋0⦌) z =
      ((SSet.functionSpaceVertexEquiv T C).symm z).app (op ⦋0⦌) t := by
  let e := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, comp_evalAtVertex,
    SSet.yonedaEquiv_symm_zero t]
  change lift (SSet.const t) (𝟙 Δ[0]) ≫ uncurry (SSet.yonedaEquiv.symm z) =
    SSet.const t ≫ ((Iso.refl T ⊗ᵢ e) ≪≫ ρ_ T).inv ≫ uncurry (SSet.yonedaEquiv.symm z)
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Iso.trans_inv, tensorIso_inv, Iso.refl_inv, id_tensorHom, Category.assoc,
      whiskerLeft_fst, ← rightUnitor_hom, Iso.inv_hom_id, Category.comp_id, lift_fst]
  · apply stdSimplex.isTerminalObj₀.hom_ext

set_option backward.isDefEq.respectTransparency false in
/-- In `toKanHomotopyCategory.{u}`, the right mapping space `Hom^R_X(x, y)` is isomorphic to the
space obtained by evaluating the printed Yoneda embedding at `x` and `y`. -/
theorem kanIso_rightMappingSpace_printedYonedaEvaluation {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) :
    Nonempty (toKanHomotopyCategory.{u}.obj (rightMappingSpace x y) ≅
      toKanHomotopyCategory.{u}.obj
        (spaces.vertexEquiv
          ((printedYonedaEmbedding X ≫
              evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌)
            (ULift.up y))).obj) := by
  let K := toKanHomotopyCategory.{u}
  have hVal : (spaces.vertexEquiv
        ((printedYonedaEmbedding X ≫
            evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌)
          (ULift.up y))).obj =
      (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) := by
    change (spaces.vertexEquiv
      ((evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}).app (op ⦋0⦌)
        (printedYonedaVertex y))).obj = _
    rw [evalAtVertex_app_zero_local]
    exact printedYonedaPresheaf_vertex y x
  let H := LeanFormalizations.Quasicategories.RightMappingComparison.realizedHom
    coherentRealization coherentRealizationObjectsIso x y
  have hRealIso : K.obj (rightMappingSpace x y) ≅
      K.obj (rightMappingRealization.obj (rightMappingSpace x y)) :=
    (rightMappingRealizationDerivedIso.app (K.obj (rightMappingSpace x y))).symm ≪≫
      rightMappingRealizationDerivedComparison.app (rightMappingSpace x y)
  have hCompIso : IsIso (K.map (rightMappingComparison x y)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (forall_simplicialGeometricWeakEquivalences_rightMappingComparison X x y)
  have hUnitIso : IsIso (K.map (cgGeometricRealizationAdjunction.unit.app H)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (cgGeometricRealization_unit_weakEquivalence H)
  have hSingEq : cgSingular.obj (cgGeometricRealization.obj H) =
      (printedYonedaObject x ⟶[SSet.{u}] printedYonedaObject y) := rfl
  exact ⟨hRealIso ≪≫ asIso (K.map (rightMappingComparison x y)) ≪≫
    asIso (K.map (cgGeometricRealizationAdjunction.unit.app H)) ≪≫
    eqToIso (congrArg K.obj (hSingEq.trans hVal.symm))⟩

/-- Transfer `IsEssentiallyCardinalSmallSpace` along an isomorphism in `toKanHomotopyCategory`
between the underlying Kan complexes of two vertices of `spaces.{u + 1}`. -/
theorem isEssentiallyCardinalSmallSpace_iff_of_kanIso {z₁ z₂ : spaces.{u + 1} _⦋0⦌}
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (e : toKanHomotopyCategory.{u + 1}.obj (spaces.vertexEquiv z₁).obj ≅
      toKanHomotopyCategory.{u + 1}.obj (spaces.vertexEquiv z₂).obj) :
    IsEssentiallyCardinalSmallSpace.{u + 1, u} τ z₁ ↔
      IsEssentiallyCardinalSmallSpace.{u + 1, u} τ z₂ := by
  have hz₁ : z₁ = spaces.ofKan (spaces.vertexEquiv z₁) := (spaces.vertexEquiv.symm_apply_apply z₁).symm
  have hz₂ : z₂ = spaces.ofKan (spaces.vertexEquiv z₂) := (spaces.vertexEquiv.symm_apply_apply z₂).symm
  rw [hz₁, hz₂]
  let : (spaces.vertexEquiv z₁).obj.KanComplex := (spaces.vertexEquiv z₁).property
  let : (spaces.vertexEquiv z₂).obj.KanComplex := (spaces.vertexEquiv z₂).property
  rw [isEssentiallyCardinalSmallSpace_ofKan_iff hτ, isEssentiallyCardinalSmallSpace_ofKan_iff hτ]
  exact ⟨fun ⟨A, hA, ⟨eA⟩⟩ ↦ ⟨A, hA, ⟨eA ≪≫ e⟩⟩, fun ⟨A, hA, ⟨eA⟩⟩ ↦ ⟨A, hA, ⟨eA ≪≫ e.symm⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.4.7.6 transferred to mapping spaces in any quasicategory `X`.**
If `c : K◁ ⟶ X` is a `κ`-small limit diagram in `X : SSet.{u + 1}`, `τ : Cardinal.{u}` is
regular with `ℵ₀ < τ` and `HasSharpCardinalBound κ τ`, and `Hom^R_X(x, c(k))` is essentially
`τ`-small for every vertex `k` of `K`, then `Hom^R_X(x, lim c)` is essentially `τ`-small. -/
theorem isEssentiallyCardinalSmallSpace_rightMappingSpace_of_isLimitDiagram
    {K X : SSet.{u + 1}} [X.Quasicategory] {κ τ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ)
    (hκτ : HasSharpCardinalBound κ τ) (hK : IsKappaSmall K κ)
    (c : simplicialLeftCone K ⟶ X) (hc : IsLimitDiagram c) (x : X _⦋0⦌)
    (hVert : ∀ k : K _⦋0⦌,
      IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨rightMappingSpace x ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k),
          rightMappingSpace_kanComplex _ _⟩)) :
    IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
      (spaces.ofKan ⟨rightMappingSpace x (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)),
        rightMappingSpace_kanComplex _ _⟩) := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let ev := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1}
  let qL : simplicialLeftCone (L.obj K) ⟶ L.obj X :=
    (printedYonedaLiftedConeIso K).inv ≫ L.map c
  have hqL : IsLimitDiagram qL := isLimitDiagram_printedYonedaLiftedCone c hc
  let cS : simplicialLeftCone (L.obj K) ⟶ spaces.{u + 1} :=
    qL ≫ printedYonedaEmbedding X ≫ ev
  have hcS : IsLimitDiagram cS :=
    isLimitDiagram_printedYoneda_evaluation qL hqL (printedYonedaEvaluationVertex x)
  let : FunctorToTypes.Small.{u + 1} (L.obj K) := fun d ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  have hLK : IsKappaSmall (L.obj K) κ := by
    let eN : (L.obj K).N ≃ K.N :=
      { toFun s := SSet.N.mk s.simplex.down
          ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff K s.simplex.down).1 s.nonDegenerate)
        invFun s := SSet.N.mk (ULift.up s.simplex)
          ((LeanFormalizations.Quasicategories.nonDegenerate_ulift_iff K s.simplex).2 s.nonDegenerate)
        left_inv s := by
          obtain ⟨n, s, rfl⟩ := s.mk_surjective
          rfl
        right_inv s := by
          obtain ⟨n, s, rfl⟩ := s.mk_surjective
          rfl }
    exact hK.of_injective eN eN.injective
  have hb : ∀ s : (L.obj K) _⦋0⦌,
      IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        ((simplicialLeftConeDiagram.app (L.obj K) ≫ cS).app (op ⦋0⦌) s) := by
    intro s
    have hdiag : simplicialLeftConeDiagram.app (L.obj K) ≫ qL =
        L.map (simplicialLeftConeDiagram.app K ≫ c) := by
      rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp]
    have hEq : (simplicialLeftConeDiagram.app (L.obj K) ≫ cS).app (op ⦋0⦌) s =
        (printedYonedaEmbedding X ≫ ev).app (op ⦋0⦌)
          (ULift.up ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) s.down)) := by
      change (ev.app (op ⦋0⦌))
        ((printedYonedaEmbedding X).app (op ⦋0⦌)
          ((simplicialLeftConeDiagram.app (L.obj K) ≫ qL).app (op ⦋0⦌) s)) = _
      rw [hdiag]
      rfl
    rw [hEq]
    obtain ⟨eK⟩ := kanIso_rightMappingSpace_printedYonedaEvaluation x
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) s.down)
    have hK' : toKanHomotopyCategory.{u + 1}.obj
        (spaces.vertexEquiv (spaces.ofKan ⟨rightMappingSpace x
          ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) s.down),
          rightMappingSpace_kanComplex _ _⟩)).obj ≅
        toKanHomotopyCategory.{u + 1}.obj
          (spaces.vertexEquiv ((printedYonedaEmbedding X ≫ ev).app (op ⦋0⦌)
            (ULift.up ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) s.down)))).obj := by
      rw [spaces.vertexEquiv_ofKan]
      exact eK
    exact (isEssentiallyCardinalSmallSpace_iff_of_kanIso hτ hK').1 (hVert s.down)
  have hApex := isEssentiallyCardinalSmallSpace_limit.{u + 1, u} hτ₀ hκτ hLK
    (simplicialLeftConeDiagram.app (L.obj K) ≫ cS) hb cS rfl hcS
  have hPtIso : simplicialLeftConePoint.app (L.obj K) ≫ (printedYonedaLiftedConeIso K).inv =
      (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ L.map (simplicialLeftConePoint.app K) := by
    apply (Iso.comp_inv_eq _).2
    rw [Category.assoc]
    apply (Iso.eq_inv_comp _).2
    exact (uliftStdJoinIso_inl.{u + 1, u + 2} ⦋0⦌ K).symm
  have hApexEq : SSet.yonedaEquiv (simplicialLeftConePoint.app (L.obj K) ≫ cS) =
      (printedYonedaEmbedding X ≫ ev).app (op ⦋0⦌)
        (ULift.up (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))) := by
    have h1 : simplicialLeftConePoint.app (L.obj K) ≫ qL =
        (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫
          L.map (simplicialLeftConePoint.app K ≫ c) := by
      dsimp only [qL]
      rw [← Category.assoc, hPtIso, Category.assoc, ← Functor.map_comp]
    change (cS.app (op ⦋0⦌)) (simplicialLeftConeVertex (L.obj K)) = _
    have hV : qL.app (op ⦋0⦌) (simplicialLeftConeVertex (L.obj K)) =
        ULift.up (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
      have hEval := ConcreteCategory.congr_hom
        (NatTrans.congr_app h1 (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2})))
      exact hEval
    change (printedYonedaEmbedding X ≫ ev).app (op ⦋0⦌)
      (qL.app (op ⦋0⦌) (simplicialLeftConeVertex (L.obj K))) = _
    rw [hV]
  rw [hApexEq] at hApex
  obtain ⟨eA⟩ := kanIso_rightMappingSpace_printedYonedaEvaluation x
    (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))
  have hA' : toKanHomotopyCategory.{u + 1}.obj
      (spaces.vertexEquiv (spaces.ofKan ⟨rightMappingSpace x
        (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)),
        rightMappingSpace_kanComplex _ _⟩)).obj ≅
      toKanHomotopyCategory.{u + 1}.obj
        (spaces.vertexEquiv ((printedYonedaEmbedding X ≫ ev).app (op ⦋0⦌)
          (ULift.up (c.app (op ⦋0⦌) (simplicialLeftConeVertex K))))).obj := by
    rw [spaces.vertexEquiv_ofKan]
    exact eA
  exact (isEssentiallyCardinalSmallSpace_iff_of_kanIso hτ hA').2 hApex

private theorem mem_degenerate_op_iff (X : SSet.{u}) {n : ℕ} (x : X.op _⦋n⦌) :
    x ∈ X.op.degenerate n ↔ opObjEquiv x ∈ X.degenerate n := by
  let : SimplexCategory.rev.IsEquivalence := SimplexCategory.revEquivalence.isEquivalence_functor
  simp only [SSet.mem_degenerate_iff]
  constructor
  · rintro ⟨m, hm, f, hf, y, hy⟩
    refine ⟨m, hm, SimplexCategory.rev.map f, inferInstance, opObjEquiv y, ?_⟩
    exact congrArg opObjEquiv hy
  · rintro ⟨m, hm, f, hf, y, hy⟩
    refine ⟨m, hm, SimplexCategory.rev.map f, inferInstance, opObjEquiv.symm y, ?_⟩
    apply opObjEquiv.injective
    have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
      ext i
      exact congrArg Fin.val (by
        change ((f i.rev.rev).rev).rev = f i
        rw [Fin.rev_rev, Fin.rev_rev])
    change X.map (SimplexCategory.rev.map (SimplexCategory.rev.map f)).op y = opObjEquiv x
    rw [hrev]
    exact hy

/-- Opposite-duality equivalence of nondegenerate simplices: `X.op` is `κ`-small iff `X` is. -/
theorem isKappaSmall_op_iff (X : SSet.{u}) (κ : Cardinal.{v}) :
    IsKappaSmall X.op κ ↔ IsKappaSmall X κ := by
  let e : X.op.N ≃ X.N :=
    { toFun s := SSet.N.mk (opObjEquiv s.simplex)
        (by
          change opObjEquiv s.simplex ∉ X.degenerate s.dim
          rw [← mem_degenerate_op_iff]; exact s.nonDegenerate)
      invFun s := SSet.N.mk (opObjEquiv.symm s.simplex)
        (by
          change opObjEquiv.symm s.simplex ∉ X.op.degenerate s.dim
          rw [mem_degenerate_op_iff, Equiv.apply_symm_apply]; exact s.nonDegenerate)
      left_inv s := by
        obtain ⟨n, ⟨x, hx⟩, rfl⟩ := s.mk_surjective
        simp only [SSet.N.mk_simplex]
        congr! 1
      right_inv s := by
        obtain ⟨n, ⟨x, hx⟩, rfl⟩ := s.mk_surjective
        simp only [SSet.N.mk_simplex]
        congr! 1 }
  exact ⟨fun h ↦ h.of_injective e.symm e.symm.injective, fun h ↦ h.of_injective e e.injective⟩

/-- Taking opposite preserves essential `τ`-smallness of Kan complexes. -/
theorem isEssentiallyCardinalSmallSpace_op_of_kan {Z : SSet.{u + 1}} [Z.KanComplex]
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hZ : IsEssentiallyCardinalSmallSpace.{u + 1, u} τ (spaces.ofKan ⟨Z, inferInstance⟩)) :
    IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
      (spaces.ofKan ⟨Z.op, kanComplex_op⟩) := by
  let : Z.op.KanComplex := kanComplex_op
  rw [isEssentiallyCardinalSmallSpace_ofKan_iff hτ] at hZ ⊢
  obtain ⟨A, hA, ⟨e⟩⟩ := hZ
  let : A.obj.KanComplex := A.property
  let : A.obj.op.KanComplex := kanComplex_op
  obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory.{u + 1} e.hom
  have hgIso : IsIso (toKanHomotopyCategory.{u + 1}.map g) := by rw [hg]; infer_instance
  have hgWeak : simplicialGeometricWeakEquivalences g :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).2 hgIso
  have hgOpWeak : simplicialGeometricWeakEquivalences (opFunctor.map g) :=
    (simplicialGeometricWeakEquivalences_opFunctor_map_iff g).2 hgWeak
  have hgOpIso : IsIso (toKanHomotopyCategory.{u + 1}.map (opFunctor.map g)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hgOpWeak
  exact ⟨⟨A.obj.op, inferInstance⟩, (isKappaSmall_op_iff A.obj τ).2 hA,
    ⟨asIso (toKanHomotopyCategory.{u + 1}.map (opFunctor.map g))⟩⟩

/-- Right mapping spaces in `X.op` are essentially `τ`-small iff the reversed right mapping spaces
in `X` are essentially `τ`-small. -/
theorem isEssentiallyCardinalSmallSpace_rightMappingSpace_op_iff {X : SSet.{u + 1}}
    [X.Quasicategory] {τ : Cardinal.{u}} (hτ : τ.IsRegular) (x y : X _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨rightMappingSpace (C := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x),
          @rightMappingSpace_kanComplex _ LeanFormalizations.Quasicategories.quasicategory_op _ _⟩) ↔
      IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨rightMappingSpace x y, rightMappingSpace_kanComplex _ _⟩) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (C := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let K := toKanHomotopyCategory.{u + 1}
  have hOpIso : Nonempty (K.obj (rightMappingSpace (C := X.op)
        (opObjEquiv.symm y) (opObjEquiv.symm x)) ≅
      K.obj (rightMappingSpace x y).op) := by
    obtain ⟨rLR, hrLR⟩ :=
      exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace x y
    have h₁ : IsIso (K.map (opFunctor.map rLR)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        ((simplicialGeometricWeakEquivalences_opFunctor_map_iff rLR).2
          (simplicialGeometricWeakEquivalences_of_homotopyInverse hrLR))
    exact ⟨K.mapIso (rightMappingSpaceIso (X := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x)) ≪≫
      (K.mapIso (LeanFormalizations.Quasicategories.leftMappingSpaceOpIso x y)).symm ≪≫
      (asIso (K.map (opFunctor.map rLR))).symm⟩
  obtain ⟨eOp⟩ := hOpIso
  have hTr : IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
      (spaces.ofKan ⟨rightMappingSpace (C := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x),
        rightMappingSpace_kanComplex _ _⟩) ↔
      IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨(rightMappingSpace x y).op, kanComplex_op⟩) := by
    let : (rightMappingSpace x y).op.KanComplex := kanComplex_op
    rw [isEssentiallyCardinalSmallSpace_ofKan_iff hτ, isEssentiallyCardinalSmallSpace_ofKan_iff hτ]
    exact ⟨fun ⟨A, hA, ⟨eA⟩⟩ ↦ ⟨A, hA, ⟨eA ≪≫ eOp⟩⟩,
      fun ⟨A, hA, ⟨eA⟩⟩ ↦ ⟨A, hA, ⟨eA ≪≫ eOp.symm⟩⟩⟩
  rw [hTr]
  constructor
  · intro h
    have h2 := isEssentiallyCardinalSmallSpace_op_of_kan hτ h
    rw [isEssentiallyCardinalSmallSpace_ofKan_iff hτ] at h2 ⊢
    obtain ⟨A, hA, ⟨eA⟩⟩ := h2
    exact ⟨A, hA, ⟨eA ≪≫ K.mapIso (opFunctorCompOpFunctorIso.app (rightMappingSpace x y))⟩⟩
  · exact isEssentiallyCardinalSmallSpace_op_of_kan hτ

end MappingSpaceHelpers

section LocalSmallness

/-- Every `u`-small simplicial set `A : SSet.{u + 1}` is `σ`-small for some regular cardinal
`σ : Cardinal.{u}` strictly above `ℵ₀`. -/
theorem exists_isKappaSmall_of_small (A : SSet.{u + 1}) [FunctorToTypes.Small.{u} A] :
    ∃ σ : Cardinal.{u}, σ.IsRegular ∧ Cardinal.aleph0 < σ ∧ IsKappaSmall A σ := by
  have hSmallN : Small.{u} A.N := by
    let ι : A.N → Σ n : ℕ, A _⦋n⦌ := fun s ↦ ⟨s.dim, s.simplex⟩
    have hInj : Function.Injective ι := by
      intro x y h
      obtain ⟨n, ⟨sx, hnx⟩, rfl⟩ := x.mk_surjective
      obtain ⟨m, ⟨sy, hny⟩, rfl⟩ := y.mk_surjective
      dsimp only [ι] at h
      have hnm : n = m := congrArg Sigma.fst h
      subst hnm
      have hs : sx = sy := eq_of_heq (Sigma.mk.inj h).2
      subst hs
      rfl
    let : ∀ n : ℕ, Small.{u} (A _⦋n⦌) := fun n ↦ inferInstance
    exact small_of_injective hInj
  let μ : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk (Shrink.{u} A.N))
  let σ : Cardinal.{u} := Order.succ μ
  have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hσReg : σ.IsRegular := Cardinal.isRegular_succ hμ
  have hσ₀ : Cardinal.aleph0 < σ := lt_of_le_of_lt hμ (Order.lt_succ μ)
  have hA : IsKappaSmall A σ := by
    rw [IsKappaSmall, HasCardinalLT, Cardinal.lift_mk_eq'.2 ⟨equivShrink.{u} A.N⟩]
    exact Cardinal.lift_lt.2 (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ μ))
  exact ⟨σ, hσReg, hσ₀, hA⟩

/-- Every `κ`-accessible quasicategory `X : SSet.{u + 1}` is locally `u`-small: every right
mapping space `Hom^R_X(x, y)` is essentially `u`-small. -/
theorem locallySmall_of_isKappaAccessible {X : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) :
    ∀ x y : X _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc
  let : X.Quasicategory := hCol.quasicategory
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  -- Step 1: For every generator `b : B _⦋0⦌` and every `y : X _⦋0⦌`, `Hom^R_X(f(b), y)` has a
  -- small Kan model at some regular cardinal `σ : Cardinal.{u}`.
  have hGenMap (b : B _⦋0⦌) (y : X _⦋0⦌) :
      ∃ σ : Cardinal.{u}, σ.IsRegular ∧ Cardinal.aleph0 < σ ∧
        IsEssentiallyCardinalSmallSpace.{u + 1, u} σ
          (spaces.ofKan ⟨rightMappingSpace (f.app (op ⦋0⦌) b) y,
            rightMappingSpace_kanComplex _ _⟩) := by
    obtain ⟨K, hSmallK, hK, d, c, hcd, hc, ⟨eY⟩⟩ := hGen y
    let : FunctorToTypes.Small.{u} K := hSmallK
    let y' := colimitConeApex c
    have hy' : simplicialRightConePoint.app K ≫ c = SSet.const y' := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    obtain ⟨eFilt⟩ := kanIso_rightMappingSpace_filteredColimit hK f hf b (hComp b) d c hcd hc hy'
    obtain ⟨eIso⟩ := kanIso_rightMappingSpace_of_iso (f.app (op ⦋0⦌) b) eY
    obtain ⟨σB, hσBreg, hσB₀, hBsmall⟩ := exists_isKappaSmall_of_small B
    obtain ⟨σK, hσKreg, hσK₀, hKsmall⟩ := exists_isKappaSmall_of_small K
    let σ : Cardinal.{u} := Order.succ (max σB σK)
    have hσReg : σ.IsRegular := Cardinal.isRegular_succ (le_trans hσB₀.le (le_max_left _ _))
    let : Fact σ.IsRegular := ⟨hσReg⟩
    have hσ₀ : Cardinal.aleph0 < σ :=
      lt_of_lt_of_le hσB₀ (le_trans (le_max_left _ _) (Order.le_succ _))
    have hBσ : IsKappaSmall B σ :=
      lt_of_lt_of_le hBsmall (Cardinal.lift_le.2 (le_trans (le_max_left _ _) (Order.le_succ _)))
    have hKσ : IsKappaSmall K σ :=
      lt_of_lt_of_le hKsmall (Cardinal.lift_le.2 (le_trans (le_max_right _ _) (Order.le_succ _)))
    let P := pullback (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)) d
    have hPsmall : IsKappaSmall P σ :=
      isKappaSmall_pullback _ d hσ₀ (isKappaSmall_undercategory_const hσ₀ hBσ b) hKσ
    let R := smallKanReplacement P
    have hRsmall : IsKappaSmall R σ := isKappaSmall_smallKanReplacement hσReg hσ₀ hPsmall
    have hUnitIso : IsIso (toKanHomotopyCategory.{u + 1}.map (smallKanReplacementUnit P)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_smallKanReplacementUnit P)
    let : (rightMappingSpace (f.app (op ⦋0⦌) b) y).KanComplex := rightMappingSpace_kanComplex _ _
    refine ⟨σ, hσReg, hσ₀, (isEssentiallyCardinalSmallSpace_ofKan_iff hσReg).2
      ⟨⟨R, inferInstance⟩, hRsmall,
        ⟨(asIso (toKanHomotopyCategory.{u + 1}.map (smallKanReplacementUnit P))).symm ≪≫
          eFilt ≪≫ eIso⟩⟩⟩
  -- Step 2: For arbitrary `x, y : X _⦋0⦌`, write `x` as a `u`-small `κ`-filtered colimit of
  -- `B`-objects, dualize to a limit in `X.op`, and apply HTT Lemma 5.4.7.6.
  intro x y
  obtain ⟨K, hSmallK, hK, d, c, hcd, hc, ⟨eX⟩⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hSmallK
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (rightMappingSpace (C := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (C := X.op) (opObjEquiv.symm y) (opObjEquiv.symm (colimitConeApex c))).KanComplex :=
    rightMappingSpace_kanComplex _ _
  obtain ⟨κK, hκKreg, hκK₀, hKsmall⟩ := exists_isKappaSmall_of_small K
  let σOf (k : K _⦋0⦌) : Cardinal.{u} := (hGenMap (d.app (op ⦋0⦌) k) y).choose
  have hσOf_spec (k : K _⦋0⦌) := (hGenMap (d.app (op ⦋0⦌) k) y).choose_spec
  let : Small.{u} (K _⦋0⦌) := hSmallK (op ⦋0⦌)
  let σFam : Shrink.{u} (K _⦋0⦌) → Cardinal.{u} :=
    fun s ↦ σOf ((equivShrink.{u} (K _⦋0⦌)).symm s)
  let supσ : Cardinal.{u} := ⨆ s : Shrink.{u} (K _⦋0⦌), σFam s
  let μ : Cardinal.{u} := max Cardinal.aleph0 (max κK supσ)
  let τ : Cardinal.{u} := Order.succ (2 ^ μ)
  have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hτReg : τ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
  have hτ₀ : Cardinal.aleph0 < τ :=
    lt_of_le_of_lt (le_trans hμ₀ (Cardinal.cantor μ).le) (Order.lt_succ _)
  have hSharp : HasSharpCardinalBound κK τ :=
    hasSharpCardinalBound_succ_two_pow (le_trans (le_max_left _ _) (le_max_right _ _)) hμ₀
  have hσLeτ (k : K _⦋0⦌) : σOf k ≤ τ := by
    have h1 : σOf k ≤ supσ := by
      have hk : k = (equivShrink.{u} (K _⦋0⦌)).symm (equivShrink.{u} (K _⦋0⦌) k) :=
        ((equivShrink.{u} (K _⦋0⦌)).symm_apply_apply k).symm
      rw [hk]
      exact le_ciSup Cardinal.bddAbove_of_small (equivShrink.{u} (K _⦋0⦌) k)
    exact le_trans h1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (Cardinal.cantor μ).le (Order.le_succ _)))
  -- Dualize `c : K▷ ⟶ X` to a limit cone `cOp : (K.op)◁ ⟶ X.op`.
  let cOp : simplicialLeftCone K.op ⟶ X.op := oppositeCoconeDiagram c
  have hcOp : IsLimitDiagram cOp := (isColimitDiagram_iff_isLimitDiagram_opposite c).1 hc
  have hKopSmall : IsKappaSmall K.op κK := (isKappaSmall_op_iff K κK).2 hKsmall
  have hVertOp (k : K.op _⦋0⦌) :
      IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
        (spaces.ofKan ⟨rightMappingSpace (C := X.op) (opObjEquiv.symm y)
          ((simplicialLeftConeDiagram.app K.op ≫ cOp).app (op ⦋0⦌) k),
          rightMappingSpace_kanComplex _ _⟩) := by
    have hBaseOp : (simplicialLeftConeDiagram.app K.op ≫ cOp).app (op ⦋0⦌) k =
        opObjEquiv.symm (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) (opObjEquiv k))) := by
      have hR : simplicialLeftConeDiagram.app K.op ≫ cOp = opFunctor.map (d ≫ f) :=
        (oppositeCoconeDiagram_restrict c).trans (congrArg opFunctor.map hcd)
      rw [hR]
      rfl
    rw [hBaseOp]
    refine (isEssentiallyCardinalSmallSpace_rightMappingSpace_op_iff hτReg _ _).2 ?_
    have hk := (hσOf_spec (opObjEquiv k)).2.2
    let : (rightMappingSpace (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) (opObjEquiv k))) y).KanComplex :=
      rightMappingSpace_kanComplex _ _
    rw [isEssentiallyCardinalSmallSpace_ofKan_iff (hσOf_spec (opObjEquiv k)).1] at hk
    rw [isEssentiallyCardinalSmallSpace_ofKan_iff hτReg]
    obtain ⟨A, hA, eA⟩ := hk
    exact ⟨A, lt_of_lt_of_le hA (Cardinal.lift_le.2 (hσLeτ (opObjEquiv k))), eA⟩
  have hLimOp := isEssentiallyCardinalSmallSpace_rightMappingSpace_of_isLimitDiagram
    hκKreg hτReg hτ₀ hSharp hKopSmall cOp hcOp (opObjEquiv.symm y) hVertOp
  have hApexOp : cOp.app (op ⦋0⦌) (simplicialLeftConeVertex K.op) =
      opObjEquiv.symm (colimitConeApex c) := by
    have hPt : simplicialLeftConePoint.app K.op ≫ cOp =
        (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
          opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
      change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫
        ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map c) = _
      have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
      have h₂ := congrArg ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ ·) h₁
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
      rw [← Category.assoc, ← h₂, Category.assoc]
      exact congrArg ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ ·) (opFunctor.map_comp _ _).symm
    have hconst : simplicialRightConePoint.app K ≫ c = SSet.const (colimitConeApex c) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    have hop : (SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u + 1}) ⟶ X) =
        SSet.const (opObjEquiv.symm (colimitConeApex c)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change opObjEquiv.symm ((SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u + 1}) ⟶ X).app
        (op ⦋0⦌) _) = _
      simp [SSet.const_app]
    have hEq := (hPt.trans (congrArg ((SSet.stdSimplex.opIso.{u + 1} ⦋0⦌).inv ≫ opFunctor.map ·) hconst)).trans hop
    exact (congrArg SSet.yonedaEquiv hEq).trans (SSet.yonedaEquiv_const _)
  rw [hApexOp] at hLimOp
  -- Transfer from `colimitConeApex c` to `x` via `eX : colimitConeApex c ≅ x` in `X.HomotopyCategory`.
  obtain ⟨eXop⟩ := nonempty_iso_op_of_iso eX
  obtain ⟨eOpX⟩ := kanIso_rightMappingSpace_of_iso (X := X.op) (opObjEquiv.symm y) eXop.symm
  have hXop : IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
      (spaces.ofKan ⟨rightMappingSpace (C := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x),
        rightMappingSpace_kanComplex _ _⟩) := by
    rw [isEssentiallyCardinalSmallSpace_ofKan_iff hτReg] at hLimOp ⊢
    obtain ⟨A, hA, ⟨eA⟩⟩ := hLimOp
    exact ⟨A, hA, ⟨eA ≪≫ eOpX⟩⟩
  have hX := (isEssentiallyCardinalSmallSpace_rightMappingSpace_op_iff hτReg x y).1 hXop
  exact isEssentiallySmallSpace_of_isKappaSmall_kanModel hτReg
    ((isEssentiallyCardinalSmallSpace_ofKan_iff hτReg).1 hX)

end LocalSmallness

section RankRaising

/-- Applying `opFunctor` preserves homotopy between morphisms into a quasicategory. -/
theorem AreHomotopic.op {K X : SSet.{u}} [X.Quasicategory] {f g : K ⟶ X}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : opFunctor.IsEquivalence := opEquivalence.isEquivalence_functor
  rw [areHomotopic_iff_areLeftHomotopic] at h ⊢
  obtain ⟨I, H, h₀, h₁⟩ := h
  have hMonoDesc : Mono (coprod.desc (opFunctor.map I.i₀) (opFunctor.map I.i₁)) := by
    have hEq : coprod.desc (opFunctor.map I.i₀) (opFunctor.map I.i₁) =
        (coprodComparison opFunctor K K) ≫ opFunctor.map (coprod.desc I.i₀ I.i₁) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc, ← Category.assoc, inl_coprodComparison, ← opFunctor.map_comp,
          coprod.inl_desc]
      · rw [coprod.inr_desc, ← Category.assoc, inr_coprodComparison, ← opFunctor.map_comp,
          coprod.inr_desc]
    rw [hEq]
    have : Mono (coprod.desc I.i₀ I.i₁) := I.mono_desc
    exact mono_comp _ _
  have hrCat : SimplicialMap.IsCategoricalEquivalence (opFunctor.map I.r) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      ((categoricalEquivalences_op_iff I.r).2
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences I.r).1
          I.isCategoricalEquivalence_r))
  let Iop : MappingCylinder K.op :=
    { obj := I.obj.op
      i₀ := opFunctor.map I.i₀
      i₁ := opFunctor.map I.i₁
      r := opFunctor.map I.r
      i₀_comp_r := by rw [← opFunctor.map_comp, I.i₀_comp_r, opFunctor.map_id]
      i₁_comp_r := by rw [← opFunctor.map_comp, I.i₁_comp_r, opFunctor.map_id]
      mono_desc := hMonoDesc
      isCategoricalEquivalence_r := hrCat }
  exact ⟨Iop, opFunctor.map H,
    by rw [← opFunctor.map_comp, h₀], by rw [← opFunctor.map_comp, h₁]⟩

/-- Two colimit diagrams in a quasicategory with homotopic base diagrams have isomorphic apices
in the homotopy category. -/
theorem nonempty_iso_colimitConeApex_of_areHomotopic_base {K X : SSet.{u}} [X.Quasicategory]
    {c₀ c₁ : simplicialRightCone K ⟶ X} (hc₀ : IsColimitDiagram c₀) (hc₁ : IsColimitDiagram c₁)
    (hbase : AreHomotopic (simplicialRightConeDiagram.app K ≫ c₀)
      (simplicialRightConeDiagram.app K ≫ c₁)) :
    Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c₀) ≅
      SSet.HomotopyCategory.mk (colimitConeApex c₁)) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hbaseOp : AreHomotopic (simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c₀)
      (simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c₁) := by
    have hR0 : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c₀ =
        opFunctor.map (simplicialRightConeDiagram.app K ≫ c₀) :=
      oppositeCoconeDiagram_restrict c₀
    have hR1 : simplicialLeftConeDiagram.app K.op ≫ oppositeCoconeDiagram c₁ =
        opFunctor.map (simplicialRightConeDiagram.app K ≫ c₁) :=
      oppositeCoconeDiagram_restrict c₁
    rw [hR0, hR1]
    exact hbase.op
  have hConeHom := areHomotopic_of_isLimitDiagram_of_areHomotopic_base
    ((isColimitDiagram_iff_isLimitDiagram_opposite c₀).1 hc₀)
    ((isColimitDiagram_iff_isLimitDiagram_opposite c₁).1 hc₁) hbaseOp
  have hPtHom := hConeHom.comp_left (simplicialLeftConePoint.app K.op)
  obtain ⟨isoPt⟩ := Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hPtHom)
  have hEv := (SSet.mapHomotopyCategory
    (evalAtVertex (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) X.op)).mapIso isoPt
  have hEval (c : simplicialRightCone K ⟶ X) :
      (evalAtVertex (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) X.op).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv _ _ (simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram c)) =
      opObjEquiv.symm (colimitConeApex c) := by
    rw [evalAtVertex_app_zero_local, Equiv.symm_apply_apply]
    have hPt : simplicialLeftConePoint.app K.op ≫ oppositeCoconeDiagram c =
        (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
          opFunctor.map (simplicialRightConePoint.app K ≫ c) := by
      change LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] K.op ≫
        ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map c) = _
      have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
        (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
      have h₂ := congrArg ((SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h₁
      rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
      rw [← Category.assoc, ← h₂, Category.assoc]
      exact congrArg ((SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) (opFunctor.map_comp _ _).symm
    have hconst : simplicialRightConePoint.app K ≫ c = SSet.const (colimitConeApex c) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    have hop : (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        opFunctor.map (SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u}) ⟶ X) =
        SSet.const (opObjEquiv.symm (colimitConeApex c)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      change opObjEquiv.symm ((SSet.const (colimitConeApex c) : (Δ[0] : SSet.{u}) ⟶ X).app
        (op ⦋0⦌) _) = _
      simp [SSet.const_app]
    have hEq := (hPt.trans (congrArg ((SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map ·) hconst)).trans hop
    exact (congrArg SSet.yonedaEquiv hEq).trans (SSet.yonedaEquiv_const _)
  have hOpApexIso : SSet.HomotopyCategory.mk (X := X.op) (opObjEquiv.symm (colimitConeApex c₀)) ≅
      SSet.HomotopyCategory.mk (X := X.op) (opObjEquiv.symm (colimitConeApex c₁)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk (hEval c₀).symm) ≪≫ hEv ≪≫
      eqToIso (congrArg SSet.HomotopyCategory.mk (hEval c₁))
  exact (nonempty_iso_of_iso_op hOpApexIso).map Iso.symm

private structure SmallPosetDiagram (B : SSet.{u + 1}) (κ τ : Cardinal.{u}) where
  S : Set τ.out
  hCard : HasCardinalLT S τ
  instOrder : PartialOrder S
  hFilt : letI := instOrder; IsKappaFiltered (nerve (ULift.{u + 1} S)) κ
  diag : letI := instOrder; nerve (ULift.{u + 1} S) ⟶ B

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.4.2.9.** If `X : SSet.{u + 1}` is a `κ`-accessible quasicategory and
`τ : Cardinal.{u}` is a regular cardinal with `HasSharpCardinalBound κ τ`, then `X` is
`τ`-accessible. -/
theorem IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound {X : SSet.{u + 1}}
    {κ τ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} X τ := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  have hLoc := locallySmall_of_isKappaAccessible hAcc
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc
  let : X.Quasicategory := hCol.quasicategory
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  have hColτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    hCol.of_le hτ hκτ.le
  -- Collect a `u`-small set of chosen colimit apices for all `τ`-small `κ`-filtered poset
  -- diagrams in `B`.
  let Idx := SmallPosetDiagram B κ τ
  have hSmallIdx : Small.{u} Idx := by
    have hSmallHom (P : Type u) [PartialOrder P] :
        Small.{u} (nerve (ULift.{u + 1} P) ⟶ B) := by
      let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) := small_nerve_liftedPoset P
      let : ∀ n : ℕ, Small.{u} ((nerve (ULift.{u + 1} P)) _⦋n⦌ → B _⦋n⦌) := fun n ↦
        let _ : Small.{u} ((nerve (ULift.{u + 1} P)) _⦋n⦌) := inferInstance
        let _ : Small.{u} (B _⦋n⦌) := inferInstance
        inferInstance
      exact small_of_injective
        (f := fun (g : nerve (ULift.{u + 1} P) ⟶ B) (n : ℕ) (x : (nerve (ULift.{u + 1} P)) _⦋n⦌) ↦
          g.app (op ⦋n⦌) x)
        (fun g₁ g₂ h ↦ by
          apply SSet.hom_ext; rintro ⟨d⟩
          induction d using SimplexCategory.rec with
          | _ n => apply ConcreteCategory.hom_ext; intro x; exact congrFun (congrFun h n) x)
    let Target := Σ (S : Set τ.out) (hP : PartialOrder S),
      @nerve (ULift.{u + 1} S) (letI := hP; inferInstance) ⟶ B
    let : ∀ (S : Set τ.out) (hP : PartialOrder S),
        Small.{u} (@nerve (ULift.{u + 1} S) (letI := hP; inferInstance) ⟶ B) :=
      fun S hP ↦ letI := hP; hSmallHom S
    have hInj : Function.Injective (fun t : Idx ↦ (⟨t.S, t.instOrder, t.diag⟩ : Target)) := by
      rintro ⟨S₁, hC₁, hP₁, hF₁, d₁⟩ ⟨S₂, hC₂, hP₂, hF₂, d₂⟩ h
      have hS : S₁ = S₂ := congrArg Sigma.fst h
      subst hS
      have hP : hP₁ = hP₂ := eq_of_heq (Sigma.mk.inj h).2 |> fun h' ↦ congrArg Sigma.fst h'
      subst hP
      have hd : d₁ = d₂ := by
        have h' := eq_of_heq (Sigma.mk.inj h).2
        exact eq_of_heq (Sigma.mk.inj h').2
      subst hd
      rfl
    exact small_of_injective hInj
  -- For each `t : Idx`, choose a colimit cone `c_t` in `X` for `t.diag ≫ f`.
  let chooseCone (t : Idx) :
      letI := t.instOrder
      { c : simplicialRightCone (nerve (ULift.{u + 1} t.S)) ⟶ X //
        simplicialRightConeDiagram.app _ ≫ c = t.diag ≫ f ∧ IsColimitDiagram c } := by
    letI := t.instOrder
    let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} t.S)) := small_nerve_liftedPoset t.S
    have hEx := hCol.exists_colimit t.hFilt (t.diag ≫ f)
    exact ⟨hEx.choose, hEx.choose_spec⟩
  let rep (t : Idx) : X _⦋0⦌ := letI := t.instOrder; colimitConeApex (chooseCone t).1
  have hRepComp (t : Idx) : IsKappaCompactObject.{u + 1, u, u} τ (rep t) := by
    let : PartialOrder t.S := t.instOrder
    have hN : HasCardinalLT (nerve (ULift.{u + 1} t.S)).N τ :=
      hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le
        (t.hCard.of_injective ULift.down ULift.down_injective)
    refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hN
      (chooseCone t).1 (chooseCone t).2.2 fun l ↦ ?_
    rw [(chooseCone t).2.1]
    exact (hComp (t.diag.app (op ⦋0⦌) l)).of_le hτ hκτ.le
  -- Form the full subcategory `F_small` on `Set.range rep`, and its replete closure `F_rep`.
  let S : Set (X _⦋0⦌) := Set.range rep
  let : Small.{u} S := small_range rep
  let P_small : ObjectProperty X.HomotopyCategory := fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ S
  let P_rep : ObjectProperty X.HomotopyCategory :=
    fun v ↦ ∃ t : Idx, Nonempty (v ≅ SSet.HomotopyCategory.mk (rep t))
  let F_small := fullSubcategory X P_small
  let F_rep := fullSubcategory X P_rep
  have hSmallF : IsEssentiallySmallQuasicategory.{u} F_small.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall X).1 hLoc S inferInstance
  obtain ⟨Bτ, hSmallBτ, hBτq, eSmall, heSmall⟩ := hSmallF
  let : Bτ.Quasicategory := hBτq
  let : FunctorToTypes.Small.{u} Bτ := hSmallBτ
  let : InnerFibration F_small.ι := innerFibration_fullSubcategory_ι P_small
  let : InnerFibration F_rep.ι := innerFibration_fullSubcategory_ι P_rep
  let : F_small.toSSet.Quasicategory := quasicategory_of_innerFibration F_small.ι
  let : F_rep.toSSet.Quasicategory := quasicategory_of_innerFibration F_rep.ι
  -- `F_small ≤ F_rep`, and the inclusion `j : F_small ⟶ F_rep` is a categorical equivalence!
  have hLe : F_small ≤ F_rep := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    rcases hx v with ⟨t, ht⟩
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk ht.symm)⟩⟩
  let j : F_small.toSSet ⟶ F_rep.toSSet := Subcomplex.homOfLE hLe
  have hj_cat : categoricalEquivalences j := by
    rw [LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun v ↦ ?_⟩, fun x y ↦ ?_⟩
    · -- Essential surjectivity: every vertex of `F_rep` is isomorphic to some `rep t` in `F_small`.
      let vX := SSet.HomotopyCategory.objEquiv v
      have hvProp : P_rep (SSet.HomotopyCategory.mk vX.val) :=
        (mem_fullSubcategory_obj_zero P_rep vX.val).1 vX.property
      obtain ⟨t, ⟨eV⟩⟩ := hvProp
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P_rep).ordinary
      let w : F_small.toSSet _⦋0⦌ :=
        ⟨rep t, (mem_fullSubcategory_obj_zero P_small (rep t)).2 ⟨t, rfl⟩⟩
      refine ⟨SSet.HomotopyCategory.mk w, ⟨?_⟩⟩
      have hEq1 : (SSet.mapHomotopyCategory F_rep.ι).obj
          ((SSet.mapHomotopyCategory j).obj (SSet.HomotopyCategory.mk w)) =
          SSet.HomotopyCategory.mk (rep t) := rfl
      have hEq2 : (SSet.mapHomotopyCategory F_rep.ι).obj v =
          SSet.HomotopyCategory.mk vX.val := by
        have hv' : v = SSet.HomotopyCategory.mk vX :=
          (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
        rw [hv']; rfl
      exact ff.preimageIso (eqToIso hEq1 ≪≫ eV.symm ≪≫ eqToIso hEq2.symm)
    · -- Fully faithful on right mapping spaces because both `F_small.ι` and `F_rep.ι` are!
      let mJ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
      let mR := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      let mS := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_small.ι x y
      have h1 : IsIso mS := isIso_rightMappingSpaceMap_fullSubcategory_ι P_small x y
      have h2 : IsIso mR := isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      have hCompMap : mJ ≫ mR = mS := by
        dsimp only [mJ, mR, mS]
        exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp j F_rep.ι x y).symm
      have hJiso : IsIso mJ := by
        refine ⟨⟨mR ≫ inv mS, ?_, ?_⟩⟩
        · rw [← Category.assoc, hCompMap, IsIso.hom_inv_id]
        · apply (cancel_mono mR).1
          rw [Category.assoc, Category.assoc, hCompMap, IsIso.inv_hom_id, Category.comp_id,
            Category.id_comp]
      exact hasSimplicialHomotopyInverse_of_isIso mJ
  -- Composite equivalence `eRep : Bτ ⟶ F_rep` and fully faithful `fτ : Bτ ⟶ X`.
  let eRep : Bτ ⟶ F_rep.toSSet := eSmall ≫ j
  have heRep : categoricalEquivalences eRep :=
    categoricalEquivalences.comp_mem _ _ heSmall hj_cat
  let fτ : Bτ ⟶ X := eRep ≫ F_rep.ι
  have hfτ : SimplicialMap.IsFullyFaithful fτ := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fτ.app (op ⦋0⦌) x) (fτ.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      eRep).1 heRep).2 x y
    have h2 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep _ _
    have h1Iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap eRep x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hCompτ (b : Bτ _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} τ (fτ.app (op ⦋0⦌) b) := by
    have hb : P_rep (SSet.HomotopyCategory.mk (fτ.app (op ⦋0⦌) b)) :=
      (mem_fullSubcategory_obj_zero P_rep _).1 (eRep.app (op ⦋0⦌) b).property
    obtain ⟨t, ⟨et⟩⟩ := hb
    exact (hRepComp t).of_iso et.symm
  -- Homotopy inverse `gRep : F_rep ⟶ Bτ` of `eRep`.
  obtain ⟨gRep, _, hgRep_eRep⟩ := (categoricalEquivalences_iff_exists_inverse eRep).1 heRep
  have hgRep_hom : AreHomotopic (gRep ≫ eRep) (𝟙 F_rep.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgRep_eRep
  refine ⟨hColτ, Bτ, inferInstance, inferInstance, fτ, hfτ, hCompτ, fun x ↦ ?_⟩
  -- Apply `exists_subdiagram_decomposition` and factor the stage diagram through `F_rep` then `Bτ`!
  obtain ⟨I, hPI, hIfilt, cI, hcIcol, ⟨eI⟩, hStage⟩ :=
    exists_subdiagram_decomposition hCol hτ hκτ f hComp hGen x
  let : PartialOrder I := hPI
  let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} I)) := small_nerve_liftedPoset I
  let dI : nerve (ULift.{u + 1} I) ⟶ X := simplicialRightConeDiagram.app _ ≫ cI
  -- Show every vertex of `dI` lies in `F_rep`, hence `dI` factors through `F_rep.ι`.
  have hdI_mem (k : (nerve (ULift.{u + 1} I)) _⦋0⦌) :
      P_rep (SSet.HomotopyCategory.mk (dI.app (op ⦋0⦌) k)) := by
    let i : I := (nerveEquiv k).down
    have hk : nerveEquiv.symm (ULift.up i) = k := Equiv.symm_apply_apply nerveEquiv k
    obtain ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, hcPapex, _⟩ := hStage i
    let : PartialOrder P := hPP
    -- Embed `P` into `τ.out` to match an index `t : Idx`.
    have hEmb : Cardinal.mk P ≤ Cardinal.mk τ.out := by
      have h1 : Cardinal.mk P < τ := by simpa [HasCardinalLT] using hPcard
      rw [Cardinal.mk_out]; exact h1.le
    obtain ⟨⟨ιP, hιP⟩⟩ := (Cardinal.le_def P τ.out).1 hEmb
    let S₀ : Set τ.out := Set.range ιP
    let ePS : P ≃ S₀ := Equiv.ofInjective ιP hιP
    have hS₀card : HasCardinalLT S₀ τ := hPcard.of_injective ePS.symm ePS.symm.injective
    let instS₀ : PartialOrder S₀ := PartialOrder.lift ePS.symm ePS.symm.injective
    let eOrder : ULift.{u + 1} P ≃o ULift.{u + 1} S₀ :=
      { toFun u := ULift.up (ePS u.down)
        invFun u := ULift.up (ePS.symm u.down)
        left_inv u := by cases u; simp
        right_inv u := by cases u; simp
        map_rel_iff' := by
          intro a b
          change ePS.symm (ePS a.down) ≤ ePS.symm (ePS b.down) ↔ a.down ≤ b.down
          simp }
    let eNerve : nerve (ULift.{u + 1} P) ≅ nerve (ULift.{u + 1} S₀) :=
      { hom := nerveMap eOrder.monotone.functor
        inv := nerveMap eOrder.symm.monotone.functor
        hom_inv_id := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
          exact ComposableArrows.ext (fun i ↦ eOrder.left_inv _) (by subsingleton)
        inv_hom_id := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
          exact ComposableArrows.ext (fun i ↦ eOrder.right_inv _) (by subsingleton) }
    have hS₀filt : IsKappaFiltered (nerve (ULift.{u + 1} S₀)) κ :=
      (isKappaFiltered_iff_of_iso eNerve κ).1 hPfilt
    let t : Idx := ⟨S₀, hS₀card, instS₀, hS₀filt, eNerve.inv ≫ dP⟩
    -- Compare the colimit cones `cP` and `chooseCone t` via the isomorphism `eNerve`!
    let cP' : simplicialRightCone (nerve (ULift.{u + 1} S₀)) ⟶ X :=
      simplicialRightConeFunctor.map eNerve.inv ≫ cP
    have hcP'_col : IsColimitDiagram cP' := by
      let : IsIso eNerve.inv := Iso.isIso_inv eNerve
      exact ((isCofinal_of_isIso eNerve.inv).isColimitDiagram_reindex_iff cP).2 hcPcol
    have hcP'_base : simplicialRightConeDiagram.app _ ≫ cP' = (eNerve.inv ≫ dP) ≫ f := by
      dsimp only [cP']
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eNerve.inv, Category.assoc,
        hcPbase, Category.assoc]
      rfl
    have hSameBase : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cP')
        (simplicialRightConeDiagram.app _ ≫ (chooseCone t).1) := by
      rw [hcP'_base, (chooseCone t).2.1]
      exact AreHomotopic.refl _
    obtain ⟨eApex⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcP'_col (chooseCone t).2.2 hSameBase
    have hApexEq : colimitConeApex cP' = dI.app (op ⦋0⦌) k := by
      have h1 : colimitConeApex cP' = colimitConeApex cP := by
        have hp : simplicialRightConePoint.app (nerve (ULift.{u + 1} S₀)) ≫
            simplicialRightConeFunctor.map eNerve.inv =
            simplicialRightConePoint.app (nerve (ULift.{u + 1} P)) :=
          (simplicialJoinInr_naturality eNerve.inv (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
        exact congrArg SSet.yonedaEquiv (by
          change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eNerve.inv ≫ cP = _
          rw [← Category.assoc, hp]; rfl)
      rw [h1, hcPapex, hk]
      rfl
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq.symm) ≪≫ eApex⟩⟩
  let dI_F : nerve (ULift.{u + 1} I) ⟶ F_rep.toSSet :=
    Subcomplex.lift dI (by
      rintro d s ⟨y, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hNat := ConcreteCategory.congr_hom (dI.naturality v.op) y
      change P_rep (SSet.HomotopyCategory.mk ((dI.app d ≫ X.map v.op) y))
      rw [← hNat]
      exact hdI_mem _)
  have hdI_F_ι : dI_F ≫ F_rep.ι = dI := Subcomplex.lift_ι dI _
  let dI_B : nerve (ULift.{u + 1} I) ⟶ Bτ := dI_F ≫ gRep
  obtain ⟨cI', hcI'_base, hcI'_col⟩ := hColτ.exists_colimit hIfilt (dI_B ≫ fτ)
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cI')
      (simplicialRightConeDiagram.app _ ≫ cI) := by
    rw [hcI'_base]
    change AreHomotopic (dI_F ≫ (gRep ≫ eRep) ≫ F_rep.ι) dI
    rw [← hdI_F_ι]
    have h1 := (hgRep_hom.comp_right F_rep.ι).comp_left dI_F
    simpa only [Category.id_comp, Category.assoc] using h1
  obtain ⟨eI'⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcI'_col hcIcol hBaseHom
  exact ⟨nerve (ULift.{u + 1} I), inferInstance, hIfilt, dI_B, cI', hcI'_base, hcI'_col,
    ⟨eI' ≪≫ eI⟩⟩

end RankRaising

section CompactCharacterizationAndLimitStability

/-- **HTT Lemma 5.4.7.5.** Let `X : SSet.{u + 1}` be a `κ`-accessible quasicategory witnessed by
a `u`-small fully faithful generator `f : B ⟶ X`, and let `τ : Cardinal.{u}` be a regular cardinal
with `ℵ₀ < τ`, `HasSharpCardinalBound κ τ`, and `IsKappaSmall B τ`. An object `y : X _⦋0⦌` is
`τ`-compact if and only if for every `b : B _⦋0⦌`, the right mapping space `Hom^R_X(f(b), y)` is
essentially `τ`-small. -/
theorem isKappaCompactObject_iff_essentiallyCardinalSmallSpace {X B : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hBsmall : IsKappaSmall B τ) (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    (y : X _⦋0⦌) :
    IsKappaCompactObject.{u + 1, u, u} τ y ↔
      ∀ b : B _⦋0⦌,
        IsEssentiallyCardinalSmallSpace.{u + 1, u} τ
          (spaces.ofKan ⟨rightMappingSpace (f.app (op ⦋0⦌) b) y,
            rightMappingSpace_kanComplex _ _⟩) := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  constructor
  · -- `(1) ⇒ (2)`: write `y` as a retract of a `τ`-small `κ`-filtered poset colimit in `B`,
    -- apply `kanIso_rightMappingSpace_filteredColimit`, `isKappaSmall_smallKanReplacement`, and
    -- `exists_isKappaSmall_kanModel_of_retract`.
    intro hy b
    obtain ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, ⟨rY⟩⟩ :=
      exists_retract_of_smallSubdiagramColimit hCol hτ hκτ f hComp hGen hy
    let : PartialOrder P := hPP
    let : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} P)) := small_nerve_liftedPoset P
    let y' := colimitConeApex cP
    have hy' : simplicialRightConePoint.app _ ≫ cP = SSet.const y' := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
    obtain ⟨eFilt⟩ := kanIso_rightMappingSpace_filteredColimit hPfilt f hf b (hComp b)
      dP cP hcPbase hcPcol hy'
    have hPsmall : IsKappaSmall (nerve (ULift.{u + 1} P)) τ :=
      hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le
        (hPcard.of_injective ULift.down ULift.down_injective)
    let E := pullback (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)) dP
    have hEsmall : IsKappaSmall E τ :=
      isKappaSmall_pullback _ dP hτ₀ (isKappaSmall_undercategory_const hτ₀ hBsmall b) hPsmall
    let R := smallKanReplacement E
    have hRsmall : IsKappaSmall R τ := isKappaSmall_smallKanReplacement hτ hτ₀ hEsmall
    have hUnitIso : IsIso (toKanHomotopyCategory.{u + 1}.map (smallKanReplacementUnit E)) :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
        (simplicialGeometricWeakEquivalences_smallKanReplacementUnit E)
    -- `Hom^R(f(b), y)` is a retract of `Hom^R(f(b), y')` in `toKanHomotopyCategory` via `rY`!
    obtain ⟨fI, fR, ⟨τIR⟩⟩ := exists_edge_retract_witness rY.i rY.r rY.retract
    let K := toKanHomotopyCategory.{u + 1}
    let fb := f.app (op ⦋0⦌) b
    let : (rightMappingSpace fb y).KanComplex := rightMappingSpace_kanComplex fb y
    let eRtoY' : K.obj R ≅ K.obj (rightMappingSpace fb y') :=
      (asIso (K.map (smallKanReplacementUnit E))).symm ≪≫ eFilt
    let sMap : K.obj (rightMappingSpace fb y) ⟶ K.obj R :=
      (K.mapIso (rightMappingSpaceIso fb y)).hom ≫
        K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose fb fI) ≫
        (K.mapIso (rightMappingSpaceIso fb y')).inv ≫ eRtoY'.inv
    let rMap : K.obj R ⟶ K.obj (rightMappingSpace fb y) :=
      eRtoY'.hom ≫ (K.mapIso (rightMappingSpaceIso fb y')).hom ≫
        K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose fb fR) ≫
        (K.mapIso (rightMappingSpaceIso fb y)).inv
    have hRetr : sMap ≫ rMap = 𝟙 _ := by
      dsimp only [sMap, rMap]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (K.map (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose fb fI)),
        rightMappingSpacePostcompose_comp_in_homotopyCategory fb τIR,
        rightMappingSpacePostcompose_id_in_homotopyCategory fb y, Category.id_comp, Iso.hom_inv_id]
    obtain ⟨M, hMsmall, ⟨eM⟩⟩ :=
      exists_isKappaSmall_kanModel_of_retract hRsmall ⟨⟨sMap, rMap, hRetr⟩⟩
    exact (isEssentiallyCardinalSmallSpace_ofKan_iff hτ).2 ⟨M, hMsmall, ⟨eM⟩⟩
  · -- `(2) ⇒ (1)`: apply HTT Proposition 5.4.1.4 to the right fibration `B_{/y'} ⟶ B`,
    -- then reindex the colimit cone along the cofinal slice lift `K ⟶ B_{/y'}` (Milestone 3b)
    -- and the categorical equivalence `Q ⟶ B_{/y'}`, and apply HTT Cor 5.3.4.15 (Milestone 1).
    intro hSmallMap
    obtain ⟨K, hSmallK, hK, d, c, hcd, hc, ⟨eY⟩⟩ := hGen y
    let : FunctorToTypes.Small.{u} K := hSmallK
    let : K.Quasicategory := hK.1
    let y' := colimitConeApex c
    -- Show `y'` is `τ`-compact, then transport along `eY : mk y' ≅ mk y`.
    suffices hy' : IsKappaCompactObject.{u + 1, u, u} τ y' from hy'.of_iso eY
    let pOver := simplicialOvercategoryProjection (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let By := pullback pOver f
    let πOver : By ⟶ simplicialOvercategory (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
      pullback.fst pOver f
    let πB : By ⟶ B := pullback.snd pOver f
    have hπB_right : IsRightFibration πB :=
      (isRightFibration_iff_rightFibrations πB).2
        (rightFibrations.of_isPullback (IsPullback.of_hasPullback pOver f)
          ((isRightFibration_iff_rightFibrations pOver).1
            (isRightFibration_simplicialOvercategoryProjection _)))
    have hπB_cart : IsCartesianFibration πB := hπB_right.isCartesianFibration
    let : InnerFibration πB := hπB_cart.innerFibration
    let : By.Quasicategory := quasicategory_of_innerFibration πB
    -- Apply HTT Prop 5.4.1.4 (`exists_smallCategoricalModel_of_cartesianFibration`) to `πB : By ⟶ B`.
    have hBase : ∃ (Q : SSet.{u + 1}) (g : Q ⟶ B),
        Q.Quasicategory ∧ IsKappaSmall Q τ ∧ SimplicialMap.IsCategoricalEquivalence g :=
      ⟨B, 𝟙 B, inferInstance, hBsmall,
        SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso (𝟙 B))⟩
    have hFiber (b : B _⦋0⦌) : ∃ (Q : SSet.{u + 1})
        (g : Q ⟶ pullback πB (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B)),
        Q.Quasicategory ∧ IsKappaSmall Q τ ∧ SimplicialMap.IsCategoricalEquivalence g := by
      let : (rightMappingSpace (f.app (op ⦋0⦌) b) y).KanComplex := rightMappingSpace_kanComplex _ _
      let : (rightMappingSpace (f.app (op ⦋0⦌) b) y').KanComplex := rightMappingSpace_kanComplex _ _
      let eFib : pullback πB (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B) ≅
          rightMappingSpace (f.app (op ⦋0⦌) b) y' :=
        pullbackLeftPullbackSndIso pOver f (SSet.const b : (Δ[0] : SSet.{u + 1}) ⟶ B) ≪≫
          eqToIso (congrArg (fun a : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ pullback pOver a)
            (SSet.const_comp b f))
      obtain ⟨eIso⟩ := kanIso_rightMappingSpace_of_iso (f.app (op ⦋0⦌) b) eY.symm
      obtain ⟨A, hA, ⟨eA⟩⟩ := (isEssentiallyCardinalSmallSpace_ofKan_iff hτ).1 (hSmallMap b)
      obtain ⟨Q, g, hQq, hQsmall, hg⟩ := exists_smallCategoricalModel_of_kanModel
        (Z := rightMappingSpace (f.app (op ⦋0⦌) b) y') ⟨A, hA, ⟨eA ≪≫ eIso⟩⟩
      exact ⟨Q, g ≫ eFib.inv, hQq, hQsmall, hg.comp
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso eFib.inv))⟩
    obtain ⟨Q, g, hQq, hQsmall, hg⟩ :=
      exists_smallCategoricalModel_of_cartesianFibration hπB_cart hτ hτ₀ hBase hFiber
    let : Q.Quasicategory := hQq
    -- Build the canonical cone `cBy : By▷ ⟶ X` with apex `y'` and base `πB ≫ f`.
    let cBy : simplicialRightCone By ⟶ X :=
      (simplicialOvercategoryHomEquiv (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X) By πOver).val
    have hcBy_pt : simplicialRightConePoint.app By ≫ cBy = SSet.const y' :=
      (simplicialOvercategoryHomEquiv (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X) By πOver).property
    have hcBy_base : simplicialRightConeDiagram.app By ≫ cBy = πB ≫ f := by
      have h1 : simplicialRightConeDiagram.app By ≫ cBy = πOver ≫ pOver :=
        (simplicialOvercategoryProjection_homEquiv (p := (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (x := πOver)).symm
      exact h1.trans pullback.condition
    -- Reindexing `cBy` along the slice lift `φ : K ⟶ By` recovers `c`!
    let cOver : K ⟶ simplicialOvercategory (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
      (simplicialOvercategoryHomEquiv (SSet.const y') K).symm ⟨c, by
        change simplicialRightConePoint.app K ≫ c = SSet.const y'
        have h : simplicialRightConePoint.app K = SSet.const (simplicialRightConeVertex K) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]; rfl
        rw [h, SSet.const_comp]; rfl⟩
    let φ : K ⟶ By := pullback.lift cOver d (by
      rw [simplicialOvercategoryProjection_homEquiv]
      dsimp only [cOver]
      rw [Equiv.apply_symm_apply]
      exact hcd)
    have hφCof : IsCofinal φ :=
      isCofinal_toSlicePullback_of_filteredColimit hK f hf hComp d c hcd hc
    have hφCone : simplicialRightConeFunctor.map φ ≫ cBy = c := by
      have hNat := simplicialOvercategoryHomEquiv_naturality
        (SSet.const y' : (Δ[0] : SSet.{u + 1}) ⟶ X) φ πOver
      have h1 : φ ≫ πOver = cOver := pullback.lift_fst _ _ _
      rw [h1] at hNat
      have h2 : (simplicialOvercategoryHomEquiv (SSet.const y') K cOver).val = c := by
        dsimp only [cOver]; rw [Equiv.apply_symm_apply]
      exact hNat.symm.trans h2
    have hcBy_col : IsColimitDiagram cBy :=
      (hφCof.isColimitDiagram_reindex_iff cBy).1 (hφCone.symm ▸ hc)
    -- Reindex `cBy` along the categorical equivalence `g : Q ⟶ By` (hence cofinal!).
    have hgCof : IsCofinal g := isCofinal_of_isCategoricalEquivalence hg
    let cQ : simplicialRightCone Q ⟶ X := simplicialRightConeFunctor.map g ≫ cBy
    have hcQ_col : IsColimitDiagram cQ := (hgCof.isColimitDiagram_reindex_iff cBy).2 hcBy_col
    have hcQ_base : simplicialRightConeDiagram.app Q ≫ cQ = (g ≫ πB) ≫ f := by
      dsimp only [cQ]
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality g, Category.assoc, hcBy_base,
        Category.assoc]
      rfl
    have hcQ_apex : colimitConeApex cQ = y' := by
      dsimp only [colimitConeApex, cQ]
      have h1 : simplicialRightConePoint.app Q ≫ simplicialRightConeFunctor.map g ≫ cBy = SSet.const y' := by
        have hp : simplicialRightConePoint.app Q ≫ simplicialRightConeFunctor.map g =
            simplicialRightConePoint.app By :=
          (simplicialJoinInr_naturality g (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
        rw [← Category.assoc, hp, hcBy_pt]
      exact (congrArg SSet.yonedaEquiv h1).trans (SSet.yonedaEquiv_const y')
    -- Apply HTT Cor 5.3.4.15 (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`)!
    have hColτ : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ := hCol.of_le hτ hκτ.le
    have hCompApex := IsKappaCompactObject.of_isColimitDiagram_smallCardinal hColτ hQsmall cQ hcQ_col
      fun q ↦ by
        rw [hcQ_base]
        exact (hComp ((g ≫ πB).app (op ⦋0⦌) q)).of_le hτ hκτ.le
    rwa [hcQ_apex] at hCompApex

/-- **HTT Proposition 5.4.7.4.** Let `X : SSet.{u + 1}` be a `κ`-accessible quasicategory witnessed
by a `u`-small fully faithful generator `f : B ⟶ X`, and let `τ : Cardinal.{u}` be a regular
cardinal with `ℵ₀ < τ`, `HasSharpCardinalBound κ τ`, and `IsKappaSmall B τ`. Then the full
subcategory of `τ`-compact objects of `X` is stable under `κ`-small limits (in particular, under
finite limits). -/
theorem IsKappaCompactObject.of_isLimitDiagram_kappaSmall {X B K : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hBsmall : IsKappaSmall B τ) (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (_ : IsKappaFiltered J κ) (d : J ⟶ B) (c : simplicialRightCone J ⟶ X),
      simplicialRightConeDiagram.app J ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        SSet.HomotopyCategory.mk x))
    (hK : IsKappaSmall K κ) (c : simplicialLeftCone K ⟶ X) (hc : IsLimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  refine (isKappaCompactObject_iff_essentiallyCardinalSmallSpace
    hCol hτ hτ₀ hκτ hBsmall f hf hComp hGen _).2 fun b ↦ ?_
  exact isEssentiallyCardinalSmallSpace_rightMappingSpace_of_isLimitDiagram
    hCol.isRegular hτ hτ₀ hκτ hK c hc (f.app (op ⦋0⦌) b) fun k ↦
      (isKappaCompactObject_iff_essentiallyCardinalSmallSpace
        hCol hτ hτ₀ hκτ hBsmall f hf hComp hGen _).1 (hBase k) b

/-- Finite-limit specialization of HTT Proposition 5.4.7.4. -/
theorem IsKappaCompactObject.of_isLimitDiagram_finite {X B K : SSet.{u + 1}}
    [X.Quasicategory] [B.Quasicategory] [FunctorToTypes.Small.{u} B]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} X κ)
    (hτ : τ.IsRegular) (hτ₀ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hBsmall : IsKappaSmall B τ) (f : B ⟶ X) (hf : SimplicialMap.IsFullyFaithful f)
    (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J)
      (_ : IsKappaFiltered J κ) (d : J ⟶ B) (c : simplicialRightCone J ⟶ X),
      simplicialRightConeDiagram.app J ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
        SSet.HomotopyCategory.mk x))
    [K.Finite] (c : simplicialLeftCone K ⟶ X) (hc : IsLimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ
        ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u + 1, u, u} τ (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  have hK : IsKappaSmall K κ :=
    lt_of_lt_of_le ((isKappaSmall_aleph0_iff K).2 inferInstance)
      (Cardinal.lift_le.2 hCol.isRegular.aleph0_le)
  exact IsKappaCompactObject.of_isLimitDiagram_kappaSmall
    hCol hτ hτ₀ hκτ hBsmall f hf hComp hGen hK c hc hBase

end CompactCharacterizationAndLimitStability

end

end HigherToposTheory
