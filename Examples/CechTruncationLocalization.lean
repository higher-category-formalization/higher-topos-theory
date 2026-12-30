module

import Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter6.CechTruncationLocalization
import HigherToposTheory.Chapter6.GroupoidObjects
import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Examples for the localization-morphism corollary of Čech truncation

Exercises `HigherToposTheory.Chapter6.CechTruncationLocalization` across four checks:
1. Actual `homotopyHomPrecompose` in the non-discrete thin quasicategory `nerve (Fin 3)` (where
   every object is `(-1)`-truncated via `isTruncatedObject_neg_one_nerve_iff`):
   - **inhabited branch**: `e01 : 0 → 1` precomposing into `2` (`IsIso`);
   - **empty branch**: `e12 : 1 → 2` precomposing into `0` (`IsIso`, exercising
     `isInitial_toSimplicialGeometricHomotopyCategory_of_not_nonempty`);
   - **negative control**: `e01 : 0 → 1` precomposing into `0` (`¬ IsIso`, separating empty vs.
     inhabited `(-1)`-truncated mapping spaces via `Localization.uniq` and `KanHomotopyCategory`).
2. Direct `isIso_of_isHomotopyTruncated_neg_one_of_nonempty_iff` check on empty and inhabited
   Kan `(-1)`-types (`rightMappingSpace (v3 1) (v3 0)` and `Δ[0]`).
3. Non-identity moving witness in the walking isomorphism `SSet.coherentIso.{u}` exercising
   `CechTruncation.baseToApexEdge`, `CechTruncation.yonedaEquiv_symm_baseToApexEdge`, and
   `CechTruncation.isIso_homotopyHomPrecompose_baseToApexEdge_overcategoryVertex`.
4. Satisfiability witness for `CechTruncation.isLocalizationMorphism_baseToApexEdge_of_isCechNerveOf`
   and `CechTruncation.isLocalizationMorphism_baseToApexMap_of_isCechNerveOf`.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples

universe u

noncomputable section

/-! ### 1. Actual precomposition in `nerve (Fin 3)` (inhabited, empty, and negative control) -/

private abbrev N3 : SSet.{0} := nerve (Fin 3)

private def v3 (i : Fin 3) : N3 _⦋0⦌ := nerveVertex i

private def e01 : SSet.Edge (v3 0) (v3 1) :=
  nerve.edgeMk (homOfLE (by decide : (0 : Fin 3) ≤ 1))

private def e12 : SSet.Edge (v3 1) (v3 2) :=
  nerve.edgeMk (homOfLE (by decide : (1 : Fin 3) ≤ 2))

private theorem isTruncatedObject_v3 (i : Fin 3) : IsTruncatedObject (-1) (v3 i) :=
  (isTruncatedObject_neg_one_nerve_iff i).2 fun _ ↦ inferInstance

private theorem nonempty_edge_v3_iff (i j : Fin 3) :
    Nonempty (SSet.Edge (v3 i) (v3 j)) ↔ i ≤ j := by
  constructor
  · rintro ⟨e⟩
    have h0 : e.edge.obj 0 = i := by
      have hs := congrArg (fun x : N3 _⦋0⦌ ↦ (nerveEquiv x : Fin 3)) e.src_eq
      exact hs
    have h1 : e.edge.obj 1 = j := by
      have ht := congrArg (fun x : N3 _⦋0⦌ ↦ (nerveEquiv x : Fin 3)) e.tgt_eq
      exact ht
    exact leOfHom (eqToHom h0.symm ≫ e.edge.hom ≫ eqToHom h1)
  · intro h
    exact ⟨nerve.edgeMk (homOfLE h)⟩

/-- Inhabited branch: precomposition with `0 → 1` into `2` in `nerve (Fin 3)` is an isomorphism in
`SimplicialGeometricHomotopyCategory`. -/
example :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e01)
      (SimplicialMap.homotopyEnrichmentVertex N3 (v3 2))) :=
  isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one e01 (isTruncatedObject_v3 2)
    (by simp [nonempty_edge_v3_iff])

/-- Empty branch: precomposition with `1 → 2` into `0` in `nerve (Fin 3)` is an isomorphism in
`SimplicialGeometricHomotopyCategory` between two empty mapping spaces. -/
example :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e12)
      (SimplicialMap.homotopyEnrichmentVertex N3 (v3 0))) :=
  isIso_homotopyHomPrecompose_of_isTruncatedObject_neg_one e12 (isTruncatedObject_v3 0)
    (by simp [nonempty_edge_v3_iff])

/-- Negative control: precomposition with `0 → 1` into `0` in `nerve (Fin 3)` is NOT an
isomorphism, because `Map(1, 0)` is empty whereas `Map(0, 0)` is inhabited. -/
example :
    ¬ IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e01)
      (SimplicialMap.homotopyEnrichmentVertex N3 (v3 0))) := by
  intro hIso
  let A := rightMappingSpace (v3 1) (v3 0)
  let B := rightMappingSpace (v3 0) (v3 0)
  have : A.KanComplex := rightMappingSpace_kanComplex (v3 1) (v3 0)
  have : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let e1 := toSimplicialGeometricHomotopyCategory.mapIso (rightMappingSpaceIso (v3 1) (v3 0)) ≪≫
    rightMappingSpaceHomotopyIso (v3 1) (v3 0)
  let e0 := toSimplicialGeometricHomotopyCategory.mapIso (rightMappingSpaceIso (v3 0) (v3 0)) ≪≫
    rightMappingSpaceHomotopyIso (v3 0) (v3 0)
  let φ := e1.hom ≫
    homotopyHomPrecompose (homotopyEnrichmentEdge e01)
      (SimplicialMap.homotopyEnrichmentVertex N3 (v3 0)) ≫
    e0.inv
  have : IsIso φ := inferInstance
  have hne0 : Nonempty (B _⦋0⦌) :=
    (nonempty_rightMappingSpace_iff_nonempty_edge (v3 0) (v3 0)).2
      ((nonempty_edge_v3_iff 0 0).2 le_rfl)
  obtain ⟨v0⟩ := hne0
  let ψ : toSimplicialGeometricHomotopyCategory.obj (Δ[0] : SSet.{0}) ⟶
      toSimplicialGeometricHomotopyCategory.obj A :=
    toSimplicialGeometricHomotopyCategory.map (SSet.const v0) ≫ inv φ
  let E := Localization.uniq toSimplicialGeometricHomotopyCategory toKanHomotopyCategory
    simplicialGeometricWeakEquivalences
  let c := Localization.compUniqFunctor toSimplicialGeometricHomotopyCategory toKanHomotopyCategory
    simplicialGeometricWeakEquivalences
  let uA : KanHomotopyCategory.mk A inferInstance ⟶ toKanHomotopyCategory.obj A :=
    KanHomotopyCategory.classOf (kanReplacementUnit.app A)
  have : IsIso uA :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_kanReplacementUnit A)
  let uPt : KanHomotopyCategory.mk (Δ[0] : SSet.{0}) inferInstance ⟶
      toKanHomotopyCategory.obj (Δ[0] : SSet.{0}) :=
    KanHomotopyCategory.classOf (kanReplacementUnit.app Δ[0])
  let k : KanHomotopyCategory.mk (Δ[0] : SSet.{0}) inferInstance ⟶
      KanHomotopyCategory.mk A inferInstance :=
    uPt ≫ (c.app Δ[0]).inv ≫ E.functor.map ψ ≫ (c.app A).hom ≫ inv uA
  obtain ⟨g, -⟩ := Quot.mk_surjective k
  have hle : (1 : Fin 3) ≤ 0 :=
    (nonempty_edge_v3_iff 1 0).1
      ((nonempty_rightMappingSpace_iff_nonempty_edge (v3 1) (v3 0)).1
        ⟨SSet.yonedaEquiv g⟩)
  exact absurd hle (by decide)

/-! ### 2. Direct empty & inhabited Kan `(-1)`-type checks -/

example :
    let E := rightMappingSpace (v3 1) (v3 0)
    IsInitial (toSimplicialGeometricHomotopyCategory.obj E) :=
  isInitial_toSimplicialGeometricHomotopyCategory_of_not_nonempty fun h ↦
    absurd ((nonempty_edge_v3_iff 1 0).1 ((nonempty_rightMappingSpace_iff_nonempty_edge _ _).1 h))
      (by decide)

example :
    IsIso (𝟙 (toSimplicialGeometricHomotopyCategory.obj (Δ[0] : SSet.{u}))) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact isIso_of_isHomotopyTruncated_neg_one_of_nonempty_iff
    (isHomotopyTruncated_stdSimplex_zero (-1)) (isHomotopyTruncated_stdSimplex_zero (-1))
    Iff.rfl _

/-! ### 3. Walking isomorphism moving witness (`CechTruncation.baseToApexEdge`) -/

private abbrev walk := SSet.coherentIso.{u}

private instance : walk.{u}.KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

private theorem exists_constCechDiagram {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    ∃ Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
        (Δ[0] : SSet.{u}) ⟶ C,
      IsColimitDiagram (simplicialJoinInl (simplicialJoin _ Δ[0]) Δ[0] ≫ Φ) ∧
        CechTruncation.target Φ = x := by
  obtain ⟨V, ⟨hV, hcol⟩, -⟩ := isEffectiveGroupoid_const x
  obtain ⟨Φ, h₁, h₂⟩ := CechTruncation.exists_of_isColimitDiagram hcol (SSet.const x) (by
    rw [augmentedSimplicialObjectConeEquiv_inl, hV, SSet.comp_const])
  refine ⟨Φ, h₁ ▸ hcol, ?_⟩
  have h : simplicialJoinInr (simplicialJoin (simplexCategoryNerve.{u}).op Δ[0]) Δ[0] ≫ Φ =
      SSet.const x := by
    have hn := simplicialJoinInr_naturality (simplicialJoinInl (simplexCategoryNerve.{u}).op
      (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, h₂, SSet.comp_const]
  rw [CechTruncation.target, h, SSet.yonedaEquiv_const]

/-- In the walking isomorphism, precomposition with the literal Čech edge
`CechTruncation.baseToApexEdge Φ (degreeVertex 0)` into the non-identity monomorphism
`coherentIso.hom : x₀ → x₁` is an isomorphism in `SimplicialGeometricHomotopyCategory`. -/
example :
    ∃ Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}))
        (Δ[0] : SSet.{u}) ⟶ walk.{u},
      ∃ q : SSet.Edge coherentIso.x₀ (CechTruncation.target Φ),
        q.edge = coherentIso.hom.edge ∧
        SSet.yonedaEquiv.symm
            (CechTruncation.baseToApexEdge Φ (CechTruncation.degreeVertex 0)).edge =
          CechTruncation.baseToApexMap Φ (CechTruncation.degreeVertex 0) ∧
        IsIso (homotopyHomPrecompose
          (homotopyEnrichmentEdge
            (CechTruncation.baseToApexEdge Φ (CechTruncation.degreeVertex 0)))
          (SimplicialMap.homotopyEnrichmentVertex _ (overcategoryVertex q))) := by
  obtain ⟨Φ, hΦ, hX⟩ := exists_constCechDiagram (C := walk.{u}) coherentIso.x₁
  let q : SSet.Edge coherentIso.x₀ (CechTruncation.target Φ) :=
    SSet.Edge.mk coherentIso.hom.edge coherentIso.hom.src_eq
      (coherentIso.hom.tgt_eq.trans hX.symm)
  have hq : IsMonomorphism q := by
    apply ((isTruncatedMorphism_neg_two_iff_isIso q).2 ?_).mono (by omega)
    refine isIso_homMk_of_edge_eq coherentIso.hom q rfl ?_
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  exact ⟨Φ, q, rfl, CechTruncation.yonedaEquiv_symm_baseToApexEdge Φ _,
    CechTruncation.isIso_homotopyHomPrecompose_baseToApexEdge_overcategoryVertex hΦ hq⟩

/-! ### 4. Satisfiability witness for `isLocalizationMorphism_baseToApexMap_of_isCechNerveOf` -/

/-- In the terminal quasicategory, the literal Čech edge `baseToApexMap Φ (degreeVertex 0)`
satisfies `IsLocalizationMorphism (truncatedObjectProperty (-1) _)`. -/
example (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0}))
      (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsLocalizationMorphism
      (truncatedObjectProperty (-1)
        (simplicialOvercategory (SSet.const (CechTruncation.target Φ) : (Δ[0] : SSet.{0}) ⟶ Δ[0])))
      (CechTruncation.baseToApexMap Φ (CechTruncation.degreeVertex 0)) := by
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact CechTruncation.isLocalizationMorphism_baseToApexMap_of_isCechNerveOf
    (hasUniversalColimitsOfShape_point _) exists_isInfinityColimit_point
    (isCechNerveOf_const x) (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

end

end HigherToposTheory.Examples
