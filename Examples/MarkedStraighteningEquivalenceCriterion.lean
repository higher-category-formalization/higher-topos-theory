module

import HigherToposTheory.Chapter3.MarkedStraighteningEquivalenceCriterion
import HigherToposTheory.Chapter3.MarkedCartesianModel

/-!
A genuinely non-constant moving example for HTT Lemma 3.2.4.1 and Corollary 3.2.1.16
over the non-trivial interval base `S = Δ[1]` and `φ = 𝟙 C[Δ[1]]`.

1. Using the actual Cartesian model category on `MarkedSSetOver Δ[1]` and the actual
   projective model category on `MarkedSimplicialPresheafDiagram C[Δ[1]]`, we verify
   that all hypotheses of `isQuillenAdjunction_coherentMarkedStraightening` (HTT
   Corollary 3.2.1.16) and all three forms of HTT Lemma 3.2.4.1 are met.
2. Between `F₀ = const(Δ[0]♯)` and its sharp tensor `G₁ = Δ[1]♯ ⊗ F₀` over `C[Δ[1]]`:
   - the canonical 1-simplex `diagramEdge : Δ[1] ⟶ (F₀ ⟶[SSet] G₁)` is genuinely
     non-constant with distinct endpoints;
   - the enriched unstraightening functor `coherentMarkedUnstraighteningEnriched (𝟙 C[Δ[1]])`
     keeps the two endpoint inclusions `endpointMap 1` and `endpointMap 0` strictly
     distinct in the sharp enriched mapping space over `Δ[1]`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory HomotopicalAlgebra SSet
open scoped Simplicial

namespace HigherToposTheory.MarkedStraighteningEquivalenceExamples

noncomputable section

universe u

attribute [-instance] MarkedSSet.sharpSliceEnrichment
attribute [local instance] MarkedSSet.sharpSliceOrdinaryEnrichment
attribute [local instance] MarkedSimplicialPresheafDiagram.sharpDiagramOrdinaryEnrichment

private abbrev I : SSet.{u} := Δ[1]
private abbrev B : SmallSimplicialCategory.{u} := coherentRealization.obj I.{u}
private abbrev φ : coherentRealization.obj I.{u} ⟶ B.{u} := 𝟙 B.{u}

private abbrev F₀ : MarkedSimplicialPresheafDiagram B.{u} :=
  (constDiagramFunctor B.{u}).obj (MarkedSSet.sharp.obj Δ[0])

private abbrev G₁ : MarkedSimplicialPresheafDiagram B.{u} :=
  ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).obj Δ[1]

private def terminalIso : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit

private def endpointMap (i : Fin 2) : F₀.{u} ⟶ G₁.{u} :=
  (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u} ≫
    ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
      (terminalIso.{u}.inv ≫ stdSimplex.δ i)

/-- The canonical moving 1-simplex `Δ[1] ⟶ (F₀ ⟶[SSet] Δ[1]♯ ⊗ F₀)` given by the
unit of the sharp tensor-hom adjunction on `MarkedSimplicialPresheafDiagram C[Δ[1]]`. -/
private def diagramEdge : (Δ[1] : SSet.{u}) ⟶ (F₀.{u} ⟶[SSet.{u}] G₁.{u}) :=
  (MarkedSimplicialPresheafDiagram.sharpDiagramTensorHomAdjunction F₀.{u}).unit.app Δ[1]

private theorem diagramEdge_nonconstant :
    stdSimplex.δ (1 : Fin 2) ≫ diagramEdge.{u} ≠
      stdSimplex.δ (0 : Fin 2) ≫ diagramEdge.{u} := by
  intro heq
  let adj := MarkedSimplicialPresheafDiagram.sharpDiagramTensorHomAdjunction F₀.{u}
  have h1 : adj.homEquiv Δ[0] G₁.{u}
        (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
          (stdSimplex.δ (1 : Fin 2))) =
      adj.homEquiv Δ[0] G₁.{u}
        (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
          (stdSimplex.δ (0 : Fin 2))) := by
    have hstep (i : Fin 2) :
        adj.homEquiv Δ[0] G₁.{u}
          (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
            (stdSimplex.δ i)) = stdSimplex.δ i ≫ diagramEdge.{u} := by
      have h := adj.homEquiv_naturality_left (stdSimplex.δ i) (𝟙 G₁.{u})
      rw [Category.comp_id] at h
      have hu : adj.homEquiv Δ[1] G₁.{u} (𝟙 G₁.{u}) = diagramEdge.{u} := by
        rw [adj.homEquiv_unit, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      exact h.trans (congrArg (stdSimplex.δ i ≫ ·) hu)
    rw [hstep 1, hstep 0]
    exact heq
  have h2 := (adj.homEquiv Δ[0] G₁.{u}).injective h1
  let X : MarkedSSetOver I.{u} := Over.mk (𝟙 (MarkedSSet.sharp.obj I.{u}))
  let toPt : MarkedSSet.sharp.obj I.{u} ⟶ MarkedSSet.sharp.obj Δ[0] :=
    MarkedSSet.sharp.map (stdSimplex.isTerminalObj₀.from I.{u})
  let u : (coherentMarkedStraighteningFunctor φ.{u}).obj X ⟶ F₀.{u} :=
    (straighteningToAmbient φ.{u}).app X ≫ (constDiagramFunctor B.{u}).map toPt
  let v₀ : (Δ[0] : SSet.{u}) ⟶ I.{u} := stdSimplex.δ (1 : Fin 2)
  let x₀ : B.{u} := straighteningLabel (𝟙 I.{u}) φ.{u} (SSet.yonedaEquiv v₀)
  let w : (Δ[0] : SSet.{u}) ⟶ (((coherentMarkedStraighteningFunctor φ.{u}).obj X).value x₀).obj :=
    straighteningJoinedVertex (𝟙 I.{u}) φ.{u} v₀
  let d₀ : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ (F₀.{u}.value x₀).obj :=
    lift (𝟙 (Δ[0] : SSet.{u})) (w ≫ SimplicialPresheafDiagram.component u.hom x₀)
  have h3 := congrArg (fun a :
      ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).obj Δ[0] ⟶ G₁.{u} ↦
      d₀ ≫ (MarkedSimplicialPresheafDiagram.component a x₀).hom ≫
        fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj) h2
  have hcomp (i : Fin 2) :
      d₀ ≫ (MarkedSimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
            (stdSimplex.δ i)) x₀).hom ≫
        fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj = stdSimplex.δ i := by
    have hmap : (MarkedSimplicialPresheafDiagram.component
        (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
          (stdSimplex.δ i)) x₀).hom =
        stdSimplex.δ i ⊗ₘ (MarkedSimplicialPresheafDiagram.component (𝟙 F₀.{u}) x₀).hom :=
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component (stdSimplex.δ i) (𝟙 F₀.{u}) x₀
    rw [hmap]
    change d₀ ≫ (stdSimplex.δ i ⊗ₘ (MarkedSimplicialPresheafDiagram.component (𝟙 F₀.{u}) x₀).hom) ≫
      fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj = stdSimplex.δ i
    rw [tensorHom_fst, ← Category.assoc, lift_fst, Category.id_comp]
  rw [hcomp 1, hcomp 0] at h3
  have hval := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    (SSet.yonedaEquiv g : (Δ[1] : SSet.{u}) _⦋0⦌) 0) h3
  exact absurd hval (by decide)

private theorem unstraightenedEndpoints_distinct :
    eHomEquiv SSet.{u} (endpointMap.{u} 1) ≫
        (coherentMarkedUnstraighteningEnriched φ.{u}).map F₀.{u} G₁.{u} ≠
      eHomEquiv SSet.{u} (endpointMap.{u} 0) ≫
        (coherentMarkedUnstraighteningEnriched φ.{u}).map F₀.{u} G₁.{u} := by
  intro heq
  have h1 : eHomEquiv SSet.{u}
        ((enrichedUnderlying (coherentMarkedUnstraighteningEnriched φ.{u})).map (endpointMap.{u} 1)) =
      eHomEquiv SSet.{u}
        ((enrichedUnderlying (coherentMarkedUnstraighteningEnriched φ.{u})).map (endpointMap.{u} 0)) := by
    have hm (i : Fin 2) :
        eHomEquiv SSet.{u}
            ((enrichedUnderlying (coherentMarkedUnstraighteningEnriched φ.{u})).map (endpointMap.{u} i)) =
          eHomEquiv SSet.{u} (endpointMap.{u} i) ≫
            (coherentMarkedUnstraighteningEnriched φ.{u}).map F₀.{u} G₁.{u} :=
      Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _
    rw [hm 1, hm 0]
    exact heq
  have h2 : (coherentMarkedUnstraighteningFunctor φ.{u}).map (endpointMap.{u} 1) =
      (coherentMarkedUnstraighteningFunctor φ.{u}).map (endpointMap.{u} 0) := by
    have hu := (eHomEquiv SSet.{u}).injective h1
    let iso := coherentMarkedUnstraighteningEnriched_underlyingIso φ.{u}
    have hn1 := iso.hom.naturality (endpointMap.{u} 1)
    have hn0 := iso.hom.naturality (endpointMap.{u} 0)
    have : IsIso (iso.hom.app F₀.{u}) := inferInstance
    apply (cancel_epi (iso.hom.app F₀.{u})).1
    rw [← hn1, ← hn0, hu]
  let X : MarkedSSetOver I.{u} := Over.mk (𝟙 (MarkedSSet.sharp.obj I.{u}))
  let toPt : MarkedSSet.sharp.obj I.{u} ⟶ MarkedSSet.sharp.obj Δ[0] :=
    MarkedSSet.sharp.map (stdSimplex.isTerminalObj₀.from I.{u})
  let u : (coherentMarkedStraighteningFunctor φ.{u}).obj X ⟶ F₀.{u} :=
    (straighteningToAmbient φ.{u}).app X ≫ (constDiagramFunctor B.{u}).map toPt
  let uAdj : X ⟶ (coherentMarkedUnstraighteningFunctor φ.{u}).obj F₀.{u} :=
    (coherentMarkedStraighteningAdjunction φ.{u}).homEquiv X F₀.{u} u
  have h3 : u ≫ endpointMap.{u} 1 = u ≫ endpointMap.{u} 0 := by
    apply ((coherentMarkedStraighteningAdjunction φ.{u}).homEquiv X G₁.{u}).injective
    have hn (i : Fin 2) :
        (coherentMarkedStraighteningAdjunction φ.{u}).homEquiv X G₁.{u} (u ≫ endpointMap.{u} i) =
          uAdj ≫ (coherentMarkedUnstraighteningFunctor φ.{u}).map (endpointMap.{u} i) :=
      (coherentMarkedStraighteningAdjunction φ.{u}).homEquiv_naturality_right u (endpointMap.{u} i)
    rw [hn 1, hn 0]
    exact congrArg (uAdj ≫ ·) h2
  let v₀ : (Δ[0] : SSet.{u}) ⟶ I.{u} := stdSimplex.δ (1 : Fin 2)
  let x₀ : B.{u} := straighteningLabel (𝟙 I.{u}) φ.{u} (SSet.yonedaEquiv v₀)
  let w : (Δ[0] : SSet.{u}) ⟶ (((coherentMarkedStraighteningFunctor φ.{u}).obj X).value x₀).obj :=
    straighteningJoinedVertex (𝟙 I.{u}) φ.{u} v₀
  have h4 := congrArg (fun a : (coherentMarkedStraighteningFunctor φ.{u}).obj X ⟶ G₁.{u} ↦
    w ≫ (MarkedSimplicialPresheafDiagram.component a x₀).hom ≫
      fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj) h3
  have hcomp (i : Fin 2) :
      w ≫ (MarkedSimplicialPresheafDiagram.component (u ≫ endpointMap.{u} i) x₀).hom ≫
          fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj =
        stdSimplex.δ i := by
    dsimp only [endpointMap]
    have hcm : (MarkedSimplicialPresheafDiagram.component
        (u ≫ (MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u} ≫
          ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
            (terminalIso.{u}.inv ≫ stdSimplex.δ i)) x₀).hom =
        SimplicialPresheafDiagram.component u.hom x₀ ≫
          SimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u}).hom x₀ ≫
          (MarkedSimplicialPresheafDiagram.component
            (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
              (terminalIso.{u}.inv ≫ stdSimplex.δ i)) x₀).hom := by
      rw [MarkedSimplicialPresheafDiagram.component_hom,
        MarkedSimplicialPresheafDiagram.component_hom]
      change SimplicialPresheafDiagram.component
        (u.hom ≫ ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u}).hom ≫
          (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
            (terminalIso.{u}.inv ≫ stdSimplex.δ i)).hom) x₀ = _
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp]
      rfl
    rw [hcm]
    have hmap : (MarkedSimplicialPresheafDiagram.component
        (((MarkedSimplicialPresheafDiagram.sharpDiagramTensorBifunctor B.{u}).obj F₀.{u}).map
          (terminalIso.{u}.inv ≫ stdSimplex.δ i)) x₀).hom =
        (terminalIso.{u}.inv ≫ stdSimplex.δ i) ⊗ₘ
          (MarkedSimplicialPresheafDiagram.component (𝟙 F₀.{u}) x₀).hom :=
      MarkedSimplicialPresheafDiagram.sharpDiagramTensorMap_component _ (𝟙 F₀.{u}) x₀
    rw [hmap]
    let a : (Δ[0] : SSet.{u}) ⟶ (𝟙_ SSet.{u}) ⊗ (F₀.{u}.value x₀).obj :=
      w ≫ SimplicialPresheafDiagram.component u.hom x₀ ≫
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u}).hom x₀
    have ha : w ≫ (SimplicialPresheafDiagram.component u.hom x₀ ≫
          SimplicialPresheafDiagram.component
            ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u}).hom x₀ ≫
          ((terminalIso.{u}.inv ≫ stdSimplex.δ i) ⊗ₘ
            (MarkedSimplicialPresheafDiagram.component (𝟙 F₀.{u}) x₀).hom)) ≫
          fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj =
        (a ≫ fst (𝟙_ SSet.{u}) (F₀.{u}.value x₀).obj ≫ terminalIso.{u}.inv) ≫ stdSimplex.δ i := by
      have htf : ((terminalIso.{u}.inv ≫ stdSimplex.δ i) ⊗ₘ
            (MarkedSimplicialPresheafDiagram.component (𝟙 F₀.{u}) x₀).hom) ≫
            fst (Δ[1] : SSet.{u}) (F₀.{u}.value x₀).obj =
          fst (𝟙_ SSet.{u}) (F₀.{u}.value x₀).obj ≫ terminalIso.{u}.inv ≫ stdSimplex.δ i :=
        tensorHom_fst _ _
      dsimp only [a]
      simp only [Category.assoc]
      exact congrArg (w ≫ SimplicialPresheafDiagram.component u.hom x₀ ≫
        SimplicialPresheafDiagram.component
          ((MarkedSimplicialPresheafDiagram.sharpDiagramTensorUnitIso B.{u}).inv.app F₀.{u}).hom x₀ ≫ ·)
        htf
    have ht : a ≫ fst (𝟙_ SSet.{u}) (F₀.{u}.value x₀).obj ≫ terminalIso.{u}.inv =
        𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ha.trans ((congrArg (· ≫ stdSimplex.δ i) ht).trans (Category.id_comp _))
  rw [hcomp 1, hcomp 0] at h4
  have hval := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    (SSet.yonedaEquiv g : (Δ[1] : SSet.{u}) _⦋0⦌) 0) h4
  exact absurd hval (by decide)

/-- Over the non-trivial interval base `S = Δ[1]` with `φ = 𝟙 C[Δ[1]]`:
1. The canonical 1-simplex `diagramEdge` in `F₀ ⟶[SSet] Δ[1]♯ ⊗ F₀` is non-constant,
   and enriched marked unstraightening keeps its two endpoints strictly distinct.
2. The actual Cartesian and projective model categories exist and satisfy all
   hypotheses of HTT Corollary 3.2.1.16 and all three forms of HTT Lemma 3.2.4.1. -/
example :
    (stdSimplex.δ (1 : Fin 2) ≫ diagramEdge.{u} ≠
      stdSimplex.δ (0 : Fin 2) ≫ diagramEdge.{u}) ∧
    (eHomEquiv SSet.{u} (endpointMap.{u} 1) ≫
        (coherentMarkedUnstraighteningEnriched φ.{u}).map F₀.{u} G₁.{u} ≠
      eHomEquiv SSet.{u} (endpointMap.{u} 0) ≫
        (coherentMarkedUnstraighteningEnriched φ.{u}).map F₀.{u} G₁.{u}) ∧
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory
    ∃ (MS : ModelCategory (MarkedSSetOver I.{u}))
      (MB : ModelCategory (MarkedSimplicialPresheafDiagram B.{u})),
      letI := MS; letI := MB
      ∃ (hCS : HomotopicalAlgebra.cofibrations (MarkedSSetOver I.{u}) =
          MarkedSSet.cofibrationsOver I.{u})
        (hWS : weakEquivalences (MarkedSSetOver I.{u}) =
          MarkedSSet.cartesianEquivalences I.{u})
        (hCB : HomotopicalAlgebra.cofibrations (MarkedSimplicialPresheafDiagram B.{u}) =
          MarkedSimplicialPresheafDiagram.projectiveCofibrations B.{u})
        (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B.{u}) =
          MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences B.{u}),
        fibrations (MarkedSimplicialPresheafDiagram B.{u}) =
          MarkedSimplicialPresheafDiagram.projectiveFibrations B.{u} ∧
        IsQuillenAdjunction (coherentMarkedStraighteningAdjunction φ.{u}) ∧
        ((isQuillenAdjunction_enriched φ.{u} hCS hWS hCB hWB).WeakEquivalenceCriterion ↔
          IsBifibrantEnrichedWeakEquivalence (V := SSet.{u})
            (G := coherentMarkedUnstraighteningEnriched φ.{u})) ∧
        ((isQuillenAdjunction_enriched φ.{u} hCS hWS hCB hWB).WeakEquivalenceCriterion ↔
          SimplicialFunctor.IsGeometricEquivalence
            (bifibrantRightSimplicialFunctor (isQuillenAdjunction_enriched φ.{u} hCS hWS hCB hWB)
              (MarkedSSet.isCofibrant_markedSSetOver I.{u} hCS))) ∧
        ((isQuillenAdjunction_enriched φ.{u} hCS hWS hCB hWB).WeakEquivalenceCriterion ↔
          SimplicialMap.IsCategoricalEquivalence
            (bifibrantRightNerveMap (isQuillenAdjunction_enriched φ.{u} hCS hWS hCB hWB)
              (MarkedSSet.isCofibrant_markedSSetOver I.{u} hCS))) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  obtain ⟨MS, _, hCS, hWS, _, _⟩ := MarkedSSet.exists_cartesianModelCategory (S := I.{u})
  obtain ⟨MB, hCB, hWB, hFB, -⟩ := MarkedSimplicialPresheafDiagram.exists_projectiveModelCategory B.{u}
  let := MS
  let := MB
  exact ⟨diagramEdge_nonconstant, unstraightenedEndpoints_distinct,
    MS, MB, hCS, hWS, hCB, hWB, hFB,
    isQuillenAdjunction_coherentMarkedStraightening φ.{u} hCS hWS hCB hWB,
    markedStraightening_quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence
      φ.{u} hCS hWS hCB hWB hFB,
    markedStraightening_quillenEquivalence_iff_bifibrantSimplicialEquivalence
      φ.{u} hCS hWS hCB hWB hFB,
    markedStraightening_quillenEquivalence_iff_bifibrantNerveEquivalence
      φ.{u} hCS hWS hCB hWB hFB⟩

end

end HigherToposTheory.MarkedStraighteningEquivalenceExamples
