module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for HTT Corollary 6.3.1.8 (`LTop ≃ RTopᵒᵖ`)

Concrete, non-vacuous moving witnesses exercising the canonical anti-equivalence
`lTopToRTopOp : LTop.{0} ⟶ (ProperGeometricMorphisms.rTop.{0}).op` and its inverse
`rTopOpToLTop`:

1. **Strict vertex preservation on distinct ∞-topoi**: `lTopToRTopOp.{0}` and `rTopOpToLTop.{0}`
   strictly preserve the vertices of `𝒮 = spaces.{0}`, the binary product ∞-topos
   `pairTopos = ∏ᶜ (fun _ : ULift.{1} Bool ↦ spaces.{0})`, and the slice ∞-topos
   `sliceEmpty = spaces_{/∅}`.
2. **Non-trivial passage to adjoints on product geometric morphisms**: for the two distinct
   product geometric morphisms `prodGMFalse, prodGMTrue : spaces.{0} ⟶ pairTopos` (whose inverse
   images are the two projections `pairTopos ⟶ spaces.{0}` and whose pushforwards insert `1_𝒮` in
   the opposite coordinate), `lTopToRTopOp.{0}` maps each `LTop`-edge to the opposite of its
   `rTop`-edge up to homotopy, `rTopOpToLTop.{0}` maps it back, and source/target vertices are
   exchanged.
3. **Explicit adjoint extraction**: `lTopToRTopOp_edge_isAdjoint` on `prodGMFalse.lTopEdge`
   recovers a right adjoint equivalent to the pushforward edge in `rTop.{0}`.
4. **Canonical natural bijection `[Δ[1], LTop.{0}] ≃ [Δ[1]ᵒᵖ, rTop.{0}]` and face naturality**:
   `lTopEquivRTopOpIsoClasses Δ[1]` matches `prodGMFalse.lTopEdge` with
   `(stdSimplex.opIso ⦋1⦌).hom ≫ prodGMFalse.rTopEdge`, and pulls back naturally along
   `stdSimplex.δ 0` and `stdSimplex.δ 1` to the vertex classes over `Δ[0]`.
5. **Non-trivial slice geometric morphism `π : spaces_{/∅} ⟶ spaces`**: exercises
   `lTopToRTopOp_geometricMorphism_edge` and `rTopOpToLTop_geometricMorphism_edge` on a
   geometric morphism between non-equivalent ∞-topoi (showing `π.inverseImage` and `π.pushforward`
   are exchanged by `lTopToRTopOp` and `rTopOpToLTop`).
6. **Isomorphism in the homotopy category of ∞-categories**: `lTopIsoRTopOpInLocalization`
   produces an explicit isomorphism in `SSet.categoricalEquivalences.Localization`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
  HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheoryExamples.LTopRTopDuality

noncomputable section

private abbrev pairIdx : Type 1 := ULift.{1} Bool

private abbrev pairSpaces : pairIdx → SSet.{1} := fun _ ↦ spaces.{0}

private abbrev pairTopos : SSet.{1} := ∏ᶜ pairSpaces

private theorem isInfinityTopos_pairTopos : IsInfinityTopos.{0, 1} pairTopos :=
  isInfinityTopos_pi (fun _ ↦ isInfinityTopos_spaces.{0})

private def idSpaces : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} :=
  identityGeometricMorphism isInfinityTopos_spaces.{0}

private def prodGMFalse : GeometricMorphism.{0, 1} spaces.{0} pairTopos :=
  productGeometricMorphism (fun _ ↦ isInfinityTopos_spaces.{0})
    (t := fun _ ↦ spaces.ofKan onePointSpace.{0})
    (fun _ ↦ isFinal_onePointSpace.{0}) (ULift.up false)

private def prodGMTrue : GeometricMorphism.{0, 1} spaces.{0} pairTopos :=
  productGeometricMorphism (fun _ ↦ isInfinityTopos_spaces.{0})
    (t := fun _ ↦ spaces.ofKan onePointSpace.{0})
    (fun _ ↦ isFinal_onePointSpace.{0}) (ULift.up true)

private abbrev spacesVertexL : (LTop.{0} : SSet.{2}) _⦋0⦌ :=
  lTopVertexOf isInfinityTopos_spaces.{0}

private abbrev spacesVertexR : (rTop.{0} : SSet.{2}) _⦋0⦌ :=
  rTopVertexOf isInfinityTopos_spaces.{0}

private abbrev pairVertexL : (LTop.{0} : SSet.{2}) _⦋0⦌ :=
  lTopVertexOf isInfinityTopos_pairTopos

private abbrev pairVertexR : (rTop.{0} : SSet.{2}) _⦋0⦌ :=
  rTopVertexOf isInfinityTopos_pairTopos

/-! ### 1. Strict Vertex Preservation on Concrete ∞-Topoi -/

/-- `lTopToRTopOp.{0}` and `rTopOpToLTop.{0}` strictly preserve the vertices of `𝒮` and `𝒮 × 𝒮`. -/
theorem witness_vertices_strict :
    lTopToRTopOp.{0}.app (op ⦋0⦌) spacesVertexL = opObjEquiv.symm spacesVertexR ∧
    lTopToRTopOp.{0}.app (op ⦋0⦌) pairVertexL = opObjEquiv.symm pairVertexR ∧
    rTopOpToLTop.{0}.app (op ⦋0⦌) (opObjEquiv.symm spacesVertexR) = spacesVertexL ∧
    rTopOpToLTop.{0}.app (op ⦋0⦌) (opObjEquiv.symm pairVertexR) = pairVertexL := by
  refine ⟨lTopToRTopOp_vertex spacesVertexL, lTopToRTopOp_vertex pairVertexL, ?_, ?_⟩
  · rw [rTopOpToLTop_vertex, Equiv.apply_symm_apply]; rfl
  · rw [rTopOpToLTop_vertex, Equiv.apply_symm_apply]; rfl

/-! ### 2. Explicit Passage to Adjoints on Product Geometric Morphisms -/

/-- On `prodGMFalse : 𝒮 ⟶ 𝒮 × 𝒮` and `prodGMTrue : 𝒮 ⟶ 𝒮 × 𝒮`, `lTopToRTopOp.{0}` exchanges the
left-exact projections `𝒮 × 𝒮 ⟶ 𝒮` in `LTop.{0}` with the opposite of the geometric pushforwards
`𝒮 ⟶ 𝒮 × 𝒮` in `rTop.{0}`, reversing endpoints, and `rTopOpToLTop.{0}` inverts this passage. -/
theorem witness_product_geometric_morphisms :
    AreHomotopic (prodGMFalse.lTopEdge ≫ lTopToRTopOp.{0}) (opEdgeMap prodGMFalse.rTopEdge) ∧
    AreHomotopic (opEdgeMap prodGMFalse.rTopEdge ≫ rTopOpToLTop.{0}) prodGMFalse.lTopEdge ∧
    AreHomotopic (prodGMTrue.lTopEdge ≫ lTopToRTopOp.{0}) (opEdgeMap prodGMTrue.rTopEdge) ∧
    AreHomotopic (opEdgeMap prodGMTrue.rTopEdge ≫ rTopOpToLTop.{0}) prodGMTrue.lTopEdge ∧
    AreHomotopic (idSpaces.lTopEdge ≫ lTopToRTopOp.{0}) (opEdgeMap idSpaces.rTopEdge) ∧
    (LTop.{0} : SSet.{2}).δ (1 : Fin 2) (SSet.yonedaEquiv prodGMFalse.lTopEdge) = pairVertexL ∧
    (LTop.{0} : SSet.{2}).δ (0 : Fin 2) (SSet.yonedaEquiv prodGMFalse.lTopEdge) = spacesVertexL ∧
    (rTop.{0} : SSet.{2}).δ (1 : Fin 2) (SSet.yonedaEquiv prodGMFalse.rTopEdge) = spacesVertexR ∧
    (rTop.{0} : SSet.{2}).δ (0 : Fin 2) (SSet.yonedaEquiv prodGMFalse.rTopEdge) = pairVertexR := by
  refine ⟨lTopToRTopOp_geometricMorphism_edge prodGMFalse,
    rTopOpToLTop_geometricMorphism_edge prodGMFalse,
    lTopToRTopOp_geometricMorphism_edge prodGMTrue,
    rTopOpToLTop_geometricMorphism_edge prodGMTrue,
    lTopToRTopOp_geometricMorphism_edge idSpaces, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (largeCatInfinity.{0}).δ (1 : Fin 2) (SSet.yonedaEquiv (prodGMFalse.lTopEdge ≫ LTop.{0}.ι)) = _
    rw [GeometricMorphism.lTopEdge_comp_ι, ← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    dsimp only [pairVertexL, lTopVertexOf]
    rw [Equiv.apply_symm_apply]
    exact (((catInfinity.edgeEquiv ⟨pairTopos, prodGMFalse.targetTopos.quasicategory⟩
      ⟨spaces.{0}, prodGMFalse.sourceTopos.quasicategory⟩).symm
      prodGMFalse.inverseImage).property.1).trans (Subtype.ext rfl)
  · apply Subtype.ext
    change (largeCatInfinity.{0}).δ (0 : Fin 2) (SSet.yonedaEquiv (prodGMFalse.lTopEdge ≫ LTop.{0}.ι)) = _
    rw [GeometricMorphism.lTopEdge_comp_ι, ← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    dsimp only [spacesVertexL, lTopVertexOf]
    rw [Equiv.apply_symm_apply]
    exact (((catInfinity.edgeEquiv ⟨pairTopos, prodGMFalse.targetTopos.quasicategory⟩
      ⟨spaces.{0}, prodGMFalse.sourceTopos.quasicategory⟩).symm
      prodGMFalse.inverseImage).property.2).trans (Subtype.ext rfl)
  · apply Subtype.ext
    change (largeCatInfinity.{0}).δ (1 : Fin 2) (SSet.yonedaEquiv (prodGMFalse.rTopEdge ≫ rTop.{0}.ι)) = _
    rw [GeometricMorphism.rTopEdge_comp_ι, ← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    dsimp only [spacesVertexR, rTopVertexOf, lTopVertexToRTop, lTopVertexOf]
    rw [Equiv.apply_symm_apply]
    exact (((catInfinity.edgeEquiv ⟨spaces.{0}, prodGMFalse.sourceTopos.quasicategory⟩
      ⟨pairTopos, prodGMFalse.targetTopos.quasicategory⟩).symm
      prodGMFalse.pushforward).property.1).trans (Subtype.ext rfl)
  · apply Subtype.ext
    change (largeCatInfinity.{0}).δ (0 : Fin 2) (SSet.yonedaEquiv (prodGMFalse.rTopEdge ≫ rTop.{0}.ι)) = _
    rw [GeometricMorphism.rTopEdge_comp_ι, ← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    dsimp only [pairVertexR, rTopVertexOf, lTopVertexToRTop, lTopVertexOf]
    rw [Equiv.apply_symm_apply]
    exact (((catInfinity.edgeEquiv ⟨spaces.{0}, prodGMFalse.sourceTopos.quasicategory⟩
      ⟨pairTopos, prodGMFalse.targetTopos.quasicategory⟩).symm
      prodGMFalse.pushforward).property.2).trans (Subtype.ext rfl)

/-! ### 3. Explicit Adjoint Extraction on `prodGMFalse.lTopEdge` -/

/-- Applying `lTopToRTopOp_edge_isAdjoint` to the non-trivial edge `prodGMFalse.lTopEdge`
produces an explicit right adjoint equivalent to the image edge in `rTop.{0}`. -/
theorem witness_edge_isAdjoint :
    let e := prodGMFalse.lTopEdge
    let F := catInfinityOneSimplexFunctor (SSet.yonedaEquiv (e ≫ LTop.{0}.ι))
    let eR : (Δ[1] : SSet.{2}) ⟶ (rTop.{0} : SSet.{2}) :=
      opEdgeMap (e ≫ lTopToRTopOp.{0}) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{0}
    let G := edgeFunctor (SSet.yonedaEquiv (eR ≫ rTop.{0}.ι))
    ∃ G' : _ ⟶ _, IsQuasicategoryLeftAdjoint F G' ∧ AreEquivalentFunctors G' G :=
  lTopToRTopOp_edge_isAdjoint prodGMFalse.lTopEdge

/-! ### 4. Canonical Natural Bijection `[Δ[1], LTop.{0}] ≃ [Δ[1]ᵒᵖ, rTop.{0}]` and Face Naturality -/

/-- The canonical bijection `lTopEquivRTopOpIsoClasses Δ[1]` matches `prodGMFalse.lTopEdge` with
`(stdSimplex.opIso ⦋1⦌).hom ≫ prodGMFalse.rTopEdge`, and restricts naturally along both face
maps `δ 0, δ 1 : Δ[0] ⟶ Δ[1]`. -/
theorem witness_natural_bijection :
    lTopEquivRTopOpIsoClasses.{0} Δ[1] (functionSpaceIsoClass prodGMFalse.lTopEdge) =
      functionSpaceIsoClass ((stdSimplex.opIso ⦋1⦌).hom ≫ prodGMFalse.rTopEdge) ∧
    lTopEquivRTopOpIsoClasses.{0} Δ[0]
      (functionSpaceIsoClass (stdSimplex.δ (1 : Fin 2) ≫ prodGMFalse.lTopEdge)) =
      functionSpaceIsoClass (opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫
        (stdSimplex.opIso ⦋1⦌).hom ≫ prodGMFalse.rTopEdge) ∧
    lTopEquivRTopOpIsoClasses.{0} Δ[0]
      (functionSpaceIsoClass (stdSimplex.δ (0 : Fin 2) ≫ prodGMFalse.lTopEdge)) =
      functionSpaceIsoClass (opFunctor.map (stdSimplex.δ (0 : Fin 2)) ≫
        (stdSimplex.opIso ⦋1⦌).hom ≫ prodGMFalse.rTopEdge) := by
  have h1 : lTopEquivRTopOpIsoClasses.{0} Δ[1] (functionSpaceIsoClass prodGMFalse.lTopEdge) =
      functionSpaceIsoClass ((stdSimplex.opIso ⦋1⦌).hom ≫ prodGMFalse.rTopEdge) :=
    (lTopEquivRTopOpIsoClasses_apply_iff _ _).2 prodGMFalse.classifiesSameToposFibration_edges
  refine ⟨h1, ?_, ?_⟩
  · have hnat := lTopEquivRTopOpIsoClasses_naturality.{0} (stdSimplex.δ (1 : Fin 2))
      (functionSpaceIsoClass prodGMFalse.lTopEdge)
    rw [h1, pre_functionSpaceIsoClass, pre_functionSpaceIsoClass] at hnat
    exact hnat
  · have hnat := lTopEquivRTopOpIsoClasses_naturality.{0} (stdSimplex.δ (0 : Fin 2))
      (functionSpaceIsoClass prodGMFalse.lTopEdge)
    rw [h1, pre_functionSpaceIsoClass, pre_functionSpaceIsoClass] at hnat
    exact hnat

/-! ### 5. Non-Trivial Slice Geometric Morphism `π : 𝒮_{/∅} ⟶ 𝒮` -/

private abbrev emptyObj : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}

private abbrev sliceEmpty : SSet.{1} :=
  simplicialOvercategory (SSet.const emptyObj : (Δ[0] : SSet.{1}) ⟶ spaces.{0})

/-- For the slice ∞-topos `𝒮_{/∅}` and its canonical geometric morphism `π : 𝒮_{/∅} ⟶ 𝒮`
(HTT Proposition 6.3.5.1), `lTopToRTopOp.{0}` exchanges `π^*` and `π_*` (and strictly preserves
the vertex `𝒮_{/∅}`), while `rTopOpToLTop.{0}` performs the inverse exchange. -/
theorem witness_slice_geometric_morphism :
    ∃ π : GeometricMorphism.{0, 1} sliceEmpty spaces.{0},
      lTopToRTopOp.{0}.app (op ⦋0⦌) (lTopVertexOf π.sourceTopos) =
        opObjEquiv.symm (rTopVertexOf π.sourceTopos) ∧
      AreHomotopic (π.lTopEdge ≫ lTopToRTopOp.{0}) (opEdgeMap π.rTopEdge) ∧
      AreHomotopic (opEdgeMap π.rTopEdge ≫ rTopOpToLTop.{0}) π.lTopEdge ∧
      ClassifiesSameToposFibration π.lTopEdge ((stdSimplex.opIso ⦋1⦌).hom ≫ π.rTopEdge) := by
  obtain ⟨π, -, -⟩ := isInfinityTopos_spaces.{0}.exists_geometricMorphism_slice emptyObj
  exact ⟨π, lTopToRTopOp_vertex (lTopVertexOf π.sourceTopos),
    lTopToRTopOp_geometricMorphism_edge π,
    rTopOpToLTop_geometricMorphism_edge π,
    π.classifiesSameToposFibration_edges⟩

/-! ### 6. Categorical Equivalence and Homotopy Category Isomorphism -/

/-- `LTop.{0}` and `(rTop.{0}).op` are categorically equivalent (in both opposite presentations)
and canonically isomorphic in the localization of `SSet.{2}` at categorical equivalences. -/
theorem witness_categorical_equivalence_and_localization :
    SimplicialMap.IsCategoricalEquivalence lTopToRTopOp.{0} ∧
    SimplicialMap.IsCategoricalEquivalence rTopOpToLTop.{0} ∧
    SimplicialMap.IsCategoricalEquivalence lTopOpToRTop.{0} ∧
    SimplicialMap.IsCategoricalEquivalence rTopToLTopOp.{0} ∧
    Nonempty (SSet.categoricalEquivalences.{2}.Q.obj (LTop.{0} : SSet.{2}) ≅
      SSet.categoricalEquivalences.{2}.Q.obj (rTop.{0} : SSet.{2}).op) :=
  ⟨isCategoricalEquivalence_lTopToRTopOp.{0},
   isCategoricalEquivalence_rTopOpToLTop.{0},
   isCategoricalEquivalence_lTopOpToRTop.{0},
   isCategoricalEquivalence_rTopToLTopOp.{0},
   ⟨lTopIsoRTopOpInLocalization SSet.categoricalEquivalences.{2}.Q⟩⟩

end

end HigherToposTheoryExamples.LTopRTopDuality
