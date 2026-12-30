module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.SliceGeometricMorphism

/-!
# Examples for `HigherToposTheory.Chapter6.EtaleSliceFunctor` (Toward HTT Remark 6.3.5.10)

All examples below work at a symbolic universe `u` on the ∞-topos of spaces `spaces.{u}` and use
only plain narrow imports (never `import HigherToposTheory` and never `import all`).

1. **Global étale antiequivalence and undercategory identification**:
   exercises `categoricalEquivalences_lTopEtToRTopEtOp`, `categoricalEquivalences_rTopEtOpToLTopEt`,
   and `etaleUndercategoryIsoFullSub` at `spaces.{u}`.
2. **Coherent slice functor and final-object normalization**:
   exercises `etaleSliceFunctor`, `etaleSliceFunctor_comp_projection`,
   `etaleSliceFunctor_at_final_isIso` at `onePointSpacesVertex.{u}`, and
   `isEssentiallySurjective_etaleSliceFunctor` on `spaces.{u}`.
3. **Base-twisted uniqueness transport**:
   exercises `exists_baseTwist_areHomotopic_of_sliceLift` on `spaces.{u}` at
   `onePointSpacesVertex.{u}` for an arbitrary competing slice lift `χ'`.
4. **Two-point fiber-swap comparison-choice negative control**:
   constructs actual slice geometric morphism `π_U` (via `IsInfinityTopos.exists_geometricMorphism_slice`)
   and slice pullback functors `a₀_pull`, `a₁_pull` along the two distinct points
   `twoPointsFalseEdge.{u}`, `twoPointsTrueEdge.{u} : onePointSpacesVertex.{u} ⟶ twoPointsSpace.{u}`
   (via `exists_etaleLeftGeometricMorphism_slicePullback`), then applies
   `twoPointsFiberSwap_regression` to exhibit a fiber-level self-equivalence `w_U` over
   `twoPointsSpace.{u}` satisfying `AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage`,
   `AreHomotopic (w_U ≫ a₀_pull) a₁_pull`, and `¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.Examples.EtaleSliceFunctor

universe u

noncomputable section

/-- 1. Global étale duality `LTop^ét ≃ (RTop^ét)ᵒᵖ` and the strict undercategory isomorphism
`(LTop^ét)_{spaces/} ≅ FullSub(LTop_{spaces/}, étale)`. -/
example :
    categoricalEquivalences lTopEtToRTopEtOp.{u} ∧
    categoricalEquivalences rTopEtOpToLTopEt.{u} ∧
    (etaleUndercategoryIsoFullSub isInfinityTopos_spaces.{u}).hom ≫
      (fullSubcategory _ (IsEtaleUnderVertex isInfinityTopos_spaces.{u})).ι =
      etaleUndercategoryInclusion isInfinityTopos_spaces.{u} :=
  ⟨categoricalEquivalences_lTopEtToRTopEtOp.{u},
   categoricalEquivalences_rTopEtOpToLTopEt.{u},
   etaleUndercategoryIsoFullSub_hom_ι isInfinityTopos_spaces.{u}⟩

/-- 2. The coherent étale slice functor on `spaces.{u}` lifts `sliceClassifier`, sends the final
object `onePointSpacesVertex.{u}` to an equivalence in `lTopEt`, and is essentially surjective. -/
example :
    etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ simplicialUndercategoryProjection _ =
      sliceClassifier isInfinityTopos_spaces.{u} ∧
    IsIso (homMk (undercategoryVertexEdge (etaleVertex isInfinityTopos_spaces.{u})
      ((etaleSliceFunctor isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
        (sliceBaseOpVertex onePointSpacesVertex.{u})))) ∧
    (∀ y : (simplicialUndercategory (SSet.const (etaleVertex isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}))).HomotopyCategory,
      ∃ U : spaces.{u} _⦋0⦌, Nonempty ((mapHomotopyCategory
        (etaleSliceFunctor isInfinityTopos_spaces.{u})).obj
        (HomotopyCategory.mk (sliceBaseOpVertex U)) ≅ y)) :=
  ⟨etaleSliceFunctor_comp_projection isInfinityTopos_spaces.{u},
   etaleSliceFunctor_at_final_isIso isInfinityTopos_spaces.{u} isFinal_onePointSpace.{u},
   isEssentiallySurjective_etaleSliceFunctor isInfinityTopos_spaces.{u}⟩

/-- 3. Base-twisted uniqueness transport on `spaces.{u}`: any competing lift `χ'` classifying
`targetEval spaces.{u}` whose value at `onePointSpacesVertex.{u}` is an equivalence agrees up to
homotopy with `etaleSliceFunctor isInfinityTopos_spaces.{u}` postcomposed with a categorical
autoequivalence `Φ` of `(lTopEt)_{spaces/}` over `lTopEt`. -/
example
    (χ' : (sliceBase spaces.{u}).op ⟶
      simplicialUndercategory (SSet.const (etaleVertex isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})))
    (hClass : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier ((χ' ≫ simplicialUndercategoryProjection _) ≫ lTopEt.{u}.ι ≫ LTop.{u}.ι)))
    (hFinalIso : IsIso (homMk (undercategoryVertexEdge (etaleVertex isInfinityTopos_spaces.{u})
      (χ'.app (op ⦋0⦌) (sliceBaseOpVertex onePointSpacesVertex.{u}))))) :
    ∃ Φ : simplicialUndercategory (SSet.const (etaleVertex isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})) ⟶
      simplicialUndercategory (SSet.const (etaleVertex isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2})),
      Φ ≫ simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _ ∧
      categoricalEquivalences Φ ∧
      AreHomotopic χ' (etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ Φ) :=
  exists_baseTwist_areHomotopic_of_sliceLift isInfinityTopos_spaces.{u} hClass
    isFinal_onePointSpace.{u} hFinalIso

/-- 4. Concrete negative control (`twoPointsFiberSwap_regression`) instantiated on `spaces.{u}`
with actual slice geometric morphism `π_U` and actual pullback functors `a₀_pull`, `a₁_pull` along
the two distinct points `twoPointsFalseEdge.{u}` and `twoPointsTrueEdge.{u}` of
`twoPointsSpace.{u}`. -/
example :
    ∃ (π_U : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) spaces.{u})
      (a₀_pull a₁_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
        simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}))
      (w_U : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
        simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})),
      categoricalEquivalences w_U ∧
      AreHomotopic (π_U.inverseImage ≫ w_U) π_U.inverseImage ∧
      AreHomotopic (w_U ≫ a₀_pull) a₁_pull ∧
      ¬ AreHomotopic (w_U ≫ a₀_pull) a₀_pull := by
  have hS : IsInfinityTopos.{u, u + 1} spaces.{u} := isInfinityTopos_spaces.{u}
  have : spaces.{u}.Quasicategory := hS.quasicategory_ambient
  obtain ⟨π_U, hπ_U, -⟩ := hS.exists_geometricMorphism_slice twoPointsSpace.{u}
  obtain ⟨φ₀, hφ₀, -⟩ := exists_etaleLeftGeometricMorphism_slicePullback hS
    (SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge)
  obtain ⟨φ₁, hφ₁, -⟩ := exists_etaleLeftGeometricMorphism_slicePullback hS
    (SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge)
  let a₀_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})).symm ≫
      φ₀.inverseImage ≫
      eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}))
  let a₁_pull : simplicialOvercategory (SSet.const twoPointsSpace.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) ⟶
      simplicialOvercategory (SSet.const onePointSpacesVertex.{u} :
        (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) :=
    eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})).symm ≫
      φ₁.inverseImage ≫
      eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}))
  have ha₀ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsFalseEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsFalseEdge.{u})) ≫ a₀_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsFalseEdge.{u}).symm)) := by
    simpa only [a₀_pull, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp] using hφ₀
  have ha₁ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm twoPointsTrueEdge.{u}.edge)).IsAssociatedRight
      (eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_tgt twoPointsTrueEdge.{u})) ≫ a₁_pull ≫
        eqToHom (congrArg simplicialOvercategory (edgeEndpointPoint_yoneda_src twoPointsTrueEdge.{u}).symm)) := by
    simpa only [a₁_pull, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      eqToHom_trans_assoc, Category.id_comp] using hφ₁
  obtain ⟨w_U, hw_cat, hw_π, hw_a1, hw_ne⟩ :=
    twoPointsFiberSwap_regression π_U hπ_U ha₀ ha₁
  exact ⟨π_U, a₀_pull, a₁_pull, w_U, hw_cat, hw_π, hw_a1, hw_ne⟩

/-- 5. Edge membership in `lTopEt` is characterized strictly by étaleness of the extracted inverse
image functor (`edge_mem_lTopEt_iff`), and every isomorphism edge (such as the identity edge at
`spaces.{u}`) belongs to `lTopEt`. -/
example :
    (Edge.id (lTopVertex (LTopStrict.of isInfinityTopos_spaces.{u}))).edge ∈
      lTopEt.{u}.obj (op ⦋1⦌) ∧
    IsEtaleLeftGeometricMorphism.{u, u + 1}
      (lTopEdgeInverseImage (Edge.id (lTopVertex (LTopStrict.of isInfinityTopos_spaces.{u})))) := by
  have : IsIso (homMk (Edge.id (lTopVertex (LTopStrict.of isInfinityTopos_spaces.{u})))) := by
    rw [SSet.HomotopyCategory.homMk_id]
    infer_instance
  have hMem : (Edge.id (lTopVertex (LTopStrict.of isInfinityTopos_spaces.{u}))).edge ∈
      lTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_lTopEt_of_isIso _
  exact ⟨hMem, (edge_mem_lTopEt_iff _).1 hMem⟩

end

end HigherToposTheory.Examples.EtaleSliceFunctor
