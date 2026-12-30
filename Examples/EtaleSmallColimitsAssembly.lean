module

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import all Examples.EtaleToposSubcategory

/-!
# Examples for `HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly`

Discriminating moving witnesses and negative controls for
`HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly` (HTT Theorem 6.3.5.13 & Remark 6.3.5.2(c)),
using narrow imports only:

1. **Moving parallel-pair isomorphism (`walkingParallelPairIsoPositiveIndex`,
   `coequalizerShapeIsoPositiveNerve`):** the two distinct non-identity morphisms `left ≠ right`
   of `AsSmall WalkingParallelPair` are sent to two distinct 1-simplices of
   `nerve AugmentedParallelPair.PositiveIndex`, with strict two-sided inversion.
2. **Unconditional Section 1 assembly on genuine Book ∞-topoi (`spaces.{u}` and the
   non-equivalence étale slice pullback `π.inverseImage : spaces.{u} ⟶ spaces_{/twoPoints}`):**
   exercises `exists_regular_hasCardinalLT_nonDegenerate`,
   `admitsKappaSmallCoproducts_of_admitsSmallCoproducts`,
   `preservesKappaSmallCoproducts_of_preservesSmallCoproducts`,
   `preservesPushouts_of_preservesCoequalizers`,
   `admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts`, and
   `preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts` unconditionally.
3. **Conditional `RTop^ét` assembly (Sections 2–4):** parameterized explicitly by the open upstream
   hypotheses `(inp : EtaleSheafInputs.{u})`, `(hGpd : EtaleGroupoidRealizationEtale.{u})`, and
   `(hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2})`, exercises
   `nonempty_etaleGroupoidResolution_of_inputs`, `etaleCoequalizerLeg_of_inputs`,
   `range_coequalizerCone_le_rTopEt_of_inputs`, `exists_isCoequalizerDiagram_rTopEt`,
   `admitsCoequalizers_rTopEt`, `preservesCoequalizers_rTopEt_ι`,
   `admitsSmallColimits_rTopEt`, `preservesSmallColimits_rTopEt_ι`,
   `colimitLeg_mem_rTopEt_of_smallDiagram`, and `etaleSmallColimits_and_remark_6_3_5_2_c`
   on concrete moving diagrams in `RTop^ét` (the non-equivalence étale slice projection
   `𝒮_{/twoPoints} ⟶ 𝒮`).
4. **Negative non-étale control:** using `Examples.EtaleToposSubcategory.exists_notMem_rTopEt`,
   exhibits a concrete morphism `eBad` of `RTop` outside `RTop^ét`, showing that arbitrary cones
   in `RTop` whose base contains `eBad` fail `Subcomplex.range q ≤ rTopEt`.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.EtaleSmallColimitsAssembly
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleSmallColimitsAssembly

noncomputable section

private theorem small_discreteNerve {A : Type (u + 1)} [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve (Discrete A)) := by
  intro d
  exact small_of_injective (f := fun σ : (nerve (Discrete A)).obj d ↦ (σ.obj 0).as)
    fun σ τ h ↦ by
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have hσ : (σ.obj 0).as = (σ.obj i).as :=
        Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le i)))
      have hτ : (τ.obj 0).as = (τ.obj i).as :=
        Discrete.eq_of_hom (τ.map (homOfLE (Fin.zero_le i)))
      exact Discrete.ext (hσ.symm.trans (h.trans hτ))

private theorem small_stdSimplex_one :
    FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 2}) := by
  intro d
  let : Finite ((Δ[1] : SSet.{u + 2}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-! ### 1. Moving parallel-pair shape isomorphism -/

/-- `coequalizerShapeIsoPositiveNerve` maps the two distinct parallel edges `left ≠ right` of
`coequalizerShape` to two distinct 1-simplices of `nerve AugmentedParallelPair.PositiveIndex`,
with strict round-trip inversion. -/
theorem coequalizerShapeIsoPositiveNerve_distinct_edges :
    let eLeft : coequalizerShape.{u + 2} _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := AsSmall.up.obj WalkingParallelPair.zero)
        (X₁ := AsSmall.up.obj WalkingParallelPair.one)
        (AsSmall.up.map WalkingParallelPairHom.left)
    let eRight : coequalizerShape.{u + 2} _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := AsSmall.up.obj WalkingParallelPair.zero)
        (X₁ := AsSmall.up.obj WalkingParallelPair.one)
        (AsSmall.up.map WalkingParallelPairHom.right)
    coequalizerShapeIsoPositiveNerve.{u + 2}.hom.app (op ⦋1⦌) eLeft ≠
      coequalizerShapeIsoPositiveNerve.{u + 2}.hom.app (op ⦋1⦌) eRight ∧
    coequalizerShapeIsoPositiveNerve.{u + 2}.inv.app (op ⦋1⦌)
        (coequalizerShapeIsoPositiveNerve.{u + 2}.hom.app (op ⦋1⦌) eLeft) = eLeft ∧
    coequalizerShapeIsoPositiveNerve.{u + 2}.inv.app (op ⦋1⦌)
        (coequalizerShapeIsoPositiveNerve.{u + 2}.hom.app (op ⦋1⦌) eRight) = eRight := by
  intro eLeft eRight
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · have hEq : eLeft = eRight := by
      have hInv := congrArg (coequalizerShapeIsoPositiveNerve.{u + 2}.inv.app (op ⦋1⦌)) h
      have hL : coequalizerShapeIsoPositiveNerve.{u + 2}.inv.app (op ⦋1⦌)
          (coequalizerShapeIsoPositiveNerve.{u + 2}.hom.app (op ⦋1⦌) eLeft) = eLeft :=
        congrArg (fun f ↦ f.app (op ⦋1⦌) eLeft) coequalizerShapeIsoPositiveNerve.{u + 2}.hom_inv_id
      have hR : coequalizerShapeIsoPositiveNerve.{u + 2}.inv.app (op ⦋1⦌)
          (coequalizerShapeIsoPositiveNerve.{u + 2}.hom.app (op ⦋1⦌) eRight) = eRight :=
        congrArg (fun f ↦ f.app (op ⦋1⦌) eRight) coequalizerShapeIsoPositiveNerve.{u + 2}.hom_inv_id
      exact hL.symm.trans (hInv.trans hR)
    have hMap : eLeft.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
        eRight.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) := by
      simpa using CategoryTheory.Functor.congr_hom hEq (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have hDown : (WalkingParallelPairHom.left : WalkingParallelPairHom .zero .one) =
        WalkingParallelPairHom.right := by
      simpa [eLeft, eRight] using congrArg AsSmall.down.map hMap
    cases hDown
  · exact congrArg (fun f ↦ f.app (op ⦋1⦌) eLeft) coequalizerShapeIsoPositiveNerve.{u + 2}.hom_inv_id
  · exact congrArg (fun f ↦ f.app (op ⦋1⦌) eRight) coequalizerShapeIsoPositiveNerve.{u + 2}.hom_inv_id

/-! ### 2. Unconditional Section 1 assembly on `spaces.{u}` and slice pullback -/

/-- Unconditional moving positive witness for Section 1 on the ∞-topos `spaces.{u}` and the
non-equivalence étale slice pullback `π.inverseImage : spaces.{u} ⟶ spaces_{/twoPoints}`:
1. `spaces.{u}` admits `u`-small colimits via
   `admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts`;
2. `π.inverseImage` preserves pushouts via `preservesPushouts_of_preservesCoequalizers`;
3. `π.inverseImage` preserves all `u`-small colimits via
   `preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts`. -/
theorem spaces_and_twoPoints_slicePullback_smallColimits :
    ∃ π : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) spaces.{u},
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u} ∧
      PreservesPushouts π.inverseImage ∧
      PresheafAmbient.PreservesSmallColimits.{u, u + 1} π.inverseImage := by
  have hS : IsInfinityTopos.{u, u + 1} spaces.{u} := isInfinityTopos_spaces.{u}
  have : spaces.{u}.Quasicategory := hS.quasicategory_ambient
  obtain ⟨π, -, -⟩ := hS.exists_geometricMorphism_slice twoPointsSpace.{u}
  have : (simplicialOvercategory (SSet.const twoPointsSpace.{u} :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    π.sourceTopos.quasicategory_ambient
  have hCoeq : AdmitsCoequalizers spaces.{u} := fun p ↦ by
    have : FunctorToTypes.Small.{u} coequalizerShape.{u + 1} :=
      small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 1} Cardinal.isRegular_aleph_one)
    obtain ⟨q, hqBase, hqCol⟩ := hS.admitsSmallColimits p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hqBase⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hqCol
  have hCoprod : AdmitsSmallCoproducts.{u} spaces.{u} := fun A _ X ↦ by
    have : FunctorToTypes.Small.{u} (nerve (Discrete A)) := small_discreteNerve.{u}
    exact hS.admitsSmallColimits (discreteDiagram X)
  have hfCoeq : PreservesCoequalizers π.inverseImage := fun q hq ↦
    π.adjunction.isColimitDiagram_comp q hq
  have hfCoprod : PreservesSmallCoproducts.{u} π.inverseImage := fun _ _ q hq ↦
    π.adjunction.isColimitDiagram_comp q hq
  have hPush : PreservesPushouts π.inverseImage :=
    preservesPushouts_of_preservesCoequalizers.{u} le_rfl hCoeq
      (admitsKappaSmallCoproducts_of_admitsSmallCoproducts hCoprod Cardinal.aleph0)
      hfCoeq (preservesKappaSmallCoproducts_of_preservesSmallCoproducts hfCoprod Cardinal.aleph0)
  exact ⟨π,
    admitsSmallColimits_of_admitsCoequalizers_and_admitsSmallCoproducts hCoeq hCoprod,
    hPush,
    preservesSmallColimits_of_preservesCoequalizers_and_preservesSmallCoproducts
      hCoeq hCoprod hfCoeq hfCoprod⟩

/-- Unconditional cardinal-bound witness (`exists_regular_hasCardinalLT_nonDegenerate` and
`small_of_hasCardinalLT`) on the finite non-trivial shape `coequalizerShape.{u + 2}`. -/
theorem coequalizerShape_regular_cardinal_small :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      HasCardinalLT coequalizerShape.{u + 2}.N κ ∧ Small.{u} coequalizerShape.{u + 2}.N := by
  have : FunctorToTypes.Small.{u} coequalizerShape.{u + 2} :=
    small_of_countablySmall (hasCardinalLT_coequalizerShape.{u + 2} Cardinal.isRegular_aleph_one)
  obtain ⟨κ, hκ, hN⟩ :=
    exists_regular_hasCardinalLT_nonDegenerate.{u, u + 2} (K := coequalizerShape.{u + 2})
  exact ⟨κ, hκ, hN, small_of_hasCardinalLT hN⟩

/-! ### 3. Conditional `RTop^ét` assembly (explicit upstream hypotheses) -/

/-- Exercising the full conditional assembly (`etaleSmallColimits_and_remark_6_3_5_2_c`,
`exists_isCoequalizerDiagram_rTopEt`, `range_coequalizerCone_le_rTopEt_of_inputs`,
`colimitLeg_mem_rTopEt_of_smallDiagram`) explicitly parameterized by `(inp, hGpd, hDet)`,
instantiated on the moving `Δ[1]`-diagram given by the non-equivalence étale slice projection
`𝒮_{/twoPoints} ⟶ 𝒮`. -/
theorem conditional_etale_slice_colimit_legs
    (inp : EtaleSheafInputs.{u})
    (hGpd : EtaleGroupoidRealizationEtale.{u})
    (hDet : EtaleColimitEdgeDetection.{u} coequalizerShape.{u + 2}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 2} (rTopEt.{u} : SSet.{u + 2}) ∧
    PresheafAmbient.PreservesSmallColimits.{u, u + 2} rTopEt.{u}.ι ∧
    (∃ (p : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}))
      (q₀ : simplicialRightCone (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})),
      simplicialRightConeDiagram.app (Δ[1] : SSet.{u + 2}) ≫ q₀ = p ≫ rTopEt.{u}.ι ∧
      IsColimitDiagram q₀ ∧
      ∀ k : (Δ[1] : SSet.{u + 2}) _⦋0⦌,
        (colimitConeLeg (q₀ : simplicialJoin (Δ[1] : SSet.{u + 2}) Δ[0] ⟶ _) k).edge ∈
          rTopEt.{u}.obj (op ⦋1⦌)) := by
  obtain ⟨hAdm, hPres, hLegs⟩ := etaleSmallColimits_and_remark_6_3_5_2_c inp hGpd hDet
  obtain ⟨π, -, hEt⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice twoPointsSpace.{u}
  have hRange : Subcomplex.range (geometricMorphismEdge π) ≤ rTopEt.{u} := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact (geometricMorphismEdge_mem_rTopEt_iff π).2 hEt
  let p : (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
    Subcomplex.lift (geometricMorphismEdge π) hRange
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 2}) := small_stdSimplex_one.{u}
  obtain ⟨q₀, hBase, hCol⟩ := admitsSmallColimits_rTop (p ≫ rTopEt.{u}.ι)
  exact ⟨hAdm, hPres, p, q₀, hBase, hCol, hLegs p q₀ hBase hCol⟩

/-! ### 4. Negative non-étale control -/

/-- Negative control contrasting with `range_coequalizerCone_le_rTopEt_of_inputs` and
`colimitLeg_mem_rTopEt_of_smallDiagram`: there exists a concrete geometric morphism `eBad` in
`RTop` (`Examples.EtaleToposSubcategory.exists_notMem_rTopEt`) such that NO cone in `RTop`
extending `eBad : Δ[1] ⟶ RTop` can factor through `RTop^ét`. -/
theorem exists_nonEtale_edge_not_factoring_through_rTopEt :
    ∃ eBad : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
      ∀ q₀ : simplicialRightCone (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}),
        simplicialRightConeDiagram.app (Δ[1] : SSet.{u + 2}) ≫ q₀ = eBad →
        ¬ Subcomplex.range q₀ ≤ rTopEt.{u} := by
  obtain ⟨s, hs⟩ := HigherToposTheory.Examples.EtaleToposSubcategory.exists_notMem_rTopEt.{u}
  refine ⟨SSet.yonedaEquiv.symm s, fun q₀ hBase hRange ↦ hs ?_⟩
  have hIn : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s : (Δ[1] : SSet.{u + 2}) ⟶ _) ∈
      (Subcomplex.range q₀).obj (op ⦋1⦌) := by
    rw [← hBase, SSet.yonedaEquiv_comp]
    exact ⟨_, rfl⟩
  rw [Equiv.apply_symm_apply] at hIn
  exact hRange _ hIn

end

end HigherToposTheory.Examples.EtaleSmallColimitsAssembly
