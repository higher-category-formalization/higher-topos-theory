module

import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.RTopSubcategory
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples and Negative Controls for HTT Definition 6.3.1.5 (`LTop` and `RTop`)

Concrete positive moving witnesses and negative controls exercising the exported API of
`HigherToposTheory.Chapter6.RTopSubcategory` on real Book ∞-topoi:

## Positive witnesses
1. **HTT §1.2.11 homotopy subcategory & pullback characterizations**:
   `RTop.{0} = homotopySubcategory RTopHInclusion.{0}`, `RTopPullbackIso.{0}`,
   `LTopPullbackIso.{0}`, and clause (1) vertex membership (`mem_RTop_vertex_iff`,
   `mem_LTop_vertex_iff`) on `𝒮 = spaces.{0}`, `pairTopos = ∏ᶜ (ULift.{1} Bool ↦ spaces.{0})`,
   and `Δ[0]`.
2. **Clauses (2)–(3) on non-identity moving geometric morphisms & inclusions `LTop ⊆ Pr^L`,
   `RTop ⊆ Pr^R`**:
   For `prodGMFalse, prodGMTrue : spaces.{0} ⟶ pairTopos`, `prodGMFalse.pushforward` and
   `prodGMTrue.pushforward` belong to `RTop.{0}` (and `prR.{0}` via `RTop_le_prR`), while
   `prodGMFalse.inverseImage` and `prodGMTrue.inverseImage` belong to `LTop.{0}` (and `prL.{0}`
   via `LTop_le_prL`), witnessed via `mem_RTop_edgeEquiv_symm_iff`, `mem_LTop_edgeEquiv_symm_iff`,
   and `isRTopMorphism_iff_exists_geometricMorphism`, together with composition closure
   `IsRTopMorphism.comp`.
3. **Repleteness & canonical antiequivalence `LTop ≃ RTopᵒᵖ`**:
   Exercises `mem_RTop_of_isIso_source`, `mem_LTop_of_isIso_source` on a homotopy isomorphism edge,
   and `canonicalAntiequivalence_LTop_RTop` together with `lTopToRTopOp_geometricMorphism_edge`
   directly on `LTop.{0}` and `RTop.{0}`.

## Negative controls
4. **Non-∞-topos object rejected by both `RTop` and `LTop`**:
   The empty simplicial set `emptySSet : SSet.{1}` is a quasicategory with no vertices and hence
   not an ∞-topos, so its vertex in `largeCatInfinity.{0}` belongs neither to `RTop.{0}` nor to
   `LTop.{0}`.
5. **Bidirectional separation `LTop \ RTop` and `RTop \ LTop`**:
   For a geometric morphism `q : Δ[0] ⟶ spaces.{0}` (HTT Proposition 6.3.4.1):
   - `q.inverseImage : spaces.{0} ⟶ Δ[0]` belongs to `LTop.{0}` yet does NOT belong to `RTop.{0}`
     (there is no geometric morphism `spaces.{0} ⟶ Δ[0]`);
   - `q.pushforward : Δ[0] ⟶ spaces.{0}` belongs to `RTop.{0}` yet does NOT belong to `LTop.{0}`
     (it sends the initial object `0` of `Δ[0]` to a final object of `spaces.{0}`, which is not
     initial in `spaces.{0}`, so it fails to preserve small colimits).
6. **Functor rejected by both `RTop` and `LTop`**:
   The constant functor `SSet.const emptyObj : spaces.{0} ⟶ spaces.{0}` fails to preserve the
   final object `pointObj`, so it belongs neither to `LTop.{0}` nor to `RTop.{0}`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial exists_edge_of_homotopyCategory_hom opEdgeMap)
open scoped Simplicial

namespace HigherToposTheoryExamples.RTopSubcategory

noncomputable section

private abbrev pairIdx : Type 1 := ULift.{1} Bool

private abbrev pairSpaces : pairIdx → SSet.{1} := fun _ ↦ spaces.{0}

private abbrev pairTopos : SSet.{1} := ∏ᶜ pairSpaces

private abbrev emptyObj : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}

private abbrev pointObj : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}

private theorem isInfinityTopos_pairTopos : IsInfinityTopos.{0, 1} pairTopos :=
  isInfinityTopos_pi (fun _ ↦ isInfinityTopos_spaces.{0})

private def prodGMFalse : GeometricMorphism.{0, 1} spaces.{0} pairTopos :=
  productGeometricMorphism (fun _ ↦ isInfinityTopos_spaces.{0})
    (t := fun _ ↦ pointObj) (fun _ ↦ isFinal_onePointSpace.{0}) (ULift.up false)

private def prodGMTrue : GeometricMorphism.{0, 1} spaces.{0} pairTopos :=
  productGeometricMorphism (fun _ ↦ isInfinityTopos_spaces.{0})
    (t := fun _ ↦ pointObj) (fun _ ↦ isFinal_onePointSpace.{0}) (ULift.up true)

private abbrev spacesSQ : SmallQuasicategory.{1} :=
  ⟨spaces.{0}, isInfinityTopos_spaces.{0}.quasicategory⟩

private abbrev pairToposSQ : SmallQuasicategory.{1} :=
  ⟨pairTopos, isInfinityTopos_pairTopos.quasicategory⟩

private abbrev pointToposSQ : SmallQuasicategory.{1} :=
  ⟨(Δ[0] : SSet.{1}), quasicategory_stdSimplex 0⟩

private theorem isInfinityTopos_stdSimplex_zero : IsInfinityTopos.{0, 1} (Δ[0] : SSet.{1}) := by
  let E : SSet.{0} := (⊥ : (Δ[0] : SSet.{0}).Subcomplex).toSSet
  have : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0
  have : E.Quasicategory :=
    have : InnerFibration (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι :=
      (innerFibration_iff _).2 fun _ _ _ ⟨i, _, _⟩ ↦ ⟨fun {a _} _ ↦ by
        exfalso
        exact False.elim (a.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by
          rw [horn_obj_zero]; trivial⟩).2⟩
    quasicategory_of_innerFibration (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
  have : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
  let hInitLE : Limits.IsInitial ((SSet.uliftFunctor.{1, 0}).obj E.op) :=
    Limits.IsInitial.ofUniqueHom
      (fun _ ↦
        { app := fun _ ↦ ↾fun x ↦ False.elim (SSet.opObjEquiv x.down).2
          naturality := fun _ _ _ ↦ by ext x; exact False.elim (SSet.opObjEquiv x.down).2 })
      (fun _ _ ↦ by ext _ x; exact False.elim (SSet.opObjEquiv x.down).2)
  let hTermPE : IsTerminal (printedPresheaves E) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ curry (CartesianMonoidalCategory.fst _ Y ≫ hInitLE.to spaces.{0}))
      (fun Y _ ↦ uncurry_injective
        ((hInitLE.isInitialObj (MonoidalCategory.tensorRight Y)).hom_ext _ _))
  exact isInfinityTopos_of_iso_presheaves (hTermPE.uniqueUpToIso stdSimplex.isTerminalObj₀)

private abbrev emptySSet : SSet.{1} :=
  (⊥ : (Δ[0] : SSet.{1}).Subcomplex).toSSet

private theorem quasicategory_emptySSet : emptySSet.Quasicategory :=
  have : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
  have : InnerFibration (⊥ : (Δ[0] : SSet.{1}).Subcomplex).ι :=
    (innerFibration_iff _).2 fun _ _ _ ⟨i, _, _⟩ ↦ ⟨fun {a _} _ ↦ by
      exfalso
      exact False.elim (a.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by
        rw [horn_obj_zero]; trivial⟩).2⟩
  quasicategory_of_innerFibration (⊥ : (Δ[0] : SSet.{1}).Subcomplex).ι

private abbrev emptySQ : SmallQuasicategory.{1} :=
  ⟨emptySSet, quasicategory_emptySSet⟩

private theorem not_isFinal_emptyObj : ¬ IsFinal spaces.{0} emptyObj := by
  intro hfin
  obtain ⟨x⟩ := nonempty_vertex_of_isFinal_spaces hfin
  rw [spaces.vertexEquiv_ofKan] at x
  exact PEmpty.elim x

private theorem not_nonempty_edge_from_final_to_empty {y : spaces.{0} _⦋0⦌}
    (hy : IsFinal spaces.{0} y) (e : SSet.Edge y emptyObj) : False := by
  obtain ⟨e₀, h₁, h₀⟩ := hy.exists_hom pointObj
  let ePtY : SSet.Edge pointObj y := SSet.Edge.mk e₀ h₁ h₀
  obtain ⟨x⟩ := (nonempty_edge_onePointSpace_iff emptyObj).1 ⟨ePtY.comp e⟩
  rw [spaces.vertexEquiv_ofKan] at x
  exact PEmpty.elim x

private theorem not_geometricMorphism_spaces_to_point
    (φ : GeometricMorphism.{0, 1} spaces.{0} (Δ[0] : SSet.{1})) : False := by
  have hFin0 : IsFinal (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) :=
    fun n _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from Δ[n + 1], stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hFinImg : IsFinal spaces.{0} (φ.inverseImage.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    φ.leftExact.isFinal_image hFin0
  obtain ⟨adjHo⟩ := φ.adjunction.nonempty_adjunction
  have h0 : HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0) =
      (mapHomotopyCategory φ.pushforward).obj (HomotopyCategory.mk emptyObj) := by
    rw [mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom
    ((adjHo.homEquiv (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0))
      (HomotopyCategory.mk emptyObj)).symm (eqToHom h0))
  exact not_nonempty_edge_from_final_to_empty hFinImg e

private theorem const_app_zero' {A B : SSet.{1}} (b : B _⦋0⦌) (a : A _⦋0⦌) :
    (SSet.const b : A ⟶ B).app (op ⦋0⦌) a = b := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by ext i; fin_cases i; rfl
  rw [hid, op_id, B.map_id]
  rfl

private theorem isLTopMorphism_of_geometricMorphism {X Y : SSet.{1}}
    (φ : GeometricMorphism.{0, 1} X Y) :
    IsLTopMorphism.{0} φ.inverseImage := by
  let : X.Quasicategory := φ.sourceTopos.quasicategory
  let : Y.Quasicategory := φ.targetTopos.quasicategory
  refine ⟨preservesSmallColimits_of_isQuasicategoryLeftAdjoint φ.adjunction, ?_⟩
  intro K hK q hq
  exact (isLeftExact_iff_preservesFiniteLimits
    φ.targetTopos.exists_finiteLimitDiagram φ.inverseImage).1 φ.leftExact hK hq

/-! ### 1. Positive Witness: HTT §1.2.11 Subcategory Identity, Pullbacks, and Clause (1) -/

/-- `RTop.{0}` coincides identically with `homotopySubcategory RTopHInclusion.{0}`, both `RTop.{0}`
and `LTop.{0}` satisfy the HTT §1.2.11 nerve-pullback characterization, and concrete ∞-topoi
(`𝒮`, `𝒮 × 𝒮`, `Δ[0]`) lie in both subcategories. -/
theorem witness_subcategory_pullback_and_vertices :
    RTop.{0} = homotopySubcategory RTopHInclusion.{0} ∧
    RTopPullbackIso.{0}.hom ≫ pullback.fst _ _ = RTop.{0}.ι ∧
    LTopPullbackIso.{0}.hom ≫ pullback.fst _ _ = LTop.{0}.ι ∧
    catInfinity.vertexEquiv.symm spacesSQ ∈ RTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm spacesSQ ∈ LTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm pairToposSQ ∈ RTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm pairToposSQ ∈ LTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm pointToposSQ ∈ RTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm pointToposSQ ∈ LTop.{0}.obj (op ⦋0⦌) := by
  refine ⟨RTop_eq_homotopySubcategory.{0}, RTopPullbackIso_hom_fst.{0},
    LTopPullbackIso_hom_fst.{0}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_RTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_spaces.{0})
  · exact (mem_LTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_spaces.{0})
  · exact (mem_RTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_pairTopos)
  · exact (mem_LTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_pairTopos)
  · exact (mem_RTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_stdSimplex_zero)
  · exact (mem_LTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_stdSimplex_zero)

/-! ### 2. Positive Witness: Moving Geometric Morphisms, Clauses (2)–(3), and `Pr^L` / `Pr^R` -/

/-- On the distinct product geometric morphisms `prodGMFalse, prodGMTrue : 𝒮 ⟶ 𝒮 × 𝒮`, the
pushforwards belong to `RTop.{0}` (hence `prR.{0}` via `RTop_le_prR`), the inverse images belong
to `LTop.{0}` (hence `prL.{0}` via `LTop_le_prL`), and `IsRTopMorphism` is closed under
composition. -/
theorem witness_moving_morphisms_and_presentable_inclusions :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pairToposSQ).symm
        prodGMFalse.pushforward).val ∈ RTop.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pairToposSQ).symm
        prodGMTrue.pushforward).val ∈ RTop.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pairToposSQ).symm
        prodGMFalse.pushforward).val ∈ prR.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pairToposSQ spacesSQ).symm
        prodGMFalse.inverseImage).val ∈ LTop.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pairToposSQ spacesSQ).symm
        prodGMTrue.inverseImage).val ∈ LTop.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pairToposSQ spacesSQ).symm
        prodGMFalse.inverseImage).val ∈ prL.{0}.obj (op ⦋1⦌) ∧
    IsRTopMorphism.{0} (𝟙 spaces.{0} ≫ prodGMFalse.pushforward) := by
  have hRF : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pairToposSQ).symm
      prodGMFalse.pushforward).val ∈ RTop.{0}.obj (op ⦋1⦌) :=
    (mem_RTop_edgeEquiv_symm_iff (X := spacesSQ) (Y := pairToposSQ)
      isInfinityTopos_spaces.{0} isInfinityTopos_pairTopos
      prodGMFalse.pushforward).2
      ((isRTopMorphism_iff_exists_geometricMorphism isInfinityTopos_spaces.{0}
        isInfinityTopos_pairTopos _).2 ⟨prodGMFalse, rfl⟩)
  have hRT : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pairToposSQ).symm
      prodGMTrue.pushforward).val ∈ RTop.{0}.obj (op ⦋1⦌) :=
    (mem_RTop_edgeEquiv_symm_iff (X := spacesSQ) (Y := pairToposSQ)
      isInfinityTopos_spaces.{0} isInfinityTopos_pairTopos
      prodGMTrue.pushforward).2
      ((isRTopMorphism_iff_exists_geometricMorphism isInfinityTopos_spaces.{0}
        isInfinityTopos_pairTopos _).2 ⟨prodGMTrue, rfl⟩)
  have hLF : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pairToposSQ spacesSQ).symm
      prodGMFalse.inverseImage).val ∈ LTop.{0}.obj (op ⦋1⦌) :=
    (mem_LTop_edgeEquiv_symm_iff (X := pairToposSQ) (Y := spacesSQ)
      isInfinityTopos_pairTopos isInfinityTopos_spaces.{0}
      prodGMFalse.inverseImage).2 (isLTopMorphism_of_geometricMorphism prodGMFalse)
  have hLT : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pairToposSQ spacesSQ).symm
      prodGMTrue.inverseImage).val ∈ LTop.{0}.obj (op ⦋1⦌) :=
    (mem_LTop_edgeEquiv_symm_iff (X := pairToposSQ) (Y := spacesSQ)
      isInfinityTopos_pairTopos isInfinityTopos_spaces.{0}
      prodGMTrue.inverseImage).2 (isLTopMorphism_of_geometricMorphism prodGMTrue)
  let : spaces.{0}.Quasicategory := isInfinityTopos_spaces.{0}.quasicategory
  exact ⟨hRF, hRT, RTop_le_prR.{0} (op ⦋1⦌) hRF, hLF, hLT, LTop_le_prL.{0} (op ⦋1⦌) hLF,
    (isRTopMorphism_id spaces.{0}).comp
      ((isRTopMorphism_iff_exists_geometricMorphism isInfinityTopos_spaces.{0}
        isInfinityTopos_pairTopos _).2 ⟨prodGMFalse, rfl⟩)⟩

/-! ### 3. Positive Witness: Repleteness & Canonical Antiequivalence `LTop ≃ RTopᵒᵖ` -/

/-- Repleteness of `RTop.{0}` and `LTop.{0}` on homotopy-category isomorphisms, together with the
canonical antiequivalence `LTop.{0} ≃ (RTop.{0}).op` acting on `prodGMFalse`. -/
theorem witness_repleteness_and_antiequivalence :
    let eId : (largeCatInfinity.{0}) _⦋1⦌ :=
      SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pairToposSQ pairToposSQ).symm (𝟙 pairTopos)).val
    eId ∈ RTop.{0}.obj (op ⦋1⦌) ∧
    eId ∈ LTop.{0}.obj (op ⦋1⦌) ∧
    SimplicialMap.IsCategoricalEquivalence (lTopToRTopOp.{0} :
      (LTop.{0} : SSet.{2}) ⟶ (RTop.{0} : SSet.{2}).op) ∧
    SimplicialMap.IsCategoricalEquivalence (rTopOpToLTop.{0} :
      (RTop.{0} : SSet.{2}).op ⟶ (LTop.{0} : SSet.{2})) ∧
    AreHomotopic (prodGMFalse.lTopEdge ≫ lTopToRTopOp.{0}) (opEdgeMap prodGMFalse.rTopEdge) := by
  intro eId
  have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' eId)) :=
    (isIso_homMk_catInfinity_iff_categoricalEquivalences
      (C := pairToposSQ) (D := pairToposSQ) (𝟙 pairTopos)).2
      (SSet.categoricalEquivalences.of_isIso (𝟙 pairTopos))
  have hSrc : (largeCatInfinity.{0}).δ (1 : Fin 2) eId = catInfinity.vertexEquiv.symm pairToposSQ := by
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h1 := ((catInfinity.edgeEquiv.{1} pairToposSQ pairToposSQ).symm (𝟙 pairTopos)).property.1
    rwa [← SSet.yonedaEquiv_naturality] at h1
  have hSrcR : (largeCatInfinity.{0}).δ (1 : Fin 2) eId ∈ RTop.{0}.obj (op ⦋0⦌) := by
    rw [hSrc]
    exact (mem_RTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_pairTopos)
  have hSrcL : (largeCatInfinity.{0}).δ (1 : Fin 2) eId ∈ LTop.{0}.obj (op ⦋0⦌) := by
    rw [hSrc]
    exact (mem_LTop_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]; exact isInfinityTopos_pairTopos)
  obtain ⟨hCat1, hCat2, -, -⟩ := canonicalAntiequivalence_LTop_RTop.{0}
  exact ⟨mem_RTop_of_isIso_source eId hIso hSrcR, mem_LTop_of_isIso_source eId hIso hSrcL,
    hCat1, hCat2, lTopToRTopOp_geometricMorphism_edge prodGMFalse⟩

/-! ### 4. Negative Control: Empty Quasicategory Rejected by Both `RTop` and `LTop` -/

/-- The empty simplicial set `emptySSet : SSet.{1}` is a quasicategory, yet it is NOT an ∞-topos
(it has no vertices, whereas every ∞-topos admits small colimits and in particular an initial
object). Consequently, its vertex in `largeCatInfinity.{0}` lies in neither `RTop.{0}` nor
`LTop.{0}`. -/
theorem negative_empty_not_in_RTop_or_LTop :
    ¬ IsInfinityTopos.{0, 1} emptySSet ∧
    catInfinity.vertexEquiv.symm emptySQ ∉ RTop.{0}.obj (op ⦋0⦌) ∧
    catInfinity.vertexEquiv.symm emptySQ ∉ LTop.{0}.obj (op ⦋0⦌) := by
  have hNotTopos : ¬ IsInfinityTopos.{0, 1} emptySSet := by
    intro hTop
    obtain ⟨q⟩ := hTop.nonempty_geometricMorphism_to_spaces
    exact False.elim (q.inverseImage.app (op ⦋0⦌) pointObj).2
  refine ⟨hNotTopos, ?_, ?_⟩
  · intro hMem
    exact hNotTopos (by simpa only [Equiv.apply_symm_apply] using (mem_RTop_vertex_iff _).1 hMem)
  · intro hMem
    exact hNotTopos (by simpa only [Equiv.apply_symm_apply] using (mem_LTop_vertex_iff _).1 hMem)

/-! ### 5. Negative Controls: Bidirectional Separation of `LTop` and `RTop` on `q : Δ[0] ⟶ 𝒮` -/

/-- For a canonical geometric morphism `q : Δ[0] ⟶ spaces.{0}` (HTT Proposition 6.3.4.1):
- `q.inverseImage : spaces.{0} ⟶ Δ[0]` belongs to `LTop.{0}` yet does NOT belong to `RTop.{0}`;
- `q.pushforward : Δ[0] ⟶ spaces.{0}` belongs to `RTop.{0}` yet does NOT belong to `LTop.{0}`. -/
theorem negative_separation_LTop_and_RTop :
    ∃ q : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0},
      SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pointToposSQ).symm
        q.inverseImage).val ∈ LTop.{0}.obj (op ⦋1⦌) ∧
      SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pointToposSQ).symm
        q.inverseImage).val ∉ RTop.{0}.obj (op ⦋1⦌) ∧
      SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pointToposSQ spacesSQ).symm
        q.pushforward).val ∈ RTop.{0}.obj (op ⦋1⦌) ∧
      SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pointToposSQ spacesSQ).symm
        q.pushforward).val ∉ LTop.{0}.obj (op ⦋1⦌) := by
  obtain ⟨q⟩ := isInfinityTopos_stdSimplex_zero.nonempty_geometricMorphism_to_spaces
  have hInvL : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pointToposSQ).symm
      q.inverseImage).val ∈ LTop.{0}.obj (op ⦋1⦌) :=
    (mem_LTop_edgeEquiv_symm_iff (X := spacesSQ) (Y := pointToposSQ)
      isInfinityTopos_spaces.{0} isInfinityTopos_stdSimplex_zero
      q.inverseImage).2 (isLTopMorphism_of_geometricMorphism q)
  have hInvNotR : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ pointToposSQ).symm
      q.inverseImage).val ∉ RTop.{0}.obj (op ⦋1⦌) := by
    intro hMem
    have hR := (mem_RTop_edgeEquiv_symm_iff (X := spacesSQ) (Y := pointToposSQ)
      isInfinityTopos_spaces.{0} isInfinityTopos_stdSimplex_zero q.inverseImage).1 hMem
    obtain ⟨φ, -⟩ := (isRTopMorphism_iff_exists_geometricMorphism isInfinityTopos_spaces.{0}
      isInfinityTopos_stdSimplex_zero q.inverseImage).1 hR
    exact not_geometricMorphism_spaces_to_point φ
  have hPushR : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pointToposSQ spacesSQ).symm
      q.pushforward).val ∈ RTop.{0}.obj (op ⦋1⦌) :=
    (mem_RTop_edgeEquiv_symm_iff (X := pointToposSQ) (Y := spacesSQ)
      isInfinityTopos_stdSimplex_zero isInfinityTopos_spaces.{0}
      q.pushforward).2
      ((isRTopMorphism_iff_exists_geometricMorphism isInfinityTopos_stdSimplex_zero
        isInfinityTopos_spaces.{0} q.pushforward).2 ⟨q, rfl⟩)
  have hPushNotL : SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} pointToposSQ spacesSQ).symm
      q.pushforward).val ∉ LTop.{0}.obj (op ⦋1⦌) := by
    intro hMem
    have hCol : PresheafAmbient.PreservesSmallColimits.{0, 1} q.pushforward :=
      ((mem_LTop_edgeEquiv_symm_iff (X := pointToposSQ) (Y := spacesSQ)
        isInfinityTopos_stdSimplex_zero isInfinityTopos_spaces.{0} q.pushforward).1 hMem).1
    let : (Δ[0] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 0
    have hFin0 : IsFinal (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) :=
      fun n _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from Δ[n + 1], stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hFinImg : IsFinal spaces.{0}
        (q.pushforward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
      (q.adjunction.isLeftExact_right isInfinityTopos_stdSimplex_zero.admitsFiniteColimits_op).isFinal_image
        hFin0
    have hSmall : FunctorToTypes.Small.{0} emptySSet := by
      intro d
      refine ⟨PEmpty.{1}, ⟨{
        toFun := fun x ↦ False.elim x.2
        invFun := fun x ↦ PEmpty.elim x
        left_inv := fun x ↦ False.elim x.2
        right_inv := fun x ↦ PEmpty.elim x }⟩⟩
    let eInit : Limits.IsInitial emptySSet :=
      Limits.IsInitial.ofUniqueHom
        (fun _ ↦ { app := fun _ ↦ ↾fun x ↦ False.elim x.2
                   naturality := fun _ _ _ ↦ by ext x; exact False.elim x.2 })
        (fun _ _ ↦ by ext _ x; exact False.elim x.2)
    let c₀ := (simplicialJoinLeftUnitIso eInit (Δ[0] : SSet.{1})).inv ≫
        SSet.const (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{1}) _⦋0⦌)
    have hTip : simplicialJoinInr emptySSet Δ[0] ≫ c₀ =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      dsimp only [c₀]
      rw [← simplicialJoinLeftUnitIso_hom eInit, Iso.hom_inv_id_assoc]
    have hInit0 : IsInitial (Δ[0] : SSet.{1}) (stdSimplex.obj₀Equiv.symm 0) :=
      fun n _ _ ↦ ⟨stdSimplex.isTerminalObj₀.from Δ[n + 1] ≫ (stdSimplex.opIso.{1} ⦋0⦌).inv,
        (cancel_mono (stdSimplex.opIso.{1} ⦋0⦌).hom).1 (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    have hc₀ : IsColimitDiagram c₀ := by
      apply (isColimitDiagram_iff_isInitial_of_isInitial eInit _).2
      rw [hTip, SSet.yonedaEquiv_const]
      exact hInit0
    have hInit : IsInitial spaces.{0}
        (q.pushforward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
      have h := (isColimitDiagram_iff_isInitial_of_isInitial eInit (c₀ ≫ q.pushforward)).1
        (hCol c₀ hc₀)
      rwa [← Category.assoc, hTip, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    obtain ⟨e, h₁, h₀⟩ := hInit.exists_hom emptyObj
    exact not_nonempty_edge_from_final_to_empty hFinImg (SSet.Edge.mk e h₁ h₀)
  exact ⟨q, hInvL, hInvNotR, hPushR, hPushNotL⟩

/-! ### 6. Negative Control: Constant Functor `const ∅ : 𝒮 ⟶ 𝒮` Rejected by Both `RTop` and `LTop` -/

/-- The constant functor `SSet.const emptyObj : spaces.{0} ⟶ spaces.{0}` does not preserve the
final object `pointObj`, so it is neither left exact (`∉ LTop.{0}`) nor a right adjoint
(`∉ RTop.{0}`). -/
theorem negative_const_empty_not_in_RTop_or_LTop :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ spacesSQ).symm
        (SSet.const emptyObj : spaces.{0} ⟶ spaces.{0})).val ∉ LTop.{0}.obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv ((catInfinity.edgeEquiv.{1} spacesSQ spacesSQ).symm
        (SSet.const emptyObj : spaces.{0} ⟶ spaces.{0})).val ∉ RTop.{0}.obj (op ⦋1⦌) := by
  have hNotLex : ¬ IsLeftExact (SSet.const emptyObj : spaces.{0} ⟶ spaces.{0}) := by
    intro hLex
    have hFin : IsFinal spaces.{0}
        ((SSet.const emptyObj : spaces.{0} ⟶ spaces.{0}).app (op ⦋0⦌) pointObj) :=
      hLex.isFinal_image isFinal_onePointSpace.{0}
    rw [const_app_zero'] at hFin
    exact not_isFinal_emptyObj hFin
  refine ⟨?_, ?_⟩
  · intro hMem
    have hFinLim := ((mem_LTop_edgeEquiv_symm_iff (X := spacesSQ) (Y := spacesSQ)
      isInfinityTopos_spaces.{0} isInfinityTopos_spaces.{0} (SSet.const emptyObj)).1 hMem).2
    exact hNotLex ((isLeftExact_iff_preservesFiniteLimits
      isInfinityTopos_spaces.{0}.exists_finiteLimitDiagram _).2 fun K _ c hc ↦ hFinLim K c hc)
  · intro hMem
    obtain ⟨fL, hadj, -⟩ := (mem_RTop_edgeEquiv_symm_iff (X := spacesSQ) (Y := spacesSQ)
      isInfinityTopos_spaces.{0} isInfinityTopos_spaces.{0} (SSet.const emptyObj)).1 hMem
    exact hNotLex (IsQuasicategoryLeftAdjoint.isLeftExact_right hadj
      isInfinityTopos_spaces.{0}.admitsFiniteColimits_op)

end

end HigherToposTheoryExamples.RTopSubcategory
