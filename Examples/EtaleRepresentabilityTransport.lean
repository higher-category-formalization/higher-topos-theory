module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.StrongInitiality
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.ClassifiedRightExactness
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter6.EtaleBaseChangeComparison
import HigherToposTheory.Chapter6.EtaleProductProjections
import HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import HigherToposTheory.Chapter6.FiberwiseEquivalences
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LargeSheafTopoi
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions

/-!
# Positive moving witness and non-invertible degenerate-topos control (`EtaleRepresentabilityTransport`)

This example file uses narrow imports only (never `import HigherToposTheory`) and exercises the
mounted `EtaleRepresentabilityTransport` API (toward HTT Lemma `6.3.5.25`) at a symbolic universe
`u`:

1. **Positive moving witness (`sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces`)**:
   On the identity morphism `constFinalLTopEdge : constFinalLTopSheaf ⟶ constFinalLTopSheaf` in
   `lTopSheaves.{u}` and the non-identity slice geometric morphism
   `sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces`, we invoke:
   - `HasEssentiallySmallFibersOnLTop` and `hasEssentiallySmallFibersOnLTop_iff_cardinalSmall`,
   - `terminalLargeSheaf` and `isFinal_terminalLargeSheaf`,
   - `exists_fiberPullbackSquare`, `isEssentiallySmallSpace_fiberSheaf_eval`,
     `exists_representingObject_of_fiberPullbackSquare`, and `exists_section_of_component`,
   - `isSquareWithSides_inducedLTopSquare`, `exists_transportedPullbackSquare`,
     `nonempty_iso_transportedRepresenting`, `exists_comparison_of_commonCospan`,
     `isIso_of_coherentPullbackComparison`, and `exists_objectwiseFiberIso_rightMappingSpace`,
   - `nonempty_corepresentableBy_smallToLargeSheaves`,
     `nonempty_corepresentableBy_of_iso_smallToLargeSheaves`,
     `exists_transportedGenerator_corepresentable_and_tautological`, and
     `directImageComparison_evalLargeSheaf_edge`.
2. **Non-invertible degenerate-topos universal sheaf morphism and moving-sections control**
   (adapted from the control described by **u9lyfish** on Hub `#3650`:
   https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8131242486):
   We construct the locus of degenerate ∞-topoi `degenerateLocusSheaf : lTopSheaves.{u} _⦋0⦌` and
   its canonical morphism `degenerateToTerminalEdge : Deg ⟶ 1` into `constFinalLTopSheaf`, and
   prove:
   - `isLTopSheaf_degenerateLocus`: `Deg` is a genuine sheaf in `lTopSheaves.{u}`,
   - `nonempty_iso_degenerateRestriction_initial`: for every ∞-topos `X`, `Deg_X` is represented by
     the initial object of `X`,
   - `hasEssentiallySmallFibersOnLTop_degenerateToTerminal`: `Deg ⟶ 1` has essentially `u`-small
     homotopy fibers at every ∞-topos in `LTop.{u}`,
   - `isUniversalLTopSheafMorphism_degenerateToTerminal`: `Deg ⟶ 1` is universal
     (`IsUniversalLTopSheafMorphism`),
   - `not_isEquivalenceEdge_degenerateToTerminal`: `Deg ⟶ 1` is **non-invertible** (evaluating to
     the empty space at `spaces.{u}` and to the one-point space at the empty slice `spaces_{/∅}`),
   - `example_degenerate_moving_sections_transport`: runs `exists_fiberPullbackSquare`,
     `exists_representingObject_of_fiberPullbackSquare`, `exists_transportedPullbackSquare`,
     `exists_objectwiseFiberIso_rightMappingSpace`, and
     `exists_transportedGenerator_corepresentable_and_tautological` on this non-invertible
     universal morphism along the moving geometric morphism `emptySliceToSpaces : spaces_{/∅} ⟶ spaces`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.SliceClassification
  (IsCartesianHom isCartesianHom_homMk_iff isCartesianHom_of_isIso homEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.EtaleRepresentabilityTransport

universe u v

noncomputable section

/-! ### Part 1: Positive moving witness on `sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces` -/

/-- The constant functor `LTop.{u} ⟶ spaces.{u + 1}` at the terminal space `onePointSpace`. -/
def constFinalLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan onePointSpace.{u + 1})

theorem isLTopSheaf_constFinal : IsLTopSheaf.{u} constFinalLTopFunctor.{u} := by
  intro i K _ q hq
  dsimp only [restrictToTopos]
  have hcomp : etaleSliceFamily.{u} i ≫ constFinalLTopFunctor.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u + 1}) :=
    SSet.comp_const _ _
  rw [hcomp]
  exact preservesSmallLimits_const_of_isFinal.{u, u + 2}
    (isFinal_onePointSpace.{u + 1}) q hq

/-- The terminal sheaf in `lTopSheaves.{u}`. -/
def constFinalLTopSheaf : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} constFinalLTopFunctor.{u},
    (mem_lTopSheaves_obj_zero.{u} _).2 (by
      rw [Equiv.symm_apply_apply]
      exact isLTopSheaf_constFinal.{u})⟩

/-- The identity morphism `1 ⟶ 1` in `lTopSheaves.{u}`. -/
def constFinalLTopEdge : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
  SSet.const constFinalLTopSheaf.{u}

/-- The non-trivial slice ∞-topos `spaces_{/Bool}` over `spaces.{u}`. -/
def spacesOverBool : SSet.{u + 1} :=
  fixedTargetArrowFiber (SSet.const (spaces.ofKan (discreteKan (ULift.{u} Bool))))

theorem isInfinityTopos_spacesOverBool : IsInfinityTopos.{u, u + 1} spacesOverBool.{u} :=
  isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u}
    (spaces.ofKan (discreteKan (ULift.{u} Bool)))

/-- A non-identity geometric morphism `spaces_{/Bool} ⟶ spaces.{u}`. -/
def sliceToSpacesGeometricMorphism :
    GeometricMorphism.{u, u + 1} spacesOverBool.{u} spaces.{u} :=
  (isInfinityTopos_spacesOverBool.{u}.nonempty_geometricMorphism_to_spaces).some

private theorem isEssentiallySmallSpace_onePoint :
    IsEssentiallySmallSpace.{u} onePointSpace.{u + 1}.obj :=
  ⟨onePointSpace.{u + 1}.obj, fun _ ↦ ⟨PUnit.{u + 1}, ⟨Equiv.punitEquivPUnit⟩⟩,
    onePointSpace.{u + 1}.property, 𝟙 _, simplicialGeometricWeakEquivalences.of_isIso _⟩

private theorem isEssentiallySmallSpace_empty :
    IsEssentiallySmallSpace.{u} presheaves.emptySpace.{u + 1}.obj :=
  ⟨presheaves.emptySpace.{u + 1}.obj,
    fun _ ↦ ⟨PEmpty.{u + 1}, ⟨Equiv.equivPEmpty (α := PEmpty.{u + 2})⟩⟩,
    presheaves.emptySpace.{u + 1}.property, 𝟙 _, simplicialGeometricWeakEquivalences.of_isIso _⟩

private theorem eval_constFinalLTopSheaf (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
      constFinalLTopSheaf.{u} = spaces.ofKan onePointSpace.{u + 1} := by
  change (evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
    (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
      constFinalLTopFunctor.{u}) = _
  rw [evalAtVertex_functionSpaceVertexEquiv]
  rfl

private theorem isEssentiallySmallSpace_of_eval_constFinal (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv
        ((lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
          constFinalLTopSheaf.{u})).obj := by
  rw [eval_constFinalLTopSheaf, spaces.vertexEquiv_ofKan]
  exact isEssentiallySmallSpace_onePoint.{u}

/-- The identity morphism on `constFinalLTopSheaf` has essentially `u`-small homotopy fibers on
`LTop.{u}`. -/
theorem hasEssentiallySmallFibersOnLTop_constFinal :
    HasEssentiallySmallFibersOnLTop.{u} constFinalLTopEdge.{u} := by
  intro Z b
  have hSrc : edgeSrc constFinalLTopEdge.{u} = constFinalLTopSheaf.{u} := by
    dsimp only [edgeSrc, constFinalLTopEdge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  have hTgt : edgeTgt constFinalLTopEdge.{u} = constFinalLTopSheaf.{u} := by
    dsimp only [edgeTgt, constFinalLTopEdge]
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const]
  exact hasEssentiallySmallFiberAt_spacesHom (lTopEdgeAt.{u} constFinalLTopEdge.{u} Z)
    (hSrc ▸ isEssentiallySmallSpace_of_eval_constFinal Z)
    (hTgt ▸ isEssentiallySmallSpace_of_eval_constFinal Z) b

/-- **Positive moving witness.** Runs the full `EtaleRepresentabilityTransport` pipeline on
`constFinalLTopEdge` along the non-identity slice geometric morphism
`sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces` at symbolic universe `u`:
local representability, pullback-pasting transport, common-cospan comparison, coherent comparison,
objectwise right-mapping-space fiber equivalence, and the tautological generator test + `direct_at`. -/
theorem example_positive_moving_transport :
    let f := sliceToSpacesGeometricMorphism.{u}
    let α := constFinalLTopEdge.{u}
    let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
    let : spacesOverBool.{u}.Quasicategory := isInfinityTopos_spacesOverBool.{u}.quasicategory
    let L := (largeGeometricMorphism.{u} f).inverseImage
    HasEssentiallySmallFibersOnLTop.{u} α ∧
    (∀ Z, HasEssentiallyCardinalSmallFibers Cardinal.univ.{u, u + 1} (lTopEdgeAt.{u} α Z)) ∧
    IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) (terminalLargeSheaf.{u} spaces.{u}) ∧
    ∃ (W : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌)
      (U : spaces.{u} _⦋0⦌)
      (sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} spacesOverBool.{u} : SSet.{u + 2}))
      (topComp : (largeSheaves.{u} spacesOverBool.{u} : SSet.{u + 2}).Edge (L.app (op ⦋0⦌) W)
        ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeSrc α)))
      (botComp : (largeSheaves.{u} spacesOverBool.{u} : SSet.{u + 2}).Edge
        (L.app (op ⦋0⦌) (terminalLargeSheaf.{u} spaces.{u}))
        ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌) (edgeTgt α))),
      IsPullbackSquare sq ∧
      topComp.src_eq = topComp.src_eq ∧
      botComp.src_eq = botComp.src_eq ∧
      Nonempty (SSet.HomotopyCategory.mk W ≅
        SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} spaces.{u} U)) ∧
      Nonempty (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ≅
        SSet.HomotopyCategory.mk
          (smallToLargeSheavesObj.{u} spacesOverBool.{u} (f.inverseImage.app (op ⦋0⦌) U))) ∧
      (∀ V : spacesOverBool.{u} _⦋0⦌,
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) U)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) U)
        IsPullbackSquare (sq ≫ evalLargeSheaf.{u} spacesOverBool.{u} V) ∧
        Nonempty (SSet.HomotopyCategory.mk
            ((evalLargeSheaf.{u} spacesOverBool.{u} V).app (op ⦋0⦌) (L.app (op ⦋0⦌) W)) ≅
          SSet.HomotopyCategory.mk
            (spaces.ofKan (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) U)))))) ∧
      ∃ r : (evalLargeSheafπ₀.{u} spacesOverBool.{u} (f.inverseImage.app (op ⦋0⦌) U)).obj
          (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W)),
        (∀ B, Function.Bijective
          (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B ↦
            (evalLargeSheafπ₀.{u} spacesOverBool.{u} (f.inverseImage.app (op ⦋0⦌) U)).map k r)) ∧
        ((homEdge (lTopDirectImageComparison.{u} f) constFinalLTopSheaf.{u}).map
            (evalLargeSheaf.{u} spaces.{u} U)).edge =
          ((homEdge (etaleSliceComparison.{u} f) (etaleSliceVertex U)).map
            ((SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
              constFinalLTopSheaf.{u}.val)).edge := by
  let f := sliceToSpacesGeometricMorphism.{u}
  let α := constFinalLTopEdge.{u}
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  let : spacesOverBool.{u}.Quasicategory := isInfinityTopos_spacesOverBool.{u}.quasicategory
  have hSmall : HasEssentiallySmallFibersOnLTop.{u} α := hasEssentiallySmallFibersOnLTop_constFinal.{u}
  have hCard := (hasEssentiallySmallFibersOnLTop_iff_cardinalSmall.{u} α).1 hSmall
  have hUniv : IsUniversalLTopSheafMorphism.{u} α :=
    isUniversalLTopSheafMorphism_const constFinalLTopSheaf.{u}
  have htFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      (terminalLargeSheaf.{u} spaces.{u}) :=
    isFinal_terminalLargeSheaf.{u} spaces.{u}
  -- Exercise `exists_section_of_component` cleanly on `constFinalLTopSheaf` at `onePointSpace`:
  have hSecComp := exists_section_of_component isInfinityTopos_spaces.{u}
    isFinal_onePointSpace.{u} ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α))
  have hGFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α)) := by
    have hTgt : edgeTgt α = constFinalLTopSheaf.{u} := by
      dsimp only [edgeTgt, α, constFinalLTopEdge]
      rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.yonedaEquiv_const]
    rw [hTgt]
    let K : SSet.{u + 2} := (⊥ : (Δ[0] : SSet.{u + 2}).Subcomplex)
    have hKInit : Limits.IsInitial K := SSet.Subcomplex.isInitialBot
    let q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) :=
      SSet.const ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) constFinalLTopSheaf.{u})
    have hlim : IsLimitDiagram q := by
      apply isLimitDiagram_largeSheaves_of_evaluation
      intro x
      apply (isLimitDiagram_iff_isFinal_of_isInitial hKInit _).2
      have hq' : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q =
          SSet.const ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) constFinalLTopSheaf.{u}) :=
        SSet.comp_const _ _
      rw [← Category.assoc, hq', SSet.const_comp, SSet.yonedaEquiv_const]
      have hx : x = printedYonedaEvaluationVertex (SSet.opObjEquiv x.down) := by
        apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv x.down).symm
      rw [hx]
      change IsFinal spaces.{u + 1}
        ((lTopSheafRestriction.{u} f.targetTopos ≫
          evalLargeSheaf.{u} spaces.{u} (SSet.opObjEquiv x.down)).app (op ⦋0⦌)
          constFinalLTopSheaf.{u})
      rw [lTopSheafRestriction_comp_evalLargeSheaf, eval_constFinalLTopSheaf]
      exact isFinal_onePointSpace.{u + 1}
    have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hKInit q).1 hlim
    have hq' : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q =
        SSet.const ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) constFinalLTopSheaf.{u}) :=
      SSet.comp_const _ _
    rw [hq', SSet.yonedaEquiv_const] at hfin
    exact hfin
  obtain ⟨_, _⟩ := hSecComp.2
  obtain ⟨ηe, hη1, hη0⟩ := hGFin.exists_hom (terminalLargeSheaf.{u} spaces.{u})
  let η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge (terminalLargeSheaf.{u} spaces.{u})
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α)) :=
    SSet.Edge.mk ηe hη1 hη0
  obtain ⟨W, s, p, v, hs, hsq⟩ := exists_fiberPullbackSquare α f.targetTopos η
  obtain ⟨U, ⟨eW⟩⟩ := exists_representingObject_of_fiberPullbackSquare hSmall f.targetTopos htFin hs hsq
  obtain ⟨sq, topComp, botComp, hsqPb, hsqSides, hLtFin, hTop, hBot⟩ :=
    exists_transportedPullbackSquare hUniv f htFin hs hsq
  -- Also exercise `exists_comparison_of_commonCospan` and `isIso_of_coherentPullbackComparison`:
  obtain ⟨eSelf, heSelfIso, -, -⟩ := exists_comparison_of_commonCospan hsqPb hsqPb hsqSides hsqSides
  have hCoherent : ∀ {v₁ w₁ : ((ihom (Δ[1] : SSet.{u + 2})).obj
      (largeSheaves.{u} spacesOverBool.{u} : SSet.{u + 2})) _⦋0⦌}
      (F₁ : SSet.HomotopyCategory.mk v₁ ⟶ SSet.HomotopyCategory.mk w₁),
      IsCartesianHom (arrowEndpoint _ 1) F₁ →
      IsIso (𝟙 (SSet.HomotopyCategory.mk v₁)) := fun F₁ hF₁ ↦
    (isIso_of_coherentPullbackComparison (D := 𝟙 _) (E := 𝟙 _) hF₁ hF₁
      (by simp only [Category.id_comp, Category.comp_id]) inferInstance
      (by rw [CategoryTheory.Functor.map_id]; infer_instance)).1
  obtain ⟨Y_W⟩ := nonempty_corepresentableBy_of_iso_smallToLargeSheaves eW
  let q : (evalLargeSheafπ₀.{u} spaces.{u} U).obj (SSet.HomotopyCategory.mk W) := Y_W.homEquiv (𝟙 _)
  have hq : ∀ B : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌,
      Function.Bijective
        (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦
          (evalLargeSheafπ₀.{u} spaces.{u} U).map h q) := by
    intro B
    have hfun : (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦
        (evalLargeSheafπ₀.{u} spaces.{u} U).map h q) = Y_W.homEquiv := by
      funext h
      dsimp only [q]
      rw [← Y_W.homEquiv_comp, Category.id_comp]
    rw [hfun]
    exact Y_W.homEquiv.bijective
  obtain ⟨r, hCorep, -, -⟩ :=
    exists_transportedGenerator_corepresentable_and_tautological f q hq
  refine ⟨hSmall, hCard, htFin, W, U, sq, topComp, botComp, hsqPb, rfl, rfl, ⟨eW⟩,
    nonempty_iso_transportedRepresenting f eW, fun V ↦ ?_, r, hCorep,
    directImageComparison_evalLargeSheaf_edge f constFinalLTopSheaf.{u} U⟩
  have hObjV := exists_objectwiseFiberIso_rightMappingSpace f eW hsqPb hLtFin V
  exact ⟨hObjV.1, hObjV.2.2⟩

/-! ### Part 2: Non-invertible degenerate-topos universal sheaf morphism and moving-sections control -/

/-- A vertex `Z ∈ LTop.{u}` is *degenerate* if its underlying ∞-topos admits an object that is
both initial and final. -/
def IsDegenerateLTopVertex (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : Prop :=
  ∃ x : (catInfinity.vertexEquiv Z.val).1 _⦋0⦌,
    IsInitial (catInfinity.vertexEquiv Z.val).1 x ∧ IsFinal (catInfinity.vertexEquiv Z.val).1 x

private theorem isInitial_of_preservesEmptyColimit {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D}
    (hF : ∀ (K : SSet.{v}) [FunctorToTypes.Small.{u} K] (q : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ C),
      IsColimitDiagram q → IsColimitDiagram (q ≫ F))
    {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsInitial D (F.app (op ⦋0⦌) x) := by
  let K : SSet.{v} := (⊥ : (Δ[0] : SSet.{v}).Subcomplex)
  have : FunctorToTypes.Small.{u} K := fun d ↦ by
    have : IsEmpty (K.obj d) := ⟨fun a ↦ a.2⟩
    exact ⟨PEmpty.{u + 1}, ⟨Equiv.equivPEmpty _⟩⟩
  have hKOpInit : Limits.IsInitial K.op := by
    refine Limits.IsInitial.ofUniqueHom (fun Y ↦
      { app := fun d ↦ ↾fun a ↦ (a.2).elim
        naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro a; exact (a.2).elim }) ?_
    intro Y m
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; exact (a.2).elim
  let q : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  have hcolim : IsColimitDiagram q := by
    refine (isColimitDiagram_iff_isLimitDiagram_opposite q).2 ?_
    refine (isLimitDiagram_iff_isFinal_of_isInitial hKOpInit _).2 ?_
    have hpt : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫
        oppositeCoconeDiagram q) = SSet.opObjEquiv.symm x := by
      have : simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫ oppositeCoconeDiagram q =
          SSet.const (SSet.opObjEquiv.symm x) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      rw [this, SSet.yonedaEquiv_const]
    rw [hpt]
    exact (isInitial_iff_isFinal_op x).1 hx
  have hcolimF : IsColimitDiagram (q ≫ F) := hF K q hcolim
  have hlimF : IsLimitDiagram (oppositeCoconeDiagram (q ≫ F)) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite (q ≫ F)).1 hcolimF
  have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hKOpInit _).1 hlimF
  have hpt : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫
      oppositeCoconeDiagram (q ≫ F)) = SSet.opObjEquiv.symm (F.app (op ⦋0⦌) x) := by
    have : simplicialJoinInl (Δ[0] : SSet.{v}) K.op ≫ oppositeCoconeDiagram (q ≫ F) =
        SSet.const (SSet.opObjEquiv.symm (F.app (op ⦋0⦌) x)) := by
      dsimp only [q]; rw [SSet.const_comp]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [this, SSet.yonedaEquiv_const]
  rw [hpt] at hfin
  exact (isInitial_iff_isFinal_op _).2 hfin

private theorem exists_isInitial_topos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    let : X.Quasicategory := hX.quasicategory
    ∃ o : X _⦋0⦌, IsInitial X o := by
  let : X.Quasicategory := hX.quasicategory
  let K : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  have : FunctorToTypes.Small.{u} K := fun d ↦ by
    have : IsEmpty (K.obj d) := ⟨fun a ↦ a.2⟩
    exact ⟨PEmpty.{u + 1}, ⟨Equiv.equivPEmpty _⟩⟩
  have hKOpInit : Limits.IsInitial K.op := by
    refine Limits.IsInitial.ofUniqueHom (fun Y ↦
      { app := fun d ↦ ↾fun a ↦ (a.2).elim
        naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro a; exact (a.2).elim }) ?_
    intro Y m
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; exact (a.2).elim
  let p : K ⟶ X := SSet.Subcomplex.isInitialBot.to X
  obtain ⟨q, -, hq⟩ := hX.admitsSmallColimits p
  have hlim : IsLimitDiagram (oppositeCoconeDiagram q) :=
    (isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq
  have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hKOpInit _).1 hlim
  let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫ oppositeCoconeDiagram q)
  refine ⟨SSet.opObjEquiv a, ?_⟩
  rw [isInitial_iff_isFinal_op, Equiv.symm_apply_apply]
  exact hfin

/-- Degeneracy is upward-closed along every morphism in `LTop.{u}`: an inverse-image functor
preserves both initial objects (`u`-small colimits) and final objects (finite limits). -/
theorem isDegenerateLTopVertex_of_edge {Z₁ Z₂ : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e : (LTop.{u} : SSet.{u + 2}).Edge Z₁ Z₂) (h₁ : IsDegenerateLTopVertex.{u} Z₁) :
    IsDegenerateLTopVertex.{u} Z₂ := by
  have heMem : e.edge.val ∈ LTop.{u}.obj (op ⦋1⦌) := e.edge.property
  obtain ⟨hTop₁, hTop₂, hLTop⟩ := (mem_LTop_edge_iff e.edge.val).1 heMem
  let g := catInfinityOneSimplexFunctor e.edge.val
  have hsrc : (largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.val = Z₁.val :=
    congrArg Subtype.val e.src_eq
  have htgt : (largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.val = Z₂.val :=
    congrArg Subtype.val e.tgt_eq
  have h1' : ∃ x : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.val)).1 _⦋0⦌,
      IsInitial _ x ∧ IsFinal _ x := hsrc ▸ h₁
  obtain ⟨x, hxInit, hxFin⟩ := h1'
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) e.edge.val)).1.Quasicategory :=
    hTop₁.quasicategory
  let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.val)).1.Quasicategory :=
    hTop₂.quasicategory
  have hLex : IsLeftExact g :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hTop₁.admitsFiniteColimits_op g).2 hLTop.2
  have h2' : ∃ y : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) e.edge.val)).1 _⦋0⦌,
      IsInitial _ y ∧ IsFinal _ y :=
    ⟨g.app (op ⦋0⦌) x,
      isInitial_of_preservesEmptyColimit.{u, u + 1} (fun _ _ q hq ↦ hLTop.1 q hq) hxInit,
      hLex.isFinal_image hxFin⟩
  rw [IsDegenerateLTopVertex, ← htgt]
  exact h2'

/-- Simplicial flag `LTop.{u} ⟶ Δ[1]` sending degenerate ∞-topoi to `1` and non-degenerate
∞-topoi to `0`. -/
def degenerateFlag : (LTop.{u} : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) where
  app d := ↾fun σ ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun i ↦
      haveI := Classical.dec (IsDegenerateLTopVertex.{u}
        ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ d.unop i).op σ))
      if IsDegenerateLTopVertex.{u}
          ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
        then (1 : Fin 2) else (0 : Fin 2),
     by
      intro i j hij
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exfalso
        apply hj
        let f : (⦋1⦌ : SimplexCategory) ⟶ d.unop :=
          SimplexCategory.Hom.mk ⟨![i, j], by
            intro a b hab
            fin_cases a <;> fin_cases b
            · exact le_rfl
            · exact hij
            · exact absurd hab (by decide)
            · exact le_rfl⟩
        let e1 : (LTop.{u} : SSet.{u + 2}) _⦋1⦌ := (LTop.{u} : SSet.{u + 2}).map f.op σ
        let e : (LTop.{u} : SSet.{u + 2}).Edge
            ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)
            ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ d.unop j).op σ) :=
          SSet.Edge.mk e1
            (by
              change (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (1 : Fin 2)).op
                ((LTop.{u} : SSet.{u + 2}).map f.op σ) = _
              rw [← types_comp_apply, ← (LTop.{u} : SSet.{u + 2}).map_comp, ← op_comp]
              have hδ : SimplexCategory.δ (1 : Fin 2) ≫ f = SimplexCategory.const ⦋0⦌ d.unop i := by
                apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
              rw [hδ])
            (by
              change (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.δ (0 : Fin 2)).op
                ((LTop.{u} : SSet.{u + 2}).map f.op σ) = _
              rw [← types_comp_apply, ← (LTop.{u} : SSet.{u + 2}).map_comp, ← op_comp]
              have hδ : SimplexCategory.δ (0 : Fin 2) ≫ f = SimplexCategory.const ⦋0⦌ d.unop j := by
                apply SimplexCategory.Hom.ext; ext k; fin_cases k; rfl
              rw [hδ])
        exact isDegenerateLTopVertex_of_edge e hi
      · exact Fin.zero_le _
      · exact le_rfl⟩)
  naturality d e θ := by
    classical
    apply ConcreteCategory.hom_ext; intro σ
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext i
    change (if IsDegenerateLTopVertex.{u}
        ((LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ e.unop i).op
          ((LTop.{u} : SSet.{u + 2}).map θ σ)) then (1 : Fin 2) else 0).val =
      (if IsDegenerateLTopVertex.{u} _ then (1 : Fin 2) else 0).val
    have hv : (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ e.unop i).op
        ((LTop.{u} : SSet.{u + 2}).map θ σ) =
        (LTop.{u} : SSet.{u + 2}).map (SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom i)).op σ := by
      rw [← types_comp_apply, ← (LTop.{u} : SSet.{u + 2}).map_comp]
      have hθ : θ ≫ (SimplexCategory.const ⦋0⦌ e.unop i).op =
          (SimplexCategory.const ⦋0⦌ d.unop (θ.unop.toOrderHom i)).op := by
        rw [← Quiver.Hom.op_unop θ, ← op_comp]
        congr 1
      rw [hθ]
    rw [hv]

/-- The canonical edge `emptySpace ⟶ onePointSpace` in `spaces.{u + 1}`. -/
def emptyToOnePointEdge : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.yonedaEquiv.symm
    (spacesEdge ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
      presheaves.emptySpace.{u + 1}.obj :
      presheaves.emptySpace.{u + 1}.obj ⟶ onePointSpace.{u + 1}.obj)).edge

/-- The functor `Deg : LTop.{u} ⟶ spaces.{u + 1}` sending degenerate ∞-topoi to `onePointSpace`
and non-degenerate ∞-topoi to `emptySpace`. -/
def degenerateLocusFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  degenerateFlag.{u} ≫ emptyToOnePointEdge.{u}

/-- The natural transformation `Deg ⟹ 1` on `LTop.{u}` built from `maxInterval`. -/
def degenerateToTerminalCyl :
    (LTop.{u} : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (degenerateFlag.{u} ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫
    EtaleBaseChangeComparison.maxInterval ≫ emptyToOnePointEdge.{u}

theorem emptyToOnePointEdge_app_zero (i : Fin 2) :
    emptyToOnePointEdge.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      if i = 0 then spaces.ofKan presheaves.emptySpace.{u + 1}
      else spaces.ofKan onePointSpace.{u + 1} := by
  let e := spacesEdge ((Functor.isTerminalConst _ Types.isTerminalPUnit).from
    presheaves.emptySpace.{u + 1}.obj :
    presheaves.emptySpace.{u + 1}.obj ⟶ onePointSpace.{u + 1}.obj)
  fin_cases i
  · change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = _
    have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact h'
  · change (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = _
    have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact h'

theorem degenerateLocusFunctor_app_zero (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    degenerateLocusFunctor.{u}.app (op ⦋0⦌) Z =
      haveI := Classical.dec (IsDegenerateLTopVertex.{u} Z)
      if IsDegenerateLTopVertex.{u} Z then spaces.ofKan onePointSpace.{u + 1}
      else spaces.ofKan presheaves.emptySpace.{u + 1} := by
  classical
  change emptyToOnePointEdge.{u}.app (op ⦋0⦌) (degenerateFlag.{u}.app (op ⦋0⦌) Z) = _
  have hflag : degenerateFlag.{u}.app (op ⦋0⦌) Z =
      stdSimplex.obj₀Equiv.symm (if IsDegenerateLTopVertex.{u} Z then (1 : Fin 2) else 0) := by
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i
    change (if IsDegenerateLTopVertex.{u} ((LTop.{u} : SSet.{u + 2}).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op Z) then (1 : Fin 2) else 0).val = _
    have hconst : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 : ⦋0⦌ ⟶ ⦋0⦌) = 𝟙 ⦋0⦌ := by
      ext j; fin_cases j; rfl
    rw [hconst, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hflag]
  split_ifs with h
  · simpa using emptyToOnePointEdge_app_zero.{u} 1
  · simpa using emptyToOnePointEdge_app_zero.{u} 0

/-- `spaces.{u}` is NOT degenerate (since `emptySpace ≠ onePointSpace`), so
`degenerateLocusFunctor` evaluates to `emptySpace` at `spacesLTopVertex.{u}`. -/
theorem not_isDegenerateLTopVertex_spaces :
    ¬ IsDegenerateLTopVertex.{u} spacesLTopVertex.{u} := by
  rintro ⟨x, hxInit, hxFin⟩
  have hcar : (catInfinity.vertexEquiv spacesLTopVertex.{u}.val).1 = spaces.{u} := by
    change (catInfinity.vertexEquiv (catInfinity.vertexEquiv.symm ⟨spaces.{u}, _⟩)).1 = spaces.{u}
    rw [Equiv.apply_symm_apply]
  have hx' : ∃ y : spaces.{u} _⦋0⦌, IsInitial spaces.{u} y ∧ IsFinal spaces.{u} y :=
    hcar ▸ ⟨x, hxInit, hxFin⟩
  obtain ⟨y, hyInit, hyFin⟩ := hx'
  obtain ⟨e1, h1, h0⟩ := hyFin.exists_hom (spaces.ofKan onePointSpace.{u})
  obtain ⟨e2, h1', h0'⟩ := hyInit.exists_hom (spaces.ofKan presheaves.emptySpace.{u})
  let f1 := spacesHom (SSet.Edge.mk e1 h1 h0)
  let f2 := spacesHom (SSet.Edge.mk e2 h1' h0')
  have hne : Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌) :=
    ⟨f1.hom.app (op ⦋0⦌) (cast (by rw [spaces.vertexEquiv_ofKan]; rfl) PUnit.unit)⟩
  obtain ⟨z⟩ := hne
  have hemp : (spaces.vertexEquiv (spaces.ofKan presheaves.emptySpace.{u})).obj _⦋0⦌ :=
    f2.hom.app (op ⦋0⦌) z
  rw [spaces.vertexEquiv_ofKan] at hemp
  exact PEmpty.elim hemp

/-- `degenerateLocusFunctor` evaluates to `emptySpace` at `spacesLTopVertex.{u}`. -/
theorem degenerateLocusFunctor_at_spaces :
    degenerateLocusFunctor.{u}.app (op ⦋0⦌) spacesLTopVertex.{u} =
      spaces.ofKan presheaves.emptySpace.{u + 1} := by
  rw [degenerateLocusFunctor_app_zero]
  simp only [not_isDegenerateLTopVertex_spaces.{u}, ↓reduceIte]

private theorem hasSimplicialHomotopyInverse_comp_local {A B C : SSet.{v}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hf)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg))

open SSet.modelCategoryQuillen in
private theorem kanComplex_of_iso_local {A B : SSet.{v}} [B.KanComplex] (e : A ≅ B) :
    A.KanComplex :=
  HomotopicalAlgebra.isFibrant_of_fibration e.hom

private theorem quasicategory_of_iso_local {A B : SSet.{v}} [B.Quasicategory] (e : A ≅ B) :
    A.Quasicategory where
  hornFilling' _ _ f h0 hn := by
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling (S := B) h0 hn (f ≫ e.hom)
    exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

private theorem kanComplex_terminal_local : (⊤_ SSet.{v}).KanComplex := by
  let e : (⊤_ SSet.{v}) ≅ onePointSpace.{v}.obj :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ Types.isTerminalPUnit)
  have : onePointSpace.{v}.obj.KanComplex := onePointSpace.{v}.property
  exact kanComplex_of_iso_local e

private theorem hasSimplicialHomotopyInverse_symm_local {A B : SSet.{v}}
    {f : A ⟶ B} (hf : HasSimplicialHomotopyInverse f) :
    ∃ g : B ⟶ A, HasSimplicialHomotopyInverse g := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨g, f, h2, h1⟩

private theorem isInitial_spaces_of_isEmpty_local {w : spaces.{v} _⦋0⦌}
    (hw : IsEmpty ((spaces.vertexEquiv w).obj _⦋0⦌)) :
    IsInitial spaces.{v} w := by
  rw [isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]
  refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _
    (isLeftFibration_simplicialUndercategoryProjection _) fun t ↦ ?_
  let y := SSet.yonedaEquiv t
  have ht : t = SSet.const y := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  obtain ⟨W, rfl⟩ := spaces.vertexEquiv.symm.surjective w
  obtain ⟨Y, hY⟩ := spaces.vertexEquiv.symm.surjective y
  rw [← hY] at ht
  rw [Equiv.apply_symm_apply] at hw
  have hEmp : ∀ d, IsEmpty (W.obj.obj d) := fun d ↦
    ⟨fun s ↦ hw.false (W.obj.map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)⟩
  have hHomT : Limits.IsTerminal ((ihom W.obj).obj Y.obj) := by
    refine Limits.IsTerminal.ofUniqueHom (fun Z ↦ curry
      { app := fun d ↦ ↾fun p ↦ ((hEmp d).false p.1).elim
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro p; exact ((hEmp _).false p.1).elim }) ?_
    intro Z m
    apply uncurry_injective
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro p
    exact ((hEmp d).false p.1).elim
  let L := SSet.uliftFunctor.{v + 1, v}
  let sing := LeanFormalizations.Quasicategories.rightMappingSingular.{v + 1}
    coherentRealizationObjectsIso
  let eR := spacesRightMappingIso W Y ≪≫
    sing.mapIso (L.mapIso (hHomT.uniqueUpToIso (Functor.isTerminalConst _
      ((Types.isTerminalEquivUnique PUnit.{v + 1}).symm inferInstance))))
  have hR : HasSimplicialHomotopyInverse
      (terminal.from (rightMappingSpace (spaces.ofKan W) (spaces.ofKan Y))) := by
    let : (rightMappingSpace (spaces.ofKan W) (spaces.ofKan Y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let hLift : Limits.IsTerminal (L.obj (onePointSpace.{v}.obj)) :=
      Functor.isTerminalConst _
        ((Types.isTerminalEquivUnique (ULift.{v + 1} PUnit.{v + 1})).symm inferInstance)
    let := (LeanFormalizations.Quasicategories.rightMappingAdjunction
      coherentRealizationObjectsIso).isRightAdjoint
    have hT := (hLift.isTerminalObj sing).ofIso eR.symm
    have := isIso_of_isTerminal hT terminalIsTerminal (terminal.from _)
    exact hasSimplicialHomotopyInverse_of_isIso _
  obtain ⟨fRL, hfRL⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace
    (spaces.ofKan W) (spaces.ofKan Y)
  obtain ⟨fLR, hfLR⟩ := hasSimplicialHomotopyInverse_symm_local hfRL
  let : (rightMappingSpace (spaces.ofKan W) (spaces.ofKan Y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  let : (leftMappingSpace (spaces.ofKan W) (spaces.ofKan Y)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  let : (⊤_ SSet.{v + 1}).KanComplex := kanComplex_terminal_local.{v + 1}
  have hL : HasSimplicialHomotopyInverse
      (terminal.from (leftMappingSpace (spaces.ofKan W) (spaces.ofKan Y))) := by
    have heq : terminal.from (leftMappingSpace (spaces.ofKan W) (spaces.ofKan Y)) =
        fLR ≫ terminal.from (rightMappingSpace (spaces.ofKan W) (spaces.ofKan Y)) :=
      terminalIsTerminal.hom_ext _ _
    rw [heq]
    exact hasSimplicialHomotopyInverse_comp_local hfLR hR
  let eFib : pullback (simplicialUndercategoryProjection (SSet.const (spaces.ofKan W))) t ≅
      leftMappingSpace (spaces.ofKan W) (spaces.ofKan Y) :=
    pullback.congrHom rfl ht ≪≫
      simplicialUndercategoryPointFiberIsoLeftMappingSpace (spaces.ofKan W) (spaces.ofKan Y)
  let : (pullback (simplicialUndercategoryProjection (SSet.const (spaces.ofKan W))) t).KanComplex :=
    kanComplex_of_iso_local eFib
  have heq : terminal.from
      (pullback (simplicialUndercategoryProjection (SSet.const (spaces.ofKan W))) t) =
      eFib.hom ≫ terminal.from (leftMappingSpace (spaces.ofKan W) (spaces.ofKan Y)) :=
    terminalIsTerminal.hom_ext _ _
  change HasSimplicialHomotopyInverse
    (terminal.from (pullback (simplicialUndercategoryProjection (SSet.const (spaces.ofKan W))) t))
  rw [heq]
  exact hasSimplicialHomotopyInverse_comp_local (hasSimplicialHomotopyInverse_of_isIso eFib.hom) hL

private theorem isInitial_emptySpace_spaces :
    IsInitial spaces.{v} (spaces.ofKan presheaves.emptySpace.{v}) :=
  isInitial_spaces_of_isEmpty_local (by
    rw [spaces.vertexEquiv_ofKan]
    exact ⟨fun x ↦ PEmpty.elim x⟩)

/-- **Characterization of degeneracy on étale slices.** For every ∞-topos `X` and every object
`V : X _⦋0⦌`, the étale slice `χ_X(V)` is degenerate if and only if `V` is initial in `X`. -/
theorem isDegenerateLTopVertex_etaleSlice_iff {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    IsDegenerateLTopVertex.{u} ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex V)) ↔
      IsInitial X V := by
  let : X.Quasicategory := hX.quasicategory
  let Z := (etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex V)
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have hCls := classifies_etaleSliceFunctor hX
  let vU : (U.obj X) _⦋0⦌ := ULift.up V
  let s : (Δ[0] : SSet.{u + 2}) ⟶ U.obj X := SSet.const vU
  obtain ⟨φ, hφ⟩ := hCls.exists_fiber_equivalence s
  -- `pullback (U.map (targetEval X)) s` is isomorphic to `U.obj (fixedTargetArrowFiber (SSet.const V))`:
  let : PreservesLimitsOfShape WalkingCospan U := by unfold U SSet.uliftFunctor; infer_instance
  let e0 : (Δ[0] : SSet.{u + 2}) ≅ U.obj (Δ[0] : SSet.{u + 1}) :=
    { hom := { app := fun _ ↦ ↾fun _ ↦ ULift.up (ULift.up (SimplexCategory.const _ ⦋0⦌ 0))
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      inv := { app := fun _ ↦ ↾fun _ ↦ ULift.up (SimplexCategory.const _ ⦋0⦌ 0)
               naturality := fun _ _ _ ↦ by apply ConcreteCategory.hom_ext; intro _; rfl }
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
        have h1 : (a.down.toOrderHom j).val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (a.down.toOrderHom j).isLt)
        exact Fin.ext h1.symm
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        apply ULift.ext; apply ULift.ext; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j
        have h1 : (a.down.down.toOrderHom j).val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (a.down.down.toOrderHom j).isLt)
        exact Fin.ext h1.symm }
  have hs : s = e0.hom ≫ U.map (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  let hU_pb : pullback (U.map (targetEval X)) s ≅
      U.obj (fixedTargetArrowFiber (SSet.const V)) := by
    have hpb1 : IsPullback (pullback.fst (U.map (targetEval X)) s)
        (pullback.snd (U.map (targetEval X)) s ≫ e0.hom)
        (U.map (targetEval X)) (U.map (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
      have hcomm : pullback.fst (U.map (targetEval X)) s ≫ U.map (targetEval X) =
          (pullback.snd (U.map (targetEval X)) s ≫ e0.hom) ≫
            U.map (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X) := by
        rw [Category.assoc, ← hs, pullback.condition]
      refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm) ?_
      refine PullbackCone.isLimitAux' _ fun c ↦ ?_
      refine ⟨pullback.lift c.fst (c.snd ≫ e0.inv) (by
          rw [Category.assoc, hs, Iso.inv_hom_id_assoc, c.condition]),
        pullback.lift_fst _ _ _, ?_, ?_⟩
      · change pullback.lift c.fst (c.snd ≫ e0.inv) _ ≫
            (pullback.snd (U.map (targetEval X)) s ≫ e0.hom) = c.snd
        rw [pullback.lift_snd_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · intro m hm1 hm2
        let m' : c.pt ⟶ pullback (U.map (targetEval X)) s := m
        change m' = pullback.lift c.fst (c.snd ≫ e0.inv) _
        apply pullback.hom_ext
        · rw [pullback.lift_fst]; exact hm1
        · rw [pullback.lift_snd]
          have hm2' : m' ≫ pullback.snd (U.map (targetEval X)) s ≫ e0.hom = c.snd := hm2
          rw [← hm2', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hpb1.isoIsPullback _ _ ((IsPullback.of_hasPullback (targetEval X) (SSet.const V)).map U)
  let F := fatOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let S := simplicialOvercategory (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let eFat : U.obj (fixedTargetArrowFiber (SSet.const V)) ≅ U.obj F :=
    U.mapIso (fatOvercategoryFixedTargetIso (SSet.const V)).symm
  let ψ := φ ≫ hU_pb.hom ≫ eFat.hom
  have hψ : SimplicialMap.IsCategoricalEquivalence ψ :=
    hφ.comp ((SimplicialMap.IsCategoricalEquivalence.of_isIso hU_pb.hom).comp
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eFat.hom))
  have hComp : SimplicialMap.IsCategoricalEquivalence
      (U.map (fatOvercategoryComparison (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalences_uliftFunctor_map
        (categoricalEquivalences_fatOvercategoryComparison (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X)))
  have hVert : (ambientOppositeVertex (s ≫ oppositeOfClassifier (etaleSliceFunctor hX ≫ LTop.{u}.ι))).1 =
      (catInfinity.vertexEquiv Z.val).1 := by
    have hpt : SSet.yonedaEquiv (s ≫ oppositeOfClassifier (etaleSliceFunctor hX ≫ LTop.{u}.ι)) =
        catInfinity.oppositeIso.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm Z.val) := by
      rw [SSet.yonedaEquiv_comp]
      dsimp only [s]
      rw [SSet.yonedaEquiv_const]
      rfl
    have hw : ambientOppositeVertex (s ≫ oppositeOfClassifier (etaleSliceFunctor hX ≫ LTop.{u}.ι)) =
        catInfinity.vertexEquiv Z.val := by
      change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (s ≫ oppositeOfClassifier (etaleSliceFunctor hX ≫ LTop.{u}.ι)))).unop = _
      rw [hpt, catInfinity.oppositeIso_vertex]
    exact congrArg Subtype.val hw
  let C := (catInfinity.vertexEquiv Z.val).1
  let : C.Quasicategory := (catInfinity.vertexEquiv Z.val).2
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  let : (fixedTargetArrowFiber (SSet.const V)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber hX V).quasicategory
  let : F.Quasicategory := quasicategory_of_iso_local (fatOvercategoryFixedTargetIso _)
  let : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (U.obj S).Quasicategory := (quasicategory_ulift_iff S).2 inferInstance
  let : (U.obj F).Quasicategory := (quasicategory_ulift_iff F).2 inferInstance
  have hDegIff_cat (A B : SSet.{u + 2}) [A.Quasicategory] [B.Quasicategory]
      {G : A ⟶ B} (hG : SimplicialMap.IsCategoricalEquivalence G) :
      (∃ a : A _⦋0⦌, IsInitial A a ∧ IsFinal A a) ↔
      (∃ b : B _⦋0⦌, IsInitial B b ∧ IsFinal B b) := by
    constructor
    · rintro ⟨a, haI, haF⟩
      exact ⟨G.app (op ⦋0⦌) a,
        (SimplicialMap.isHInitial_iff_isInitial _).1
          ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hG a).2
            ((SimplicialMap.isHInitial_iff_isInitial _).2 haI)),
        (SimplicialMap.isHFinal_iff_isFinal _).1
          ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hG a).2
            ((SimplicialMap.isHFinal_iff_isFinal _).2 haF))⟩
    · rintro ⟨b, hbI, hbF⟩
      let : (SSet.mapHomotopyCategory G).IsEquivalence := hG.isEquivalence_mapHomotopyCategory
      obtain ⟨aObj, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage (SSet.mapHomotopyCategory G)
        (SSet.HomotopyCategory.mk b)
      let a : A _⦋0⦌ := SSet.HomotopyCategory.objEquiv aObj
      have haObj : SSet.HomotopyCategory.mk a = aObj :=
        Equiv.symm_apply_apply SSet.HomotopyCategory.objEquiv aObj
      let ea' : SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) a) ≅ SSet.HomotopyCategory.mk b :=
        eqToIso (by rw [← haObj]; rfl) ≪≫ ea
      exact ⟨a,
        (SimplicialMap.isHInitial_iff_isInitial _).1
          ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hG a).1
            ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso ea').2
              ((SimplicialMap.isHInitial_iff_isInitial _).2 hbI))),
        (SimplicialMap.isHFinal_iff_isFinal _).1
          ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hG a).1
            ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso ea').2
              ((SimplicialMap.isHFinal_iff_isFinal _).2 hbF)))⟩
  have hDegIff_U (A : SSet.{u + 1}) [A.Quasicategory] :
      (∃ a : A _⦋0⦌, IsInitial A a ∧ IsFinal A a) ↔
      (∃ a : (U.obj A) _⦋0⦌, IsInitial (U.obj A) a ∧ IsFinal (U.obj A) a) := by
    let : (U.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
    have hUInit (a : A _⦋0⦌) : IsInitial (U.obj A) (ULift.up a : (U.obj A) _⦋0⦌) ↔ IsInitial A a :=
      (isInitial_iff_isFinal_op (C := U.obj A) (ULift.up a : (U.obj A) _⦋0⦌)).trans
        ((isFinal_ulift_iff.{u + 1, u + 2} (x := SSet.opObjEquiv.symm a)).trans
          (isInitial_iff_isFinal_op (C := A) a).symm)
    have hUFin (a : A _⦋0⦌) : IsFinal (U.obj A) (ULift.up a : (U.obj A) _⦋0⦌) ↔ IsFinal A a :=
      isFinal_ulift_iff.{u + 1, u + 2} (x := a)
    exact ⟨fun ⟨a, hI, hF⟩ ↦ ⟨ULift.up a, (hUInit a).2 hI, (hUFin a).2 hF⟩,
      fun ⟨a, hI, hF⟩ ↦ ⟨a.down, (hUInit a.down).1 hI, (hUFin a.down).1 hF⟩⟩
  let ψ' : U.obj C ⟶ U.obj F := eqToHom (congrArg U.obj hVert.symm) ≫ ψ
  have hψ' : SimplicialMap.IsCategoricalEquivalence ψ' :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp hψ
  have hDegIff : IsDegenerateLTopVertex.{u} Z ↔ ∃ y : S _⦋0⦌, IsInitial S y ∧ IsFinal S y :=
    (hDegIff_U C).trans ((hDegIff_cat (U.obj C) (U.obj F) hψ').trans
      ((hDegIff_cat (U.obj S) (U.obj F) hComp).symm.trans (hDegIff_U S).symm))
  rw [hDegIff]
  constructor
  · rintro ⟨y, hyI, hyF⟩
    have hFinalId : IsFinal S (overcategoryVertex (SSet.Edge.id V)) :=
      isFinal_overcategoryVertex_id V
    obtain ⟨iso⟩ := ToposShape.nonempty_iso_of_isFinal hyF hFinalId
    have hIdInit : IsInitial S (overcategoryVertex (SSet.Edge.id V)) :=
      (SimplicialMap.isHInitial_iff_isInitial _).1
        ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso iso).1
          ((SimplicialMap.isHInitial_iff_isInitial _).2 hyI))
    obtain ⟨g, -, hg, -, -, -⟩ := hX.exists_rightAdjoints_slice V
    have hVInit := isInitial_of_preservesEmptyColimit.{u, u + 1}
      (F := simplicialOvercategoryProjection (SSet.const V))
      (fun _ _ q hq ↦ hg.isColimitDiagram_comp q hq) hIdInit
    rwa [simplicialOvercategoryProjection_overcategoryVertex] at hVInit
  · intro hV
    have hS_topos : IsInfinityTopos.{u, u + 1} S :=
      (isInfinityTopos_iff_of_categoricalEquivalences
        (categoricalEquivalences.comp_mem _ _
          (categoricalEquivalences_fatOvercategoryComparison (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ X))
          (categoricalEquivalences.of_isIso (fatOvercategoryFixedTargetIso (SSet.const V)).hom))).2
        (isInfinityTopos_targetEvalFiber hX V)
    obtain ⟨o, ho⟩ := exists_isInitial_topos hS_topos
    exact ⟨o, ho, hX.isFinal_overcategory_of_isInitial hV o⟩

/-- If every vertex of the base of a limit cone `q : K◁ ⟶ C` is final in `C`, and `C` admits a
final object `t`, then the cone point of `q` is also final in `C`. -/
private theorem isFinal_conePoint_of_forall_isFinal {K C : SSet.{v}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q)
    {t : C _⦋0⦌} (ht : IsFinal C t)
    (hBase : ∀ k : K _⦋0⦌, IsFinal C ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsFinal C (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ q)) := by
  let p := simplicialLeftConeDiagram.app K ≫ q
  let proj := simplicialUndercategoryProjection (SSet.const t : (Δ[0] : SSet.{v}) ⟶ C)
  have hTriv : (MorphismProperty.monomorphisms SSet.{v}).rlp (pullback.snd proj p) := by
    have hp : leftFibrations proj :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    refine trivialKanFibrations_of_isLeftFibration_of_contractibleFibers _
      ((isLeftFibration_iff_leftFibrations _).2
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback proj p) hp)) fun x ↦ ?_
    let b := p.app (op ⦋0⦌) (SSet.yonedaEquiv x)
    have hx : x ≫ p = SSet.const b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    let e : pullback (pullback.snd proj p) x ≅ leftMappingSpace t b :=
      pullbackLeftPullbackSndIso proj p x ≪≫ pullback.congrHom rfl hx ≪≫
        simplicialUndercategoryPointFiberIsoLeftMappingSpace t b
    apply LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [show terminal.from (pullback (pullback.snd proj p) x) = e.hom ≫ terminal.from _ from
      terminalIsTerminal.hom_ext _ _]
    exact (MorphismProperty.monomorphisms SSet.{v}).rlp.comp_mem _ _
      ((MorphismProperty.monomorphisms SSet.{v}).rlp.of_isIso _)
      (leftMappingSpace_terminal_rlp_of_isFinal t b (hBase (SSet.yonedaEquiv x)))
  have hLift := hTriv (⊥ : K.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to (pullback proj p)) (⊥ : K.Subcomplex).ι
      (pullback.snd proj p) (𝟙 K) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let s : K ⟶ simplicialUndercategory (SSet.const t : (Δ[0] : SSet.{v}) ⟶ C) :=
    sq.lift ≫ pullback.fst proj p
  have hsProj : s ≫ proj = p := by
    dsimp only [s]
    rw [Category.assoc, pullback.condition, sq.fac_right_assoc, Category.id_comp]
  let r : simplicialLeftCone K ⟶ C := (simplicialUndercategoryHomEquiv (SSet.const t) K s).val
  have hrInl : simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ r = SSet.const t :=
    (simplicialUndercategoryHomEquiv (SSet.const t) K s).property
  have hrInr : simplicialLeftConeDiagram.app K ≫ r = p := by
    change simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ r = p
    rw [← simplicialUndercategoryProjection_homEquiv (SSet.const t) s]
    exact hsProj
  have hrLim : IsLimitDiagram r := by
    refine isLimitDiagram_of_forall_isFinal r fun z ↦ ?_
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{v}) K z with ⟨w, rfl⟩ | ⟨k, rfl⟩
    · have hw : r.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{v}) K).app (op ⦋0⦌) w) = t := by
        change (simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ r).app (op ⦋0⦌) w = t
        rw [hrInl, SSet.const_app]
        change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
        rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]; rfl
      rw [hw]; exact ht
    · have hk : r.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{v}) K).app (op ⦋0⦌) k) =
          p.app (op ⦋0⦌) k := by
        have hrInr' : simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ r = p := hrInr
        change (simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ r).app (op ⦋0⦌) k = p.app (op ⦋0⦌) k
        rw [hrInr']
      rw [hk]; exact hBase k
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let vq : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let vr : (simplicialOvercategory p) _⦋0⦌ := (simplicialOvercategoryVertexEquiv p).symm ⟨r, hrInr⟩
  have hvq : IsFinal (simplicialOvercategory p) vq := by
    change IsInfinityLimit p vq
    rw [isInfinityLimit_iff_isLimitDiagram p vq]
    simpa [vq] using hq
  have hvr : IsFinal (simplicialOvercategory p) vr := by
    change IsInfinityLimit p vr
    rw [isInfinityLimit_iff_isLimitDiagram p vr]
    simpa [vr] using hrLim
  obtain ⟨eCone⟩ := ToposShape.nonempty_iso_of_isFinal hvr hvq
  have hIsoC := (SSet.mapHomotopyCategory (simplicialOvercategoryProjection p)).mapIso eCone
  have hvrProj : (simplicialOvercategoryProjection p).app (op ⦋0⦌) vr = t := by
    have h1 := congrArg SSet.yonedaEquiv
      (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm vr))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    rw [← simplicialOvercategoryVertexEquiv_apply_val p vr] at h1
    have h2 : ((simplicialOvercategoryVertexEquiv p) vr).val = r :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv p) ⟨r, hrInr⟩)
    rw [h2] at h1
    change (simplicialOvercategoryProjection p).app (op ⦋0⦌) vr =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ r) at h1
    rw [hrInl, SSet.yonedaEquiv_const] at h1
    exact h1
  have hvqProj : (simplicialOvercategoryProjection p).app (op ⦋0⦌) vq =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ q) := by
    have h1 := congrArg SSet.yonedaEquiv
      (simplicialOvercategoryProjection_homEquiv p (SSet.yonedaEquiv.symm vq))
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    rw [← simplicialOvercategoryVertexEquiv_apply_val p vq] at h1
    have h2 : ((simplicialOvercategoryVertexEquiv p) vq).val = q :=
      congrArg Subtype.val (Equiv.apply_symm_apply (simplicialOvercategoryVertexEquiv p) ⟨q, rfl⟩)
    rw [h2] at h1
    exact h1
  have hIsoFinal : SSet.HomotopyCategory.mk t ≅
      SSet.HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{v}) K ≫ q)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hvrProj.symm) ≪≫
      hIsoC ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hvqProj)
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso hIsoFinal).1
      ((SimplicialMap.isHFinal_iff_isFinal _).2 ht))

/-- **Sheaf condition for `degenerateLocusFunctor`.** `Deg : LTop.{u} ⟶ spaces.{u + 1}` belongs to
`lTopSheaves.{u} = Shv̂(LTopᵒᵖ)`. -/
theorem isLTopSheaf_degenerateLocus : IsLTopSheaf.{u} degenerateLocusFunctor.{u} := by
  intro i K _ q hq
  let X := i.space
  let hX : IsInfinityTopos.{u, u + 1} X := i.isTopos
  let : X.Quasicategory := hX.quasicategory
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (U.obj X).op.Quasicategory := quasicategory_op
  dsimp only [restrictToTopos, etaleSliceFamily]
  let F := etaleSliceFunctor hX ≫ degenerateLocusFunctor.{u}
  by_cases hAll : ∀ k : K _⦋0⦌,
      IsDegenerateLTopVertex.{u}
        ((etaleSliceFunctor hX).app (op ⦋0⦌)
          ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k))
  · have hBaseFinal : ∀ k : K _⦋0⦌,
        IsFinal (U.obj X).op ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k) := by
      intro k
      let v := (simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k
      have hv : v = etaleSliceVertex (SSet.opObjEquiv v).down := by
        dsimp only [etaleSliceVertex]
        exact (Equiv.symm_apply_apply SSet.opObjEquiv v).symm
      have hDeg : IsDegenerateLTopVertex.{u}
          ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex (SSet.opObjEquiv v).down)) := by
        rw [← hv]; exact hAll k
      have hInit : IsInitial X (SSet.opObjEquiv v).down :=
        (isDegenerateLTopVertex_etaleSlice_iff hX _).1 hDeg
      have hFin : IsFinal (U.obj X).op (etaleSliceVertex (SSet.opObjEquiv v).down) :=
        (isFinal_ulift_iff.{u + 1, u + 2} (x := SSet.opObjEquiv.symm (SSet.opObjEquiv v).down)).2
          ((isInitial_iff_isFinal_op _).1 hInit)
      change IsFinal (U.obj X).op v
      rw [hv]; exact hFin
    obtain ⟨o, ho⟩ := exists_isInitial_topos hX
    have htOp : IsFinal (U.obj X).op (etaleSliceVertex o) :=
      (isFinal_ulift_iff.{u + 1, u + 2} (x := SSet.opObjEquiv.symm o)).2
        ((isInitial_iff_isFinal_op _).1 ho)
    have hApexFinal : IsFinal (U.obj X).op
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q)) :=
      isFinal_conePoint_of_forall_isFinal q hq htOp hBaseFinal
    refine isLimitDiagram_of_forall_isFinal (q ≫ F) fun z ↦ ?_
    have hDegZ : IsDegenerateLTopVertex.{u}
        ((etaleSliceFunctor hX).app (op ⦋0⦌) (q.app (op ⦋0⦌) z)) := by
      let q' : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (U.obj X).op := q
      rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 2}) K z with ⟨w, rfl⟩ | ⟨k, rfl⟩
      · have hqz : q'.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) w) =
            SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q') := by
          have hwId : w = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2})) := by
            apply stdSimplex.obj₀Equiv.injective
            exact Subsingleton.elim (α := Fin 1) _ _
          rw [hwId]
          change (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q').app (op ⦋0⦌)
            (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2}))) = _
          rw [← SSet.yonedaEquiv_comp, Category.id_comp]
        change IsDegenerateLTopVertex.{u}
          ((etaleSliceFunctor hX).app (op ⦋0⦌)
            (q'.app (op ⦋0⦌) ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) w)))
        rw [hqz]
        let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q')
        have ha : a = etaleSliceVertex (SSet.opObjEquiv a).down := by
          dsimp only [etaleSliceVertex]
          exact (Equiv.symm_apply_apply SSet.opObjEquiv a).symm
        change IsDegenerateLTopVertex.{u} ((etaleSliceFunctor hX).app (op ⦋0⦌) a)
        rw [ha, isDegenerateLTopVertex_etaleSlice_iff hX]
        have hFinOp : IsFinal (U.obj X).op (etaleSliceVertex (SSet.opObjEquiv a).down) :=
          ha ▸ hApexFinal
        exact (isInitial_iff_isFinal_op _).2
          ((isFinal_ulift_iff.{u + 1, u + 2} (x := SSet.opObjEquiv.symm (SSet.opObjEquiv a).down)).1 hFinOp)
      · exact hAll k
    change IsFinal spaces.{u + 1}
      (degenerateLocusFunctor.{u}.app (op ⦋0⦌)
        ((etaleSliceFunctor hX).app (op ⦋0⦌) (q.app (op ⦋0⦌) z)))
    rw [degenerateLocusFunctor_app_zero]
    simp only [hDegZ, ↓reduceIte]
    exact isFinal_onePointSpace.{u + 1}
  · push Not at hAll
    obtain ⟨k, hk⟩ := hAll
    refine isLimitDiagram_of_isEmpty_value (q ≫ F) k ?_
    have hval : ((simplicialLeftConeDiagram.app K ≫ q ≫ F).app (op ⦋0⦌) k) =
        spaces.ofKan presheaves.emptySpace.{u + 1} := by
      change degenerateLocusFunctor.{u}.app (op ⦋0⦌)
        ((etaleSliceFunctor hX).app (op ⦋0⦌)
          ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) = _
      rw [degenerateLocusFunctor_app_zero]
      simp only [hk, ↓reduceIte]
    rw [hval, spaces.vertexEquiv_ofKan]
    exact ⟨fun x ↦ PEmpty.elim x⟩

/-- The degenerate-topos sheaf `Deg ∈ lTopSheaves.{u}`. -/
def degenerateLocusSheaf : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
      degenerateLocusFunctor.{u},
    (mem_lTopSheaves_obj_zero.{u} _).2 (by
      rw [Equiv.symm_apply_apply]
      exact isLTopSheaf_degenerateLocus.{u})⟩

private theorem maxInterval_ι₀ :
    SSet.ι₀ ≫ EtaleBaseChangeComparison.maxInterval.{u + 2} = 𝟙 (Δ[1] : SSet.{u + 2}) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply ULift.ext; apply SimplexCategory.Hom.ext; ext j
  exact congrArg Fin.val (max_eq_left (Fin.zero_le (x.down.toOrderHom j)))

private theorem maxInterval_ι₁ :
    SSet.ι₁ ≫ EtaleBaseChangeComparison.maxInterval.{u + 2} =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  apply ULift.ext; apply SimplexCategory.Hom.ext; ext j
  exact congrArg Fin.val (max_eq_right (Fin.le_last (x.down.toOrderHom j)))

private theorem ι₀_degenerateToTerminalCyl :
    SSet.ι₀ ≫ degenerateToTerminalCyl.{u} = degenerateLocusFunctor.{u} := by
  dsimp only [degenerateToTerminalCyl, degenerateLocusFunctor]
  rw [← Category.assoc]
  have h0 : SSet.ι₀ ≫ (degenerateFlag.{u} ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
      degenerateFlag.{u} ≫ SSet.ι₀ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [h0, Category.assoc, ← Category.assoc SSet.ι₀, maxInterval_ι₀, Category.id_comp]

private theorem ι₁_degenerateToTerminalCyl :
    SSet.ι₁ ≫ degenerateToTerminalCyl.{u} = constFinalLTopFunctor.{u} := by
  dsimp only [degenerateToTerminalCyl, constFinalLTopFunctor]
  rw [← Category.assoc]
  have h1 : SSet.ι₁ ≫ (degenerateFlag.{u} ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) =
      degenerateFlag.{u} ≫ SSet.ι₁ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [h1, Category.assoc, ← Category.assoc SSet.ι₁, maxInterval_ι₁, ← Category.assoc,
    SSet.comp_const, SSet.const_comp]
  have hev := emptyToOnePointEdge_app_zero.{u} 1
  simp only [Fin.one_eq_zero_iff] at hev
  rw [hev]
  rfl

private theorem functionSpaceVertexEquiv_symm_yonedaEquiv {A B : SSet.{v}}
    (g : (Δ[0] : SSet.{v}) ⟶ (ihom A).obj B) :
    (SSet.functionSpaceVertexEquiv A B).symm (SSet.yonedaEquiv g) =
      (ρ_ A).inv ≫ A ◁ (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        SSet.stdSimplex.isTerminalObj₀).hom ≫ uncurry g := by
  change (ρ_ A).inv ≫ A ◁ ((CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀).hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv g)) ≫
    (ihom.ev A).app B = _
  rw [Equiv.symm_apply_apply, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

private theorem functionSpaceVertexEquiv_symm_curry_δ₁ {A B : SSet.{v}}
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B) :
    (SSet.functionSpaceVertexEquiv A B).symm
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry H)) = SSet.ι₀ ≫ H := by
  rw [functionSpaceVertexEquiv_symm_yonedaEquiv, uncurry_natural_left, uncurry_curry]
  have hι : (ρ_ A).inv ≫
      A ◁ (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        SSet.stdSimplex.isTerminalObj₀).hom ≫
      A ◁ stdSimplex.δ (1 : Fin 2) = SSet.ι₀ := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro a; rfl
  rw [← hι, Category.assoc, Category.assoc]

private theorem functionSpaceVertexEquiv_symm_curry_δ₀ {A B : SSet.{v}}
    (H : A ⊗ (Δ[1] : SSet.{v}) ⟶ B) :
    (SSet.functionSpaceVertexEquiv A B).symm
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry H)) = SSet.ι₁ ≫ H := by
  rw [functionSpaceVertexEquiv_symm_yonedaEquiv, uncurry_natural_left, uncurry_curry]
  have hι : (ρ_ A).inv ≫
      A ◁ (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        SSet.stdSimplex.isTerminalObj₀).hom ≫
      A ◁ stdSimplex.δ (0 : Fin 2) = SSet.ι₁ := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro a; rfl
  rw [← hι, Category.assoc, Category.assoc]

/-- The canonical morphism `Deg ⟶ 1` in `lTopSheaves.{u}`. -/
def degenerateToTerminalEdge : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
  Subcomplex.lift (curry degenerateToTerminalCyl.{u}) (by
    dsimp only [lTopSheaves, sheavesOnLTop]
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases k
    · have h0 : (curry degenerateToTerminalCyl.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          degenerateLocusSheaf.{u}.val := by
        apply (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm.injective
        change (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm _ =
          (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
            (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
              degenerateLocusFunctor.{u})
        rw [Equiv.symm_apply_apply]
        have hδ : (curry degenerateToTerminalCyl.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
            SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry degenerateToTerminalCyl.{u}) := by
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
        rw [hδ, functionSpaceVertexEquiv_symm_curry_δ₁, ι₀_degenerateToTerminalCyl]
      change IsLTopSheaf.{u} ((SSet.functionSpaceVertexEquiv _ _).symm
        ((curry degenerateToTerminalCyl.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      rw [h0]
      exact (mem_lTopSheaves_obj_zero.{u} _).1 degenerateLocusSheaf.{u}.property
    · have h1 : (curry degenerateToTerminalCyl.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
          constFinalLTopSheaf.{u}.val := by
        apply (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm.injective
        change (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm _ =
          (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
            (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
              constFinalLTopFunctor.{u})
        rw [Equiv.symm_apply_apply]
        have hδ : (curry degenerateToTerminalCyl.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry degenerateToTerminalCyl.{u}) := by
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
        rw [hδ, functionSpaceVertexEquiv_symm_curry_δ₀, ι₁_degenerateToTerminalCyl]
      change IsLTopSheaf.{u} ((SSet.functionSpaceVertexEquiv _ _).symm
        ((curry degenerateToTerminalCyl.{u}).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
      rw [h1]
      exact (mem_lTopSheaves_obj_zero.{u} _).1 constFinalLTopSheaf.{u}.property)

theorem edgeSrc_degenerateToTerminalEdge :
    edgeSrc degenerateToTerminalEdge.{u} = degenerateLocusSheaf.{u} := by
  apply Subtype.ext
  have hcomp : degenerateToTerminalEdge.{u} ≫ lTopSheaves.{u}.ι =
      curry degenerateToTerminalCyl.{u} := Subcomplex.lift_ι _ _
  have hδ1 : (stdSimplex.δ (1 : Fin 2) ≫ degenerateToTerminalEdge.{u}) ≫ lTopSheaves.{u}.ι =
      stdSimplex.δ (1 : Fin 2) ≫ curry degenerateToTerminalCyl.{u} := by
    rw [Category.assoc, hcomp]
  have hev := congrArg SSet.yonedaEquiv hδ1
  rw [SSet.yonedaEquiv_comp] at hev
  have hlhs : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ degenerateToTerminalEdge.{u}) =
      edgeSrc degenerateToTerminalEdge.{u} := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
  rw [hlhs] at hev
  change (lTopSheaves.{u}.ι.app (op ⦋0⦌) (edgeSrc degenerateToTerminalEdge.{u})) =
    degenerateLocusSheaf.{u}.val
  rw [hev]
  apply (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm.injective
  change (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm _ =
    (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
      (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
        degenerateLocusFunctor.{u})
  rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_curry_δ₁, ι₀_degenerateToTerminalCyl]

theorem edgeTgt_degenerateToTerminalEdge :
    edgeTgt degenerateToTerminalEdge.{u} = constFinalLTopSheaf.{u} := by
  apply Subtype.ext
  have hcomp : degenerateToTerminalEdge.{u} ≫ lTopSheaves.{u}.ι =
      curry degenerateToTerminalCyl.{u} := Subcomplex.lift_ι _ _
  have hδ0 : (stdSimplex.δ (0 : Fin 2) ≫ degenerateToTerminalEdge.{u}) ≫ lTopSheaves.{u}.ι =
      stdSimplex.δ (0 : Fin 2) ≫ curry degenerateToTerminalCyl.{u} := by
    rw [Category.assoc, hcomp]
  have hev := congrArg SSet.yonedaEquiv hδ0
  rw [SSet.yonedaEquiv_comp] at hev
  have hlhs : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ degenerateToTerminalEdge.{u}) =
      edgeTgt degenerateToTerminalEdge.{u} := by
    rw [stdSimplex.yonedaEquiv_δ_comp]
  rw [hlhs] at hev
  change (lTopSheaves.{u}.ι.app (op ⦋0⦌) (edgeTgt degenerateToTerminalEdge.{u})) =
    constFinalLTopSheaf.{u}.val
  rw [hev]
  apply (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm.injective
  change (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm _ =
    (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
      (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
        constFinalLTopFunctor.{u})
  rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_curry_δ₀, ι₁_degenerateToTerminalCyl]

private theorem eval_degenerateLocusSheaf (Z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
      degenerateLocusSheaf.{u} = degenerateLocusFunctor.{u}.app (op ⦋0⦌) Z := by
  change (evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
    (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}
      degenerateLocusFunctor.{u}) = _
  rw [evalAtVertex_functionSpaceVertexEquiv]

/-- Every morphism `Deg ⟶ 1` has essentially `u`-small homotopy fibers on `LTop.{u}`. -/
theorem hasEssentiallySmallFibersOnLTop_degenerateToTerminal :
    HasEssentiallySmallFibersOnLTop.{u} degenerateToTerminalEdge.{u} := by
  intro Z b
  have hSrcSmall : IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv
        ((lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
          (edgeSrc degenerateToTerminalEdge.{u}))).obj := by
    rw [edgeSrc_degenerateToTerminalEdge, eval_degenerateLocusSheaf, degenerateLocusFunctor_app_zero]
    split_ifs
    · rw [spaces.vertexEquiv_ofKan]; exact isEssentiallySmallSpace_onePoint.{u}
    · rw [spaces.vertexEquiv_ofKan]; exact isEssentiallySmallSpace_empty.{u}
  have hTgtSmall : IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv
        ((lTopSheaves.{u}.ι ≫ evalAtVertex Z spaces.{u + 1}).app (op ⦋0⦌)
          (edgeTgt degenerateToTerminalEdge.{u}))).obj := by
    rw [edgeTgt_degenerateToTerminalEdge]
    exact isEssentiallySmallSpace_of_eval_constFinal Z
  exact hasEssentiallySmallFiberAt_spacesHom (lTopEdgeAt.{u} degenerateToTerminalEdge.{u} Z)
    hSrcSmall hTgtSmall b

private theorem isFinal_spaces_of_hasHomotopyInverse_terminal {W : KanCat.{u + 1}}
    (hW : HasSimplicialHomotopyInverse (terminal.from W.obj)) :
    IsFinal spaces.{u + 1} (spaces.ofKan W) := by
  let : W.obj.KanComplex := W.property
  let : onePointSpace.{u + 1}.obj.KanComplex := onePointSpace.{u + 1}.property
  let : (⊤_ SSet.{u + 1}).KanComplex := kanComplex_terminal_local.{u + 1}
  let g : W.obj ⟶ onePointSpace.{u + 1}.obj :=
    (Functor.isTerminalConst _ Types.isTerminalPUnit).from W.obj
  have hWEquiv : HasSimplicialHomotopyInverse g := by
    have : g = terminal.from W.obj ≫
        (terminalIsTerminal.uniqueUpToIso
          (Functor.isTerminalConst _ Types.isTerminalPUnit)).hom :=
      (Functor.isTerminalConst _ Types.isTerminalPUnit).hom_ext _ _
    rw [this]
    exact hasSimplicialHomotopyInverse_comp_local hW (hasSimplicialHomotopyInverse_of_isIso _)
  let gHom : W ⟶ onePointSpace.{u + 1} := ObjectProperty.homMk g
  have hIso : IsIso (homMk (spacesEdgeOfHom gHom)) :=
    isIso_homMk_spacesEdgeOfHom gHom hWEquiv
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso (asIso (homMk (spacesEdgeOfHom gHom)))).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 isFinal_onePointSpace.{u + 1}))

/-- For every ∞-topos `X` and initial object `o` of `X`, the restriction `Deg_X` of
`degenerateLocusSheaf` to `X` is represented by `o` (i.e., `Deg_X ≅ j_X(o)` in `largeSheaves X`),
and in particular `Deg_X` is initial in `largeSheaves X`. -/
theorem nonempty_iso_degenerateRestriction_initial {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {o : X _⦋0⦌} (ho : IsInitial X o) :
    let : X.Quasicategory := hX.quasicategory
    Nonempty (SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} X o) ≅
      SSet.HomotopyCategory.mk
        ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u})) := by
  let : X.Quasicategory := hX.quasicategory
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hoU : IsInitial (U.obj X) (ULift.up o : (U.obj X) _⦋0⦌) :=
    (isInitial_iff_isFinal_op (C := U.obj X) (ULift.up o : (U.obj X) _⦋0⦌)).2
      ((isFinal_ulift_iff.{u + 1, u + 2} (x := SSet.opObjEquiv.symm o)).2
        ((isInitial_iff_isFinal_op _).1 ho))
  have hjInit : IsInitial (largeSheaves.{u} X : SSet.{u + 2}) (smallToLargeSheavesObj.{u} X o) :=
    isInitial_of_preservesEmptyColimit.{u, u + 2}
      (F := smallToLargeSheaves.{u} X)
      (fun _ _ q hq ↦ preservesSmallColimits_smallToLargeSheaves hX q hq) hoU
  obtain ⟨e0, h1, h0⟩ := hjInit.exists_hom
    ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u})
  let e : (largeSheaves.{u} X : SSet.{u + 2}).Edge (smallToLargeSheavesObj.{u} X o)
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u}) :=
    SSet.Edge.mk e0 h1 h0
  have hIso : IsIso (homMk e) := by
    refine (isIso_homMk_limitPreservingFunctors_iff (X := U.obj X) (C := spaces.{u + 1}) e).2 fun a ↦ ?_
    obtain ⟨vU, rfl⟩ := SSet.opObjEquiv.symm.surjective a
    obtain ⟨V⟩ := vU
    change IsIso (homMk (e.map ((largeSheaves.{u} X).ι ≫
      evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1})))
    have hTgt : ((largeSheaves.{u} X).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
        ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u}) =
        degenerateLocusFunctor.{u}.app (op ⦋0⦌)
          ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex V)) := by
      change (lTopSheafRestriction.{u} hX ≫ evalLargeSheaf.{u} X V).app (op ⦋0⦌)
        degenerateLocusSheaf.{u} = _
      rw [lTopSheafRestriction_comp_evalLargeSheaf, eval_degenerateLocusSheaf]
    let : (rightMappingSpace V o).KanComplex := rightMappingSpace_kanComplex V o
    obtain ⟨eKan⟩ := kanIso_rightMappingSpace_printedYonedaEvaluation (X := X) V o
    have hSrcEq : ((largeSheaves.{u} X).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
        (smallToLargeSheavesObj.{u} X o) =
        (printedYonedaEmbedding X ≫
          evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
          (ULift.up o) := by
      change (smallToLargeSheaves.{u} X ≫ (largeSheaves.{u} X).ι ≫
        evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌) (ULift.up o) = _
      rw [← Category.assoc, smallToLargeSheaves_ι]
    let K₁ : KanCat.{u + 1} := spaces.vertexEquiv
      ((printedYonedaEmbedding X ≫
        evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌) (ULift.up o))
    let K₂ : KanCat.{u + 1} := KanCat.of (rightMappingSpace V o)
    have : K₁.obj.KanComplex := K₁.property
    have : K₂.obj.KanComplex := K₂.property
    obtain ⟨fKan, hfKan⟩ :=
      surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory.{u + 1} eKan.symm.hom
    have hfKanIso : IsIso (toKanHomotopyCategory.{u + 1}.map fKan) := hfKan ▸ inferInstance
    have hfKanHeq : HasSimplicialHomotopyInverse fKan :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan fKan).1 hfKanIso
    have hSpIso : IsIso (homMk (spacesEdgeOfHom (ObjectProperty.homMk fKan : K₁ ⟶ K₂))) :=
      isIso_homMk_spacesEdgeOfHom (ObjectProperty.homMk fKan : K₁ ⟶ K₂) hfKanHeq
    let eSp : SSet.HomotopyCategory.mk (spaces.ofKan K₁) ≅
        SSet.HomotopyCategory.mk (spaces.ofKan K₂) :=
      asIso (homMk (spacesEdgeOfHom (ObjectProperty.homMk fKan : K₁ ⟶ K₂)))
    have hSrcIso : SSet.HomotopyCategory.mk
        (((largeSheaves.{u} X).ι ≫
          evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
          (smallToLargeSheavesObj.{u} X o)) ≅
        SSet.HomotopyCategory.mk (spaces.ofKan K₂) := by
      have hOf : spaces.ofKan K₁ = ((largeSheaves.{u} X).ι ≫
          evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
          (smallToLargeSheavesObj.{u} X o) := by
        dsimp only [K₁]; rw [spaces.ofKan_vertexEquiv, hSrcEq]
      exact eqToIso (congrArg SSet.HomotopyCategory.mk hOf.symm) ≪≫ eSp
    by_cases hV : IsInitial X V
    · have hTgtFin : IsFinal spaces.{u + 1}
          (((largeSheaves.{u} X).ι ≫
            evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
            ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u})) := by
        rw [hTgt, degenerateLocusFunctor_app_zero]
        simp only [(isDegenerateLTopVertex_etaleSlice_iff hX V).2 hV, ↓reduceIte]
        exact isFinal_onePointSpace.{u + 1}
      have hLContr : HasSimplicialHomotopyInverse (terminal.from (leftMappingSpace V o)) :=
        LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
          (leftMappingSpace_terminal_rlp_of_isInitial V o hV)
      obtain ⟨fRL, hfRL⟩ := exists_hasSimplicialHomotopyInverse_rightMappingSpace_leftMappingSpace V o
      let : (leftMappingSpace V o).KanComplex := leftMappingSpace_kanComplex V o
      let : (⊤_ SSet.{u + 1}).KanComplex := kanComplex_terminal_local.{u + 1}
      have hRContr : HasSimplicialHomotopyInverse (terminal.from (rightMappingSpace V o)) := by
        have hcomp : terminal.from (rightMappingSpace V o) =
            fRL ≫ terminal.from (leftMappingSpace V o) := terminalIsTerminal.hom_ext _ _
        rw [hcomp]
        exact hasSimplicialHomotopyInverse_comp_local hfRL hLContr
      have hSrcFin : IsFinal spaces.{u + 1}
          (((largeSheaves.{u} X).ι ≫
            evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
            (smallToLargeSheavesObj.{u} X o)) :=
        (SimplicialMap.isHFinal_iff_isFinal _).1
          ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso hSrcIso).2
            ((SimplicialMap.isHFinal_iff_isFinal _).2
              (isFinal_spaces_of_hasHomotopyInverse_terminal (W := K₂) hRContr)))
      exact isIso_of_isTerminal
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hSrcFin).isTerminal_homotopyCategory.some
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hTgtFin).isTerminal_homotopyCategory.some _
    · have hTgtInit : IsInitial spaces.{u + 1}
          (((largeSheaves.{u} X).ι ≫
            evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
            ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u})) := by
        rw [hTgt, degenerateLocusFunctor_app_zero]
        have hNotDeg : ¬ IsDegenerateLTopVertex.{u}
            ((etaleSliceFunctor hX).app (op ⦋0⦌) (etaleSliceVertex V)) :=
          fun h ↦ hV ((isDegenerateLTopVertex_etaleSlice_iff hX V).1 h)
        simp only [hNotDeg, ↓reduceIte]
        exact isInitial_emptySpace_spaces.{u + 1}
      have hREmp : IsEmpty (K₂.obj _⦋0⦌) := by
        refine ⟨fun f ↦ hV ?_⟩
        obtain ⟨fEdge⟩ := (nonempty_rightMappingSpace_iff_nonempty_edge V o).1 ⟨f⟩
        have hBotSmall : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦ by
          have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
            ⟨fun x ↦ ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2})).app d x).elim⟩
          exact ⟨PEmpty.{u + 1}, ⟨Equiv.equivPEmpty _⟩⟩
        have hTgtEq : (SSet.yonedaEquiv.symm fEdge.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = o := by
          have h := congrArg SSet.yonedaEquiv fEdge.δ_zero_yonedaEquiv_symm
          rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
            Equiv.apply_symm_apply] at h
          exact h
        have hSrcEq : (SSet.yonedaEquiv.symm fEdge.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = V := by
          have h := congrArg SSet.yonedaEquiv fEdge.δ_one_yonedaEquiv_symm
          rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
            Equiv.apply_symm_apply] at h
          exact h
        have hVInit := isInitial_of_edge_to_isInitial
          (hX.hasSmallUniversalColimits (⊥_ SSet.{u + 1})) (SSet.yonedaEquiv.symm fEdge.edge)
          (hTgtEq.symm ▸ ho)
        exact hSrcEq ▸ hVInit
      have hK2Init : IsInitial spaces.{u + 1} (spaces.ofKan K₂) :=
        isInitial_spaces_of_isEmpty_local (by rw [spaces.vertexEquiv_ofKan]; exact hREmp)
      have hSrcInit : IsInitial spaces.{u + 1}
          (((largeSheaves.{u} X).ι ≫
            evalAtVertex (printedYonedaEvaluationVertex V) spaces.{u + 1}).app (op ⦋0⦌)
            (smallToLargeSheavesObj.{u} X o)) :=
        (SimplicialMap.isHInitial_iff_isInitial _).1
          ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso hSrcIso).2
            ((SimplicialMap.isHInitial_iff_isInitial _).2 hK2Init))
      exact isIso_of_isInitial
        (SimplicialMap.IsHInitial.of_isInitial hSrcInit).isInitial_homotopyCategory.some
        (SimplicialMap.IsHInitial.of_isInitial hTgtInit).isInitial_homotopyCategory.some _
  exact ⟨asIso (homMk e)⟩

private theorem isInitial_degenerateRestriction {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInitial (largeSheaves.{u} X : SSet.{u + 2})
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) degenerateLocusSheaf.{u}) := by
  let : X.Quasicategory := hX.quasicategory
  obtain ⟨o, ho⟩ := exists_isInitial_topos hX
  obtain ⟨e⟩ := nonempty_iso_degenerateRestriction_initial hX ho
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hoU : IsInitial (U.obj X) (ULift.up o : (U.obj X) _⦋0⦌) :=
    (isInitial_iff_isFinal_op (C := U.obj X) (ULift.up o : (U.obj X) _⦋0⦌)).2
      ((isFinal_ulift_iff.{u + 1, u + 2} (x := SSet.opObjEquiv.symm o)).2
        ((isInitial_iff_isFinal_op _).1 ho))
  have hjInit : IsInitial (largeSheaves.{u} X : SSet.{u + 2}) (smallToLargeSheavesObj.{u} X o) :=
    isInitial_of_preservesEmptyColimit.{u, u + 2}
      (F := smallToLargeSheaves.{u} X)
      (fun _ _ q hq ↦ preservesSmallColimits_smallToLargeSheaves hX q hq) hoU
  exact (SimplicialMap.isHInitial_iff_isInitial _).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso e).1
      ((SimplicialMap.isHInitial_iff_isInitial _).2 hjInit))

private theorem isFinal_constFinalRestriction {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsFinal (largeSheaves.{u} X : SSet.{u + 2})
      ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) constFinalLTopSheaf.{u}) := by
  let : X.Quasicategory := hX.quasicategory
  let K : SSet.{u + 2} := (⊥ : (Δ[0] : SSet.{u + 2}).Subcomplex)
  have hKInit : Limits.IsInitial K := SSet.Subcomplex.isInitialBot
  let q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largeSheaves.{u} X : SSet.{u + 2}) :=
    SSet.const ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) constFinalLTopSheaf.{u})
  have hlim : IsLimitDiagram q := by
    apply isLimitDiagram_largeSheaves_of_evaluation
    intro x
    apply (isLimitDiagram_iff_isFinal_of_isInitial hKInit _).2
    have hq' : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q =
        SSet.const ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) constFinalLTopSheaf.{u}) :=
      SSet.comp_const _ _
    rw [← Category.assoc, hq', SSet.const_comp, SSet.yonedaEquiv_const]
    have hx : x = printedYonedaEvaluationVertex (SSet.opObjEquiv x.down) := by
      apply ULift.ext; exact (Equiv.symm_apply_apply SSet.opObjEquiv x.down).symm
    rw [hx]
    change IsFinal spaces.{u + 1}
      ((lTopSheafRestriction.{u} hX ≫
        evalLargeSheaf.{u} X (SSet.opObjEquiv x.down)).app (op ⦋0⦌)
        constFinalLTopSheaf.{u})
    rw [lTopSheafRestriction_comp_evalLargeSheaf, eval_constFinalLTopSheaf]
    exact isFinal_onePointSpace.{u + 1}
  have hfin := (isLimitDiagram_iff_isFinal_of_isInitial hKInit q).1 hlim
  have hq' : simplicialJoinInl (Δ[0] : SSet.{u + 2}) K ≫ q =
      SSet.const ((lTopSheafRestriction.{u} hX).app (op ⦋0⦌) constFinalLTopSheaf.{u}) :=
    SSet.comp_const _ _
  rw [hq', SSet.yonedaEquiv_const] at hfin
  exact hfin

/-- **Universality of `Deg ⟶ 1`.** The morphism `degenerateToTerminalEdge : Deg ⟶ 1` in
`lTopSheaves.{u}` is universal (`IsUniversalLTopSheafMorphism`): for every geometric morphism
`f : Y ⟶ X`, both vertical edges `θ_f(Deg)` (initial to initial) and `θ_f(1)` (final to final) of
`inducedLTopSquare f degenerateToTerminalEdge` are equivalences. -/
theorem isUniversalLTopSheafMorphism_degenerateToTerminal :
    IsUniversalLTopSheafMorphism.{u} degenerateToTerminalEdge.{u} := by
  rw [isUniversalLTopSheafMorphism_iff]
  intro X Y f
  let : X.Quasicategory := f.targetTopos.quasicategory
  let : Y.Quasicategory := f.sourceTopos.quasicategory
  let L := (largeGeometricMorphism.{u} f).inverseImage
  have hSides := isSquareWithSides_inducedLTopSquare f degenerateToTerminalEdge.{u}
  have hVert0 : IsEquivalenceEdge
      (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫
        inducedLTopSquare.{u} f degenerateToTerminalEdge.{u}) := by
    change IsEquivalenceEdge
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        inducedLTopSquare.{u} f degenerateToTerminalEdge.{u})
    rw [← hSides.top, IsEquivalenceEdge, Equiv.apply_symm_apply]
    have hSrcInit : IsInitial (largeSheaves.{u} Y : SSet.{u + 2})
        (L.app (op ⦋0⦌) ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌)
          (edgeSrc degenerateToTerminalEdge.{u}))) := by
      rw [edgeSrc_degenerateToTerminalEdge]
      exact isInitial_of_preservesEmptyColimit.{u, u + 2} (F := L)
        (fun _ _ q hq ↦ (largeGeometricMorphism.{u} f).adjunction.isColimitDiagram_comp q hq)
        (isInitial_degenerateRestriction f.targetTopos)
    have hTgtInit : IsInitial (largeSheaves.{u} Y : SSet.{u + 2})
        ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌)
          (edgeSrc degenerateToTerminalEdge.{u})) := by
      rw [edgeSrc_degenerateToTerminalEdge]
      exact isInitial_degenerateRestriction f.sourceTopos
    have hKey : ∀ {a b : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌}
        (e : (largeSheaves.{u} Y : SSet.{u + 2}).Edge a b),
        IsInitial (largeSheaves.{u} Y : SSet.{u + 2}) a →
        IsInitial (largeSheaves.{u} Y : SSet.{u + 2}) b →
        IsIso (homMk (SSet.Edge.mk' e.edge)) := by
      intro a b e ha hb
      have hI1 : IsInitial (largeSheaves.{u} Y : SSet.{u + 2}) ((largeSheaves.{u} Y).toSSet.δ 1 e.edge) :=
        e.src_eq.symm ▸ ha
      have hI2 : IsInitial (largeSheaves.{u} Y : SSet.{u + 2}) ((largeSheaves.{u} Y).toSSet.δ 0 e.edge) :=
        e.tgt_eq.symm ▸ hb
      exact isIso_of_isInitial
        (SimplicialMap.IsHInitial.of_isInitial hI1).isInitial_homotopyCategory.some
        (SimplicialMap.IsHInitial.of_isInitial hI2).isInitial_homotopyCategory.some _
    exact hKey _ hSrcInit hTgtInit
  have hVert1 : IsEquivalenceEdge
      (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫
        inducedLTopSquare.{u} f degenerateToTerminalEdge.{u}) := by
    change IsEquivalenceEdge
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        inducedLTopSquare.{u} f degenerateToTerminalEdge.{u})
    rw [← hSides.bottom, IsEquivalenceEdge, Equiv.apply_symm_apply]
    have hSrcFin : IsFinal (largeSheaves.{u} Y : SSet.{u + 2})
        (L.app (op ⦋0⦌) ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌)
          (edgeTgt degenerateToTerminalEdge.{u}))) := by
      rw [edgeTgt_degenerateToTerminalEdge]
      exact (largeGeometricMorphism.{u} f).leftExact.isFinal_image
        (isFinal_constFinalRestriction f.targetTopos)
    have hTgtFin : IsFinal (largeSheaves.{u} Y : SSet.{u + 2})
        ((lTopSheafRestriction.{u} f.sourceTopos).app (op ⦋0⦌)
          (edgeTgt degenerateToTerminalEdge.{u})) := by
      rw [edgeTgt_degenerateToTerminalEdge]
      exact isFinal_constFinalRestriction f.sourceTopos
    have hKey : ∀ {a b : (largeSheaves.{u} Y : SSet.{u + 2}) _⦋0⦌}
        (e : (largeSheaves.{u} Y : SSet.{u + 2}).Edge a b),
        IsFinal (largeSheaves.{u} Y : SSet.{u + 2}) a →
        IsFinal (largeSheaves.{u} Y : SSet.{u + 2}) b →
        IsIso (homMk (SSet.Edge.mk' e.edge)) := by
      intro a b e ha hb
      have hF1 : IsFinal (largeSheaves.{u} Y : SSet.{u + 2}) ((largeSheaves.{u} Y).toSSet.δ 1 e.edge) :=
        e.src_eq.symm ▸ ha
      have hF2 : IsFinal (largeSheaves.{u} Y : SSet.{u + 2}) ((largeSheaves.{u} Y).toSSet.δ 0 e.edge) :=
        e.tgt_eq.symm ▸ hb
      exact isIso_of_isTerminal
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hF1).isTerminal_homotopyCategory.some
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hF2).isTerminal_homotopyCategory.some _
    exact hKey _ hSrcFin hTgtFin
  exact UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical _ hVert0 hVert1

/-- **Non-invertibility of `Deg ⟶ 1`.** The universal morphism `degenerateToTerminalEdge : Deg ⟶ 1`
is NOT an equivalence in `lTopSheaves.{u}`: at `spaces.{u}` it evaluates to the map
`emptySpace ⟶ onePointSpace`, which admits no inverse. -/
theorem not_isEquivalenceEdge_degenerateToTerminal :
    ¬ IsEquivalenceEdge degenerateToTerminalEdge.{u} := by
  intro hEq
  have hEv : IsEquivalenceEdge
      (degenerateToTerminalEdge.{u} ≫ lTopSheaves.{u}.ι ≫
        evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}) :=
    IsEquivalenceEdge.comp_functor hEq _
  let e := lTopEdgeAt.{u} degenerateToTerminalEdge.{u} spacesLTopVertex.{u}
  have heEq : SSet.yonedaEquiv.symm e.edge =
      degenerateToTerminalEdge.{u} ≫ lTopSheaves.{u}.ι ≫
        evalAtVertex spacesLTopVertex.{u} spaces.{u + 1} := by
    dsimp only [e, lTopEdgeAt]
    rw [SSet.Edge.map_edge]
    change SSet.yonedaEquiv.symm
      ((lTopSheaves.{u}.ι ≫ evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋1⦌)
        (SSet.yonedaEquiv degenerateToTerminalEdge.{u})) = _
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  rw [← heEq, IsEquivalenceEdge, Equiv.apply_symm_apply] at hEv
  have hIsoE : IsIso (homMk e) := by
    have key : ∀ {a b : spaces.{u + 1} _⦋0⦌} (e' : spaces.{u + 1}.Edge a b),
        IsIso (homMk (SSet.Edge.mk' e'.edge)) → IsIso (homMk e') := by
      intro a b e' h
      rcases e' with ⟨edge', rfl, rfl⟩
      exact h
    exact key e hEv
  have hSrc : ((lTopSheaves.{u}.ι ≫ evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋0⦌)
      (edgeSrc degenerateToTerminalEdge.{u})) = spaces.ofKan presheaves.emptySpace.{u + 1} := by
    rw [edgeSrc_degenerateToTerminalEdge, eval_degenerateLocusSheaf,
      degenerateLocusFunctor_at_spaces]
  have hTgt : ((lTopSheaves.{u}.ι ≫ evalAtVertex spacesLTopVertex.{u} spaces.{u + 1}).app (op ⦋0⦌)
      (edgeTgt degenerateToTerminalEdge.{u})) = spaces.ofKan onePointSpace.{u + 1} := by
    rw [edgeTgt_degenerateToTerminalEdge, eval_constFinalLTopSheaf]
  let invHom := inv (homMk e)
  obtain ⟨eInv, -⟩ := exists_edge_of_homotopyCategory_hom invHom
  let g := spacesHom eInv
  have hObjMk : ∀ x : spaces.{u + 1} _⦋0⦌,
      SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk x) = x := fun x ↦
    Equiv.apply_symm_apply SSet.HomotopyCategory.objEquiv x
  have hPt : (spaces.vertexEquiv _).obj _⦋0⦌ :=
    g.hom.app (op ⦋0⦌) (cast (by
      change PUnit.{u + 2} = (spaces.vertexEquiv _).obj _⦋0⦌
      rw [hObjMk, hTgt, spaces.vertexEquiv_ofKan]; rfl) PUnit.unit)
  rw [hObjMk, hSrc, spaces.vertexEquiv_ofKan] at hPt
  exact PEmpty.elim hPt

/-- The degenerate slice ∞-topos `spaces_{/∅}` over the empty space. -/
def spacesOverEmpty : SSet.{u + 1} :=
  fixedTargetArrowFiber (SSet.const (spaces.ofKan presheaves.emptySpace.{u}))

theorem isInfinityTopos_spacesOverEmpty : IsInfinityTopos.{u, u + 1} spacesOverEmpty.{u} :=
  isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u}
    (spaces.ofKan presheaves.emptySpace.{u})

/-- The moving geometric morphism `spaces_{/∅} ⟶ spaces.{u}` from the degenerate slice into
`spaces.{u}`. -/
def emptySliceToSpaces : GeometricMorphism.{u, u + 1} spacesOverEmpty.{u} spaces.{u} :=
  (isInfinityTopos_spacesOverEmpty.{u}.nonempty_geometricMorphism_to_spaces).some

/-- `degenerateLocusFunctor` evaluates to `onePointSpace` on the étale slice over `∅ ∈ spaces.{u}`,
contrasting with `degenerateLocusFunctor_at_spaces` (`emptySpace` at `spaces.{u}`). -/
theorem degenerateLocus_at_emptyEtaleSlice :
    degenerateLocusFunctor.{u}.app (op ⦋0⦌)
      ((etaleSliceFunctor isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
        (etaleSliceVertex (spaces.ofKan presheaves.emptySpace.{u}))) =
      spaces.ofKan onePointSpace.{u + 1} := by
  rw [degenerateLocusFunctor_app_zero]
  simp only [(isDegenerateLTopVertex_etaleSlice_iff isInfinityTopos_spaces.{u} _).2
    isInitial_emptySpace_spaces.{u}, ↓reduceIte]

/-- **Non-invertible moving-sections control.** Exercises the full `EtaleRepresentabilityTransport`
pipeline on the non-invertible universal sheaf morphism `degenerateToTerminalEdge : Deg ⟶ 1`
along the moving geometric morphism `emptySliceToSpaces : spaces_{/∅} ⟶ spaces.{u}`:
`Deg` is genuinely non-constant (`emptySpace` at `spaces`, `onePointSpace` at the empty slice),
`Deg ⟶ 1` is universal with essentially `u`-small fibers yet NOT an equivalence, and pullback
transport represents the transported fiber by `f^* U` with the tautological generator property. -/
theorem example_degenerate_moving_sections_transport :
    let f := emptySliceToSpaces.{u}
    let α := degenerateToTerminalEdge.{u}
    let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
    let : spacesOverEmpty.{u}.Quasicategory := isInfinityTopos_spacesOverEmpty.{u}.quasicategory
    let L := (largeGeometricMorphism.{u} f).inverseImage
    ¬ IsEquivalenceEdge α ∧
    IsUniversalLTopSheafMorphism.{u} α ∧
    HasEssentiallySmallFibersOnLTop.{u} α ∧
    degenerateLocusFunctor.{u}.app (op ⦋0⦌) spacesLTopVertex.{u} =
      spaces.ofKan presheaves.emptySpace.{u + 1} ∧
    degenerateLocusFunctor.{u}.app (op ⦋0⦌)
      ((etaleSliceFunctor isInfinityTopos_spaces.{u}).app (op ⦋0⦌)
        (etaleSliceVertex (spaces.ofKan presheaves.emptySpace.{u}))) =
      spaces.ofKan onePointSpace.{u + 1} ∧
    ∃ (W : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌)
      (U : spaces.{u} _⦋0⦌)
      (sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (largeSheaves.{u} spacesOverEmpty.{u} : SSet.{u + 2})),
      IsPullbackSquare sq ∧
      Nonempty (SSet.HomotopyCategory.mk W ≅
        SSet.HomotopyCategory.mk (smallToLargeSheavesObj.{u} spaces.{u} U)) ∧
      Nonempty (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ≅
        SSet.HomotopyCategory.mk
          (smallToLargeSheavesObj.{u} spacesOverEmpty.{u} (f.inverseImage.app (op ⦋0⦌) U))) ∧
      (∀ V : spacesOverEmpty.{u} _⦋0⦌,
        let : (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) U)).KanComplex :=
          rightMappingSpace_kanComplex V (f.inverseImage.app (op ⦋0⦌) U)
        IsPullbackSquare (sq ≫ evalLargeSheaf.{u} spacesOverEmpty.{u} V) ∧
        Nonempty (SSet.HomotopyCategory.mk
            ((evalLargeSheaf.{u} spacesOverEmpty.{u} V).app (op ⦋0⦌) (L.app (op ⦋0⦌) W)) ≅
          SSet.HomotopyCategory.mk
            (spaces.ofKan (KanCat.of (rightMappingSpace V (f.inverseImage.app (op ⦋0⦌) U)))))) ∧
      ∃ r : (evalLargeSheafπ₀.{u} spacesOverEmpty.{u} (f.inverseImage.app (op ⦋0⦌) U)).obj
          (SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W)),
        ∀ B, Function.Bijective
          (fun k : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) W) ⟶ SSet.HomotopyCategory.mk B ↦
            (evalLargeSheafπ₀.{u} spacesOverEmpty.{u} (f.inverseImage.app (op ⦋0⦌) U)).map k r) := by
  let f := emptySliceToSpaces.{u}
  let α := degenerateToTerminalEdge.{u}
  let : spaces.{u}.Quasicategory := isInfinityTopos_spaces.{u}.quasicategory
  let : spacesOverEmpty.{u}.Quasicategory := isInfinityTopos_spacesOverEmpty.{u}.quasicategory
  have hNotEq : ¬ IsEquivalenceEdge α := not_isEquivalenceEdge_degenerateToTerminal.{u}
  have hUniv : IsUniversalLTopSheafMorphism.{u} α :=
    isUniversalLTopSheafMorphism_degenerateToTerminal.{u}
  have hSmall : HasEssentiallySmallFibersOnLTop.{u} α :=
    hasEssentiallySmallFibersOnLTop_degenerateToTerminal.{u}
  have htFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      (terminalLargeSheaf.{u} spaces.{u}) :=
    isFinal_terminalLargeSheaf.{u} spaces.{u}
  have hGFin : IsFinal (largeSheaves.{u} spaces.{u} : SSet.{u + 2})
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α)) := by
    rw [edgeTgt_degenerateToTerminalEdge]
    exact isFinal_constFinalRestriction f.targetTopos
  obtain ⟨ηe, hη1, hη0⟩ := hGFin.exists_hom (terminalLargeSheaf.{u} spaces.{u})
  let η : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}).Edge (terminalLargeSheaf.{u} spaces.{u})
      ((lTopSheafRestriction.{u} f.targetTopos).app (op ⦋0⦌) (edgeTgt α)) :=
    SSet.Edge.mk ηe hη1 hη0
  obtain ⟨W, s, p, v, hs, hsq⟩ := exists_fiberPullbackSquare α f.targetTopos η
  obtain ⟨U, ⟨eW⟩⟩ := exists_representingObject_of_fiberPullbackSquare hSmall f.targetTopos htFin hs hsq
  obtain ⟨sq, topComp, botComp, hsqPb, -, hLtFin, -, -⟩ :=
    exists_transportedPullbackSquare hUniv f htFin hs hsq
  obtain ⟨Y_W⟩ := nonempty_corepresentableBy_of_iso_smallToLargeSheaves eW
  let q : (evalLargeSheafπ₀.{u} spaces.{u} U).obj (SSet.HomotopyCategory.mk W) := Y_W.homEquiv (𝟙 _)
  have hq : ∀ B : (largeSheaves.{u} spaces.{u} : SSet.{u + 2}) _⦋0⦌,
      Function.Bijective
        (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦
          (evalLargeSheafπ₀.{u} spaces.{u} U).map h q) := by
    intro B
    have hfun : (fun h : SSet.HomotopyCategory.mk W ⟶ SSet.HomotopyCategory.mk B ↦
        (evalLargeSheafπ₀.{u} spaces.{u} U).map h q) = Y_W.homEquiv := by
      funext h; dsimp only [q]; rw [← Y_W.homEquiv_comp, Category.id_comp]
    rw [hfun]; exact Y_W.homEquiv.bijective
  obtain ⟨r, hCorep, -, -⟩ :=
    exists_transportedGenerator_corepresentable_and_tautological f q hq
  refine ⟨hNotEq, hUniv, hSmall, degenerateLocusFunctor_at_spaces.{u},
    degenerateLocus_at_emptyEtaleSlice.{u}, W, U, sq, hsqPb, ⟨eW⟩,
    nonempty_iso_transportedRepresenting f eW, fun V ↦ ?_, r, hCorep⟩
  have hObjV := exists_objectwiseFiberIso_rightMappingSpace f eW hsqPb hLtFin V
  exact ⟨hObjV.1, hObjV.2.2⟩

end

end HigherToposTheory.Examples.EtaleRepresentabilityTransport
