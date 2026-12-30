module

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresheaf
import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial
import HigherToposTheory.Chapter5.LiteralPresentableSections
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.AccessibleBousfieldLocalizationsUnconditional
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
# Moving examples for unconditional HTT Proposition A.3.7.8

Concrete, non-vacuous witnesses exercising
`HigherToposTheory.Chapter6.AccessibleBousfieldLocalizationsUnconditional`:

1. **Non-`SSet` moving witness — projective simplicial presheaves on the walking arrow `Fin 2`:**
   Applies the unconditional HTT Proposition A.3.7.8 theorem
   (`exists_bousfieldLocalization_of_accessibleLocalization`) directly to the left proper
   combinatorial simplicial model category `(Fin 2)ᵒᵖ ⥤ SSet.{0}` (with the projective
   Kan–Quillen model structure) without supplying any accessibility hypothesis for its bifibrant
   nerve. Inverting the representable arrow `repArrow : y(0) ⟶ y(1)` produces a left proper
   combinatorial simplicial left Bousfield localization `A'` in which:
   - `repArrow` is a weak equivalence in `A'` but NOT a weak equivalence in the original projective
     Kan–Quillen model structure;
   - the constant terminal diagram `constPointDiagram` is fibrant in `A'`;
   - the moving diagram `movingArrowDiagram = (pt → Bool)` is fibrant in the original projective
     model structure but NOT fibrant in `A'`.

2. **Truncated Kan–Quillen localizations of `SSet.{0}` (unconditional):**
   Applies `exists_bousfieldLocalization_of_accessibleLocalization` directly to `SSet.{0}` for
   every `n ≥ -2` without using `isIndAccessible_spaces`, obtaining a left proper combinatorial
   simplicial localization whose fibrant objects are the `n`-truncated Kan complexes, and verifies
   that the discrete two-point simplicial set is fibrant for `n = 0` and not for `n = -1`.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.BifibrantNerve HigherToposTheory.IsInfinityTopos Limits MonoidalClosed
open MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace AccessibleBousfieldLocalizationsUnconditionalExamples

/-! ### Shared Kan–Quillen separation tool -/

private abbrev twoPointSet : SSet.{0} := (Functor.const _).obj Bool

private instance : twoPointSet.KanComplex := kanComplex_const Bool

private def constBoolMap (X : SSet.{0}) (b : Bool) : X ⟶ twoPointSet where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private theorem kan_isCofibrant (X : SSet.{0}) :
    letI := kanQuillenModelCategory.{0}
    IsCofibrant X := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  exact (isCofibrant_iff X).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

/-- If two maps `Y ⟶ Bool` agree after precomposition with `f : X ⟶ Y` but differ on some vertex
of `Y`, then `f` is not a Kan–Quillen weak equivalence. -/
private theorem not_kanWeakEquivalence_of_twoPointSet_separator
    {X Y : SSet.{0}} (f : X ⟶ Y) (g₁ g₂ : Y ⟶ twoPointSet)
    (hcomp : f ≫ g₁ = f ≫ g₂) (x : Y _⦋0⦌)
    (hneq : g₁.app (op ⦋0⦌) x ≠ g₂.app (op ⦋0⦌) x) :
    letI := kanQuillenModelCategory.{0}
    ¬ weakEquivalences SSet.{0} f := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  let : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf _
  intro hf
  have hQiso : IsIso ((weakEquivalences SSet.{0}).Q.map f) :=
    Localization.inverts (weakEquivalences SSet.{0}).Q (weakEquivalences SSet.{0}) f hf
  have hQeq : (weakEquivalences SSet.{0}).Q.map g₁ = (weakEquivalences SSet.{0}).Q.map g₂ := by
    rw [← cancel_epi ((weakEquivalences SSet.{0}).Q.map f), ← Functor.map_comp,
      ← Functor.map_comp, hcomp]
  let xMap : (Δ[0] : SSet.{0}) ⟶ Y := SSet.yonedaEquiv.symm x
  have hQeq0 : (weakEquivalences SSet.{0}).Q.map (xMap ≫ g₁) =
      (weakEquivalences SSet.{0}).Q.map (xMap ≫ g₂) := by
    rw [Functor.map_comp, Functor.map_comp, hQeq]
  have : IsCofibrant (Δ[0] : SSet.{0}) := kan_isCofibrant Δ[0]
  have : IsFibrant twoPointSet := (isFibrant_iff twoPointSet).2 (kanComplex_const Bool)
  let T := simplicialSetTensorCotensor.{0}
  have hT := simplicialSetTensorCotensor_isModelCompatible.{0}
  have hmapEq : (weakEquivalences SSet.{0}).Q.map
      (T.mappingVertexEquiv Δ[0] twoPointSet (simplicialHomVertex (xMap ≫ g₁))) =
    (weakEquivalences SSet.{0}).Q.map
      (T.mappingVertexEquiv Δ[0] twoPointSet (simplicialHomVertex (xMap ≫ g₂))) := by
    rw [T.mappingVertexEquiv_simplicialHomVertex, T.mappingVertexEquiv_simplicialHomVertex]
    exact hQeq0
  obtain ⟨w⟩ := T.mappingEdge_of_map_eq hT Δ[0] twoPointSet (weakEquivalences SSet.{0}).Q hmapEq
  let wMap : (Δ[1] : SSet.{0}) ⟶ (ihom (Δ[0] : SSet.{0})).obj twoPointSet :=
    SSet.yonedaEquiv.symm w.edge
  let h1 : (Δ[0] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ twoPointSet :=
    MonoidalClosed.uncurry wMap
  let ptToTensor : (Δ[1] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) :=
    { app d := ↾fun u ↦ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), u)
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro u
        exact Prod.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) rfl }
  let s : (Δ[1] : SSet.{0}) ⟶ twoPointSet := ptToTensor ≫ h1
  have hface (i : Fin 2) (g : (Δ[0] : SSet.{0}) ⟶ twoPointSet)
      (hw : ((ihom (Δ[0] : SSet.{0})).obj twoPointSet).δ i w.edge = simplicialHomVertex g) :
      stdSimplex.δ i ≫ s = g := by
    have hδ : stdSimplex.δ i ≫ wMap =
        SSet.yonedaEquiv.symm (simplicialHomVertex g) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rw [← hw]
      change ((ihom (Δ[0] : SSet.{0})).obj twoPointSet).map (SimplexCategory.δ i).op
        (SSet.yonedaEquiv wMap) = ((ihom (Δ[0] : SSet.{0})).obj twoPointSet).δ i w.edge
      rw [Equiv.apply_symm_apply]
      rfl
    have hunc : ((Δ[0] : SSet.{0}) ◁ stdSimplex.δ i) ≫ h1 =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (simplicialHomVertex g)) := by
      dsimp [h1]
      rw [← MonoidalClosed.uncurry_natural_left, hδ]
    let ptToTensor0 : (Δ[0] : SSet.{0}) ⟶ (Δ[0] : SSet.{0}) ⊗ (Δ[0] : SSet.{0}) :=
      { app d' := ↾fun u' ↦ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), u')
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; intro u'
          exact Prod.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) rfl }
    have hpt : stdSimplex.δ i ≫ ptToTensor = ptToTensor0 ≫ ((Δ[0] : SSet.{0}) ◁ stdSimplex.δ i) := by
      apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro u'
      exact Prod.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) rfl
    let unitToPoint : (Δ[0] : SSet.{0}) ⟶ 𝟙_ SSet.{0} :=
      { app _ := ↾fun _ ↦ PUnit.unit, naturality _ _ _ := rfl }
    have hsim_eq : SSet.yonedaEquiv.symm (simplicialHomVertex g) =
        unitToPoint ≫ eHomEquiv SSet.{0} g := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have heHom_eq : MonoidalClosed.uncurry (eHomEquiv SSet.{0} g) =
        (ρ_ (Δ[0] : SSet.{0})).hom ≫ g := by
      change MonoidalClosed.uncurry (MonoidalClosed.curry ((ρ_ (Δ[0] : SSet.{0})).hom ≫ g)) = _
      exact MonoidalClosed.uncurry_curry _
    have hunc_g : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (simplicialHomVertex g)) =
        ((Δ[0] : SSet.{0}) ◁ unitToPoint) ≫ (ρ_ (Δ[0] : SSet.{0})).hom ≫ g := by
      rw [hsim_eq, MonoidalClosed.uncurry_natural_left, heHom_eq]
    calc stdSimplex.δ i ≫ s
        = (stdSimplex.δ i ≫ ptToTensor) ≫ h1 := (Category.assoc _ _ _).symm
      _ = ptToTensor0 ≫ ((Δ[0] : SSet.{0}) ◁ stdSimplex.δ i) ≫ h1 := by rw [hpt, Category.assoc]
      _ = ptToTensor0 ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (simplicialHomVertex g)) := by
            rw [hunc]
      _ = ptToTensor0 ≫ ((Δ[0] : SSet.{0}) ◁ unitToPoint) ≫ (ρ_ (Δ[0] : SSet.{0})).hom ≫ g := by
            rw [hunc_g]
      _ = g := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro u
            have hpt_u : u = stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
              stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
            rw [hpt_u]; rfl
  have h0 : stdSimplex.δ (1 : Fin 2) ≫ s = xMap ≫ g₁ := hface 1 (xMap ≫ g₁) w.src_eq
  have h1' : stdSimplex.δ (0 : Fin 2) ≫ s = xMap ≫ g₂ := hface 0 (xMap ≫ g₂) w.tgt_eq
  have heq : s.app (op ⦋0⦌) ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      s.app (op ⦋0⦌) ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) := by
    have hn1 := ConcreteCategory.congr_hom (s.naturality (SimplexCategory.δ (1 : Fin 2)).op)
      (SSet.yonedaEquiv (𝟙 Δ[1]))
    have hn0 := ConcreteCategory.congr_hom (s.naturality (SimplexCategory.δ (0 : Fin 2)).op)
      (SSet.yonedaEquiv (𝟙 Δ[1]))
    have hd1 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 Δ[1])) =
        (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) :=
      stdSimplex.objEquiv.injective (by
        change SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (1 : Fin 2)
        simp)
    have hd0 : (Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 Δ[1])) =
        (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) :=
      stdSimplex.objEquiv.injective (by
        change SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋0⦌ ≫ SimplexCategory.δ (0 : Fin 2)
        simp)
    change s.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 Δ[1]))) =
      s.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) at hn1
    change s.app (op ⦋0⦌) ((Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (𝟙 Δ[1]))) =
      s.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) at hn0
    rw [hd1] at hn1
    rw [hd0] at hn0
    exact hn1.trans hn0.symm
  have hv1 : (xMap ≫ g₁).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) = g₁.app (op ⦋0⦌) x := by
    change g₁.app (op ⦋0⦌) (xMap.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) = g₁.app (op ⦋0⦌) x
    have hx : xMap.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) = x := SSet.yonedaEquiv.apply_symm_apply x
    rw [hx]
  have hv2 : (xMap ≫ g₂).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) = g₂.app (op ⦋0⦌) x := by
    change g₂.app (op ⦋0⦌) (xMap.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) = g₂.app (op ⦋0⦌) x
    have hx : xMap.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) = x := SSet.yonedaEquiv.apply_symm_apply x
    rw [hx]
  have hs1 := ConcreteCategory.congr_hom (NatTrans.congr_app h0 (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Δ[0]))
  have hs2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1' (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Δ[0]))
  exact hneq (hv1.symm.trans (hs1.symm.trans (heq.trans (hs2.trans hv2))))

/-! ### 1. Non-`SSet` moving witness: projective simplicial presheaves on `Fin 2` -/

section WalkingArrowPresheaves

private abbrev ArrowPresheaves := (Fin 2)ᵒᵖ ⥤ SSet.{0}

local instance : ModelCategory ArrowPresheaves :=
  projectiveKanQuillenModelCategory (Fin 2)ᵒᵖ

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} ArrowPresheaves :=
  WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory (Fin 2)ᵒᵖ

private theorem arrowPresheaves_combinatorial :
    IsCombinatorialModelCategory.{0} ArrowPresheaves := by
  let : IsLocallyPresentable.{0} ArrowPresheaves :=
    WeakExponentialLimit.Dugger.projectiveLocallyPresentable (Fin 2)
  let : IsSmall.{0} SSet.modelCategoryQuillen.I.{0} := KanModelStructure.combinatorial.{0}.2.1
  exact IsCombinatorialModelCategory.of_rlp
    (I := projectiveGenerators (Fin 2)ᵒᵖ SSet.modelCategoryQuillen.I.{0})
    (J := projectiveGenerators (Fin 2)ᵒᵖ SSet.modelCategoryQuillen.J.{0})
    (WeakExponentialLimit.Dugger.projectiveBoundary_rlp (Fin 2))
    (by rw [projectiveGenerators_rlp, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp])

private theorem arrowPresheaves_leftProper : IsLeftProper ArrowPresheaves :=
  WeakExponentialLimit.Dugger.projectiveLeftProper (Fin 2)

private theorem arrowPresheaves_simplicial :
    IsSimplicialModelCategory.{0} ArrowPresheaves :=
  WeakExponentialLimit.Dugger.projectivePresheaf_isSimplicialModelCategory (Fin 2)ᵒᵖ

private abbrev unitSSet : SSet.{0} := 𝟙_ SSet.{0}

private abbrev freeRep (c : (Fin 2)ᵒᵖ) : ArrowPresheaves :=
  (evaluationLeftAdjoint SSet.{0} c).obj unitSSet

private theorem freeRep_isCofibrant (c : (Fin 2)ᵒᵖ) : IsCofibrant (freeRep c) := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  have : (evaluationLeftAdjoint SSet.{0} c).IsLeftAdjoint :=
    (evaluationAdjunctionRight SSet.{0} c).isLeftAdjoint
  have hInit : IsInitial ((evaluationLeftAdjoint SSet.{0} c).obj (⊥_ SSet.{0})) :=
    initialIsInitial.isInitialObj (evaluationLeftAdjoint SSet.{0} c)
  have hMap : initial.to (freeRep c) =
      (hInit.uniqueUpToIso initialIsInitial).inv ≫
        (evaluationLeftAdjoint SSet.{0} c).map (initial.to unitSSet) :=
    initialIsInitial.hom_ext _ _
  rw [hMap]
  refine ((trivialFibrations ArrowPresheaves).llp.cancel_left_of_respectsIso _ _).2 ?_
  intro X Y p hp
  dsimp only [freeRep]
  rw [(evaluationAdjunctionRight SSet.{0} c).hasLiftingProperty_iff]
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have hpc : trivialFibrations SSet.{0} (p.app c) := by
    refine ⟨?_, ?_⟩
    · have hpf := hp.1
      rw [projectiveKanQuillenModelCategory_fibrations] at hpf
      exact hpf c
    · have hpw := hp.2
      rw [projectiveKanQuillenModelCategory_weakEquivalences] at hpw
      exact hpw c
  exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations SSet.{0}) _ _
    ((cofibration_iff _).1 ((isCofibrant_iff unitSSet).1 (kan_isCofibrant unitSSet))) hpc

private theorem isFibrant_iff_pointwiseKan (F : ArrowPresheaves) :
    IsFibrant F ↔ ∀ c : (Fin 2)ᵒᵖ, (F.obj c).KanComplex := by
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
  constructor
  · intro h c
    let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    have ht : IsTerminal ((⊤_ ArrowPresheaves).obj c) :=
      terminalIsTerminal.isTerminalObj ((evaluation (Fin 2)ᵒᵖ SSet.{0}).obj c)
    have hEq : (terminal.from F).app c =
        terminal.from (F.obj c) ≫ (terminalIsTerminal.uniqueUpToIso ht).hom :=
      ht.hom_ext _ _
    have hf : fibrations SSet.{0} (terminal.from (F.obj c)) := by
      have hc := h c
      rw [hEq] at hc
      exact ((fibrations SSet.{0}).cancel_right_of_respectsIso _ _).1 hc
    exact (isFibrant_iff (F.obj c)).1 ((HomotopicalAlgebra.isFibrant_iff _).2 ((fibration_iff _).2 hf))
  · intro h c
    let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    have ht : IsTerminal ((⊤_ ArrowPresheaves).obj c) :=
      terminalIsTerminal.isTerminalObj ((evaluation (Fin 2)ᵒᵖ SSet.{0}).obj c)
    have hEq : (terminal.from F).app c =
        terminal.from (F.obj c) ≫ (terminalIsTerminal.uniqueUpToIso ht).hom :=
      ht.hom_ext _ _
    rw [hEq]
    have : IsFibrant (F.obj c) := (isFibrant_iff (F.obj c)).2 (h c)
    exact ((fibrations SSet.{0}).cancel_right_of_respectsIso _ _).2
      ((fibration_iff _).1 ((HomotopicalAlgebra.isFibrant_iff _).1 inferInstance))

private theorem kanComplex_of_iso {X Y : SSet.{0}} (e : X ≅ Y) (hY : Y.KanComplex) :
    X.KanComplex := by
  let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
  have : IsFibrant Y := (isFibrant_iff Y).2 hY
  have hf : fibrations SSet.{0} (terminal.from X) := by
    have hEq : terminal.from X = e.hom ≫ terminal.from Y := terminal.hom_ext _ _
    rw [hEq]
    exact ((fibrations SSet.{0}).cancel_left_of_respectsIso _ _).2
      ((fibration_iff _).1 ((HomotopicalAlgebra.isFibrant_iff _).1 inferInstance))
  exact (isFibrant_iff X).1 ((HomotopicalAlgebra.isFibrant_iff _).2 ((fibration_iff _).2 hf))

private theorem kanComplex_unitSSet : unitSSet.KanComplex :=
  kanComplex_of_iso
    { hom := { app _ := ↾fun _ ↦ PUnit.unit, naturality _ _ _ := rfl }
      inv := { app _ := ↾fun _ ↦ PUnit.unit, naturality _ _ _ := rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
    (kanComplex_const PUnit)

private theorem freeRep_isFibrant (c : (Fin 2)ᵒᵖ) : IsFibrant (freeRep c) := by
  rw [isFibrant_iff_pointwiseKan]
  intro d
  by_cases h : Nonempty (c ⟶ d)
  · obtain ⟨f⟩ := h
    let iso : (freeRep c).obj d ≅ unitSSet :=
      { hom := Sigma.desc fun _ ↦ 𝟙 unitSSet
        inv := Sigma.ι (fun _ : c ⟶ d ↦ unitSSet) f
        hom_inv_id := by
          change Sigma.desc (fun _ : c ⟶ d ↦ 𝟙 unitSSet) ≫
            Sigma.ι (fun _ : c ⟶ d ↦ unitSSet) f = 𝟙 _
          apply Sigma.hom_ext; intro g
          rw [Subsingleton.elim g f]
          simp
        inv_hom_id := by
          change Sigma.ι (fun _ : c ⟶ d ↦ unitSSet) f ≫
            Sigma.desc (fun _ : c ⟶ d ↦ 𝟙 unitSSet) = 𝟙 _
          simp }
    exact kanComplex_of_iso iso kanComplex_unitSSet
  · have : IsEmpty (c ⟶ d) := not_nonempty_iff.1 h
    let iso : (freeRep c).obj d ≅ (Functor.const _).obj PEmpty :=
      { hom := Sigma.desc fun g ↦ IsEmpty.elim inferInstance g
        inv := { app _ := ↾fun x ↦ PEmpty.elim x
                 naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x }
        hom_inv_id := by
          change Sigma.desc (fun g : c ⟶ d ↦ IsEmpty.elim inferInstance g) ≫ _ = 𝟙 _
          apply Sigma.hom_ext; intro g; exact IsEmpty.elim inferInstance g
        inv_hom_id := by
          apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro x
          exact PEmpty.elim x }
    exact kanComplex_of_iso iso (kanComplex_const PEmpty)

private def arrowLe : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)

/-- The canonical representable morphism `y(0) ⟶ y(1)` in `(Fin 2)ᵒᵖ ⥤ SSet.{0}`. -/
private def repArrow : freeRep (op (0 : Fin 2)) ⟶ freeRep (op (1 : Fin 2)) :=
  ((evaluationAdjunctionRight SSet.{0} (op (0 : Fin 2))).homEquiv unitSSet (freeRep (op 1))).symm
    (Sigma.ι (fun _ : (op (1 : Fin 2) ⟶ op (0 : Fin 2)) ↦ unitSSet) arrowLe.op)

private theorem functor_eqToIso_naturality {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ : C ⥤ D} (h : F₁ = F₂) {X Y : C} (f : X ⟶ Y) :
    F₁.map f ≫ (eqToIso (congrArg (fun F : C ⥤ D ↦ F.obj Y) h)).hom =
      (eqToIso (congrArg (fun F : C ⥤ D ↦ F.obj X) h)).hom ≫ F₂.map f := by
  subst h; simp

/-- Helper identifying the cotensor of `projectivePresheafTensorCotensor` at `K` and `G` with
`G ⋙ ihom K`. -/
private def projectiveCotensorObjIso (K : SSet.{0}) (G : ArrowPresheaves) :
    ((WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor (Fin 2)ᵒᵖ).cotensor.obj (op K)).obj G ≅
      (WeakExponentialLimit.Dugger.projectivePresheafCotensor (Fin 2)ᵒᵖ |>.obj (op K)).obj G :=
  eqToIso (congrArg (fun F ↦ (F.obj (op K)).obj G)
    (WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor_cotensor (Fin 2)ᵒᵖ))

private theorem projectiveCotensorObjIso_naturality {K₁ K₂ : SSet.{0}ᵒᵖ} (k : K₁ ⟶ K₂)
    (G : ArrowPresheaves) :
    ((WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor (Fin 2)ᵒᵖ).cotensor.map k).app G ≫
        (projectiveCotensorObjIso K₂.unop G).hom =
      (projectiveCotensorObjIso K₁.unop G).hom ≫
        ((WeakExponentialLimit.Dugger.projectivePresheafCotensor (Fin 2)ᵒᵖ).map k).app G := by
  have h := NatTrans.congr_app
    (functor_eqToIso_naturality
      (WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor_cotensor (Fin 2)ᵒᵖ) k) G
  simpa [projectiveCotensorObjIso] using h

private def eHomFreeRepYonedaIso (c : (Fin 2)ᵒᵖ) (G : ArrowPresheaves) :
    yoneda.obj (freeRep c ⟶[SSet.{0}] G) ≅ yoneda.obj (G.obj c) := by
  let T := WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor (Fin 2)ᵒᵖ
  refine NatIso.ofComponents (fun K ↦ ?_) (fun {K₁ K₂} k ↦ ?_)
  · refine Equiv.toIso ((((T.tensorHom.adj (freeRep c)).homEquiv K.unop G).symm.trans
      ((T.tensorCotensor.adj K.unop).homEquiv (freeRep c) G)).trans
      ((Iso.homCongr (Iso.refl _) (projectiveCotensorObjIso K.unop G)).trans
      (((evaluationAdjunctionRight SSet.{0} c).homEquiv unitSSet _).trans ?_)))
    exact
      { toFun := fun (f : 𝟙_ SSet.{0} ⟶ (ihom K.unop).obj (G.obj c)) ↦
          (ρ_ K.unop).inv ≫ MonoidalClosed.uncurry f
        invFun := fun g ↦ MonoidalClosed.curry ((ρ_ K.unop).hom ≫ g)
        left_inv := fun f ↦ by
          dsimp only
          apply MonoidalClosed.uncurry_injective
          rw [MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc]
        right_inv := fun g ↦ by
          dsimp only
          rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc] }
  · apply ConcreteCategory.hom_ext; intro u
    let u' : K₁.unop ⟶ ((eHomFunctor SSet.{0} ArrowPresheaves).obj (op (freeRep c))).obj G := u
    change (ρ_ K₂.unop).inv ≫ MonoidalClosed.uncurry
      ((evaluationAdjunctionRight SSet.{0} c).homEquiv unitSSet _
        (((T.tensorCotensor.adj K₂.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₂.unop G).symm (k.unop ≫ u')) ≫
            (projectiveCotensorObjIso K₂.unop G).hom)) =
      k.unop ≫ (ρ_ K₁.unop).inv ≫ MonoidalClosed.uncurry
        ((evaluationAdjunctionRight SSet.{0} c).homEquiv unitSSet _
          (((T.tensorCotensor.adj K₁.unop).homEquiv (freeRep c) G)
            (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') ≫
              (projectiveCotensorObjIso K₁.unop G).hom))
    have h1 : ((T.tensorHom.adj (freeRep c)).homEquiv K₂.unop G).symm (k.unop ≫ u') =
        (T.tensor.obj (freeRep c)).map k.unop ≫
          ((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u' :=
      (T.tensorHom.adj (freeRep c)).homEquiv_naturality_left_symm k.unop u'
    have h2 : ((T.tensorCotensor.adj K₂.unop).homEquiv (freeRep c) G)
        ((T.tensor.obj (freeRep c)).map k.unop ≫
          ((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') =
        ((T.tensorCotensor.adj K₁.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') ≫
            (T.cotensor.map k).app G :=
      T.tensorCotensor.homEquiv_naturality_one k.unop
        (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u')
    have h3 : (((T.tensorCotensor.adj K₁.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') ≫
          (T.cotensor.map k).app G) ≫ (projectiveCotensorObjIso K₂.unop G).hom =
        (((T.tensorCotensor.adj K₁.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') ≫
          (projectiveCotensorObjIso K₁.unop G).hom) ≫
            ((WeakExponentialLimit.Dugger.projectivePresheafCotensor (Fin 2)ᵒᵖ).map k).app G := by
      rw [Category.assoc, projectiveCotensorObjIso_naturality, Category.assoc]
    have hgoal : (((T.tensorCotensor.adj K₂.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₂.unop G).symm (k.unop ≫ u')) ≫
          (projectiveCotensorObjIso K₂.unop G).hom) =
        (((T.tensorCotensor.adj K₁.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') ≫
          (projectiveCotensorObjIso K₁.unop G).hom) ≫
            ((WeakExponentialLimit.Dugger.projectivePresheafCotensor (Fin 2)ᵒᵖ).map k).app G := by
      rw [h1, h2, h3]
    have hpre_eq : ((evaluation (Fin 2)ᵒᵖ SSet.{0}).obj c).map
        (((WeakExponentialLimit.Dugger.projectivePresheafCotensor (Fin 2)ᵒᵖ).map k).app G) =
        (MonoidalClosed.pre k.unop).app (G.obj c) := rfl
    have huncurry_comp_pre {A K₁' K₂' Z : SSet.{0}} (a : A ⟶ (ihom K₁').obj Z) (f : K₂' ⟶ K₁') :
        MonoidalClosed.uncurry (a ≫ (MonoidalClosed.pre f).app Z) =
          (f ▷ A) ≫ MonoidalClosed.uncurry a := by
      rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc]
      have hpre' : (K₂' ◁ (MonoidalClosed.pre f).app Z) ≫ (ihom.ev K₂').app Z =
          (f ▷ (ihom K₁').obj Z) ≫ (ihom.ev K₁').app Z := by
        rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
      rw [hpre', ← Category.assoc, whisker_exchange, Category.assoc]
    let a : 𝟙_ SSet.{0} ⟶ (ihom K₁.unop).obj (G.obj c) :=
      (evaluationAdjunctionRight SSet.{0} c).homEquiv unitSSet _
        (((T.tensorCotensor.adj K₁.unop).homEquiv (freeRep c) G)
          (((T.tensorHom.adj (freeRep c)).homEquiv K₁.unop G).symm u') ≫
          (projectiveCotensorObjIso K₁.unop G).hom)
    have ha_eq : (evaluationAdjunctionRight SSet.{0} c).homEquiv unitSSet _
          (((T.tensorCotensor.adj K₂.unop).homEquiv (freeRep c) G)
            (((T.tensorHom.adj (freeRep c)).homEquiv K₂.unop G).symm (k.unop ≫ u')) ≫
            (projectiveCotensorObjIso K₂.unop G).hom) =
        a ≫ (MonoidalClosed.pre k.unop).app (G.obj c) := by
      rw [hgoal, (evaluationAdjunctionRight SSet.{0} c).homEquiv_naturality_right]
      exact congrArg (_ ≫ ·) hpre_eq
    change (ρ_ K₂.unop).inv ≫ MonoidalClosed.uncurry _ = k.unop ≫ (ρ_ K₁.unop).inv ≫ MonoidalClosed.uncurry a
    rw [ha_eq, huncurry_comp_pre a k.unop, ← Category.assoc, ← rightUnitor_inv_naturality,
      Category.assoc]

/-- Natural isomorphism `eHom (freeRep c) G ≅ G.obj c`, identifying precomposition by `repArrow`
with evaluation of `G.map arrowLe.op`. -/
private def eHomFreeRepIso (c : (Fin 2)ᵒᵖ) (G : ArrowPresheaves) :
    (freeRep c ⟶[SSet.{0}] G) ≅ G.obj c :=
  Yoneda.fullyFaithful.preimageIso (eHomFreeRepYonedaIso c G)

private theorem eHomFreeRepIso_naturality (G : ArrowPresheaves) :
    eHomWhiskerRight SSet.{0} repArrow G ≫ (eHomFreeRepIso (op 0) G).hom =
      (eHomFreeRepIso (op 1) G).hom ≫ G.map arrowLe.op := by
  let T := WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor (Fin 2)ᵒᵖ
  apply Yoneda.fullyFaithful.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  have hpre (c : (Fin 2)ᵒᵖ) : yoneda.map (eHomFreeRepIso c G).hom = (eHomFreeRepYonedaIso c G).hom :=
    Yoneda.fullyFaithful.map_preimage _
  rw [hpre (op 0), hpre (op 1)]
  apply NatTrans.ext; funext K; apply ConcreteCategory.hom_ext; intro u
  let u' : K.unop ⟶ ((eHomFunctor SSet.{0} ArrowPresheaves).obj (op (freeRep (op 1)))).obj G := u
  change (ρ_ K.unop).inv ≫ MonoidalClosed.uncurry
    ((evaluationAdjunctionRight SSet.{0} (op 0)).homEquiv unitSSet _
      (((T.tensorCotensor.adj K.unop).homEquiv (freeRep (op 0)) G)
        (((T.tensorHom.adj (freeRep (op 0))).homEquiv K.unop G).symm
          (u' ≫ eHomWhiskerRight SSet.{0} repArrow G)) ≫
            (projectiveCotensorObjIso K.unop G).hom)) =
    ((ρ_ K.unop).inv ≫ MonoidalClosed.uncurry
      ((evaluationAdjunctionRight SSet.{0} (op 1)).homEquiv unitSSet _
        (((T.tensorCotensor.adj K.unop).homEquiv (freeRep (op 1)) G)
          (((T.tensorHom.adj (freeRep (op 1))).homEquiv K.unop G).symm u') ≫
            (projectiveCotensorObjIso K.unop G).hom))) ≫ G.map arrowLe.op
  have h1 : ((T.tensorHom.adj (freeRep (op 0))).homEquiv K.unop G).symm
      (u' ≫ eHomWhiskerRight SSet.{0} repArrow G) =
      ((T.tensor.map repArrow).app K.unop) ≫
        ((T.tensorHom.adj (freeRep (op 1))).homEquiv K.unop G).symm u' := by
    apply ((T.tensorHom.adj (freeRep (op 0))).homEquiv K.unop G).injective
    rw [Equiv.apply_symm_apply]
    have hnat := T.tensorHom.homEquiv_naturality_one repArrow
      (((T.tensorHom.adj (freeRep (op 1))).homEquiv K.unop G).symm u')
    change _ = T.tensorHom.homEquiv _
    rw [hnat]
    exact (congrArg (· ≫ eHomWhiskerRight SSet.{0} repArrow G)
      (((T.tensorHom.adj (freeRep (op 1))).homEquiv K.unop G).apply_symm_apply u')).symm
  let φ := ((T.tensorCotensor.adj K.unop).homEquiv (freeRep (op 1)) G)
    (((T.tensorHom.adj (freeRep (op 1))).homEquiv K.unop G).symm u') ≫
      (projectiveCotensorObjIso K.unop G).hom
  have hstep : ((T.tensorCotensor.adj K.unop).homEquiv (freeRep (op 0)) G)
        (((T.tensorHom.adj (freeRep (op 0))).homEquiv K.unop G).symm
          (u' ≫ eHomWhiskerRight SSet.{0} repArrow G)) ≫
        (projectiveCotensorObjIso K.unop G).hom =
      repArrow ≫ φ := by
    rw [h1]
    change ((T.tensorCotensor.adj K.unop).homEquiv (freeRep (op 0)) G)
        ((T.tensor.flip.obj K.unop).map repArrow ≫
          ((T.tensorHom.adj (freeRep (op 1))).homEquiv K.unop G).symm u') ≫
        (projectiveCotensorObjIso K.unop G).hom =
      repArrow ≫ φ
    rw [(T.tensorCotensor.adj K.unop).homEquiv_naturality_left, Category.assoc]
  let b : 𝟙_ SSet.{0} ⟶ (ihom K.unop).obj (G.obj (op 1)) :=
    (evaluationAdjunctionRight SSet.{0} (op 1)).homEquiv unitSSet _ φ
  have heval :
      (evaluationAdjunctionRight SSet.{0} (op 0)).homEquiv unitSSet _
          (((T.tensorCotensor.adj K.unop).homEquiv (freeRep (op 0)) G)
            (((T.tensorHom.adj (freeRep (op 0))).homEquiv K.unop G).symm
              (u' ≫ eHomWhiskerRight SSet.{0} repArrow G)) ≫
            (projectiveCotensorObjIso K.unop G).hom) =
        b ≫ (ihom K.unop).map (G.map arrowLe.op) := by
    rw [hstep]
    dsimp only [b]
    rw [(evaluationAdjunctionRight SSet.{0} (op 0)).homEquiv_naturality_right]
    have happ : (evaluationAdjunctionRight SSet.{0} (op 0)).homEquiv unitSSet (freeRep (op 1))
        repArrow =
      Sigma.ι (fun _ : (op (1 : Fin 2) ⟶ op (0 : Fin 2)) ↦ unitSSet) arrowLe.op :=
      ((evaluationAdjunctionRight SSet.{0} (op 0)).homEquiv unitSSet (freeRep (op 1))).apply_symm_apply _
    let ι11 : unitSSet ⟶ (freeRep (op 1)).obj (op 1) :=
      Sigma.ι (fun _ : (op (1 : Fin 2) ⟶ op (1 : Fin 2)) ↦ unitSSet) (𝟙 _)
    have hnat_free :
        ((evaluationAdjunctionRight SSet.{0} (op 0)).homEquiv unitSSet (freeRep (op 1))) repArrow =
          ι11 ≫ (freeRep (op 1)).map arrowLe.op := by
      rw [happ]; simp [ι11, freeRep, evaluationLeftAdjoint]
    rw [hnat_free, Category.assoc]
    change ι11 ≫ ((freeRep (op 1)).map arrowLe.op ≫ φ.app (op 0)) = _
    rw [φ.naturality arrowLe.op, ← Category.assoc]
    rfl
  change (ρ_ K.unop).inv ≫ MonoidalClosed.uncurry _ =
    ((ρ_ K.unop).inv ≫ MonoidalClosed.uncurry b) ≫ G.map arrowLe.op
  rw [heval, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- The constant terminal diagram `const (𝟙_ SSet)` in `(Fin 2)ᵒᵖ ⥤ SSet.{0}`. -/
private def constPointDiagram : ArrowPresheaves :=
  (Functor.const (Fin 2)ᵒᵖ).obj unitSSet

private theorem constPointDiagram_isFibrant : IsFibrant constPointDiagram := by
  rw [isFibrant_iff_pointwiseKan]
  intro _
  exact kanComplex_unitSSet

private def movingObj (c : (Fin 2)ᵒᵖ) : SSet.{0} :=
  match c.unop with
  | ⟨0, _⟩ => twoPointSet
  | ⟨1, _⟩ => unitSSet

private def movingMap {c d : (Fin 2)ᵒᵖ} (f : c ⟶ d) : movingObj c ⟶ movingObj d :=
  match c, d, f with
  | Opposite.op ⟨0, _⟩, Opposite.op ⟨0, _⟩, _ => 𝟙 twoPointSet
  | Opposite.op ⟨0, _⟩, Opposite.op ⟨1, _⟩, f =>
      False.elim (by have h : (1 : Fin 2) ≤ (0 : Fin 2) := leOfHom f.unop; exact absurd h (by decide))
  | Opposite.op ⟨1, _⟩, Opposite.op ⟨0, _⟩, _ => constBoolMap unitSSet true
  | Opposite.op ⟨1, _⟩, Opposite.op ⟨1, _⟩, _ => 𝟙 unitSSet

/-- A nonconstant moving diagram `(pt → Bool)` sending `op 1 ↦ 𝟙_ SSet`, `op 0 ↦ twoPointSet`,
and the unique non-identity arrow `op 1 ⟶ op 0` to `constBoolMap (𝟙_ SSet) true`. -/
private def movingArrowDiagram : ArrowPresheaves where
  obj := movingObj
  map := movingMap
  map_id := by
    rintro ⟨⟨c, hc⟩⟩
    match c with
    | 0 => rfl
    | 1 => rfl
  map_comp := by
    rintro ⟨⟨c, hc⟩⟩ ⟨⟨d, hd⟩⟩ ⟨⟨e, he⟩⟩ f g
    match c, d, e with
    | 0, 0, 0 => exact (Category.id_comp _).symm
    | 0, 0, 1 => exfalso; have h : (1 : ℕ) ≤ 0 := leOfHom g.unop; omega
    | 0, 1, _ => exfalso; have h : (1 : ℕ) ≤ 0 := leOfHom f.unop; omega
    | 1, 0, 0 => exact (Category.comp_id _).symm
    | 1, 0, 1 => exfalso; have h : (1 : ℕ) ≤ 0 := leOfHom g.unop; omega
    | 1, 1, 0 => exact (Category.id_comp _).symm
    | 1, 1, 1 => exact (Category.id_comp _).symm

private theorem movingArrowDiagram_isFibrant : IsFibrant movingArrowDiagram := by
  rw [isFibrant_iff_pointwiseKan]
  rintro ⟨⟨c, hc⟩⟩
  match c with
  | 0 => exact kanComplex_const Bool
  | 1 => exact kanComplex_unitSSet

private theorem eqToHom_fullSubcategory_hom {C : Type*} [Category* C] {P : ObjectProperty C}
    {X Y : P.FullSubcategory} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := by
  subst h; rfl

private theorem homOfNerveEdge_congr {C : Type*} [Category* C] [SimplicialCategory C]
    {x₁ y₁ x₂ y₂ : (SimplicialNerve C) _⦋0⦌} (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂)
    (he : e₁.edge = e₂.edge) :
    ∃ (hx : simplicialNerveVertexEquiv C x₁ = simplicialNerveVertexEquiv C x₂)
      (hy : simplicialNerveVertexEquiv C y₁ = simplicialNerveVertexEquiv C y₂),
      homOfNerveEdge e₁ = eqToHom hx ≫ homOfNerveEdge e₂ ≫ eqToHom hy.symm := by
  have hx : x₁ = x₂ :=
    e₁.src_eq.symm.trans ((congrArg ((SimplicialNerve C).δ 1) he).trans e₂.src_eq)
  have hy : y₁ = y₂ :=
    e₁.tgt_eq.symm.trans ((congrArg ((SimplicialNerve C).δ 0) he).trans e₂.tgt_eq)
  subst hx; subst hy
  have he' : e₁ = e₂ := Edge.ext he
  subst he'
  exact ⟨rfl, rfl, by simp⟩

/-- **Moving non-`SSet` witness for unconditional HTT Proposition A.3.7.8:**
Applying `exists_bousfieldLocalization_of_accessibleLocalization` directly to the projective
Kan–Quillen model category `(Fin 2)ᵒᵖ ⥤ SSet.{0}` (with no accessibility assumption on its
bifibrant nerve) yields a left proper combinatorial simplicial left Bousfield localization `A'`
inverting the representable arrow `repArrow : y(0) ⟶ y(1)`. It strictly enlarges the weak
equivalences (`repArrow` is a weak equivalence in `A'` but not in `A`) and strictly shrinks the
fibrant objects (`constPointDiagram` is fibrant in `A'`, whereas the moving arrow diagram
`movingArrowDiagram` is fibrant in `A` but not in `A'`). -/
theorem walkingArrowPresheaves_unconditional_bousfieldLocalization :
    ∃ A' : LeftBousfieldLocalization ArrowPresheaves,
      (letI := A'.model; IsCombinatorialModelCategory.{0} ArrowPresheaves) ∧
      (letI := A'.model; IsSimplicialModelCategory.{0} ArrowPresheaves) ∧
      (letI := A'.model; IsLeftProper ArrowPresheaves) ∧
      modelWeakEquivalences A'.model repArrow ∧
      ¬ weakEquivalences ArrowPresheaves repArrow ∧
      modelIsFibrant A'.model constPointDiagram ∧
      IsFibrant movingArrowDiagram ∧
      ¬ modelIsFibrant A'.model movingArrowDiagram := by
  let y0 : BifibrantObject ArrowPresheaves :=
    ⟨freeRep (op 0), freeRep_isCofibrant (op 0), freeRep_isFibrant (op 0)⟩
  let y1 : BifibrantObject ArrowPresheaves :=
    ⟨freeRep (op 1), freeRep_isCofibrant (op 1), freeRep_isFibrant (op 1)⟩
  let eEdge := nerveEdgeOfHom (ObjectProperty.homMk (X := y0) (Y := y1) repArrow)
  let eα : (Δ[1] : SSet.{1}) ⟶ bifibrantNerve ArrowPresheaves :=
    SSet.yonedaEquiv.symm eEdge.edge
  let S : Set ((Δ[1] : SSet.{1}) ⟶ bifibrantNerve ArrowPresheaves) := {eα}
  let P : ObjectProperty (bifibrantNerve ArrowPresheaves).HomotopyCategory :=
    fun x ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv x)
  have : (bifibrantNerve ArrowPresheaves).Quasicategory :=
    BifibrantNerve.quasicategory arrowPresheaves_simplicial
  have hPres : IsPresentableQuasicategory.{0, 1} (bifibrantNerve ArrowPresheaves) :=
    isPresentableQuasicategory_bifibrantNerve arrowPresheaves_combinatorial arrowPresheaves_simplicial
  have hAccLoc : LiteralPresentableSections.IsAccessibleLocalization.{0} P := by
    have hEquiv : (∃ S' : Set ((Δ[1] : SSet.{1}) ⟶ bifibrantNerve ArrowPresheaves),
        Small.{0} S' ∧ ∀ x, P (HomotopyCategory.mk x) ↔ LocalEquivalences.IsLocal S' x) ↔
      LiteralPresentableSections.IsAccessibleLocalization.{0} P :=
      (LiteralPresentableSections.isAccessibleLocalization_tfae_of_presentable hPres P).out 4 1
    exact hEquiv.1 ⟨S, inferInstance, fun _ ↦ Iff.rfl⟩
  obtain ⟨hRep, L, hadj, κ, hcont⟩ := hAccLoc
  let : P.IsClosedUnderIsomorphisms := hRep
  obtain ⟨A', hcomb', hsimp', hleft', hfib, hweak⟩ :=
    exists_bousfieldLocalization_of_accessibleLocalization
      arrowPresheaves_combinatorial arrowPresheaves_leftProper arrowPresheaves_simplicial
      P hadj (Or.inr ⟨κ, hcont⟩)
  let T := WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor (Fin 2)ᵒᵖ
  have hT := WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor_isModelCompatible (Fin 2)ᵒᵖ
  let Sfam : PUnit.{1} → ((Δ[1] : SSet.{1}) ⟶ bifibrantNerve ArrowPresheaves) := fun _ ↦ eα
  have hSfam : ∀ z, P (HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal Sfam z := by
    intro z
    rw [LocalizationLeftAdjoints.isLocal_iff_isLocal_range]
    have hrange : Set.range Sfam = S := by
      ext f; simp [Sfam, S]
    rw [hrange]
    rfl
  have hMorphism_iso (F : ArrowPresheaves) (hF : IsFibrant F) :
      IsIso ((derivedMappingInto T hT F).map
        ((weakEquivalences ArrowPresheaves).Q.map
          (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv eα)))).op) ↔
      IsIso ((derivedMappingInto T hT F).map
        ((weakEquivalences ArrowPresheaves).Q.map repArrow).op) := by
    have : IsFibrant F := hF
    obtain ⟨hx, hy, hEqB⟩ := homOfNerveEdge_congr
      (Edge.mk' (SSet.yonedaEquiv eα)) eEdge (SSet.yonedaEquiv.apply_symm_apply _)
    have hx' : simplicialNerveVertexEquiv (BifibrantObject ArrowPresheaves)
        ((bifibrantNerve ArrowPresheaves).δ 1 (SSet.yonedaEquiv eα)) = y0 :=
      hx.trans (Equiv.apply_symm_apply _ y0)
    have hy' : simplicialNerveVertexEquiv (BifibrantObject ArrowPresheaves)
        ((bifibrantNerve ArrowPresheaves).δ 0 (SSet.yonedaEquiv eα)) = y1 :=
      hy.trans (Equiv.apply_symm_apply _ y1)
    have hObjSrc : BifibrantNerve.object ((bifibrantNerve ArrowPresheaves).δ 1 (SSet.yonedaEquiv eα)) =
        freeRep (op 0) := congrArg ObjectProperty.FullSubcategory.obj hx'
    have hObjTgt : BifibrantNerve.object ((bifibrantNerve ArrowPresheaves).δ 0 (SSet.yonedaEquiv eα)) =
        freeRep (op 1) := congrArg ObjectProperty.FullSubcategory.obj hy'
    have hEq : BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv eα)) =
        eqToHom hObjSrc ≫ repArrow ≫ eqToHom hObjTgt.symm := by
      have h1 : homOfNerveEdge eEdge = ObjectProperty.homMk (X := y0) (Y := y1) repArrow :=
        homOfNerveEdge_nerveEdgeOfHom _
      have hB : homOfNerveEdge (Edge.mk' (SSet.yonedaEquiv eα)) =
          eqToHom hx' ≫ ObjectProperty.homMk (X := y0) (Y := y1) repArrow ≫ eqToHom hy'.symm := by
        have hEqB' := hEqB
        rw [h1] at hEqB'
        exact hEqB'
      have hBhom := congrArg (fun g ↦ g.hom) hB
      change (homOfNerveEdge (Edge.mk' (SSet.yonedaEquiv eα))).hom = _
      rw [hBhom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
        eqToHom_fullSubcategory_hom, eqToHom_fullSubcategory_hom]
      rfl
    rw [hEq, Functor.map_comp, Functor.map_comp, op_comp, op_comp,
      Functor.map_comp, Functor.map_comp, isIso_comp_right_iff, isIso_comp_left_iff]
  have hP_iff (F : ArrowPresheaves) (hF : IsFibrant F) :
      P ((toLocalization arrowPresheaves_simplicial).inv.obj ((weakEquivalences ArrowPresheaves).Q.obj F)) ↔
        simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{0} repArrow F) := by
    have : IsFibrant F := hF
    rw [← isFibrantMappingLocal_iff_inv arrowPresheaves_simplicial T hT hSfam F,
      isFibrantMappingLocal_bousfieldGenerators_iff]
    have : IsCofibrant (freeRep (op 0)) := freeRep_isCofibrant (op 0)
    have : IsCofibrant (freeRep (op 1)) := freeRep_isCofibrant (op 1)
    constructor
    · intro h
      have h1 := h _ (ofHoms.mk PUnit.unit)
      exact (isIso_derivedMappingInto_map_iff T hT F repArrow).1 ((hMorphism_iso F hF).1 h1)
    · intro h A B i hi
      obtain ⟨⟨⟩⟩ := hi
      exact (hMorphism_iso F hF).2 ((isIso_derivedMappingInto_map_iff T hT F repArrow).2 h)
  refine ⟨A', hcomb', hsimp', hleft', ?_, ?_, ?_, movingArrowDiagram_isFibrant, ?_⟩
  · -- `repArrow` is a weak equivalence in `A'`
    rw [hweak, isIso_map_reflection_inv_iff arrowPresheaves_simplicial T hT P hadj]
    intro z hz
    have hloc := (isLocal_iff_isFibrantMappingLocal T hT Sfam z).1 ((hSfam z).1 hz)
    rw [isFibrantMappingLocal_bousfieldGenerators_iff] at hloc
    exact (hMorphism_iso (object z) inferInstance).1 (hloc _ (ofHoms.mk PUnit.unit))
  · -- `repArrow` is NOT a weak equivalence in `A`
    intro hw
    rw [projectiveKanQuillenModelCategory_weakEquivalences] at hw
    have hw1 := hw (op (1 : Fin 2))
    let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    refine not_kanWeakEquivalence_of_twoPointSet_separator (repArrow.app (op 1))
      (constBoolMap _ true) (constBoolMap _ false) ?_
      ((Sigma.ι (fun _ : (op (1 : Fin 2) ⟶ op (1 : Fin 2)) ↦ unitSSet) (𝟙 _)).app
        (op ⦋0⦌) PUnit.unit) (by change true ≠ false; decide) hw1
    dsimp [freeRep, evaluationLeftAdjoint]
    apply Sigma.hom_ext; intro g
    exact absurd (leOfHom g.unop) (by decide)
  · -- `constPointDiagram` IS fibrant in `A'`
    have : IsFibrant constPointDiagram := constPointDiagram_isFibrant
    rw [hfib, hP_iff constPointDiagram constPointDiagram_isFibrant]
    refine ⟨constPointDiagram_isFibrant, ?_⟩
    have hEq : eHomWhiskerRight SSet.{0} repArrow constPointDiagram =
        (eHomFreeRepIso (op 1) constPointDiagram).hom ≫
          constPointDiagram.map arrowLe.op ≫
          (eHomFreeRepIso (op 0) constPointDiagram).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact eHomFreeRepIso_naturality constPointDiagram
    rw [hEq]
    have : IsIso (constPointDiagram.map arrowLe.op) := by
      change IsIso (𝟙 unitSSet); infer_instance
    have : IsIso ((eHomFreeRepIso (op 1) constPointDiagram).hom ≫
        constPointDiagram.map arrowLe.op ≫
        (eHomFreeRepIso (op 0) constPointDiagram).inv) := inferInstance
    exact simplicialGeometricWeakEquivalences.of_isIso _
  · -- `movingArrowDiagram` is NOT fibrant in `A'`
    have : IsFibrant movingArrowDiagram := movingArrowDiagram_isFibrant
    rw [hfib, hP_iff movingArrowDiagram movingArrowDiagram_isFibrant]
    rintro ⟨-, hwe⟩
    let : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    have hwe' : weakEquivalences SSet.{0} (eHomWhiskerRight SSet.{0} repArrow movingArrowDiagram) :=
      hwe
    have hEq : movingArrowDiagram.map arrowLe.op =
        (eHomFreeRepIso (op 1) movingArrowDiagram).inv ≫
          eHomWhiskerRight SSet.{0} repArrow movingArrowDiagram ≫
          (eHomFreeRepIso (op 0) movingArrowDiagram).hom := by
      rw [eHomFreeRepIso_naturality, Iso.inv_hom_id_assoc]
    have hmapW : weakEquivalences SSet.{0} (movingArrowDiagram.map arrowLe.op) := by
      rw [hEq]
      exact (weakEquivalences SSet.{0}).comp_mem _ _ ((weakEquivalences SSet.{0}).of_isIso _)
        ((weakEquivalences SSet.{0}).comp_mem _ _ hwe' ((weakEquivalences SSet.{0}).of_isIso _))
    change weakEquivalences SSet.{0} (constBoolMap unitSSet true) at hmapW
    refine not_kanWeakEquivalence_of_twoPointSet_separator (constBoolMap unitSSet true)
      (𝟙 twoPointSet) (constBoolMap twoPointSet true) ?_ false (by change false ≠ true; decide) hmapW
    apply SSet.hom_ext; intro n; apply ConcreteCategory.hom_ext; intro u; rfl

end WalkingArrowPresheaves

/-! ### 2. Unconditional truncated Kan–Quillen localizations of `SSet.{0}` -/

section TruncatedSpaces

private theorem enrichment_ext {V C : Type*} [Category* V] [MonoidalCategory V] [Category* C]
    {I J : EnrichedOrdinaryCategory V C}
    (h : I.toEnrichedCategory.Hom = J.toEnrichedCategory.Hom)
    (hid : HEq I.toEnrichedCategory.id J.toEnrichedCategory.id)
    (hcomp : HEq I.toEnrichedCategory.comp J.toEnrichedCategory.comp)
    (he : HEq (@I.homEquiv) (@J.homEquiv)) : I = J := by
  obtain @⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := I
  obtain @⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := J
  cases h; cases hid; cases hcomp; cases he; rfl

set_option backward.isDefEq.respectTransparency false in
private theorem enrichment_eq :
    (SimplicialObject.instSimplicialCategorySSet : EnrichedOrdinaryCategory SSet.{0} SSet.{0}) =
      MonoidalClosed.enrichedOrdinaryCategorySelf _ := by
  refine enrichment_ext rfl (heq_of_eq (funext fun _ ↦ rfl))
    (heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun z ↦ ?_))
    (heq_of_eq (funext fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ rfl))
  apply MonoidalClosed.uncurry_injective
  refine Eq.trans ?_ ((congrArg _ (MonoidalClosed.comp_eq x y z)).trans
    (MonoidalClosed.uncurry_curry _)).symm
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨_, _, _⟩; rfl

private theorem closed_of_iso {C D : SSet.{1}} [C.Quasicategory] [D.Quasicategory] (e : C ≅ D)
    {n : ℤ} {κ : Cardinal.{0}} (h : TruncatedClosedUnderFilteredColimits.{0} D n κ) :
    TruncatedClosedUnderFilteredColimits.{0} C n κ := by
  intro K _ hK q hq hx
  refine (isTruncatedObject_iff_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso e.hom) _).1 ?_
  exact h hK (q ≫ e.hom) ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) q).2 hq) fun x ↦
      (isTruncatedObject_iff_of_categoricalEquivalence
        (categoricalEquivalences.of_isIso e.hom) _).2 (hx x)

private theorem closed_spaces (n : ℤ) (κ : Cardinal.{0}) :
    TruncatedClosedUnderFilteredColimits.{0} spaces.{0} n κ := by
  let e : PresheafAmbient.presheaves.{0, 1} (Δ[0] : SSet.{0}) ≅ spaces.{0} :=
    uliftFunctorSelfIso.{1} _ ≪≫ presheaves.pointIso
  intro K _ hK
  exact closed_of_iso e.symm (PresheafAmbient.truncatedClosedUnderFilteredColimits _ n κ) hK

section NerveTransport

variable {I : EnrichedOrdinaryCategory SSet.{0} SSet.{0}} {E : ObjectProperty SSet.{0}}
  (hI : SimplicialObject.instSimplicialCategorySSet = I) (hE : SSet.KanComplex = E)

include hI hE

private theorem isReflective_nerve {n : ℤ} (hn : -2 ≤ n) :
    IsReflectiveSubcategory (truncatedObjectProperty n (SimplicialNerve E.FullSubcategory)) := by
  subst hI hE
  exact isInfinityTopos_spaces.isReflectiveSubcategory_truncated hn

private theorem closed_nerve (n : ℤ) (κ : Cardinal.{0}) :
    TruncatedClosedUnderFilteredColimits.{0} (SimplicialNerve E.FullSubcategory) n κ := by
  subst hI hE
  exact closed_spaces n κ

private theorem isTruncatedObject_nerve_iff (n : ℤ)
    (z : (SimplicialNerve E.FullSubcategory) _⦋0⦌) :
    IsTruncatedObject n z ↔ IsHomotopyTruncated n (simplicialNerveVertexEquiv _ z).obj := by
  subst hI hE
  obtain ⟨X, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective z
  have : X.obj.KanComplex := X.property
  exact isTruncatedObject_spaces_iff n X.obj

end NerveTransport

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private theorem sset_simplicial : IsSimplicialModelCategory.{0} SSet.{0} :=
  ⟨simplicialSetTensorCotensor.{0}, simplicialSetTensorCotensor_isModelCompatible⟩

private theorem sset_combinatorial : IsCombinatorialModelCategory.{0} SSet.{0} := by
  obtain ⟨_, _, _, hI, hJ⟩ := KanModelStructure.combinatorial.{0}
  exact .of_generators hI hJ

private theorem kan_eq :
    (SSet.KanComplex : ObjectProperty SSet.{0}) = bifibrantObjects SSet.{0} := by
  ext X
  exact ⟨fun h ↦ ⟨kan_isCofibrant X, (isFibrant_iff X).2 h⟩, fun h ↦ (isFibrant_iff X).1 h.2⟩

/-- Unconditional HTT Proposition A.3.7.8 applied to `n`-truncated spaces for every `n ≥ -2`,
without supplying any external accessibility proof for `N(SSet°)`. -/
theorem truncatedKanQuillen_unconditional {n : ℤ} (hn : -2 ≤ n) :
    ∃ A' : LeftBousfieldLocalization SSet.{0},
      (letI := A'.model; IsCombinatorialModelCategory.{0} SSet.{0}) ∧
      (letI := A'.model; IsSimplicialModelCategory.{0} SSet.{0}) ∧
      (letI := A'.model; IsLeftProper SSet.{0}) ∧
      (∀ X : SSet.{0}, modelIsFibrant A'.model X ↔ X.KanComplex ∧ IsHomotopyTruncated n X) ∧
      ∀ ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y), modelWeakEquivalences A'.model f ↔
        ∀ Z : SSet.{0}, Z.KanComplex → IsHomotopyTruncated n Z →
          weakEquivalences SSet.{0} (eHomWhiskerRight SSet.{0} f Z) := by
  let P : ObjectProperty (bifibrantNerve SSet.{0}).HomotopyCategory :=
    truncatedObjectProperty n (bifibrantNerve SSet.{0})
  have : (bifibrantNerve SSet.{0}).Quasicategory := quasicategory sset_simplicial
  have hRep : P.IsClosedUnderIsomorphisms :=
    ⟨fun {x y} e hx ↦ (isTruncatedObject_iff_of_iso (c₁ := SSet.HomotopyCategory.objEquiv x)
      (c₂ := SSet.HomotopyCategory.objEquiv y) e n).1 hx⟩
  let : P.IsClosedUnderIsomorphisms := hRep
  obtain ⟨L, hL⟩ := isReflective_nerve enrichment_eq kan_eq hn
  have hc : PresheafAmbient.AdmitsSmallColimits.{0, 1} (bifibrantNerve SSet.{0}) :=
    (isIndAccessible_and_admitsSmallColimits_bifibrantNerve sset_combinatorial sset_simplicial).2
  have hAcc : IsSmallKappaContinuous.{1, 0, 0}
      (L ≫ (fullSubcategory (bifibrantNerve SSet.{0}) P).ι) Cardinal.aleph0 := by
    refine ⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun _ p ↦ hc p⟩, inferInstance,
      fun hK c h ↦ ?_⟩
    have hn' : TruncatedClosedUnderFilteredColimits.{0} (bifibrantNerve SSet.{0}) n Cardinal.aleph0 :=
      closed_nerve enrichment_eq kan_eq n _
    have := hn'.isColimitDiagram_comp_ι hK _ (hL.isColimitDiagram_comp c h) (hc _)
    exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp this
  obtain ⟨A', h₁, h₂, h₃, hfib, hweak⟩ := exists_bousfieldLocalization_of_accessibleLocalization
    sset_combinatorial KanModelStructure.leftProper sset_simplicial P hL (Or.inr ⟨_, hAcc⟩)
  refine ⟨A', h₁, h₂, h₃, fun X ↦ ?_, fun X Y f ↦ ?_⟩
  · refine (hfib X).trans ((and_congr_left' (isFibrant_iff X)).trans (and_congr_right fun hX ↦ ?_))
    have : X.KanComplex := hX
    let B : BifibrantObject SSet.{0} := ⟨X, kan_isCofibrant X, (isFibrant_iff X).2 hX⟩
    let z := (simplicialNerveVertexEquiv (BifibrantObject SSet.{0})).symm B
    let e : (toLocalization sset_simplicial).inv.obj ((weakEquivalences SSet.{0}).Q.obj X) ≅
        HomotopyCategory.mk z :=
      ((toLocalization sset_simplicial).asEquivalence.unitIso.app (HomotopyCategory.mk z)).symm
    exact (P.prop_iff_of_iso e).trans (isTruncatedObject_nerve_iff enrichment_eq kan_eq n z)
  · have := kan_isCofibrant X
    have := kan_isCofibrant Y
    refine (hweak f).trans ((isIso_map_reflection_inv_iff sset_simplicial simplicialSetTensorCotensor.{0}
      simplicialSetTensorCotensor_isModelCompatible P hL _).trans ?_)
    refine (forall₂_congr fun z _ ↦ isIso_derivedMappingInto_map_iff
      simplicialSetTensorCotensor.{0} simplicialSetTensorCotensor_isModelCompatible (object z) f).trans
      ⟨fun h Z hZ hnZ ↦ ?_, fun h z hz ↦ h _ ((isFibrant_iff _).1 inferInstance)
        ((isTruncatedObject_nerve_iff enrichment_eq kan_eq n z).1 hz)⟩
    exact h ((simplicialNerveVertexEquiv (BifibrantObject SSet.{0})).symm
      ⟨Z, kan_isCofibrant Z, (isFibrant_iff Z).2 hZ⟩)
      ((isTruncatedObject_nerve_iff enrichment_eq kan_eq n _).2 hnZ)

/-- Concrete separation between the `0`-truncated and `(-1)`-truncated unconditional localizations
of `SSet.{0}`: `twoPointSet` is fibrant in the `0`-truncated localization and not in the
`(-1)`-truncated localization. -/
theorem truncatedKanQuillen_twoPointSet_separation :
    ∃ (A0 Aneg1 : LeftBousfieldLocalization SSet.{0}),
      modelIsFibrant A0.model twoPointSet ∧ ¬ modelIsFibrant Aneg1.model twoPointSet := by
  obtain ⟨A0, -, -, -, hfib0, -⟩ := truncatedKanQuillen_unconditional (n := 0) (by omega)
  obtain ⟨Aneg1, -, -, -, hfibneg1, -⟩ := truncatedKanQuillen_unconditional (n := -1) (by omega)
  refine ⟨A0, Aneg1, (hfib0 twoPointSet).2 ⟨kanComplex_const Bool, isHomotopyTruncated_zero_const Bool⟩,
    fun h ↦ ?_⟩
  have hneg : IsHomotopyTruncated (-1) twoPointSet := ((hfibneg1 twoPointSet).1 h).2
  let c (b : Bool) : (Δ[0] : SSet.{0}) ⟶ twoPointSet := constBoolMap Δ[0] b
  obtain ⟨g, hg⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (-1)).1 hneg 1 (by omega)
    (twoPointsBoundaryIso.inv ≫ coprod.desc (c true) (c false))
  have hconst (x : (Δ[1] : SSet.{0}) _⦋0⦌) : g.app _ x = g.app _ (SSet.yonedaEquiv (𝟙 _)) := by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    have hφ : stdSimplex.objEquiv.symm φ = (Δ[1] : SSet.{0}).map φ.op (SSet.yonedaEquiv (𝟙 _)) :=
      stdSimplex.objEquiv.injective (Category.comp_id φ).symm
    exact (congrArg (g.app _) hφ).trans
      (ConcreteCategory.congr_hom (g.naturality φ.op) (SSet.yonedaEquiv (𝟙 _)))
  have key (i : (Δ[0] : SSet.{0}) ⟶ twoPoints) (b : Bool)
      (hi : i ≫ coprod.desc (c true) (c false) = c b) :
      g.app _ (SSet.yonedaEquiv (𝟙 _)) = b := by
    have h' : (i ≫ twoPointsBoundaryIso.hom ≫ (boundary 1).ι) ≫ g = c b := by
      rw [Category.assoc, Category.assoc, hg, Iso.hom_inv_id_assoc, hi]
    rw [← hconst ((i ≫ twoPointsBoundaryIso.hom ≫ (boundary 1).ι).app _ (SSet.yonedaEquiv (𝟙 _)))]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 _))
  exact Bool.noConfusion ((key coprod.inl true (coprod.inl_desc _ _)).symm.trans
    (key coprod.inr false (coprod.inr_desc _ _)))

end TruncatedSpaces

end AccessibleBousfieldLocalizationsUnconditionalExamples

end
