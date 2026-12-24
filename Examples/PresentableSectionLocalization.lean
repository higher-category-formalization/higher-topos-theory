module

import HigherToposTheory.Chapter5.PresentableSectionLocalization
import HigherToposTheory.Chapter5.ReflectiveCartesianSections
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.MarkedCartesianFibrations
import Mathlib.Order.CompleteLattice.Basic

/-!
# Positive and negative witnesses for HTT Proposition 5.5.3.17

1. **Positive interval witness (`S = Δ[1] : SSet.{1}`, `p₁ = snd Δ[1] Δ[1]`)**:
   - `p₁ : Δ[1] ⊗ Δ[1] ⟶ Δ[1]` is a presentable fibration (`IsPresentableFibration.{0, 1} p₁`).
   - Its section space `sectionSpace p₁ (𝟙 Δ[1])` is locally `0`-small and admits all `0`-small
     colimits, and the full subcategory `cartesianSections p₁` of Cartesian sections is
     **unconditionally** a strongly reflective (reflective, replete, presentable) subcategory
     whose evaluation at `{1}` is a trivial Kan fibration.
   - Strict properness: the constant section at `1` is Cartesian, while the diagonal section
     `lift (𝟙 Δ[1]) (𝟙 Δ[1])` is genuinely non-Cartesian.

2. **Positive non-quasicategory witness (`S = Λ[2, 0] : SSet.{1}`, `p₂ = snd Δ[1] Λ[2, 0]`)**:
   - Over the small non-quasicategory base `Λ[2, 0]`, `p₂` is a presentable fibration whose
     section space is locally `0`-small and admits all `0`-small colimits, and each edge
     restriction functor `edgeRestriction p₂ e` preserves all `0`-small colimits.
   - Strict properness of the edge intersection `𝒞₀ = ⋂_e 𝒞(e)`: letting `e₀₁` and `e₀₂` be the
     two non-degenerate edges of `Λ[2, 0]`, we construct explicit sections witnessing
     `∅ ≠ 𝒞₀ ⊊ 𝒞(e₀₁) ⊊ 𝒞`: a constant section in `𝒞₀`, a half-constant section in `𝒞(e₀₁) \ 𝒞₀`
     (constant on `e₀₁`, non-constant on `e₀₂`), and a section outside `𝒞(e₀₁)`.

3. **Negative / boundary witnesses**:
   - `stdSimplex.δ 0 : (Δ[0] : SSet.{1}) ⟶ Δ[1]` has empty strict fiber over `0` and empty
     section space, so its section space does not admit `0`-small colimits (no initial object) and
     `stdSimplex.δ 0` is neither a Cartesian fibration nor a presentable fibration.
   - `stdSimplex.isTerminalObj₀.from (⊥_ SSet.{1}) : ⊥_ SSet.{1} ⟶ Δ[0]` **is** a Cartesian
     fibration (vacuously), yet fails `IsPresentableFibration.{0, 1}` because its strict fiber
     over `0` is empty and hence does not admit `0`-small colimits.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.PresentableSectionLocalization
open HigherToposTheory.CartesianSectionMappingSpaces HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableSectionLocalization

noncomputable section

/-! ### Reusable helpers for `Δ[1] : SSet.{1}` and product presentable fibrations -/

private theorem admitsSmallColimits_nerve_completeLattice (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem isPresentable_nerve_finiteCompleteLattice (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice (ULift.{1} P)⟩

private def deltaOneIsoNerveBool : (Δ[1] : SSet.{1}) ≅ nerve (ULift.{1} Bool) :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun f ↦
          { obj := fun i ↦ ULift.up (decide ((stdSimplex.objEquiv f).toOrderHom i = 1))
            map := fun {i j} h ↦ homOfLE (by
              have hle : (stdSimplex.objEquiv f).toOrderHom i ≤
                  (stdSimplex.objEquiv f).toOrderHom j :=
                (stdSimplex.objEquiv f).toOrderHom.monotone (leOfHom h)
              change decide ((stdSimplex.objEquiv f).toOrderHom i = 1) ≤
                decide ((stdSimplex.objEquiv f).toOrderHom j = 1)
              generalize (stdSimplex.objEquiv f).toOrderHom i = hi at hle ⊢
              generalize (stdSimplex.objEquiv f).toOrderHom j = hj at hle ⊢
              fin_cases hi <;> fin_cases hj <;> simp_all)
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun g ↦
          stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk
              ⟨fun i ↦ if (g.obj i).down then 1 else 0,
               fun {i j} h ↦ by
                 have hle : g.obj i ≤ g.obj j := leOfHom (g.map (homOfLE h))
                 have hle' : (g.obj i).down ≤ (g.obj j).down := hle
                 cases h1 : (g.obj i).down <;> cases h2 : (g.obj j).down <;> simp_all
                 exact absurd hle' (by decide)⟩)
        left_inv := fun f ↦ by
          apply stdSimplex.objEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
          change (if decide ((stdSimplex.objEquiv f).toOrderHom i = 1) then (1 : Fin 2) else 0) = _
          generalize (stdSimplex.objEquiv f).toOrderHom i = k
          fin_cases k <;> rfl
        right_inv := fun g ↦ ComposableArrows.ext (fun i ↦ by
          apply ULift.ext
          change decide ((if (g.obj i).down then (1 : Fin 2) else 0) = 1) = (g.obj i).down
          cases (g.obj i).down <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} α ↦ by ext f i; rfl)

private theorem isPresentable_deltaOne :
    IsPresentableQuasicategory.{0, 1} (Δ[1] : SSet.{1}) :=
  (isPresentable_nerve_finiteCompleteLattice Bool).of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso deltaOneIsoNerveBool.inv)

private def productFiberIso (S : SSet.{1}) (s : S _⦋0⦌) :
    pullback (snd (Δ[1] : SSet.{1}) S) (SSet.const (X := (Δ[0] : SSet.{1})) s) ≅ (Δ[1] : SSet.{1}) where
  hom := pullback.fst _ _ ≫ fst (Δ[1] : SSet.{1}) S
  inv := pullback.lift (lift (𝟙 (Δ[1] : SSet.{1})) (SSet.const s))
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [lift_snd, SSet.comp_const])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, lift_snd, SSet.comp_const, Category.id_comp, pullback.condition,
          SSet.comp_const]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  inv_hom_id := by
    rw [pullback.lift_fst_assoc, lift_fst]

private theorem isPullback_snd_deltaOne (S : SSet.{1}) :
    IsPullback (fst (Δ[1] : SSet.{1}) S) (snd (Δ[1] : SSet.{1}) S)
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct (Δ[1] : SSet.{1}) S)
    stdSimplex.isTerminalObj₀

private theorem isPresentableFibration_snd_deltaOne (S : SSet.{1}) :
    IsPresentableFibration.{0, 1} (snd (Δ[1] : SSet.{1}) S) where
  isCartesian := isCartesianFibration_of_isPullback (isPullback_snd_deltaOne S)
    (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1}))
  isCocartesian := by
    let : (Δ[1] : SSet.{1}).op.Quasicategory := quasicategory_op
    have hOpPb : IsPullback (SSet.opFunctor.map (fst (Δ[1] : SSet.{1}) S))
        (SSet.opFunctor.map (snd (Δ[1] : SSet.{1}) S))
        (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1}).op)
        (stdSimplex.isTerminalObj₀.from S.op) := by
      refine ((isPullback_snd_deltaOne S).map SSet.opEquivalence.functor).of_iso
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌)
        (by ext d x; rfl) (by ext d x; rfl)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact isCartesianFibration_of_isPullback hOpPb
      (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1}).op)
  fiberPresentable := fun s ↦ by
    let : (pullback (snd (Δ[1] : SSet.{1}) S) (SSet.const (X := (Δ[0] : SSet.{1})) s)).Quasicategory :=
      quasicategory_strictFiber_of_isCartesianFibration (isCartesianFibration_of_isPullback
        (isPullback_snd_deltaOne S) (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1}))) s
    exact isPresentable_deltaOne.of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (productFiberIso S s).inv)

private theorem not_isCartesianEdge_id_toPoint :
    ¬ IsCartesianEdge (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{1})) (𝟙 (Δ[1] : SSet.{1})) := by
  let e := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1})))
  have he : SSet.yonedaEquiv.symm e.edge = 𝟙 (Δ[1] : SSet.{1}) := Equiv.symm_apply_apply _ _
  rw [← he, isCartesianEdge_iff_isIso_homMk_of_isTerminal _ stdSimplex.isTerminalObj₀]
  intro h
  obtain ⟨g⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 h
  have h₀ : g.inv.edge 0 = 1 := congrArg (fun z : (Δ[1] : SSet.{1}) _⦋0⦌ ↦ z 0) g.inv.src_eq
  have h₁ : g.inv.edge 1 = 0 := congrArg (fun z : (Δ[1] : SSet.{1}) _⦋0⦌ ↦ z 0) g.inv.tgt_eq
  have hle : g.inv.edge 0 ≤ g.inv.edge 1 :=
    stdSimplex.monotone_apply g.inv.edge (by decide : (0 : Fin 2) ≤ 1)
  rw [h₀, h₁] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-! ### Part 1: Positive interval witness `S = Δ[1]`, `p₁ = snd Δ[1] Δ[1]` -/

private abbrev pInterval : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ Δ[1] := snd (Δ[1] : SSet.{1}) Δ[1]

private def diagSection : (sectionSpace pInterval (𝟙 (Δ[1] : SSet.{1}))) _⦋0⦌ :=
  (strictSectionVertexEquiv pInterval (𝟙 Δ[1])).symm ⟨lift (𝟙 Δ[1]) (𝟙 Δ[1]), lift_snd _ _⟩

private def constOneSection : (sectionSpace pInterval (𝟙 (Δ[1] : SSet.{1}))) _⦋0⦌ :=
  (strictSectionVertexEquiv pInterval (𝟙 Δ[1])).symm
    ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]), lift_snd _ _⟩

private theorem small_deltaOne : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun d ↦
  small_of_injective (f := (stdSimplex.objEquiv : (Δ[1] : SSet.{1}).obj d ≃ (d.unop ⟶ ⦋1⦌)))
    stdSimplex.objEquiv.injective

/-- Positive witness over `Δ[1]`: `pInterval = snd Δ[1] Δ[1]` is a presentable fibration whose
section space is locally small and small-cocomplete, whose Cartesian sections form an
unconditionally strongly reflective proper subcategory, and whose terminal evaluation is a
trivial Kan fibration. -/
example :
    IsPresentableFibration.{0, 1} pInterval ∧
    IsLocallySmallQuasicategory.{0, 1} (sectionSpace pInterval (𝟙 Δ[1])) ∧
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (sectionSpace pInterval (𝟙 Δ[1])) ∧
    IsStronglyReflectiveSubcategory.{0, 1} (cartesianSectionsProperty pInterval) ∧
    trivialKanFibrations (cartesianSectionsEvaluation pInterval (stdSimplex.obj₀Equiv.symm 1)) ∧
    cartesianSectionsProperty pInterval (HomotopyCategory.mk constOneSection) ∧
    ¬ cartesianSectionsProperty pInterval (HomotopyCategory.mk diagSection) := by
  have hp : IsPresentableFibration.{0, 1} pInterval := isPresentableFibration_snd_deltaOne Δ[1]
  have : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := small_deltaOne
  refine ⟨hp, hp.isLocallySmallQuasicategory_sectionSpace, hp.admitsSmallColimits_sectionSpace,
    isStronglyReflectiveSubcategory_cartesianSections_interval hp,
    trivialKanFibrations_cartesianSectionsEvaluation_one hp.isCartesian, ?_, ?_⟩
  · rw [cartesianSectionsProperty_eq_cartesianSectionProperty pInterval hp.isCartesian,
      cartesianSectionProperty_mk, constOneSection, Equiv.apply_symm_apply]
    apply isCartesianEdge_of_isPullback (isPullback_snd_deltaOne Δ[1])
    rw [lift_fst]
    exact (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1})).isCartesianEdge_const _
  · rw [cartesianSectionsProperty_eq_cartesianSectionProperty pInterval hp.isCartesian,
      cartesianSectionProperty_mk, diagSection, Equiv.apply_symm_apply,
      (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1})).isCartesianEdge_iff_of_isPullback
        (isPullback_snd_deltaOne Δ[1]), lift_fst]
    exact not_isCartesianEdge_id_toPoint

/-! ### Part 2: Positive non-quasicategory witness `S = Λ[2, 0]`, `p₂ = snd Δ[1] Λ[2, 0]` -/

private abbrev hornBase : SSet.{1} := Λ[2, 0]
private abbrev pHorn : (Δ[1] : SSet.{1}) ⊗ hornBase ⟶ hornBase := snd (Δ[1] : SSet.{1}) hornBase

private theorem small_hornBase : FunctorToTypes.Small.{0} hornBase := fun d ↦ by
  have : Small.{0} ((Δ[2] : SSet.{1}).obj d) :=
    small_of_injective (f := (stdSimplex.objEquiv : (Δ[2] : SSet.{1}).obj d ≃ (d.unop ⟶ ⦋2⦌)))
      stdSimplex.objEquiv.injective
  exact small_of_injective (f := fun x : hornBase.obj d ↦ x.val) Subtype.val_injective

private def hornEdge01 : (Δ[1] : SSet.{1}) ⟶ hornBase :=
  Subcomplex.lift (stdSimplex.δ (2 : Fin 3)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.horn_obj]
    intro hEq
    have hmem : (2 : Fin 3) ∈
        Set.range (stdSimplex.objEquiv ((stdSimplex.δ (2 : Fin 3)).app d x)).toOrderHom ∪ {0} :=
      hEq ▸ Set.mem_univ 2
    rcases hmem with ⟨j, hj⟩ | h0
    · exact Fin.succAbove_ne 2 _ hj
    · exact (by decide : (2 : Fin 3) ≠ 0) h0)

private def hornEdge02 : (Δ[1] : SSet.{1}) ⟶ hornBase :=
  Subcomplex.lift (stdSimplex.δ (1 : Fin 3)) (by
    rintro d _ ⟨x, rfl⟩
    rw [SSet.horn_obj]
    intro hEq
    have hmem : (1 : Fin 3) ∈
        Set.range (stdSimplex.objEquiv ((stdSimplex.δ (1 : Fin 3)).app d x)).toOrderHom ∪ {0} :=
      hEq ▸ Set.mem_univ 1
    rcases hmem with ⟨j, hj⟩ | h0
    · exact Fin.succAbove_ne 1 _ hj
    · exact (by decide : (1 : Fin 3) ≠ 0) h0)

private theorem hornEdge01_ι : hornEdge01 ≫ (horn 2 0).ι = stdSimplex.δ (2 : Fin 3) := by
  ext d x; rfl

private theorem hornEdge02_ι : hornEdge02 ≫ (horn 2 0).ι = stdSimplex.δ (1 : Fin 3) := by
  ext d x; rfl

private def collapse01Map : (Δ[2] : SSet.{1}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i = 2 then 1 else 0, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩)

private def collapse12Map : (Δ[2] : SSet.{1}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i = 0 then 0 else 1, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩)

private def hornConstSection : (sectionSpace pHorn (𝟙 hornBase)) _⦋0⦌ :=
  (strictSectionVertexEquiv pHorn (𝟙 hornBase)).symm
    ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 hornBase), lift_snd _ _⟩

private def hornHalfConstSection : (sectionSpace pHorn (𝟙 hornBase)) _⦋0⦌ :=
  (strictSectionVertexEquiv pHorn (𝟙 hornBase)).symm
    ⟨lift ((horn 2 0).ι ≫ collapse01Map) (𝟙 hornBase), lift_snd _ _⟩

private def hornNonConstSection : (sectionSpace pHorn (𝟙 hornBase)) _⦋0⦌ :=
  (strictSectionVertexEquiv pHorn (𝟙 hornBase)).symm
    ⟨lift ((horn 2 0).ι ≫ collapse12Map) (𝟙 hornBase), lift_snd _ _⟩

/-- Positive witness over the non-quasicategory base `Λ[2, 0]`: `pHorn` is a presentable
fibration whose section space is locally small and small-cocomplete, whose edge restrictions
preserve small colimits, and whose edgewise intersection `𝒞₀ = ⋂_e 𝒞(e)` is strictly proper
(`∅ ≠ 𝒞₀ ⊊ 𝒞(e₀₁) ⊊ 𝒞`). -/
example :
    IsPresentableFibration.{0, 1} pHorn ∧
    IsLocallySmallQuasicategory.{0, 1} (sectionSpace pHorn (𝟙 hornBase)) ∧
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (sectionSpace pHorn (𝟙 hornBase)) ∧
    PresheafAmbient.PreservesSmallColimits.{0, 1} (edgeRestriction pHorn hornEdge01) ∧
    cartesianSections pHorn = ⨅ e : (Δ[1] : SSet.{1}) ⟶ hornBase, edgeCartesianSections pHorn e ∧
    cartesianSectionsProperty pHorn (HomotopyCategory.mk hornConstSection) ∧
    edgeCartesianProperty pHorn hornEdge01 (HomotopyCategory.mk hornHalfConstSection) ∧
    ¬ cartesianSectionsProperty pHorn (HomotopyCategory.mk hornHalfConstSection) ∧
    ¬ edgeCartesianProperty pHorn hornEdge01 (HomotopyCategory.mk hornNonConstSection) := by
  have hp : IsPresentableFibration.{0, 1} pHorn := isPresentableFibration_snd_deltaOne hornBase
  have : FunctorToTypes.Small.{0} hornBase := small_hornBase
  have hEdge01_collapse01 : hornEdge01 ≫ (horn 2 0).ι ≫ collapse01Map =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [← Category.assoc, hornEdge01_ι]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  have hEdge02_collapse01 : hornEdge02 ≫ (horn 2 0).ι ≫ collapse01Map = 𝟙 (Δ[1] : SSet.{1}) := by
    rw [← Category.assoc, hornEdge02_ι]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  have hEdge01_collapse12 : hornEdge01 ≫ (horn 2 0).ι ≫ collapse12Map = 𝟙 (Δ[1] : SSet.{1}) := by
    rw [← Category.assoc, hornEdge01_ι]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    fin_cases i <;> rfl
  refine ⟨hp, hp.isLocallySmallQuasicategory_sectionSpace, hp.admitsSmallColimits_sectionSpace,
    preservesSmallColimits_edgeRestriction hp hornEdge01,
    cartesianSections_eq_iInf_edgeCartesianSections pHorn, ?_, ?_, ?_, ?_⟩
  · intro e
    change IsCartesianEdge pHorn (e ≫ (strictSectionVertexEquiv pHorn (𝟙 hornBase) hornConstSection).val)
    rw [hornConstSection, Equiv.apply_symm_apply]
    apply isCartesianEdge_of_isPullback (isPullback_snd_deltaOne hornBase)
    rw [Category.assoc, lift_fst, SSet.comp_const]
    exact (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1})).isCartesianEdge_const _
  · change IsCartesianEdge pHorn
      (hornEdge01 ≫ (strictSectionVertexEquiv pHorn (𝟙 hornBase) hornHalfConstSection).val)
    rw [hornHalfConstSection, Equiv.apply_symm_apply]
    apply isCartesianEdge_of_isPullback (isPullback_snd_deltaOne hornBase)
    rw [Category.assoc, lift_fst, hEdge01_collapse01]
    exact (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1})).isCartesianEdge_const _
  · intro hAll
    have h02 : IsCartesianEdge pHorn
        (hornEdge02 ≫ (strictSectionVertexEquiv pHorn (𝟙 hornBase) hornHalfConstSection).val) :=
      hAll hornEdge02
    rw [hornHalfConstSection, Equiv.apply_symm_apply,
      (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1})).isCartesianEdge_iff_of_isPullback
        (isPullback_snd_deltaOne hornBase), Category.assoc, lift_fst, hEdge02_collapse01] at h02
    exact not_isCartesianEdge_id_toPoint h02
  · intro h01
    change IsCartesianEdge pHorn
      (hornEdge01 ≫ (strictSectionVertexEquiv pHorn (𝟙 hornBase) hornNonConstSection).val) at h01
    rw [hornNonConstSection, Equiv.apply_symm_apply,
      (MarkedSSet.isCartesianFibration_toPoint (Δ[1] : SSet.{1})).isCartesianEdge_iff_of_isPullback
        (isPullback_snd_deltaOne hornBase), Category.assoc, lift_fst, hEdge01_collapse12] at h01
    exact not_isCartesianEdge_id_toPoint h01

/-! ### Part 3: Negative / boundary witnesses -/

private abbrev emptySSet : SSet.{1} := (⊥ : (Δ[0] : SSet.{1}).Subcomplex).toSSet

private theorem not_admitsSmallColimits_of_isEmpty {C : SSet.{1}} (hEmpty : IsEmpty (C _⦋0⦌)) :
    ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1} C := by
  intro hCol
  have : FunctorToTypes.Small.{0} emptySSet := fun d ↦ by
    have : IsEmpty (emptySSet.obj d) := ⟨fun x ↦ x.property⟩
    infer_instance
  let d₀ : emptySSet ⟶ C :=
    { app := fun _ ↦ ↾fun x ↦ x.property.elim
      naturality := fun _ _ _ ↦ by ext x; exact x.property.elim }
  obtain ⟨q, _, _⟩ := hCol d₀
  exact hEmpty.false ((simplicialRightConePoint.app emptySSet ≫ q).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0))

/-- Boundary witness 1: `stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]` has empty section space (failing
`AdmitsSmallColimits`) and is neither a Cartesian fibration nor a presentable fibration. -/
example :
    IsEmpty ((sectionSpace (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) (𝟙 Δ[1])) _⦋0⦌) ∧
    ¬ PresheafAmbient.AdmitsSmallColimits.{0, 1}
        (sectionSpace (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) (𝟙 Δ[1])) ∧
    ¬ IsPresentableFibration.{0, 1} (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) := by
  have hEmpty : IsEmpty
      ((sectionSpace (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) (𝟙 Δ[1])) _⦋0⦌) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨s, hs⟩ := strictSectionVertexEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ Δ[1])
      (𝟙 Δ[1]) x
    have h0 := congrArg (fun f : (Δ[1] : SSet.{1}) ⟶ Δ[1] ↦
      stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) hs
    have hL : stdSimplex.obj₀Equiv
        ((s ≫ stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = 1 := by
      have hsub : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.obj₀Equiv.injective; exact Subsingleton.elim (α := Fin 1) _ _
      change stdSimplex.obj₀Equiv ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)
        (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = 1
      rw [hsub]; rfl
    have hR : stdSimplex.obj₀Equiv
        (NatTrans.app (𝟙 (Δ[1] : SSet.{1})) (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = 0 := rfl
    rw [hL, hR] at h0
    exact (by decide : (1 : Fin 2) ≠ 0) h0
  refine ⟨hEmpty, not_admitsSmallColimits_of_isEmpty hEmpty, fun hp ↦ ?_⟩
  exact not_admitsSmallColimits_of_isEmpty hEmpty hp.admitsSmallColimits_sectionSpace

/-- Boundary witness 2: `stdSimplex.isTerminalObj₀.from emptySSet : emptySSet ⟶ Δ[0]` is
vacuously a Cartesian fibration, yet fails `IsPresentableFibration` because its strict fiber over
`0` is empty and fails `AdmitsSmallColimits`. -/
example :
    IsCartesianFibration (stdSimplex.isTerminalObj₀.from emptySSet) ∧
    ¬ IsPresentableFibration.{0, 1} (stdSimplex.isTerminalObj₀.from emptySSet) := by
  let pBot : emptySSet ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from emptySSet
  have hEmptyBot (d : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.obj d) := ⟨fun x ↦ x.property⟩
  have hCart : IsCartesianFibration pBot := by
    refine ⟨?_, fun b y _ ↦ ?_⟩
    · apply (innerFibration_iff pBot).2
      rintro _ _ _ @⟨n, i, h0, hi⟩
      constructor
      intro d _ _
      exact (hEmptyBot (op ⦋0⦌)).elim
        (d.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm 0, by rw [SSet.horn_obj_zero]; trivial⟩)
    · exact (hEmptyBot (op ⦋0⦌)).elim (y.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
  refine ⟨hCart, fun hp ↦ ?_⟩
  have hFibEmpty : IsEmpty
      ((pullback pBot (SSet.const (X := (Δ[0] : SSet.{1})) (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌) :=
    ⟨fun x ↦ (hEmptyBot (op ⦋0⦌)).false ((pullback.fst pBot _).app (op ⦋0⦌) x)⟩
  exact not_admitsSmallColimits_of_isEmpty hFibEmpty
    (hp.fiberPresentable (stdSimplex.obj₀Equiv.symm 0)).2

end

end HigherToposTheory.Examples.PresentableSectionLocalization
