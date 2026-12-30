module

import HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter5.CocompletionInclusionAdjoint

/-!
# Examples for `Cat_∞^{𝒦'} ⟶ Cat_∞^{𝒦}` left adjoints (HTT Corollary 5.3.6.10)

Concrete witnesses and a sharp boundary control for
`HigherToposTheory.Chapter5.CocompletionInclusionAdjoint`:

1. **Positive witness 1 (unconditional presheaf universal unit, HTT Example 5.3.6.6)**:
   On the concrete quasicategories `Δ[0]` and `Δ[1]`, `presheaf_isUniversalUnit_catInfinityColimit`
   yields a `⊥`-colimit-preserving unit point into `printedPresheaves` inducing a simplicial
   geometric weak equivalence on every Kan mapping space into `D ∈ Cat_∞^{small}`.
2. **Positive witness 2 (nontrivial relative `P_Σ(Δ[0])` universal unit, HTT Remark 5.5.8.16(3))**:
   For `𝒦 = finiteDiscreteShapes ≠ ⊥` and `𝒦' = smallShapes`, `productPreservingPresheaf_isUniversalUnit_catInfinityColimit`
   yields a finite-coproduct-preserving unit point `Δ[0] ⟶ P_Σ(Δ[0])` inducing a simplicial
   geometric weak equivalence on every Kan mapping space into `D ∈ Cat_∞^{small}` inside
   `Cat_∞^{finiteDiscreteShapes}`.
3. **Positive witness 3 (equality left adjoints with objectwise formula and `Cat_∞` embedding)**:
   Both `catInfinityColimitInclusion (le_refl ⊥)` and `catInfinityColimitInclusion (le_refl smallShapes)`
   have explicit quasicategory left adjoints fixing every object vertex, `catInfinityColimitBotIso`
   identifies `Cat_∞^{⊥} ≅ Cat_∞`, and `catInfinityColimitInclusion_comp_toCatInfinity` verifies
   compatibility of the subcategory inclusions into `Cat_∞`.
4. **Negative control (strict subcomplex exclusion on `nerve (Fin 2)`)**:
   For the empty-diagram class `𝒦 = (· = nerve (Discrete PEmpty))` on `nerve (Fin 2)`, the
   identity preserves `𝒦`-indexed colimits (so its vertex belongs to `colimitPreservingHom 𝒦`),
   whereas the constant functor at `1 : Fin 2` fails to preserve the initial object `0 : Fin 2`
   and is strictly excluded from `colimitPreservingHom 𝒦`.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.CocompletionInclusionAdjoint
open scoped Simplicial

namespace CocompletionInclusionAdjointExamples

noncomputable section

/-- Positive witness 1a: unconditional presheaf universal unit on `Δ[0]` (HTT Example 5.3.6.6). -/
example :
    let CLift : catInfinityColimitSimplicial.{1} (⊥ : ObjectProperty SSet.{1}) :=
      ⟨⟨(SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}),
          (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (Δ[0] : SSet.{0})).2
            inferInstance⟩,
        fun _ hK _ ↦ False.elim hK⟩
    let PC : catInfinityColimitSimplicial.{1} smallShapes.{0, 1} :=
      ⟨⟨printedPresheaves (Δ[0] : SSet.{0}), inferInstance⟩,
        (isFreeCocompletion_printedYonedaEmbedding (Δ[0] : SSet.{0})).admits⟩
    ∃ (hjPres : PreservesColimitsIndexedBy (⊥ : ObjectProperty SSet.{1})
        (printedYonedaEmbedding (Δ[0] : SSet.{0}))),
      ∀ D : catInfinityColimitSimplicial.{1} smallShapes.{0, 1},
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤
              smallShapes.{0, 1})).map PC D ≫
            eHomWhiskerRight SSet.{2}
              (ForgetEnrichment.homOf SSet.{2}
                (colimitPreservingPoint (𝒦 := ⊥) (C := CLift.1) (D := PC.1)
                  (printedYonedaEmbedding (Δ[0] : SSet.{0})) hjPres :
                  𝟙_ SSet.{2} ⟶ (CLift ⟶[SSet.{2}]
                    (catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤
                      smallShapes.{0, 1})).obj PC)))
              (ForgetEnrichment.of SSet.{2}
                ((catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤
                  smallShapes.{0, 1})).obj D))) :=
  presheaf_isUniversalUnit_catInfinityColimit (Δ[0] : SSet.{0})

/-- Positive witness 1b: unconditional presheaf universal unit on `Δ[1]` (non-discrete spine). -/
example :
    let CLift : catInfinityColimitSimplicial.{1} (⊥ : ObjectProperty SSet.{1}) :=
      ⟨⟨(SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}),
          (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (Δ[1] : SSet.{0})).2
            inferInstance⟩,
        fun _ hK _ ↦ False.elim hK⟩
    let PC : catInfinityColimitSimplicial.{1} smallShapes.{0, 1} :=
      ⟨⟨printedPresheaves (Δ[1] : SSet.{0}), inferInstance⟩,
        (isFreeCocompletion_printedYonedaEmbedding (Δ[1] : SSet.{0})).admits⟩
    ∃ (hjPres : PreservesColimitsIndexedBy (⊥ : ObjectProperty SSet.{1})
        (printedYonedaEmbedding (Δ[1] : SSet.{0}))),
      ∀ D : catInfinityColimitSimplicial.{1} smallShapes.{0, 1},
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤
              smallShapes.{0, 1})).map PC D ≫
            eHomWhiskerRight SSet.{2}
              (ForgetEnrichment.homOf SSet.{2}
                (colimitPreservingPoint (𝒦 := ⊥) (C := CLift.1) (D := PC.1)
                  (printedYonedaEmbedding (Δ[1] : SSet.{0})) hjPres :
                  𝟙_ SSet.{2} ⟶ (CLift ⟶[SSet.{2}]
                    (catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤
                      smallShapes.{0, 1})).obj PC)))
              (ForgetEnrichment.of SSet.{2}
                ((catInfinityColimitSimplicialInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤
                  smallShapes.{0, 1})).obj D))) :=
  presheaf_isUniversalUnit_catInfinityColimit (Δ[1] : SSet.{0})

private theorem isColimitDiagram_of_isTerminal {U K : SSet} (hU : Limits.IsTerminal U)
    (g : simplicialJoin K Δ[0] ⟶ U) : IsColimitDiagram g := by
  let p := simplicialJoinInl K Δ[0] ≫ g
  change LeanFormalizations.Quasicategories.IsInitial (simplicialUndercategory p) _
  refine LeanFormalizations.Quasicategories.isInitial_iff_boundary.2 fun n f _ ↦
    ⟨(simplicialUndercategoryHomEquiv p _).symm ⟨hU.from _, hU.hom_ext _ _⟩, ?_⟩
  exact (simplicialUndercategoryHomEquiv p _).injective (Subtype.ext (hU.hom_ext _ _))

private theorem admitsKappaSmallCoproducts_deltaZero :
    AdmitsKappaSmallCoproducts (Δ[0] : SSet.{0}) Cardinal.aleph0.{0} := fun _ _ _ ↦ by
  refine ⟨(simplicialUndercategoryVertexEquiv _).symm
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩, ?_⟩
  rw [IsCoproduct, isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  exact isColimitDiagram_of_isTerminal SSet.stdSimplex.isTerminalObj₀ _

private theorem admitsFiniteDiscrete_ulift_deltaZero :
    AdmitsColimitsIndexedBy finiteDiscreteShapes.{1}
      ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})) := by
  have hU : Limits.IsTerminal ((SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})) :=
    SSet.stdSimplex.isTerminalObj₀.isTerminalObj SSet.uliftFunctor.{1, 0}
  exact fun _ _ _ ↦ ⟨hU.from _, hU.hom_ext _ _, isColimitDiagram_of_isTerminal hU _⟩

/-- Positive witness 2: nontrivial relative (`𝒦 = finiteDiscreteShapes ≠ ⊥`) universal unit on
`Δ[0] ⟶ P_Σ(Δ[0])` inside `Cat_∞^{finiteDiscreteShapes}` (HTT Remark 5.5.8.16(3)). -/
example :
    let CLift : catInfinityColimitSimplicial.{1} finiteDiscreteShapes.{1} :=
      ⟨⟨(SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0}),
          (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (Δ[0] : SSet.{0})).2
            inferInstance⟩,
        admitsFiniteDiscrete_ulift_deltaZero⟩
    let PSigmaC : catInfinityColimitSimplicial.{1} smallShapes.{0, 1} :=
      ⟨⟨(productPreservingPresheaves (Δ[0] : SSet.{0}) : SSet.{1}), fullSubcategory_quasicategory _⟩,
        admitsColimitsIndexedBy_smallShapes_productPreservingPresheaves
          admitsKappaSmallCoproducts_deltaZero⟩
    ∃ (hjPres : PreservesColimitsIndexedBy finiteDiscreteShapes.{1}
        (productPreservingYoneda (Δ[0] : SSet.{0}))),
      ∀ D : catInfinityColimitSimplicial.{1} smallShapes.{0, 1},
        simplicialGeometricWeakEquivalences
          ((catInfinityColimitSimplicialInclusion
              finiteDiscreteShapes_le_smallShapes.{0}).map PSigmaC D ≫
            eHomWhiskerRight SSet.{2}
              (ForgetEnrichment.homOf SSet.{2}
                (colimitPreservingPoint (𝒦 := finiteDiscreteShapes.{1})
                  (C := CLift.1) (D := PSigmaC.1)
                  (productPreservingYoneda (Δ[0] : SSet.{0})) hjPres :
                  𝟙_ SSet.{2} ⟶ (CLift ⟶[SSet.{2}]
                    (catInfinityColimitSimplicialInclusion
                      finiteDiscreteShapes_le_smallShapes.{0}).obj PSigmaC)))
              (ForgetEnrichment.of SSet.{2}
                ((catInfinityColimitSimplicialInclusion
                  finiteDiscreteShapes_le_smallShapes.{0}).obj D))) :=
  productPreservingPresheaf_isUniversalUnit_catInfinityColimit (Δ[0] : SSet.{0})
    admitsKappaSmallCoproducts_deltaZero admitsFiniteDiscrete_ulift_deltaZero

/-- Positive witness 3: unconditional equality left adjoints on `⊥` and `smallShapes` with their
objectwise formula, compatibility of `catInfinityColimitBotIso` and
`catInfinityColimitToCatInfinity`, and Kan-complex structure on the Hom spaces of `Cat_∞^{⊥}`. -/
example :
    let ptBot : ColimitQuasicategory (⊥ : ObjectProperty SSet.{0}) :=
      ⟨⟨(Δ[0] : SSet.{0}), inferInstance⟩, fun _ hK _ ↦ False.elim hK⟩
    (∃ L : catInfinityColimit.{0} ⊥ ⟶ catInfinityColimit.{0} ⊥,
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion (le_refl (⊥ : ObjectProperty SSet.{0}))) ∧
      L.app (op ⦋0⦌) ((coherentNerveVertexEquiv (catInfinityColimitSimplicial ⊥)).symm ptBot) =
        (coherentNerveVertexEquiv (catInfinityColimitSimplicial ⊥)).symm ptBot) ∧
    (∃ L : catInfinityColimit.{1} smallShapes.{0, 1} ⟶ catInfinityColimit.{1} smallShapes.{0, 1},
      IsQuasicategoryLeftAdjoint L (catInfinityColimitInclusion (le_refl smallShapes.{0, 1}))) ∧
    catInfinityColimitInclusion (bot_le : (⊥ : ObjectProperty SSet.{1}) ≤ smallShapes.{0, 1}) ≫
        catInfinityColimitBotIso.{1}.hom =
      catInfinityColimitToCatInfinity smallShapes.{0, 1} ∧
    (colimitPreservingHom (⊥ : ObjectProperty SSet.{0})
      ⟨(Δ[0] : SSet.{0}), inferInstance⟩ ⟨(Δ[1] : SSet.{0}), inferInstance⟩ : SSet.{1}).KanComplex := by
  intro ptBot
  obtain ⟨L₀, hL₀, hFix₀⟩ :=
    exists_leftAdjoint_catInfinityColimitInclusion_eq (⊥ : ObjectProperty SSet.{0})
  obtain ⟨L₁, hL₁, _⟩ :=
    exists_leftAdjoint_catInfinityColimitInclusion_eq smallShapes.{0, 1}
  refine ⟨⟨L₀, hL₀, hFix₀ ptBot⟩, ⟨L₁, hL₁⟩, ?_,
    kanComplex_colimitPreservingHom (⊥ : ObjectProperty SSet.{0})
      ⟨(Δ[0] : SSet.{0}), inferInstance⟩ ⟨(Δ[1] : SSet.{0}), inferInstance⟩⟩
  rw [catInfinityColimitBotIso_hom, catInfinityColimitInclusion_comp_toCatInfinity]

/-! ### Negative control: initial-object preservation strictly filters `colimitPreservingHom` -/

private abbrev EmptyShape : SSet.{0} := nerve (Discrete PEmpty.{1})
private abbrev InitialClass : ObjectProperty SSet.{0} := fun K ↦ K = EmptyShape
private abbrev WalkArrow : SmallQuasicategory.{0} := ⟨nerve (Fin 2), inferInstance⟩

private def emptyDiagram : Discrete PEmpty.{1} ⥤ Fin 2 where
  obj x := PEmpty.elim x.as
  map {x} _ := PEmpty.elim x.as

private def initialZeroCocone : Cocone emptyDiagram where
  pt := (0 : Fin 2)
  ι := { app := fun x ↦ PEmpty.elim x.as }

private def initialZeroIsColimit : IsColimit initialZeroCocone where
  desc s := homOfLE (Fin.zero_le s.pt)
  fac _ x := PEmpty.elim x.as
  uniq _ _ _ := Subsingleton.elim _ _

private def constOneFunctor : Fin 2 ⥤ Fin 2 := (Functor.const (Fin 2)).obj (1 : Fin 2)

/-- Negative control: for `InitialClass` (empty-indexed colimits = initial objects) on
`nerve (Fin 2)`, the identity lies in `colimitPreservingHom InitialClass`, whereas the constant
functor at `1 : Fin 2` fails to preserve the initial object `0 : Fin 2` and is excluded from
`colimitPreservingHom InitialClass`. -/
example :
    (catInfinity.homVertexEquiv WalkArrow WalkArrow).symm (𝟙 WalkArrow.1) ∈
      (colimitPreservingHom InitialClass WalkArrow WalkArrow).obj (op ⦋0⦌) ∧
    (catInfinity.homVertexEquiv WalkArrow WalkArrow).symm (nerveMap constOneFunctor) ∉
      (colimitPreservingHom InitialClass WalkArrow WalkArrow).obj (op ⦋0⦌) := by
  constructor
  · rw [mem_colimitPreservingHom_zero, Equiv.apply_symm_apply]
    exact PreservesColimitsIndexedBy.id InitialClass WalkArrow.1
  · rw [mem_colimitPreservingHom_zero, Equiv.apply_symm_apply]
    intro hPres
    have hColim0 : IsColimitDiagram (nerveCoconeDiagram initialZeroCocone) :=
      (isColimitDiagram_nerveCoconeDiagram_iff initialZeroCocone).2 ⟨initialZeroIsColimit⟩
    have hColim1 : IsColimitDiagram (nerveCoconeDiagram initialZeroCocone ≫ nerveMap constOneFunctor) :=
      hPres (rfl : EmptyShape = EmptyShape) (nerveCoconeDiagram initialZeroCocone) hColim0
    let F1 : Discrete PEmpty.{1} ⥤ Fin 2 := emptyDiagram ⋙ constOneFunctor
    let q' : simplicialJoin EmptyShape Δ[0] ⟶ nerve (Fin 2) :=
      nerveCoconeDiagram initialZeroCocone ≫ nerveMap constOneFunctor
    have hinl : simplicialJoinInl EmptyShape Δ[0] ≫ q' = nerveMap F1 := by
      apply SSet.hom_ext
      rintro ⟨⟨n⟩⟩
      apply ConcreteCategory.hom_ext
      intro σ
      exact PEmpty.elim (σ.obj 0).as
    let v := (simplicialUndercategoryVertexEquiv (nerveMap F1)).symm ⟨q', hinl⟩
    let c : Cocone F1 := nerveEquiv ((nerveCoconeIso F1).inv.app (op ⦋0⦌) v)
    have hc : nerveCoconeDiagram c = q' := by
      have hv : (nerveCoconeIso F1).hom.app (op ⦋0⦌) (nerveEquiv.symm c) = v :=
        (congrArg _ (nerveEquiv.symm_apply_apply _)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveCoconeIso F1).inv_hom_id _) v)
      rw [nerveCoconeDiagram_eq_vertexEquiv]
      exact (congrArg (fun u ↦ (simplicialUndercategoryVertexEquiv (nerveMap F1) u).val) hv).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
    have hcPt : c.pt = (1 : Fin 2) := by
      have hInr : (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm (nerveEquiv.symm c.pt) =
          (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm
            (nerveEquiv.symm (1 : Fin 2)) := by
        calc (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm (nerveEquiv.symm c.pt)
            = simplicialJoinInr EmptyShape Δ[0] ≫ nerveCoconeDiagram c :=
              (nerveCoconeDiagram_inr c).symm
          _ = (simplicialJoinInr EmptyShape Δ[0] ≫ nerveCoconeDiagram initialZeroCocone) ≫
                nerveMap constOneFunctor := by
              rw [hc, Category.assoc]
          _ = (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm
                (nerveEquiv.symm (0 : Fin 2)) ≫ nerveMap constOneFunctor := by
              rw [nerveCoconeDiagram_inr initialZeroCocone]; rfl
          _ = (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm
                (nerveEquiv.symm (1 : Fin 2)) :=
              (SSet.yonedaEquiv_symm_comp (X := nerve (Fin 2)) (n := ⦋0⦌)
                (nerveEquiv.symm (0 : Fin 2)) (nerveMap constOneFunctor)).trans
                (congrArg (SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm
                  (nerveMap_app_mk₀ constOneFunctor (0 : Fin 2)))
      exact nerveEquiv.symm.injective
        ((SSet.yonedaEquiv (X := nerve (Fin 2)) (n := ⦋0⦌)).symm.injective hInr)
    have hColimC : IsColimitDiagram (nerveCoconeDiagram c) := hc.symm ▸ hColim1
    obtain ⟨hIso1⟩ := (isColimitDiagram_nerveCoconeDiagram_iff c).1 hColimC
    let zeroCocone : Cocone F1 :=
      { pt := (0 : Fin 2)
        ι := { app := fun x ↦ PEmpty.elim x.as } }
    have hLe : (1 : Fin 2) ≤ (0 : Fin 2) := by
      rw [← hcPt]
      exact leOfHom (hIso1.desc zeroCocone)
    exact absurd hLe (by decide)

end

end CocompletionInclusionAdjointExamples
