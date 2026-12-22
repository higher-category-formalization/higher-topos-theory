module

public import HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
public import HigherToposTheory.Chapter5.AdjointKanExtension
public import HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.AdjointKanExtension
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.AdjunctionIntervalStrictification
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.PresheafRestrictionAdjoint
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CocartesianULift
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange

/-!
# Adjunction for colimit-preserving functors out of presheaves (HTT Corollary 5.2.6.5)

Let `C : SSet.{u}` be a small quasicategory and `D : SSet.{u + 1}` a locally small
quasicategory. For any small-colimit-preserving functor `F : printedPresheaves C ⟶ D`,
let `f := printedYonedaEmbedding C ≫ F` and let
`G := j' ≫ (pre (opFunctor.map f)).app spaces.{u} : D ⟶ printedPresheaves C`, where
`j' : D ⟶ (ihom D.op).obj spaces.{u}` is a locally small Yoneda embedding of `D`.
Then:

1. `G` is right adjoint to `F` (`isQuasicategoryLeftAdjoint_presheafColimitFunctor`).
2. For any unit `η : AdjunctionUnitTransformation F G` (`η.IsUnit`), the whiskered
   transformation `f = j_C ≫ F ⟹ (j_C ≫ F) ≫ (G ≫ F)` exhibits `G ≫ F` as a left
   Kan extension of `f` along `f` (`isLeftKan_presheafColimitAdjunction_unit`).

Note that once a small-colimit-preserving functor `F : P(C) ⟶ D` is given, neither
claim requires `D` to admit all small colimits; in HTT Corollary 5.2.6.5 that
hypothesis ensures the existence of such `F` from an arbitrary `f : C ⟶ D` via
Theorem 5.1.5.6.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Contravariant representable presheaves preserve all limits -/

set_option backward.isDefEq.respectTransparency false in
/-- Every contravariant representable presheaf `printedYonedaPresheaf y : L(A.op) ⟶ spaces`
preserves all limits in `L(A.op)`. -/
theorem isLimitDiagram_printedYonedaPresheaf {A : SSet.{u}} [A.Quasicategory]
    {K : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A.op)
    (hq : IsLimitDiagram q) (y : A _⦋0⦌) :
    IsLimitDiagram (q ≫ printedYonedaPresheaf y) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let B := realizationSingularCategory A
  let a : B := printedYonedaObject y
  let h : ∀ b : B, (b ⟶[SSet.{u}] a).KanComplex := fun b ↦ rsKan A b a
  let i := printedYonedaPresheafPresentation A
  let E := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  have hPresEquiv : SimplicialMap.IsCategoricalEquivalence i := by
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    apply categoricalEquivalences.comp_mem
    · exact categoricalEquivalences_uliftFunctor_map
        ((categoricalEquivalences_op_iff (spaceUnit A)).2
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences)
    · exact categoricalEquivalences.of_isIso _
  rw [printedYonedaPresheaf_eq y]
  have he := covariantYoneda_precomp q i a h
  apply (congrArg (fun c : simplicialLeftCone K ⟶ spaces.{u} ↦ IsLimitDiagram c) he).mpr
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : (Δ[0] : SSet.{u + 1}) ⟶ E)
  have hE : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{u + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2 (rsKan A b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hE
  let : E.Quasicategory := quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : (L.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  have hi : IsLimitDiagram (q ≫ i) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hPresEquiv q).2 hq
  have ht := (isLimitDiagram_iff_representableSectionRestriction (q ≫ i)).1 hi
    (coherentCovariantYonedaVertex a)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hpb := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (coherentCovariantYonedaDiagram (q ≫ i) a h))
    leftFibrations_pointedSpacesProjection
  have e := coherentCovariantYonedaDiagramIso (q ≫ i) a h
  exact (isLimitDiagram_iff_classifiedSectionRestriction _ _
    (LeftFibrationCovariantZigzag.of_iso e hpb)).2
    ((sectionRestriction_iff_baseChange hp (q ≫ i) (simplicialLeftConeDiagram.app K)).1 ht)

/-! ### Section 2: Transpose between `B ⟶ Fun(A.op, S)` and `A ⟶ Fun(B, S).op` -/

private def uliftOpIso (X : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj X.op ≅ ((SSet.uliftFunctor.{u + 1, u}).obj X).op :=
  Iso.refl _

private theorem uliftOpIso_naturality {X Y : SSet.{u}} (h : X ⟶ Y) :
    (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map h) ≫ (uliftOpIso Y).hom =
      (uliftOpIso X).hom ≫ opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map h) :=
  rfl

/-- Transpose a morphism `H : B ⟶ Fun(A.op, S)` to `A ⟶ Fun(B, S).op`. -/
private def presheafTranspose {A B S : SSet.{v}} (H : B ⟶ (ihom A.op).obj S) :
    A ⟶ ((ihom B).obj S).op :=
  (opFunctorCompOpFunctorIso.app A).inv ≫
    opFunctor.map (curry ((β_ B A.op).hom ≫ uncurry H))

private theorem presheafTranspose_natural_pre {A' A B S : SSet.{v}} (k : A' ⟶ A)
    (H : B ⟶ (ihom A.op).obj S) :
    presheafTranspose (H ≫ (pre (opFunctor.map k)).app S) = k ≫ presheafTranspose H := by
  unfold presheafTranspose
  have hcur : curry ((β_ B A'.op).hom ≫ uncurry (H ≫ (pre (opFunctor.map k)).app S)) =
      opFunctor.map k ≫ curry ((β_ B A.op).hom ≫ uncurry H) := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_natural_left, uncurry_curry]
    have hbr : (B ◁ opFunctor.map k) ≫ (β_ B A.op).hom =
        (β_ B A'.op).hom ≫ (opFunctor.map k ▷ B) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, ← hbr, Category.assoc]
  rw [hcur, Functor.map_comp, ← Category.assoc]
  have hnat := (opFunctorCompOpFunctorIso.inv.naturality k).symm
  change k ≫ (opFunctorCompOpFunctorIso.app A).inv =
    (opFunctorCompOpFunctorIso.app A').inv ≫ opFunctor.map (opFunctor.map k) at hnat
  rw [← hnat, Category.assoc]

private theorem presheafTranspose_op {A B S : SSet.{v}} (H : B ⟶ (ihom A.op).obj S) :
    opFunctor.map (presheafTranspose H) ≫ (opFunctorCompOpFunctorIso.app ((ihom B).obj S)).hom =
      curry ((β_ B A.op).hom ≫ uncurry H) := by
  unfold presheafTranspose
  rw [Functor.map_comp, Category.assoc]
  have hn := opFunctorCompOpFunctorIso.hom.naturality (curry ((β_ B A.op).hom ≫ uncurry H))
  change opFunctor.map (opFunctor.map (curry ((β_ B A.op).hom ≫ uncurry H))) ≫
      (opFunctorCompOpFunctorIso.app ((ihom B).obj S)).hom =
    (opFunctorCompOpFunctorIso.app A.op).hom ≫ curry ((β_ B A.op).hom ≫ uncurry H) at hn
  rw [hn, ← Category.assoc]
  have h := SSet.opEquivalence.functor_unitIso_comp A
  change opFunctor.map (opFunctorCompOpFunctorIso.app A).inv ≫
    (opFunctorCompOpFunctorIso.app A.op).hom = 𝟙 A.op at h
  rw [h, Category.id_comp]

private theorem slice_uncurry_local {A B S : SSet.{v}} (q : B ⟶ (ihom A).obj S) (b : B _⦋0⦌) :
    lift (𝟙 A) (SSet.const b) ≫ uncurry q =
      (SSet.functionSpaceVertexEquiv A S).symm (q.app (op ⦋0⦌) b) := by
  obtain ⟨F, hF⟩ := (SSet.functionSpaceVertexEquiv A S).surjective (q.app (op ⦋0⦌) b)
  have hb : SSet.yonedaEquiv.symm b ≫ q =
      SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A S F) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hF]
  have hs : lift (𝟙 A) (SSet.const b) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ A ◁ SSet.yonedaEquiv.symm b := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
      have := SSet.yonedaEquiv_symm_zero b
      rfl
  rw [← hF, Equiv.symm_apply_apply, hs, Category.assoc, ← uncurry_natural_left, hb,
    uncurry_functionSpaceVertex, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

private theorem presheafTranspose_eval {A B S : SSet.{v}} (H : B ⟶ (ihom A.op).obj S)
    (b : B _⦋0⦌) :
    curry ((β_ B A.op).hom ≫ uncurry H) ≫ evalAtVertex b S =
      (SSet.functionSpaceVertexEquiv A.op S).symm (H.app (op ⦋0⦌) b) := by
  rw [comp_evalAtVertex, uncurry_curry]
  have hpair : lift (SSet.const b) (𝟙 A.op) ≫ (β_ B A.op).hom =
      lift (𝟙 A.op) (SSet.const b) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hpair]
  exact slice_uncurry_local H b

private theorem areHomotopic_presheafTranspose_iff {A B S : SSet.{v}} [S.Quasicategory]
    (H₁ H₂ : B ⟶ (ihom A.op).obj S) :
    AreHomotopic H₁ H₂ ↔ AreHomotopic (presheafTranspose H₁) (presheafTranspose H₂) := by
  let : ((ihom A.op).obj S).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj S).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj S).op.Quasicategory := quasicategory_op
  let J := coherentIso.{v}
  let : J.KanComplex := coherentIso_kanComplex
  let : J.op.KanComplex := inferInstance
  have hWC : IsWeaklyContractible J := coherentIso_isWeaklyContractible
  have hWCOp : IsWeaklyContractible J.op := (isWeaklyContractible_op_iff J).2 hWC
  have hne : coherentIso.x₀ ≠ coherentIso.x₁ := coherentIso_x₀_ne_x₁
  have hneOp : (opObjEquiv.symm coherentIso.x₀ : J.op _⦋0⦌) ≠ opObjEquiv.symm coherentIso.x₁ :=
    fun e ↦ hne (opObjEquiv.symm.injective e)
  let : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : PreservesLimits opFunctor.{v} := opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  constructor
  · intro h
    obtain ⟨K, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom hWC hne H₁ H₂).1 h
    apply (areHomotopic_iff_exists_contractibleKanCylinder_hom hWCOp hneOp _ _).2
    let K' : A.op ⊗ J ⟶ (ihom B).obj S :=
      curry ((α_ B A.op J).inv ≫ ((β_ B A.op).hom ▷ J) ≫ (α_ A.op B J).hom ≫ uncurry K)
    let L : A ⊗ J.op ⟶ ((ihom B).obj S).op :=
      ((opFunctorCompOpFunctorIso.app A).inv ▷ J.op) ≫
        (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).inv ≫
        opFunctor.map K'
    refine ⟨L, ?_, ?_⟩
    · have hEnd : (lift (𝟙 A) (SSet.const (opObjEquiv.symm coherentIso.x₀)) ≫
          ((opFunctorCompOpFunctorIso.app A).inv ▷ J.op)) ≫
          (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).inv =
          (opFunctorCompOpFunctorIso.app A).inv ≫
          opFunctor.map (lift (𝟙 A.op) (SSet.const coherentIso.x₀)) := by
        rw [Iso.comp_inv_eq]
        apply CartesianMonoidalCategory.hom_ext
        · have hpf : (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).hom ≫
              fst ((opFunctor ⋙ opFunctor).obj A) J.op = opFunctor.map (fst A.op J) :=
            CartesianMonoidalCategory.prodComparison_fst opFunctor A.op J
          rw [Category.assoc, Category.assoc, hpf, Category.assoc, ← Functor.map_comp,
            CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id]
          change _ = (opFunctorCompOpFunctorIso.app A).inv ≫ 𝟙 ((opFunctor ⋙ opFunctor).obj A)
          rw [Category.comp_id, CartesianMonoidalCategory.whiskerRight_fst]
          change lift (𝟙 A) (SSet.const _) ≫
            fst A J.op ≫ (opFunctorCompOpFunctorIso.app A).inv = _
          rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · have hps : (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).hom ≫
              snd ((opFunctor ⋙ opFunctor).obj A) J.op = opFunctor.map (snd A.op J) :=
            CartesianMonoidalCategory.prodComparison_snd opFunctor A.op J
          rw [Category.assoc, Category.assoc, hps, CartesianMonoidalCategory.whiskerRight_snd]
          change lift (𝟙 A) (SSet.const (opObjEquiv.symm coherentIso.x₀)) ≫ snd A J.op = _
          rw [CartesianMonoidalCategory.lift_snd]
          ext n s; rfl
      rw [← Category.assoc, ← Category.assoc, hEnd, Category.assoc, ← Functor.map_comp]
      congr 2
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hComm : (((B ◁ lift (𝟙 A.op) (SSet.const coherentIso.x₀)) ≫ (α_ B A.op J).inv) ≫
          ((β_ B A.op).hom ▷ J)) ≫ (α_ A.op B J).hom =
          (β_ B A.op).hom ≫ (A.op ◁ lift (𝟙 B) (SSet.const coherentIso.x₀)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hComm, Category.assoc,
        ← uncurry_natural_left, h₀, uncurry_curry]
    · have hEnd : (lift (𝟙 A) (SSet.const (opObjEquiv.symm coherentIso.x₁)) ≫
          ((opFunctorCompOpFunctorIso.app A).inv ▷ J.op)) ≫
          (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).inv =
          (opFunctorCompOpFunctorIso.app A).inv ≫
          opFunctor.map (lift (𝟙 A.op) (SSet.const coherentIso.x₁)) := by
        rw [Iso.comp_inv_eq]
        apply CartesianMonoidalCategory.hom_ext
        · have hpf : (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).hom ≫
              fst ((opFunctor ⋙ opFunctor).obj A) J.op = opFunctor.map (fst A.op J) :=
            CartesianMonoidalCategory.prodComparison_fst opFunctor A.op J
          rw [Category.assoc, Category.assoc, hpf, Category.assoc, ← Functor.map_comp,
            CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id]
          change _ = (opFunctorCompOpFunctorIso.app A).inv ≫ 𝟙 ((opFunctor ⋙ opFunctor).obj A)
          rw [Category.comp_id, CartesianMonoidalCategory.whiskerRight_fst]
          change lift (𝟙 A) (SSet.const _) ≫
            fst A J.op ≫ (opFunctorCompOpFunctorIso.app A).inv = _
          rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
        · have hps : (CartesianMonoidalCategory.prodComparisonIso opFunctor A.op J).hom ≫
              snd ((opFunctor ⋙ opFunctor).obj A) J.op = opFunctor.map (snd A.op J) :=
            CartesianMonoidalCategory.prodComparison_snd opFunctor A.op J
          rw [Category.assoc, Category.assoc, hps, CartesianMonoidalCategory.whiskerRight_snd]
          change lift (𝟙 A) (SSet.const (opObjEquiv.symm coherentIso.x₁)) ≫ snd A J.op = _
          rw [CartesianMonoidalCategory.lift_snd]
          ext n s; rfl
      rw [← Category.assoc, ← Category.assoc, hEnd, Category.assoc, ← Functor.map_comp]
      congr 2
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hComm : (((B ◁ lift (𝟙 A.op) (SSet.const coherentIso.x₁)) ≫ (α_ B A.op J).inv) ≫
          ((β_ B A.op).hom ▷ J)) ≫ (α_ A.op B J).hom =
          (β_ B A.op).hom ≫ (A.op ◁ lift (𝟙 B) (SSet.const coherentIso.x₁)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hComm, Category.assoc,
        ← uncurry_natural_left, h₁, uncurry_curry]
  · intro h
    obtain ⟨L, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom hWCOp hneOp _ _).1 h
    apply (areHomotopic_iff_exists_contractibleKanCylinder_hom hWC hne H₁ H₂).2
    let K' : A.op ⊗ J ⟶ (ihom B).obj S :=
      (A.op ◁ (opFunctorCompOpFunctorIso.app J).inv) ≫
        (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).inv ≫
        opFunctor.map L ≫ (opFunctorCompOpFunctorIso.app ((ihom B).obj S)).hom
    let K : B ⊗ J ⟶ (ihom A.op).obj S :=
      curry ((α_ A.op B J).inv ≫ ((β_ A.op B).hom ▷ J) ≫ (α_ B A.op J).hom ≫ uncurry K')
    refine ⟨K, ?_, ?_⟩
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hComm : (((A.op ◁ lift (𝟙 B) (SSet.const coherentIso.x₀)) ≫ (α_ A.op B J).inv) ≫
          ((β_ A.op B).hom ▷ J)) ≫ (α_ B A.op J).hom =
          (β_ A.op B).hom ≫ (B ◁ lift (𝟙 A.op) (SSet.const coherentIso.x₀)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hComm, Category.assoc,
        ← uncurry_natural_left]
      have hEnd : lift (𝟙 A.op) (SSet.const coherentIso.x₀) ≫ K' =
          curry ((β_ B A.op).hom ≫ uncurry H₁) := by
        dsimp only [K']
        have hEnd' : (lift (𝟙 A.op) (SSet.const coherentIso.x₀) ≫
            (A.op ◁ (opFunctorCompOpFunctorIso.app J).inv)) ≫
            (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).inv =
            opFunctor.map (lift (𝟙 A) (SSet.const (opObjEquiv.symm coherentIso.x₀))) := by
          rw [Iso.comp_inv_eq]
          apply CartesianMonoidalCategory.hom_ext
          · have hpf : (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).hom ≫
                fst A.op ((opFunctor ⋙ opFunctor).obj J) = opFunctor.map (fst A J.op) :=
              CartesianMonoidalCategory.prodComparison_fst opFunctor A J.op
            rw [Category.assoc, Category.assoc, hpf, ← Functor.map_comp,
              CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id,
              CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
          · have hps : (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).hom ≫
                snd A.op ((opFunctor ⋙ opFunctor).obj J) = opFunctor.map (snd A J.op) :=
              CartesianMonoidalCategory.prodComparison_snd opFunctor A J.op
            rw [Category.assoc, Category.assoc, hps, CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.lift_snd_assoc]
            ext n s; rfl
        rw [← Category.assoc, ← Category.assoc, hEnd', ← Functor.map_comp_assoc, h₀,
          presheafTranspose_op]
      rw [hEnd, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    · apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have hComm : (((A.op ◁ lift (𝟙 B) (SSet.const coherentIso.x₁)) ≫ (α_ A.op B J).inv) ≫
          ((β_ A.op B).hom ▷ J)) ≫ (α_ B A.op J).hom =
          (β_ A.op B).hom ≫ (B ◁ lift (𝟙 A.op) (SSet.const coherentIso.x₁)) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hComm, Category.assoc,
        ← uncurry_natural_left]
      have hEnd : lift (𝟙 A.op) (SSet.const coherentIso.x₁) ≫ K' =
          curry ((β_ B A.op).hom ≫ uncurry H₂) := by
        dsimp only [K']
        have hEnd' : (lift (𝟙 A.op) (SSet.const coherentIso.x₁) ≫
            (A.op ◁ (opFunctorCompOpFunctorIso.app J).inv)) ≫
            (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).inv =
            opFunctor.map (lift (𝟙 A) (SSet.const (opObjEquiv.symm coherentIso.x₁))) := by
          rw [Iso.comp_inv_eq]
          apply CartesianMonoidalCategory.hom_ext
          · have hpf : (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).hom ≫
                fst A.op ((opFunctor ⋙ opFunctor).obj J) = opFunctor.map (fst A J.op) :=
              CartesianMonoidalCategory.prodComparison_fst opFunctor A J.op
            rw [Category.assoc, Category.assoc, hpf, ← Functor.map_comp,
              CartesianMonoidalCategory.lift_fst, CategoryTheory.Functor.map_id,
              CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.lift_fst]
          · have hps : (CartesianMonoidalCategory.prodComparisonIso opFunctor A J.op).hom ≫
                snd A.op ((opFunctor ⋙ opFunctor).obj J) = opFunctor.map (snd A J.op) :=
              CartesianMonoidalCategory.prodComparison_snd opFunctor A J.op
            rw [Category.assoc, Category.assoc, hps, CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.lift_snd_assoc]
            ext n s; rfl
        rw [← Category.assoc, ← Category.assoc, hEnd', ← Functor.map_comp_assoc, h₁,
          presheafTranspose_op]
      rw [hEnd, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-! ### Section 3: Comparing `j_D ≫ R_F` with `U(G) ≫ j_{P(C)}` -/

private theorem presheavesValueLift_pre {X Y : SSet.{u + 1}} (h : X ⟶ Y) :
    presheavesValueLift Y ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (opFunctor.map h))).app spaces.{u + 1} =
      (SSet.uliftFunctor.{u + 2, u + 1}).map ((pre (opFunctor.map h)).app spaces.{u}) ≫
        presheavesValueLift X := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  unfold presheavesValueLift
  rw [Category.assoc]
  have h1 : (ihom (U.obj Y.op)).map spacesValueUniverseLift.{u} ≫
      (pre (U.map (opFunctor.map h))).app spaces.{u + 1} =
      (pre (U.map (opFunctor.map h))).app (U.obj spaces.{u}) ≫
        (ihom (U.obj X.op)).map spacesValueUniverseLift.{u} :=
    ((pre (U.map (opFunctor.map h))).naturality spacesValueUniverseLift.{u}).symm
  rw [h1, ← Category.assoc, ← Category.assoc]
  congr 1
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_natural_left]
  unfold simplicialULiftExpComparison
  rw [uncurry_curry, uncurry_curry, ← Category.assoc, Functor.LaxMonoidal.μ_natural_left,
    Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, ← U.map_comp, ← U.map_comp]
  congr 2

private theorem pre_op_ulift_comp {A B C : SSet.{u}} (k : A ⟶ B) (g : B ⟶ C) (S : SSet.{u + 1}) :
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map g))).app S ≫
        (pre (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map k))).app S =
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (k ≫ g)))).app S := by
  change (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map g))).app S ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map k))).app S = _
  apply uncurry_injective
  rw [uncurry_pre_app,
    ← Category.id_comp ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map g))).app S),
    uncurry_pre_app,
    ← Category.id_comp ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (k ≫ g)))).app S),
    uncurry_pre_app, ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_printedYonedaPresheaf_op {A : SSet.{u}} [A.Quasicategory]
    {K : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ ((SSet.uliftFunctor.{u + 1, u}).obj A).op)
    (hq : IsLimitDiagram q) (y : A _⦋0⦌) :
    IsLimitDiagram (q ≫ (SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A).op
      spaces.{u}).symm (printedYonedaVertex y)) := by
  have hEq : (SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A).op
      spaces.{u}).symm (printedYonedaVertex y) = printedYonedaPresheaf y := by
    apply (SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A).op spaces.{u}).injective
    rw [Equiv.apply_symm_apply]
    exact printedYonedaPresheaf_asVertex y
  rw [hEq]
  exact isLimitDiagram_printedYonedaPresheaf q hq y

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the enlarged universe `SSet.{u + 2}`, restricting `printedYonedaEmbedding D`
along `F : P(C) ⟶ D` is homotopic to `U(G) ≫ printedYonedaEmbedding (P(C))`. -/
private theorem areHomotopic_yoneda_comp_restriction {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (F : printedPresheaves C ⟶ D) (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (j' : D ⟶ (ihom D.op).obj spaces.{u}) (hj' : IsLocallySmallYonedaEmbedding D j') :
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let f := printedYonedaEmbedding C ≫ F
    let G := j' ≫ (pre (opFunctor.map f)).app spaces.{u}
    AreHomotopic
      (printedYonedaEmbedding D ≫ (pre (U.map (opFunctor.map F))).app spaces.{u + 1})
      (U.map G ≫ printedYonedaEmbedding (printedPresheaves C)) := by
  intro U f G
  let L := SSet.uliftFunctor.{u + 1, u}
  let PC := printedPresheaves C
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U.obj PC).Quasicategory := (quasicategory_ulift_iff PC).2 inferInstance
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (printedPresheaves PC).Quasicategory := functorSimplicialSet_quasicategory _ _
  let R_F := (pre (U.map (opFunctor.map F))).app spaces.{u + 1}
  let H₁ : U.obj D ⟶ (ihom (U.obj PC).op).obj spaces.{u + 1} :=
    printedYonedaEmbedding D ≫ R_F
  let H₂ : U.obj D ⟶ (ihom (U.obj PC).op).obj spaces.{u + 1} :=
    U.map G ≫ printedYonedaEmbedding PC
  let target : SSet.{u + 2} := ((ihom (U.obj D)).obj spaces.{u + 1}).op
  let : ((ihom (U.obj D)).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (opFunctor.obj ((ihom (U.obj D)).obj spaces.{u + 1})).Quasicategory := quasicategory_op
  let : ((opFunctor ⋙ opFunctor).obj ((ihom (U.obj D)).obj spaces.{u + 1})).Quasicategory :=
    quasicategory_op
  let : ((𝟭 SSet.{u + 2}).obj ((ihom (U.obj D)).obj spaces.{u + 1})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : target.Quasicategory := quasicategory_op
  have hTargetColim : PresheafAmbient.AdmitsSmallColimits.{u} target := by
    intro K hK d
    let Y := (ihom (U.obj D)).obj spaces.{u + 1}
    let : FunctorToTypes.Small.{u + 1} K.op := fun n ↦ by
      let : Small.{u} (K.obj ((SimplexCategory.rev).op.obj n)) := hK _
      exact Small.mk' ((equivShrink.{u, u + 2} (K.obj ((SimplexCategory.rev).op.obj n))).trans
        Equiv.ulift.{u + 1, u}.symm)
    let I := opFunctorCompOpFunctorIso.app Y
    let d' : K.op ⟶ Y := opFunctor.map d ≫ I.hom
    obtain ⟨c, hc, hlim, _⟩ := exists_pointwiseLimitDiagram d' (fun s ↦ by
      obtain ⟨c', hc', _, hlim'⟩ := exists_limitDiagram_spaces (d' ≫ evalAtVertex s spaces.{u + 1})
      exact ⟨c', hc', hlim'⟩)
    let : opFunctor.{u + 2}.IsEquivalence := opEquivalence.isEquivalence_functor
    let q : simplicialRightCone K ⟶ target :=
      opFunctor.preimage ((oppositeUnderJoinSimplexIso K ⦋0⦌).hom ≫ c ≫ I.inv)
    have hq_op : oppositeCoconeDiagram q = c ≫ I.inv := by
      change (oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ opFunctor.map q = c ≫ I.inv
      rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
    refine ⟨q, ?_, ?_⟩
    · apply opFunctor.map_injective
      change opFunctor.map (simplicialJoinInl K Δ[0] ≫ q) = opFunctor.map d
      rw [← oppositeCoconeDiagram_restrict, hq_op, ← Category.assoc]
      change (simplicialLeftConeDiagram.app K.op ≫ c) ≫ I.inv = opFunctor.map d
      rw [hc, Category.assoc]
      exact (congrArg (opFunctor.map d ≫ ·) I.hom_inv_id).trans (Category.comp_id _)
    · rw [isColimitDiagram_iff_isLimitDiagram_opposite, hq_op]
      exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso I.inv) c).2 hlim
  -- Compare transposes via `areHomotopic_of_yonedaRestriction_colimitPreserving`!
  have hPres₁ : PresheafAmbient.PreservesSmallColimits.{u} (presheafTranspose H₁) := by
    intro K hK q hq
    let e := opFunctorCompOpFunctorIso.app ((ihom (U.obj D)).obj spaces.{u + 1})
    rw [isColimitDiagram_iff_isLimitDiagram_opposite, oppositeCoconeDiagram_postcomp]
    apply (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) _).1
    rw [Category.assoc, presheafTranspose_op]
    apply isLimitDiagram_functor_of_pointwise
    intro b
    obtain ⟨y, rfl⟩ := ULift.up_surjective b
    rw [Category.assoc, presheafTranspose_eval]
    have hVal : (SSet.functionSpaceVertexEquiv (U.obj PC).op spaces.{u + 1}).symm
        (H₁.app (op ⦋0⦌) (ULift.up y)) =
        U.map (opFunctor.map F) ≫ printedYonedaPresheaf y := by
      apply (SSet.functionSpaceVertexEquiv (U.obj PC).op spaces.{u + 1}).injective
      rw [Equiv.apply_symm_apply]
      change (R_F.app (op ⦋0⦌) (printedYonedaVertex y)) = _
      rw [printedYonedaPresheaf_asVertex y]
      exact functionSpaceVertexEquiv_pre (U.map (opFunctor.map F)) (printedYonedaPresheaf y)
    rw [hVal, ← Category.assoc]
    -- Show `oppositeCoconeDiagram q ≫ U.map F.op` is a limit diagram in `U.obj D.op`!
    have hqF : IsColimitDiagram (q ≫ U.map F) := by
      let : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
        let : Small.{u} (K.obj n) := hK n
        exact Small.mk' ((equivShrink.{u, u + 2} (K.obj n)).trans Equiv.ulift.{u + 1, u}.symm)
      let J := FunctorToTypes.shrink.{u + 1} K
      let eJ := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
      let : FunctorToTypes.Small.{u} J := fun d ↦
        small_of_injective ((eJ.app d).toEquiv.injective.comp ULift.up_injective)
      let t := simplicialRightConeFunctor.map eJ.hom
      let q₀ := IndAmbient.descendCone.{u + 1, u + 2} (t ≫ q)
      have hLift : IndAmbient.liftCone.{u + 1, u + 2} q₀ = t ≫ q := IndAmbient.liftCone_descendCone _
      have heJ := isCofinal_of_isIso eJ.hom
      have hq₀ : IsColimitDiagram q₀ :=
        (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} q₀).1
          (hLift.symm ▸ (isColimitDiagram_restrict_iff heJ q).1 hq)
      have hq₀F : IsColimitDiagram (q₀ ≫ F) := hF q₀ hq₀
      apply (isColimitDiagram_restrict_iff heJ (q ≫ U.map F)).2
      change IsColimitDiagram (t ≫ q ≫ U.map F)
      rw [← Category.assoc, ← hLift]
      have hComp : IndAmbient.liftCone.{u + 1, u + 2} q₀ ≫ U.map F =
          IndAmbient.liftCone.{u + 1, u + 2} (q₀ ≫ F) := by
        unfold IndAmbient.liftCone
        rw [Category.assoc, U.map_comp]
      rw [hComp]
      exact (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 hq₀F
    have hqF_lim : IsLimitDiagram (oppositeCoconeDiagram q ≫ U.map (opFunctor.map F)) := by
      have hEq : oppositeCoconeDiagram q ≫ U.map (opFunctor.map F) =
          oppositeCoconeDiagram (q ≫ U.map F) := by
        change oppositeCoconeDiagram q ≫ opFunctor.map (U.map F) = _
        exact (oppositeCoconeDiagram_postcomp q (U.map F)).symm
      rw [hEq]
      exact (isColimitDiagram_iff_isLimitDiagram_opposite (q ≫ U.map F)).1 hqF
    exact isLimitDiagram_printedYonedaPresheaf _ hqF_lim y
  have hPres₂ : PresheafAmbient.PreservesSmallColimits.{u} (presheafTranspose H₂) := by
    intro K hK q hq
    let e := opFunctorCompOpFunctorIso.app ((ihom (U.obj D)).obj spaces.{u + 1})
    rw [isColimitDiagram_iff_isLimitDiagram_opposite, oppositeCoconeDiagram_postcomp]
    apply (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) _).1
    rw [Category.assoc, presheafTranspose_op]
    apply isLimitDiagram_functor_of_pointwise
    intro b
    obtain ⟨y, rfl⟩ := ULift.up_surjective b
    rw [Category.assoc, presheafTranspose_eval]
    have hApp : H₂.app (op ⦋0⦌) (ULift.up y) = printedYonedaVertex (G.app (op ⦋0⦌) y) := rfl
    rw [hApp]
    exact isLimitDiagram_printedYonedaPresheaf_op (A := PC) (oppositeCoconeDiagram q)
      ((isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq) (G.app (op ⦋0⦌) y)
  have hRestr : AreHomotopic
      (PresheafAmbient.yoneda.{u, u + 2} C ≫ presheafTranspose H₁)
      (PresheafAmbient.yoneda.{u, u + 2} C ≫ presheafTranspose H₂) := by
    rw [← presheafTranspose_natural_pre, ← presheafTranspose_natural_pre]
    apply (areHomotopic_presheafTranspose_iff _ _).1
    have h1 : H₁ ≫ (pre (opFunctor.map (PresheafAmbient.yoneda.{u, u + 2} C))).app spaces.{u + 1} =
        printedYonedaEmbedding D ≫ (pre (U.map (opFunctor.map f))).app spaces.{u + 1} := by
      change (printedYonedaEmbedding D ≫ R_F) ≫ _ = _
      rw [Category.assoc]
      exact congrArg (printedYonedaEmbedding D ≫ ·)
        (pre_op_ulift_comp (printedYonedaEmbedding C) F spaces.{u + 1})
    have h1' : AreHomotopic
        (printedYonedaEmbedding D ≫ (pre (U.map (opFunctor.map f))).app spaces.{u + 1})
        (U.map G ≫ presheavesValueLift (L.obj C)) := by
      have hA : AreHomotopic
          (printedYonedaEmbedding D ≫ (pre (U.map (opFunctor.map f))).app spaces.{u + 1})
          (U.map j' ≫ presheavesValueLift D ≫ (pre (U.map (opFunctor.map f))).app spaces.{u + 1}) := by
        rw [← Category.assoc]
        exact hj'.symm.comp_right _
      rw [presheavesValueLift_pre f, ← Category.assoc, ← U.map_comp] at hA
      exact hA
    have h2 : AreHomotopic
        (H₂ ≫ (pre (opFunctor.map (PresheafAmbient.yoneda.{u, u + 2} C))).app spaces.{u + 1})
        (U.map G ≫ presheavesValueLift (L.obj C)) := by
      dsimp only [H₂, PresheafAmbient.yoneda]
      rw [Category.assoc]
      exact (areHomotopic_presheafYonedaRestriction C).comp_left (U.map G)
    rw [h1]
    exact h1'.trans h2.symm
  exact (areHomotopic_presheafTranspose_iff H₁ H₂).2
    (areHomotopic_of_yonedaRestriction_colimitPreserving C hTargetColim hPres₁ hPres₂ hRestr)

/-! ### Section 4: Restricting adjunctions along fully faithful functors and `SSet.uliftFunctor` -/

private theorem fullyFaithful_comp_univ {X Y Z : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    [Z.Quasicategory] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap] at hf hg ⊢
  intro x y
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp f g x y]
  let kA : KanHomotopyCategory.{v} :=
    ⟨LeanFormalizations.Quasicategories.rightMappingSpace x y,
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y⟩
  let kB : KanHomotopyCategory.{v} :=
    ⟨LeanFormalizations.Quasicategories.rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y),
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _⟩
  let kC : KanHomotopyCategory.{v} :=
    ⟨LeanFormalizations.Quasicategories.rightMappingSpace
        (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) (g.app (op ⦋0⦌) (f.app (op ⦋0⦌) y)),
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _⟩
  have : IsIso (KanHomotopyCategory.classOf (X := kA) (Y := kB)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hf x y)
  have : IsIso (KanHomotopyCategory.classOf (X := kB) (Y := kC)
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap g
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hg _ _)
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := kA) (Y := kC) _).1
    (by rw [KanHomotopyCategory.classOf_comp (Y := kB)]; infer_instance)

private theorem isFullyFaithful_ihom_map {K X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) :
    SimplicialMap.IsFullyFaithful ((ihom K).map i) := by
  let : (fullVertexImage i : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have heq : categoricalEquivalences (toFullVertexImage i) :=
    ((isCategoricalEquivalence_toFullVertexImage_iff i).2 hi).categoricalEquivalences
  have h1 : categoricalEquivalences ((ihom K).map (toFullVertexImage i)) :=
    SSet.categoricalEquivalences.ihom_map heq K
  have hPost : (ihom K).map i = (ihom K).map (toFullVertexImage i) ≫
      (ihom K).map (fullVertexImage i).ι := by
    rw [← Functor.map_comp, toFullVertexImage_ι]
  rw [hPost]
  let : IsIso (toFullVertexImage ((ihom K).map (fullVertexImage i).ι)) :=
    isIso_toFullVertexImage_ihom_fullSubcategory K _
  rw [← toFullVertexImage_ι ((ihom K).map (fullVertexImage i).ι)]
  let : ((ihom K).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj (fullVertexImage i : SSet.{v})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (fullVertexImage ((ihom K).map (fullVertexImage i).ι) : SSet.{v}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact fullyFaithful_comp_univ _ _
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ h1)).1
    (fullyFaithful_comp_univ _ _
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
          (categoricalEquivalences.of_isIso _))).1
      (isFullyFaithful_fullSubcategory_ι _))

private theorem isIso_mapHom_of_isFullyFaithful {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    {i : X ⟶ Y} (hi : SimplicialMap.IsFullyFaithful i) (x y : X _⦋0⦌) :
    IsIso (homotopyHomMap i (x := x) (y := y) rfl rfl) := by
  have hInv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap i).1 hi x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (i.app (op ⦋0⦌) x) (i.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hGeom : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse hInv
  have : IsIso (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap i x y)) :=
    Localization.inverts toSimplicialGeometricHomotopyCategory
      simplicialGeometricWeakEquivalences _ hGeom
  rw [← isIso_comp_left_iff (rightMappingSpaceHomotopyIso x y).hom,
    ← rightMappingSpaceHomotopyIso_naturality]
  infer_instance

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- An adjunction `F' ⊣ G'` restricts along fully faithful functors `i : X ⟶ X'` and
`j : Y ⟶ Y'` whenever `i ≫ F' ≃ F ≫ j` and `j ≫ G' ≃ G ≫ i`. -/
theorem isQuasicategoryLeftAdjoint_of_fullyFaithful {X Y X' Y' : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] [X'.Quasicategory] [Y'.Quasicategory]
    {i : X ⟶ X'} {j : Y ⟶ Y'} (hi : SimplicialMap.IsFullyFaithful i)
    (hj : SimplicialMap.IsFullyFaithful j)
    {F : X ⟶ Y} {G : Y ⟶ X} {F' : X' ⟶ Y'} {G' : Y' ⟶ X'}
    (hAdj : IsQuasicategoryLeftAdjoint F' G')
    (hF : AreHomotopic (i ≫ F') (F ≫ j))
    (hG : AreHomotopic (j ≫ G') (G ≫ i)) :
    IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨η', hη'⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F' G').1 hAdj
  obtain ⟨βF, hβF⟩ := hF.exists_homotopy
  obtain ⟨βG, hβG⟩ := hG.exists_homotopy
  let h₁ : SSet.Homotopy i (i ≫ F' ≫ G') :=
    simplicialHomotopyOfCylinder ((i ▷ Δ[1]) ≫ η'.h)
      (by rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, η'.h₀, Category.comp_id])
      (by rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, η'.h₁])
  let h₂ : SSet.Homotopy (i ≫ F' ≫ G') (F ≫ j ≫ G') :=
    simplicialHomotopyOfCylinder (βF.h ≫ G')
      (by rw [← Category.assoc, βF.h₀, Category.assoc])
      (by rw [← Category.assoc, βF.h₁, Category.assoc])
  let h₃ : SSet.Homotopy (F ≫ j ≫ G') (F ≫ G ≫ i) :=
    simplicialHomotopyOfCylinder ((F ▷ Δ[1]) ≫ βG.h)
      (by rw [← Category.assoc, ι₀_whiskerRight, Category.assoc, βG.h₀])
      (by rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, βG.h₁])
  obtain ⟨θ₁₂, hθ₁₂⟩ := exists_comp_homotopies h₁ h₂
  obtain ⟨θ, hθ⟩ := exists_comp_homotopies θ₁₂ h₃
  -- Lift `θ : i ⟹ F ≫ G ≫ i` along the fully faithful functor `(ihom X).map i`.
  let : (functorSimplicialSet X X).Quasicategory := functorSimplicialSet_quasicategory X X
  let : (functorSimplicialSet X X').Quasicategory := functorSimplicialSet_quasicategory X X'
  obtain ⟨hFull⟩ := (isFullyFaithful_ihom_map (K := X) hi).ordinary
  let eθ := (functorSimplicialSetEdgeEquiv i (F ≫ G ≫ i)).symm θ
  have hSrc : (SSet.mapHomotopyCategory ((ihom X).map i)).obj
      (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X X).symm (𝟙 X))) =
      SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X X').symm i) := by
    rw [SSet.mapHomotopyCategory_obj_mk, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    apply congrArg SSet.HomotopyCategory.mk
    rw [functionSpaceVertexEquiv_post (𝟙 X) i, Category.id_comp]
  have hTgt : (SSet.mapHomotopyCategory ((ihom X).map i)).obj
      (SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X X).symm (F ≫ G))) =
      SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X X').symm (F ≫ G ≫ i)) := by
    rw [SSet.mapHomotopyCategory_obj_mk, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    apply congrArg SSet.HomotopyCategory.mk
    rw [functionSpaceVertexEquiv_post (F ≫ G) i, Category.assoc]
  let m : SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X X).symm (𝟙 X)) ⟶
      SSet.HomotopyCategory.mk ((functorSimplicialSetVertexEquiv X X).symm (F ≫ G)) :=
    hFull.preimage (eqToHom hSrc ≫ SSet.HomotopyCategory.homMk eθ ≫ eqToHom hTgt.symm)
  obtain ⟨eη, heη⟩ := exists_edge_of_homotopyCategory_hom m
  let η : AdjunctionUnitTransformation F G := functorSimplicialSetEdgeEquiv (𝟙 X) (F ≫ G) eη
  -- For every vertex `x`, `((η.component x).map i)` equals `atVertex θ x` in `X'.HomotopyCategory`!
  have hCompEq (x : X _⦋0⦌) :
      eEdge ((η.component x).map i) =
        eEdge (η'.component (i.app (op ⦋0⦌) x)) ≫
          eEdge ((atVertex βF x).map G') ≫
          eEdge (atVertex βG (F.app (op ⦋0⦌) x)) := by
    have hMapM : (SSet.mapHomotopyCategory ((ihom X).map i)).map (SSet.HomotopyCategory.homMk eη) =
        eqToHom hSrc ≫ SSet.HomotopyCategory.homMk eθ ≫ eqToHom hTgt.symm := by
      rw [heη]; exact hFull.map_preimage _
    -- Evaluate at `x : X _⦋0⦌` via `evalAtVertex x X'`.
    have hEv := congrArg (SSet.mapHomotopyCategory (evalAtVertex x X')).map hMapM
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
      SSet.mapHomotopyCategory_map_homMk] at hEv
    have hEvEdge : ∀ {A : SSet.{v}} {K₁ K₂ : X ⟶ A} (h : SSet.Homotopy K₁ K₂),
        (((functorSimplicialSetEdgeEquiv K₁ K₂).symm h).map (evalAtVertex x A)).edge =
          (atVertex h x).edge := by
      intro A K₁ K₂ h
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
        comp_evalAtVertex]
      change IntervalCorrespondence.intervalEdge x ≫ uncurry (curry h.h) = _
      rw [uncurry_curry]
    have hEvalNat : ((ihom X).map i) ≫ evalAtVertex x X' = evalAtVertex x X ≫ i := by
      rw [comp_evalAtVertex]
      change lift (SSet.const x) (𝟙 ((ihom X).obj X)) ≫ uncurry ((ihom X).map i) =
        (lift (SSet.const x) (𝟙 ((ihom X).obj X)) ≫ (ihom.ev X).app X) ≫ i
      rw [Category.assoc]
      congr 1
    have h1Edge : ((eη.map ((ihom X).map i)).map (evalAtVertex x X')).edge =
        ((η.component x).map i).edge := by
      rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
      have hNatApp : ((evalAtVertex x X').app (op ⦋1⦌)
            (((ihom X).map i).app (op ⦋1⦌) eη.edge)) =
          i.app (op ⦋1⦌) ((evalAtVertex x X).app (op ⦋1⦌) eη.edge) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hEvalNat (op ⦋1⦌)) eη.edge
      exact hNatApp.trans (congrArg (i.app (op ⦋1⦌)) (by
        have hηEdge := hEvEdge (A := X) η
        rw [Equiv.symm_apply_apply] at hηEdge
        exact hηEdge))
    have h2Edge : (eθ.map (evalAtVertex x X')).edge = (atVertex θ x).edge := hEvEdge θ
    have hHoEq : SSet.HomotopyCategory.homMk ((η.component x).map i) =
        SSet.HomotopyCategory.homMk (atVertex θ x) := by
      have hV0 : i.app (op ⦋0⦌) x =
          (evalAtVertex x X').app (op ⦋0⦌) (((ihom X).map i).app (op ⦋0⦌)
            ((functorSimplicialSetVertexEquiv X X).symm (𝟙 X))) := by
        have h0 : ((evalAtVertex x X').app (op ⦋0⦌) (((ihom X).map i).app (op ⦋0⦌)
              ((functorSimplicialSetVertexEquiv X X).symm (𝟙 X)))) =
            i.app (op ⦋0⦌) ((evalAtVertex x X).app (op ⦋0⦌)
              ((functorSimplicialSetVertexEquiv X X).symm (𝟙 X))) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hEvalNat (op ⦋0⦌))
            ((functorSimplicialSetVertexEquiv X X).symm (𝟙 X))
        rw [h0, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          evalAtVertex_functionSpaceVertexEquiv]
        rfl
      have hV1 : i.app (op ⦋0⦌) ((F ≫ G).app (op ⦋0⦌) x) =
          (evalAtVertex x X').app (op ⦋0⦌) (((ihom X).map i).app (op ⦋0⦌)
            ((functorSimplicialSetVertexEquiv X X).symm (F ≫ G))) := by
        have h1 : ((evalAtVertex x X').app (op ⦋0⦌) (((ihom X).map i).app (op ⦋0⦌)
              ((functorSimplicialSetVertexEquiv X X).symm (F ≫ G)))) =
            i.app (op ⦋0⦌) ((evalAtVertex x X).app (op ⦋0⦌)
              ((functorSimplicialSetVertexEquiv X X).symm (F ≫ G))) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hEvalNat (op ⦋0⦌))
            ((functorSimplicialSetVertexEquiv X X).symm (F ≫ G))
        rw [h1, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
          evalAtVertex_functionSpaceVertexEquiv]
      have hE1 : (eη.map ((ihom X).map i)).map (evalAtVertex x X') =
          ((η.component x).map i).ofEq hV0 hV1 :=
        Edge.ext h1Edge
      have hE2 : eθ.map (evalAtVertex x X') =
          (atVertex θ x).ofEq
            (by
              rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
              exact (evalAtVertex_functionSpaceVertexEquiv i x).symm)
            (by
              rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
              exact (evalAtVertex_functionSpaceVertexEquiv (F ≫ G ≫ i) x).symm) :=
        Edge.ext h2Edge
      rw [hE1, hE2, homMk_ofEq, homMk_ofEq] at hEv
      have hCancel : ∀ {a b c d : X'.HomotopyCategory} (ha : a = b) (hd : c = d)
          (f g : b ⟶ c), eqToHom ha ≫ f ≫ eqToHom hd = eqToHom ha ≫ g ≫ eqToHom hd → f = g := by
        intro a b c d ha hd f g hfg
        subst ha hd
        simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hfg
      have hEv' : eqToHom (congrArg SSet.HomotopyCategory.mk hV0.symm) ≫
          SSet.HomotopyCategory.homMk ((η.component x).map i) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hV1) =
          eqToHom (congrArg SSet.HomotopyCategory.mk hV0.symm) ≫
          SSet.HomotopyCategory.homMk (atVertex θ x) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk hV1) := by
        simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hEv
      exact hCancel _ _ _ _ hEv'
    have hEdgeH : eEdge ((η.component x).map i) = eEdge (atVertex θ x) := by
      rw [eEdge_eq ((η.component x).map i), eEdge_eq (atVertex θ x), hHoEq]
    have h1x : atVertex h₁ x = η'.component (i.app (op ⦋0⦌) x) :=
      homotopyWhiskerLeft_app i η' x
    have h2x : atVertex h₂ x = (atVertex βF x).map G' :=
      homotopyWhiskerRight_app βF G' x
    have h3x : atVertex h₃ x = atVertex βG (F.app (op ⦋0⦌) x) :=
      homotopyWhiskerLeft_app F βG x
    rw [hEdgeH, ← eEdge_comp (hθ x).some, ← eEdge_comp (hθ₁₂ x).some, h1x, h2x, h3x,
      Category.assoc]
  -- Now verify `η.IsUnit` via `η.isUnit_iff_isIso_geometricHomMap`!
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).2
    ⟨η, η.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_⟩
  let H := SimplicialGeometricHomotopyCategory.{v}
  have := isIso_mapHom_of_isFullyFaithful hi x (G.app (op ⦋0⦌) y)
  have := isIso_mapHom_of_isFullyFaithful hj (F.app (op ⦋0⦌) x) y
  have := η'.isIso_geometricHomMap hη' (i.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
  have := (isIso_eEdge_iff _).2 (hβF x)
  have := (isIso_eEdge_iff _).2 (hβG y)
  have := (isIso_eEdge_iff _).2 (hβG (F.app (op ⦋0⦌) x))
  have := isIso_preHom (eEdge (atVertex βF x)) (eVertex Y' (j.app (op ⦋0⦌) y))
  have := isIso_postHom (eVertex X' (i.app (op ⦋0⦌) x)) (eEdge (atVertex βG y))
  -- Compare `η.geometricHomMap x y ≫ mapHom i x (G y)` with
  -- `mapHom j (F x) y ≫ preHom (eEdge (atVertex βF x)) _ ≫ η'.geometricHomMap (i x) (j y) ≫ postHom _ (eEdge (atVertex βG y))`!
  have hMain : η.geometricHomMap x y ≫ homotopyHomMap i (x := x) (y := G.app (op ⦋0⦌) y) rfl rfl =
      homotopyHomMap j (x := F.app (op ⦋0⦌) x) (y := y) rfl rfl ≫
        eHomWhiskerRight H (eEdge (atVertex βF x)) (eVertex Y' (j.app (op ⦋0⦌) y)) ≫
        η'.geometricHomMap (i.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y) ≫
        eHomWhiskerLeft H (eVertex X' (i.app (op ⦋0⦌) x)) (eEdge (atVertex βG y)) := by
    have hPreI : eHomWhiskerRight H (eEdge (η.component x)) (eVertex X (G.app (op ⦋0⦌) y)) ≫
        mapHom i x (G.app (op ⦋0⦌) y) =
        mapHom i ((F ≫ G).app (op ⦋0⦌) x) (G.app (op ⦋0⦌) y) ≫
          eHomWhiskerRight H (eEdge ((η.component x).map i))
            (eVertex X' (i.app (op ⦋0⦌) (G.app (op ⦋0⦌) y))) :=
      preHom_map i (η.component x) (G.app (op ⦋0⦌) y)
    have hPreG' : eHomWhiskerRight H (eEdge (atVertex βF x)) (eVertex Y' (j.app (op ⦋0⦌) y)) ≫
        mapHom G' (F'.app (op ⦋0⦌) (i.app (op ⦋0⦌) x)) (j.app (op ⦋0⦌) y) =
        mapHom G' (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) (j.app (op ⦋0⦌) y) ≫
          eHomWhiskerRight H (eEdge ((atVertex βF x).map G'))
            (eVertex X' (G'.app (op ⦋0⦌) (j.app (op ⦋0⦌) y))) :=
      preHom_map G' (atVertex βF x) (j.app (op ⦋0⦌) y)
    change (mapHom G (F.app (op ⦋0⦌) x) y ≫
        eHomWhiskerRight H (eEdge (η.component x)) (eVertex X (G.app (op ⦋0⦌) y))) ≫
        mapHom i x (G.app (op ⦋0⦌) y) = _
    rw [Category.assoc, hPreI, ← Category.assoc,
      mapHom_comp G i (F.app (op ⦋0⦌) x) y, hCompEq x,
      eHomWhiskerRight_comp, eHomWhiskerRight_comp]
    have hNatG : (mapHom j (F.app (op ⦋0⦌) x) y ≫
          mapHom G' (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) (j.app (op ⦋0⦌) y)) ≫
          eHomWhiskerLeft H (eVertex X' (G'.app (op ⦋0⦌) (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) x))))
            (eEdge (atVertex βG y)) =
        mapHom (G ≫ i) (F.app (op ⦋0⦌) x) y ≫
          eHomWhiskerRight H (eEdge (atVertex βG (F.app (op ⦋0⦌) x)))
            (eVertex X' (i.app (op ⦋0⦌) (G.app (op ⦋0⦌) y))) := by
      rw [mapHom_comp j G' (F.app (op ⦋0⦌) x) y]
      exact mapHom_naturality βG (F.app (op ⦋0⦌) x) y
    rw [← Category.assoc, ← Category.assoc, ← hNatG, Category.assoc, Category.assoc, Category.assoc]
    congr 1
    have hEx1 : eHomWhiskerLeft H
          (eVertex X' (G'.app (op ⦋0⦌) (j.app (op ⦋0⦌) (F.app (op ⦋0⦌) x))))
          (eEdge (atVertex βG y)) ≫
        eHomWhiskerRight H (eEdge ((atVertex βF x).map G'))
          (eVertex X' (i.app (op ⦋0⦌) (G.app (op ⦋0⦌) y))) =
        eHomWhiskerRight H (eEdge ((atVertex βF x).map G'))
          (eVertex X' (G'.app (op ⦋0⦌) (j.app (op ⦋0⦌) y))) ≫
        eHomWhiskerLeft H
          (eVertex X' (G'.app (op ⦋0⦌) (F'.app (op ⦋0⦌) (i.app (op ⦋0⦌) x))))
          (eEdge (atVertex βG y)) :=
      eHom_whisker_exchange H (eEdge ((atVertex βF x).map G')) (eEdge (atVertex βG y))
    have hEx2 : eHomWhiskerLeft H
          (eVertex X' (G'.app (op ⦋0⦌) (F'.app (op ⦋0⦌) (i.app (op ⦋0⦌) x))))
          (eEdge (atVertex βG y)) ≫
        eHomWhiskerRight H (eEdge (η'.component (i.app (op ⦋0⦌) x)))
          (eVertex X' (i.app (op ⦋0⦌) (G.app (op ⦋0⦌) y))) =
        eHomWhiskerRight H (eEdge (η'.component (i.app (op ⦋0⦌) x)))
          (eVertex X' (G'.app (op ⦋0⦌) (j.app (op ⦋0⦌) y))) ≫
        eHomWhiskerLeft H (eVertex X' (i.app (op ⦋0⦌) x)) (eEdge (atVertex βG y)) :=
      eHom_whisker_exchange H (eEdge (η'.component (i.app (op ⦋0⦌) x))) (eEdge (atVertex βG y))
    rw [← Category.assoc (eHomWhiskerLeft H _ _), hEx1,
      Category.assoc (eHomWhiskerRight H _ _), hEx2,
      ← Category.assoc, ← hPreG']
    simp only [Category.assoc]
    rw [← Category.assoc (mapHom G' _ _)]
    rfl
  apply (isIso_comp_right_iff (η.geometricHomMap x y)
    (homotopyHomMap i (x := x) (y := G.app (op ⦋0⦌) y) rfl rfl)).1
  rw [hMain]
  infer_instance

/-! ### Reflection of `IsQuasicategoryLeftAdjoint` along `SSet.uliftFunctor` -/

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLastOuterHornFinalEdge (n : ℕ) :
    (uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫
        LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u + 1} n =
      (SSet.uliftFunctor.{u + 1, u}).map
          (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n) ≫
        (uliftHornIso.{u, u + 1} (0 + n + 2) (Fin.last (0 + n + 2))).hom := by
  apply (cancel_mono (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  rw [Category.assoc, Category.assoc, uliftHornIso_ι, ← Functor.map_comp_assoc,
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion,
    LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCartesianEdge p e) :
    IsCartesianEdge ((SSet.uliftFunctor.{u + 1, u}).map p)
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{u, u + 1} m (Fin.last m)
  let B := uliftStdIso.{u, u + 1} ⦋m⦌
  let C := uliftStdIso.{u, u + 1} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m (Fin.last m)).ι ≫ c₀ := by
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hd : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← uliftLastOuterHornFinalEdge,
      Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨k⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ L.map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← Functor.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← Functor.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianEdge_of_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCocartesianEdge ((SSet.uliftFunctor.{u + 1, u}).map p)
      ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{u + 1, u}).map e)) :
    IsCocartesianEdge p e := by
  let L := SSet.uliftFunctor.{u + 1, u}
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{u, u + 1} m 0
  let B := uliftStdIso.{u, u + 1} ⦋m⦌
  let C := uliftStdIso.{u, u + 1} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  have hsq : (A.inv ≫ L.map d) ≫ L.map p = (horn m 0).ι ≫ (B.inv ≫ L.map c) := by
    rw [Category.assoc, ← L.map_comp, sq.w, L.map_comp, ← Category.assoc]
    apply (cancel_epi A.hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc A.hom, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc]
  have hed' : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (A.inv ≫ L.map d) =
      C.inv ≫ L.map e := by
    apply (cancel_epi C.hom).1
    rw [C.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc]
    have hInit : C.hom ≫ LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u + 1} n =
        L.map (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{u} n) ≫ A.hom := by
      apply (cancel_mono (horn m 0).ι).1
      rw [Category.assoc, Category.assoc, uliftHornIso_ι, ← Functor.map_comp_assoc,
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι]
      rfl
    rw [hInit, Category.assoc, Category.assoc, A.hom_inv_id_assoc, ← L.map_comp, hed]
  obtain ⟨k⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he n ⟨hsq⟩ hed').exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage (B.hom ≫ k.l), ?_, ?_⟩
  · apply ff.map_injective
    rw [L.map_comp, ff.map_preimage, ← Category.assoc, ← uliftHornIso_ι, Category.assoc,
      k.fac_left, A.hom_inv_id_assoc]
  · apply ff.map_injective
    rw [L.map_comp, ff.map_preimage, Category.assoc, k.fac_right, B.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem isCocartesianEdge_comp_iso_iff {X S T : SSet.{u}} (p : X ⟶ S) (e : S ≅ T)
    (u : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge (p ≫ e.hom) u ↔ IsCocartesianEdge p u := by
  simp only [isCocartesianEdge_iff_hasLift_firstOuterHorn]
  constructor
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) 0).ι (p ≫ e.hom) (c ≫ e.hom) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    apply (cancel_mono e.hom).1
    rw [Category.assoc]; exact l.fac_right
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) 0).ι p (c ≫ e.inv) :=
      ⟨by apply (cancel_mono e.hom).1; simp only [Category.assoc, e.inv_hom_id, Category.comp_id]; exact sq.w⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    rw [← Category.assoc, l.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_comp_iso_iff {X S T : SSet.{u}} (p : X ⟶ S) (e : S ≅ T)
    (u : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge (p ≫ e.hom) u ↔ IsCartesianEdge p u := by
  simp only [isCartesianEdge_iff_hasLift_lastOuterHorn]
  constructor
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (p ≫ e.hom) (c ≫ e.hom) :=
      ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    apply (cancel_mono e.hom).1
    rw [Category.assoc]; exact l.fac_right
  · intro h n d c sq hu
    have sq' : CommSq d (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p (c ≫ e.inv) :=
      ⟨by apply (cancel_mono e.hom).1; simp only [Category.assoc, e.inv_hom_id, Category.comp_id]; exact sq.w⟩
    obtain ⟨l⟩ := (h n sq' hu).exists_lift
    refine CommSq.HasLift.mk' ⟨l.l, l.fac_left, ?_⟩
    rw [← Category.assoc, l.fac_right, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianFibration_comp_iso {X S T : SSet.{u}} (p : X ⟶ S) (e : S ≅ T)
    (hp : IsCartesianFibration p) : IsCartesianFibration (p ≫ e.hom) := by
  have hInner : InnerFibration (p ≫ e.hom) := by
    rw [SSet.innerFibration_iff]
    exact innerFibrations.comp_mem _ _ ((SSet.innerFibration_iff p).1 hp.1)
      (innerFibrations.of_isIso e.hom)
  refine ⟨hInner, fun g y hy ↦ ?_⟩
  obtain ⟨u, hu₀, hup, huCart⟩ := hp.2 (g ≫ e.inv) y (by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
    exact hy)
  refine ⟨u, hu₀, ?_, (isCartesianEdge_comp_iso_iff p e u).2 huCart⟩
  rw [← Category.assoc, hup, Category.assoc, e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianFibration_ulift {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : IsCartesianFibration p) :
    IsCartesianFibration ((SSet.uliftFunctor.{u + 1, u}).map p) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  have hInner : InnerFibration (L.map p) := by
    rw [SSet.innerFibration_iff]
    intro K K' i hi
    cases hi with
    | intro j h0 hn =>
      rename_i m
      refine ⟨fun {d c} sq ↦ ?_⟩
      let A := uliftHornIso.{u, u + 1} (m + 2) j
      let B := uliftStdIso.{u, u + 1} ⦋m + 2⦌
      let d₀ := ff.preimage (A.hom ≫ d)
      let c₀ := ff.preimage (B.hom ≫ c)
      have hs : d₀ ≫ p = (horn (m + 2) j).ι ≫ c₀ := by
        apply ff.map_injective
        rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, sq.w,
          ← Category.assoc, uliftHornIso_ι, Category.assoc]
      have hrlp := (SSet.innerFibration_iff p).1 hp.1 _ (innerHornInclusions.intro j h0 hn)
      obtain ⟨k⟩ := (hrlp.sq_hasLift ⟨hs⟩).exists_lift
      refine CommSq.HasLift.mk' ⟨B.inv ≫ L.map k.l, ?_, ?_⟩
      · apply (cancel_epi A.hom).1
        rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
          ← L.map_comp, k.fac_left, ff.map_preimage]
      · rw [Category.assoc, ← L.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]
  refine ⟨hInner, fun g y hy ↦ ?_⟩
  let g₀ : (Δ[1] : SSet.{u}) ⟶ Y := ff.preimage ((uliftStdIso.{u, u + 1} ⦋1⦌).hom ≫ g)
  let y₀ : (Δ[0] : SSet.{u}) ⟶ X := ff.preimage ((uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ y)
  have hy₀ : y₀ ≫ p = stdSimplex.δ (0 : Fin 2) ≫ g₀ := by
    apply ff.map_injective
    rw [L.map_comp, L.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc, hy]
    have hδ : (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) =
        L.map (stdSimplex.δ (0 : Fin 2)) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom := rfl
    rw [← Category.assoc, hδ, Category.assoc]
  obtain ⟨e₀, he₀_tgt, he₀_p, he₀_cart⟩ := hp.2 g₀ y₀ hy₀
  refine ⟨(uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map e₀, ?_, ?_, isCartesianEdge_ulift p e₀ he₀_cart⟩
  · apply (cancel_epi (uliftStdIso.{u, u + 1} ⦋0⦌).hom).1
    have hδ : (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) =
        L.map (stdSimplex.δ (0 : Fin 2)) ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom := rfl
    rw [← Category.assoc, ← Category.assoc, hδ, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← L.map_comp, he₀_tgt, ff.map_preimage]
  · rw [Category.assoc, ← L.map_comp, he₀_p, ff.map_preimage, Iso.inv_hom_id_assoc]

private theorem uliftIntervalProdIso_intervalEdge (K : SSet.{u}) (x : K _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 1, u}
    let x' : (L.obj K) _⦋0⦌ := ULift.up x
    IntervalCorrespondence.intervalEdge x' ≫ (uliftIntervalProdIso K).hom =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge x) := by
  intro L x'
  apply (cancel_mono (asIso (Functor.LaxMonoidal.μ L K Δ[1])).inv).1
  rw [uliftIntervalProdIso, Iso.trans_hom, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · have hfst : (asIso (Functor.LaxMonoidal.μ L K Δ[1])).inv ≫ fst (L.obj K) (L.obj Δ[1]) =
        L.map (fst K Δ[1]) := by rw [asIso_inv, IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    rw [Category.assoc, Category.assoc, hfst, Category.assoc, ← L.map_comp]
    simp only [IntervalCorrespondence.intervalEdge, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.lift_fst]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  · have hsnd : (asIso (Functor.LaxMonoidal.μ L K Δ[1])).inv ≫ snd (L.obj K) (L.obj Δ[1]) =
        L.map (snd K Δ[1]) := by rw [asIso_inv, IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    rw [Category.assoc, Category.assoc, hsnd, Category.assoc, ← L.map_comp]
    simp only [IntervalCorrespondence.intervalEdge, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
      CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- `SSet.uliftFunctor` reflects `IsQuasicategoryLeftAdjoint`. -/
theorem isQuasicategoryLeftAdjoint_of_uliftFunctor_map {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint ((SSet.uliftFunctor.{u + 1, u}).map F)
      ((SSet.uliftFunctor.{u + 1, u}).map G)) :
    IsQuasicategoryLeftAdjoint F G := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (L.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor; infer_instance
  let M := CartesianIntervalCorrespondence.correspondence G
  have hM : IsCartesianFibration M.projection :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  have hMG : M.IsAssociatedRight G := CartesianIntervalCorrespondence.isAssociatedRight G
  let pL : L.obj M.total ⟶ (Δ[1] : SSet.{u + 1}) :=
    L.map M.projection ≫ (uliftStdIso.{u, u + 1} ⦋1⦌).hom
  have hpL : IsCartesianFibration pL :=
    isCartesianFibration_comp_iso (L.map M.projection) (uliftStdIso.{u, u + 1} ⦋1⦌)
      (isCartesianFibration_ulift M.projection hM)
  let fiberIso (i : Fin 2) : L.obj (correspondenceFiber M.projection i) ≅
      correspondenceFiber pL i := by
    have pb := (IsPullback.of_hasPullback M.projection
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).map L
    have pb' : IsPullback (L.map (pullback.fst M.projection _))
        (L.map (pullback.snd M.projection _) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom)
        pL (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      pb.of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) (uliftStdIso.{u, u + 1} ⦋1⦌)
        (by simp) (by simp) (by simp [pL]) (by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl)
    exact pb'.isoPullback
  let M_L : IntervalCorrespondence (L.obj C) (L.obj D) :=
    { total := L.obj M.total
      projection := pL
      source := L.map M.source ≫ (fiberIso 0).hom
      target := L.map M.target ≫ (fiberIso 1).hom
      sourceEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence)
        (categoricalEquivalences.of_isIso _)
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_uliftFunctor_map M.targetEquivalence)
        (categoricalEquivalences.of_isIso _) }
  have hSrcInc : M_L.sourceInclusion = L.map M.sourceInclusion := by
    change (L.map M.source ≫ (fiberIso 0).hom) ≫ pullback.fst _ _ = L.map (M.source ≫ pullback.fst _ _)
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, L.map_comp]
  have hTgtInc : M_L.targetInclusion = L.map M.targetInclusion := by
    change (L.map M.target ≫ (fiberIso 1).hom) ≫ pullback.fst _ _ = L.map (M.target ≫ pullback.fst _ _)
    rw [Category.assoc, IsPullback.isoPullback_hom_fst, L.map_comp]
  have hM_LG : M_L.IsAssociatedRight (L.map G) := by
    obtain ⟨R, hR⟩ := hMG
    refine ⟨⟨(uliftIntervalProdIso D).hom ≫ L.map R.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩
    · rw [Category.assoc, ← L.map_comp_assoc, R.over, uliftIntervalProdIso_snd]
    · have hAt0 : ι₀ ≫ R.hom = G ≫ M.sourceInclusion := R.atSource
      change (ι₀ ≫ (uliftIntervalProdIso D).hom) ≫ L.map R.hom = _
      rw [uliftIntervalProdIso_ι₀, ← L.map_comp, hAt0, L.map_comp, hSrcInc]
    · have hAt1 : ι₁ ≫ R.hom = M.targetInclusion := R.atTarget
      change (ι₁ ≫ (uliftIntervalProdIso D).hom) ≫ L.map R.hom = _
      rw [uliftIntervalProdIso_ι₁, ← L.map_comp, hAt1, hTgtInc]
    · obtain ⟨y, rfl⟩ := ULift.up_surjective y
      let y' : (L.obj D) _⦋0⦌ := ULift.up y
      have hEdge : IntervalCorrespondence.intervalEdge y' ≫
          (uliftIntervalProdIso D).hom ≫ L.map R.hom =
          (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge y ≫ R.hom) := by
        rw [← Category.assoc, uliftIntervalProdIso_intervalEdge D y, Category.assoc, ← L.map_comp]
      change IsCartesianEdge pL (IntervalCorrespondence.intervalEdge y' ≫ _)
      rw [hEdge]
      exact (isCartesianEdge_comp_iso_iff (L.map M.projection) (uliftStdIso.{u, u + 1} ⦋1⦌) _).2
        (isCartesianEdge_ulift M.projection _ (hR y))
  -- Transport `IsAssociatedLeft (L.map F)` from `h` to `M_L`!
  obtain ⟨A, hAF, hAG⟩ := h
  obtain ⟨W, a, b, hW, _, ha, hb, wa, wb, ha₀, hb₀, ha₁, hb₁⟩ :=
    CartesianIntervalCorrespondence.exists_commonCartesianIntervalCorrespondence
      A.toIntervalCorrespondence M_L (L.map G) A.cartesian hpL hAG hM_LG
  have hWF := (isAssociatedLeft_iff_of_equivalence W A.toIntervalCorrespondence a (L.map F)
    wa ha₀ ha₁ ha hW A.cartesian).2 hAF
  have hM_LF : M_L.IsAssociatedLeft (L.map F) :=
    (isAssociatedLeft_iff_of_equivalence W M_L b (L.map F) wb hb₀ hb₁ hb hW hpL).1 hWF
  -- Descend the associated left cylinder from `M_L` to `M`!
  obtain ⟨H_L, hH_L⟩ := hM_LF
  let H_hom : C ⊗ (Δ[1] : SSet.{u}) ⟶ M.total :=
    ff.preimage ((uliftIntervalProdIso C).inv ≫ H_L.hom)
  have hH_hom : L.map H_hom = (uliftIntervalProdIso C).inv ≫ H_L.hom := ff.map_preimage _
  have hMF : M.IsAssociatedLeft F := by
    refine ⟨⟨H_hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · apply ff.map_injective
      apply (cancel_mono (uliftStdIso.{u, u + 1} ⦋1⦌).hom).1
      rw [L.map_comp, Category.assoc, hH_hom, Category.assoc]
      change (uliftIntervalProdIso C).inv ≫ H_L.hom ≫ pL = _
      rw [H_L.over, ← uliftIntervalProdIso_snd, Iso.inv_hom_id_assoc]
    · have hAt0 : ι₀ ≫ H_L.hom = M_L.sourceInclusion := H_L.atSource
      apply ff.map_injective
      rw [L.map_comp, hH_hom, ← Category.assoc]
      change (L.map ι₀ ≫ (uliftIntervalProdIso C).inv) ≫ H_L.hom = _
      rw [← uliftIntervalProdIso_ι₀, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        hAt0, hSrcInc]
    · have hAt1 : ι₁ ≫ H_L.hom = L.map F ≫ M_L.targetInclusion := H_L.atTarget
      apply ff.map_injective
      rw [L.map_comp, hH_hom, ← Category.assoc]
      change (L.map ι₁ ≫ (uliftIntervalProdIso C).inv) ≫ H_L.hom = _
      rw [← uliftIntervalProdIso_ι₁, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        hAt1, hTgtInc, ← L.map_comp]
    · apply isCocartesianEdge_of_ulift M.projection
      let x' : (L.obj C) _⦋0⦌ := ULift.up x
      have hEdge₀ : ((uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge x)) ≫
          (uliftIntervalProdIso C).inv = IntervalCorrespondence.intervalEdge x' := by
        apply (cancel_mono (uliftIntervalProdIso C).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact (uliftIntervalProdIso_intervalEdge C x).symm
      have hEdge : (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫ L.map (IntervalCorrespondence.intervalEdge x ≫ H_hom) =
          IntervalCorrespondence.intervalEdge x' ≫ H_L.hom := by
        rw [L.map_comp, hH_hom, ← Category.assoc, ← Category.assoc, hEdge₀]
      rw [hEdge]
      exact (isCocartesianEdge_comp_iso_iff (L.map M.projection) (uliftStdIso.{u, u + 1} ⦋1⦌) _).1
        (hH_L x')
  exact (isQuasicategoryLeftAdjoint_iff_isAssociatedLeft_correspondence F G).2 hMF

/-! ### Section 5: HTT Corollary 5.2.6.5 -/

/-- The whiskered left extension `k ≫ T ⟹ (k ≫ F) ≫ (G ≫ T)` of `k ≫ T` along `k ≫ F`
induced by an adjunction unit `η : AdjunctionUnitTransformation F G`. -/
def AdjunctionUnitTransformation.whiskeredLeftExtension {A C D X : SSet.{v}}
    {F : C ⟶ D} {G : D ⟶ C} (k : A ⟶ C)
    (η : AdjunctionUnitTransformation F G) (T : C ⟶ X) :
    LeftExtension (k ≫ F) (k ≫ T) :=
  LeftExtension.ofCylinder
    (pushout.desc ((k ▷ (Δ[1] : SSet.{v})) ≫ η.h ≫ T) (G ≫ T)
      (by
        have h1 : ι₁ ≫ η.h = F ≫ G := η.h₁
        rw [← Category.assoc, ι₁_whiskerRight, Category.assoc, reassoc_of% h1, Category.assoc]))
    (by
      have h0 : ι₀ ≫ η.h = 𝟙 C := η.h₀
      rw [LeftExtensionCylinder.sourceIn, Category.assoc, pushout.inl_desc, ← Category.assoc,
        ι₀_whiskerRight, Category.assoc, reassoc_of% h0])

@[simp]
theorem AdjunctionUnitTransformation.whiskeredLeftExtension_target {A C D X : SSet.{v}}
    {F : C ⟶ D} {G : D ⟶ C} (k : A ⟶ C)
    (η : AdjunctionUnitTransformation F G) (T : C ⟶ X) :
    (η.whiskeredLeftExtension k T).target = G ≫ T := by
  rw [whiskeredLeftExtension, LeftExtension.ofCylinder_target, pushout.inr_desc]

@[reassoc (attr := simp)]
theorem AdjunctionUnitTransformation.prismIn_whiskeredLeftExtension_toCylinder
    {A C D X : SSet.{v}} {F : C ⟶ D} {G : D ⟶ C} (k : A ⟶ C)
    (η : AdjunctionUnitTransformation F G) (T : C ⟶ X) :
    LeftExtensionCylinder.prismIn (k ≫ F) ≫ (η.whiskeredLeftExtension k T).toCylinder =
      (k ▷ (Δ[1] : SSet.{v})) ≫ η.h ≫ T := by
  rw [LeftExtension.prismIn_toCylinder, whiskeredLeftExtension, LeftExtension.ofCylinder_edge,
    pushout.inl_desc, Equiv.symm_apply_apply, uncurry_curry]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.2.6.5 (Claim 1).** For a small quasicategory `C`, a locally small
quasicategory `D`, a small-colimit-preserving functor `F : P(C) ⟶ D`, and a locally small
Yoneda embedding `j'` of `D`, the functor `G = j' ≫ pre((j_C ≫ F).op)` is right adjoint
to `F`. -/
theorem isQuasicategoryLeftAdjoint_presheafColimitFunctor {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (F : printedPresheaves C ⟶ D) (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (j' : D ⟶ (ihom D.op).obj spaces.{u}) (hj' : IsLocallySmallYonedaEmbedding D j') :
    IsQuasicategoryLeftAdjoint F
      (j' ≫ (pre (opFunctor.map (printedYonedaEmbedding C ≫ F))).app spaces.{u}) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let PC := printedPresheaves C
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (U.obj PC).Quasicategory := (quasicategory_ulift_iff PC).2 inferInstance
  let : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let : (printedPresheaves PC).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let G := j' ≫ (pre (opFunctor.map (printedYonedaEmbedding C ≫ F))).app spaces.{u}
  obtain ⟨PF, hAdjPF, _, hPFYon⟩ := exists_presheafRestriction_leftAdjoint F
  have hGYon := areHomotopic_yoneda_comp_restriction F hF j' hj'
  have hAdjU : IsQuasicategoryLeftAdjoint (U.map F) (U.map G) :=
    isQuasicategoryLeftAdjoint_of_fullyFaithful
      (printedYonedaEmbedding_isFullyFaithful PC)
      (printedYonedaEmbedding_isFullyFaithful D)
      hAdjPF hPFYon hGYon
  exact isQuasicategoryLeftAdjoint_of_uliftFunctor_map hAdjU

/-! ### Claim 2: The whiskered unit exhibits `G ≫ F` as a left Kan extension of `f` along `f` -/

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.2.6.5 (Claim 2).** For a small-colimit-preserving functor
`F : P(C) ⟶ D` with right adjoint `G : D ⟶ P(C)` and unit `η`, the whiskered unit
`f = j_C ≫ F ⟹ (j_C ≫ F) ≫ (G ≫ F)` exhibits `G ≫ F` as a left Kan extension of `f`
along `f`. -/
theorem isLeftKan_presheafColimitAdjunction_unit {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (F : printedPresheaves C ⟶ D) (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (G : D ⟶ printedPresheaves C)
    (η : AdjunctionUnitTransformation F G) (hη : η.IsUnit) :
    (η.whiskeredLeftExtension (printedYonedaEmbedding C) F).IsLeftKan := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let PC := printedPresheaves C
  let jC := printedYonedaEmbedding C
  let f := jC ≫ F
  let : PC.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  -- Work inside the Cartesian correspondence `M = correspondence G`.
  let M := CartesianIntervalCorrespondence.correspondence G
  let p := M.projection
  let hCart : IsCartesianFibration p :=
    CartesianIntervalCorrespondence.isCartesianFibration_correspondence G
  let : InnerFibration p := hCart.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨Fcyl, A, h₂, h₀, h₁, hFsrc⟩ := exists_unitCylinder η
  have hco : ∀ x : PC _⦋0⦌,
      IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ Fcyl.hom) :=
    (isUnit_iff_cylinderComponent_isCocartesian η Fcyl A h₂ h₀ h₁).1 hη
  have hCoFib : IsCocartesianFibration p := M.isCocartesianFibration_of_associatedLeft ⟨Fcyl, hco⟩
  -- Define the full subcategory `M₀ ⊆ M.total` spanned by `jC(L(C))` in fiber 0 and all of fiber 1.
  let P₀ : ObjectProperty M.total.HomotopyCategory :=
    fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ Set.range ((jC ≫ M.sourceInclusion).app (op ⦋0⦌))
  let P₁ : ObjectProperty M.total.HomotopyCategory := LeftKanExtension.zeroVertices p
  let P_M0 : ObjectProperty M.total.HomotopyCategory :=
    fun v ↦ P₀ v ∨ p.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv v) = stdSimplex.obj₀Equiv.symm 1
  have hP0_le_P1 : P₀ ≤ P₁ := by
    intro v hv
    obtain ⟨c, hc⟩ := hv
    change p.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv v) = stdSimplex.obj₀Equiv.symm 0
    rw [← hc]
    have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := p) (g := SSet.const (stdSimplex.obj₀Equiv.symm 0))) (op ⦋0⦌))
      ((jC ≫ M.source).app (op ⦋0⦌) c)
    exact hcond
  let M₀ : M.total.Subcomplex := fullSubcategory M.total P_M0
  let : (M₀ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P_M0
  let p₀ : (M₀ : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) := M₀.ι ≫ p
  -- Helper: every vertex of `Δ[m]` (`m ≥ 2`) lies in any horn `Λ[m, j]`.
  have hHornVertexMem : ∀ (m : ℕ) (j : Fin (m + 1)) (hm : 2 ≤ m)
      (v : (Δ[m] : SSet.{u + 1}) _⦋0⦌), v ∈ (horn m j).obj (op ⦋0⦌) := by
    intro m j hm v
    let k : Fin (m + 1) := stdSimplex.obj₀Equiv v
    have hjlt := j.isLt
    have hklt := k.isLt
    have h2 : ∃ a : Fin (m + 1), a ≠ j ∧ a ≠ k := by
      by_cases hj0 : j.val = 0
      · by_cases hk1 : k.val = 1
        · exact ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · by_cases hk0 : k.val = 0
        · by_cases hj1 : j.val = 1
          · exact ⟨⟨2, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
              fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨a, haj, hak⟩ := h2
    refine (SSet.mem_horn_iff_notMem_range v j).2 ⟨a, haj, ?_⟩
    rintro ⟨t, ht⟩
    have ht0 : t = 0 := Fin.eq_zero t
    subst ht0
    exact hak ht.symm
  -- `p₀` is a coCartesian fibration!
  have hp₀_inner : InnerFibration p₀ := by
    rw [SSet.innerFibration_iff]
    intro K K' i hi
    cases hi with
    | intro j h0 hn =>
      rename_i m
      refine ⟨fun {d c} sq ↦ ?_⟩
      have sqM : CommSq (d ≫ M₀.ι) (horn (m + 2) j).ι p c :=
        ⟨by rw [Category.assoc]; exact sq.w⟩
      have hrlp := (SSet.innerFibration_iff p).1 inferInstance _ (innerHornInclusions.intro j h0 hn)
      obtain ⟨l⟩ := (hrlp.sq_hasLift sqM).exists_lift
      have hRange : Subcomplex.range l.l ≤ M₀ := by
        apply range_le_fullSubcategory_of_vertices
        intro v
        have hMem := hHornVertexMem (m + 2) j (by omega) v
        have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌)) ⟨v, hMem⟩
        change l.l.app (op ⦋0⦌) v = (d.app (op ⦋0⦌) ⟨v, hMem⟩).val at hFac
        rw [hFac]
        exact (mem_fullSubcategory_obj_zero P_M0 _).1 (d.app (op ⦋0⦌) ⟨v, hMem⟩).property
      refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
      · apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
      · rw [Subcomplex.lift_ι_assoc, l.fac_right]
  have hp₀_cocartEdge : ∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ (M₀ : SSet.{u + 1})),
      IsCocartesianEdge p (e ≫ M₀.ι) → IsCocartesianEdge p₀ e := by
    intro e he
    apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p₀ e).2
    intro n d c sq hed
    have sqM : CommSq (d ≫ M₀.ι) (horn (0 + n + 2) 0).ι p c :=
      ⟨by rw [Category.assoc]; exact sq.w⟩
    have hedM : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (d ≫ M₀.ι) =
        e ≫ M₀.ι := by
      rw [← Category.assoc, hed]
    obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p (e ≫ M₀.ι)).1 he n sqM hedM).exists_lift
    have hRange : Subcomplex.range l.l ≤ M₀ := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      have hMem := hHornVertexMem (0 + n + 2) 0 (by omega) v
      have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌)) ⟨v, hMem⟩
      change l.l.app (op ⦋0⦌) v = (d.app (op ⦋0⦌) ⟨v, hMem⟩).val at hFac
      rw [hFac]
      exact (mem_fullSubcategory_obj_zero P_M0 _).1 (d.app (op ⦋0⦌) ⟨v, hMem⟩).property
    refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
    · apply (cancel_mono M₀.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
    · rw [Subcomplex.lift_ι_assoc, l.fac_right]
  have hp₀_cocart : IsCocartesianFibration p₀ := by
    apply (isCocartesianFibration_iff_exists_isCocartesianEdge p₀).2
    refine ⟨hp₀_inner, fun g x hx ↦ ?_⟩
    have hEdgeClass : g = 𝟙 Δ[1] ∨ ∃ i : Fin 2, g = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      let φ : ⦋1⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv g)
      have hφ : g = stdSimplex.map φ := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        change φ = stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.{u + 1}.map φ))
        symm
        ext t
        rfl
      have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
      have hmono : φ.toOrderHom 0 ≤ φ.toOrderHom 1 := φ.toOrderHom.monotone (by decide)
      have hConstEq : ∀ (i : Fin 2), φ.toOrderHom 0 = i → φ.toOrderHom 1 = i →
          g = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        intro i h0 h1
        rw [hφ]
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective
        ext t
        have hL : (stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.{u + 1}.map φ))).toOrderHom t =
            φ.toOrderHom t := rfl
        have hR : (stdSimplex.objEquiv (SSet.yonedaEquiv
            (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]))).toOrderHom t =
            i := rfl
        rw [hL, hR]
        fin_cases t
        · simpa using congrArg Fin.val h0
        · simpa using congrArg Fin.val h1
      rcases h2 (φ.toOrderHom 0) with h0 | h0 <;> rcases h2 (φ.toOrderHom 1) with h1 | h1
      · exact Or.inr ⟨0, hConstEq 0 h0 h1⟩
      · left
        rw [hφ]
        have : φ = 𝟙 ⦋1⦌ := by ext t; fin_cases t <;> simp [h0, h1]
        rw [this, CategoryTheory.Functor.map_id]
      · exfalso; rw [h0, h1] at hmono; exact absurd hmono (by decide)
      · exact Or.inr ⟨1, hConstEq 1 h0 h1⟩
    rcases hEdgeClass with rfl | ⟨i, rfl⟩
    · -- `g = 𝟙 Δ[1]`: lift along `p` via `hCoFib`, target lies in fiber 1 ⊆ M₀!
      obtain ⟨e, he₀, hep, heCo⟩ :=
        ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hCoFib).2 (𝟙 Δ[1]) (x ≫ M₀.ι)
          (by simpa [Category.assoc] using hx)
      have hRange : Subcomplex.range e ≤ M₀ := by
        apply range_le_fullSubcategory_of_vertices
        intro v
        obtain ⟨k, hv⟩ : ∃ k : Fin 2, v = stdSimplex.obj₀Equiv.symm k :=
          ⟨stdSimplex.obj₀Equiv v, (Equiv.symm_apply_apply _ _).symm⟩
        rw [hv]
        fin_cases k
        · dsimp only
          have hv0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
              (x.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).val := by
            have := ConcreteCategory.congr_hom (NatTrans.congr_app he₀ (op ⦋0⦌))
              (stdSimplex.obj₀Equiv.symm 0)
            exact this
          change P_M0 (SSet.HomotopyCategory.mk (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          rw [hv0]
          exact (mem_fullSubcategory_obj_zero P_M0 _).1 (x.app (op ⦋0⦌) _).property
        · right
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hep (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 1)
          exact h1
      let e₀ := Subcomplex.lift e hRange
      refine ⟨e₀, ?_, ?_, hp₀_cocartEdge e₀ (by rw [Subcomplex.lift_ι]; exact heCo)⟩
      · apply (cancel_mono M₀.ι).1; rw [Category.assoc, Subcomplex.lift_ι, he₀]
      · rw [Subcomplex.lift_ι_assoc, hep]
    · -- `g = const i`: take the degenerate edge `stdSimplex.σ 0 ≫ x`!
      let e₀ : (Δ[1] : SSet.{u + 1}) ⟶ (M₀ : SSet.{u + 1}) :=
        SSet.stdSimplex.σ (0 : Fin 1) ≫ x
      have he₀_src : stdSimplex.δ (1 : Fin 2) ≫ e₀ = x := by
        dsimp only [e₀]
        rw [← Category.assoc, show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 Δ[0] from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      have he₀_p : e₀ ≫ p₀ = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        dsimp only [e₀]
        rw [Category.assoc, hx, ← Category.assoc, SSet.comp_const]
      have he₀_co : IsCocartesianEdge p₀ e₀ := by
        apply hp₀_cocartEdge e₀
        have hEq : e₀ ≫ M₀.ι = stdSimplex.σ (0 : Fin 1) ≫ (x ≫ M₀.ι) := Category.assoc _ _ _
        rw [hEq]
        refine (isCocartesianEdge_iff_shared p _).2
          (LeanFormalizations.Quasicategories.isCocartesianEdge_of_invStruct p _ ?_)
        have hEdgeEq : SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ (x ≫ M₀.ι)) =
            (Edge.id (SSet.yonedaEquiv (x ≫ M₀.ι))).edge := by
          rw [SSet.stdSimplex.yonedaEquiv_σ_comp]
          rfl
        have hIdIso : IsIso (SSet.HomotopyCategory.homMk (Edge.id (SSet.yonedaEquiv (x ≫ M₀.ι)))) := by
          rw [SSet.HomotopyCategory.homMk_id]
          infer_instance
        obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 hIdIso
        exact ⟨inv.ofEq hEdgeEq.symm⟩
      exact ⟨e₀, he₀_src, he₀_p, he₀_co⟩
  -- Build the `IntervalCorrespondence (L.obj C) D` on `M₀`!
  have : Mono M.sourceInclusion := by
    change Mono (M.source ≫ pullback.fst _ _)
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      ⟨fun g₁ g₂ _ ↦ stdSimplex.isTerminalObj₀.hom_ext g₁ g₂⟩
    exact mono_comp _ _
  have : Mono M.targetInclusion := by
    change Mono (M.target ≫ pullback.fst _ _)
    have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
      ⟨fun g₁ g₂ _ ↦ stdSimplex.isTerminalObj₀.hom_ext g₁ g₂⟩
    exact mono_comp _ _
  have hRangeSrc : Subcomplex.range (jC ≫ M.sourceInclusion) ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro c
    exact Or.inl ⟨c, rfl⟩
  have hRangeTgt : Subcomplex.range M.targetInclusion ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    intro d
    right
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := p) (g := SSet.const (stdSimplex.obj₀Equiv.symm 1))) (op ⦋0⦌))
      (M.target.app (op ⦋0⦌) d)
  have hSrc0_w : Subcomplex.lift (jC ≫ M.sourceInclusion) hRangeSrc ≫ p₀ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [Subcomplex.lift_ι_assoc, Category.assoc]
    change jC ≫ (M.source ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const,
      SSet.comp_const]
  let src0 : L.obj C ⟶ correspondenceFiber p₀ 0 :=
    pullback.lift (Subcomplex.lift (jC ≫ M.sourceInclusion) hRangeSrc)
      (stdSimplex.isTerminalObj₀.from _) hSrc0_w
  have hTgt0_w : Subcomplex.lift M.targetInclusion hRangeTgt ≫ p₀ =
      stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Subcomplex.lift_ι_assoc]
    change (M.target ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const, SSet.comp_const]
  let tgt0 : D ⟶ correspondenceFiber p₀ 1 :=
    pullback.lift (Subcomplex.lift M.targetInclusion hRangeTgt)
      (stdSimplex.isTerminalObj₀.from _) hTgt0_w
  have hSrc0Equiv : categoricalEquivalences src0 := by
    let FV := fullVertexImage jC
    have hRangeFV : Subcomplex.range (FV.ι ≫ M.sourceInclusion) ≤ M₀ := by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨c, hc⟩ := (mem_fullSubcategory_obj_zero _ x.val).1 x.property
      left
      exact ⟨c, congrArg (M.sourceInclusion.app (op ⦋0⦌)) hc⟩
    let fibToPC : correspondenceFiber p₀ 0 ⟶ PC :=
      pullback.lift (pullback.fst p₀ _ ≫ M₀.ι) (pullback.snd p₀ _)
        (by rw [Category.assoc]; exact pullback.condition) ≫ inv M.source
    have hFibToPC_inc : fibToPC ≫ M.sourceInclusion = pullback.fst p₀ _ ≫ M₀.ι := by
      dsimp only [fibToPC]
      change (_ ≫ inv M.source) ≫ M.source ≫ pullback.fst _ _ = _
      rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    have hRangeFib : Subcomplex.range fibToPC ≤ FV := by
      apply range_le_fullSubcategory_of_vertices
      intro z
      have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := p₀) (g := SSet.const (stdSimplex.obj₀Equiv.symm 0))) (op ⦋0⦌)) z
      have hpm0 : p.app (op ⦋0⦌) ((pullback.fst p₀ _).app (op ⦋0⦌) z).val = stdSimplex.obj₀Equiv.symm 0 :=
        hcond
      have hmem := (mem_fullSubcategory_obj_zero P_M0 _).1 ((pullback.fst p₀ _).app (op ⦋0⦌) z).property
      rcases hmem with ⟨c, hc⟩ | h1
      · refine ⟨c, ?_⟩
        have hEq : (SSet.const (jC.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u + 1}) ⟶ PC) ≫ M.sourceInclusion =
            SSet.const (fibToPC.app (op ⦋0⦌) z) ≫ M.sourceInclusion := by
          rw [SSet.const_comp, SSet.const_comp]
          have hf := ConcreteCategory.congr_hom (NatTrans.congr_app hFibToPC_inc (op ⦋0⦌)) z
          change SSet.const ((jC ≫ M.sourceInclusion).app (op ⦋0⦌) c) =
            SSet.const ((fibToPC ≫ M.sourceInclusion).app (op ⦋0⦌) z)
          rw [hc, hf]
          rfl
        have hConst := (cancel_mono M.sourceInclusion).1 hEq
        have hVal : jC.app (op ⦋0⦌) c = fibToPC.app (op ⦋0⦌) z := by
          simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hConst
        exact hVal
      · exfalso
        have h01 := hpm0.symm.trans h1
        have h01' := congrArg (fun t ↦ (stdSimplex.obj₀Equiv t).val) h01
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01'
        exact absurd h01' (by decide)
    have hESrc_w : Subcomplex.lift (FV.ι ≫ M.sourceInclusion) hRangeFV ≫ p₀ =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      rw [Subcomplex.lift_ι_assoc, Category.assoc]
      change FV.ι ≫ (M.source ≫ pullback.fst p (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ p = _
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const,
        SSet.comp_const]
    let eSrc : (FV : SSet.{u + 1}) ≅ correspondenceFiber p₀ 0 :=
      { hom := pullback.lift (Subcomplex.lift (FV.ι ≫ M.sourceInclusion) hRangeFV)
          (stdSimplex.isTerminalObj₀.from _) hESrc_w
        inv := Subcomplex.lift fibToPC hRangeFib
        hom_inv_id := by
          apply (cancel_mono FV.ι).1
          apply (cancel_mono M.sourceInclusion).1
          rw [Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc, hFibToPC_inc,
            ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · apply (cancel_mono M₀.ι).1
            rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι,
              ← Category.assoc, Subcomplex.lift_ι, hFibToPC_inc, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have hFacSrc : toFullVertexImage jC ≫ eSrc.hom = src0 := by
      apply pullback.hom_ext
      · apply (cancel_mono M₀.ι).1
        dsimp only [eSrc, src0]
        rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι,
          ← Category.assoc, toFullVertexImage_ι, pullback.lift_fst, Subcomplex.lift_ι]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hFacSrc]
    let : (FV : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have : IsIso eSrc.hom := eSrc.isIso_hom
    exact categoricalEquivalences.comp_mem _ _
      ((isCategoricalEquivalence_toFullVertexImage_iff jC).2
        (printedYonedaEmbedding_isFullyFaithful C)).categoricalEquivalences
      (categoricalEquivalences.of_isIso eSrc.hom)
  have hTgt0Equiv : categoricalEquivalences tgt0 := by
    let eTgt : D ≅ correspondenceFiber p₀ 1 :=
      { hom := tgt0
        inv := pullback.lift (pullback.fst p₀ _ ≫ M₀.ι) (pullback.snd p₀ _)
          (by rw [Category.assoc]; exact pullback.condition) ≫ inv M.target
        hom_inv_id := by
          apply (cancel_mono M.targetInclusion).1
          change ((tgt0 ≫ _) ≫ inv M.target) ≫ M.target ≫ pullback.fst _ _ = _
          rw [Category.assoc, IsIso.inv_hom_id_assoc, Category.assoc, pullback.lift_fst,
            ← Category.assoc, pullback.lift_fst, Subcomplex.lift_ι, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · apply (cancel_mono M₀.ι).1
            dsimp only [tgt0]
            rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Subcomplex.lift_ι]
            change (_ ≫ inv M.target) ≫ M.target ≫ pullback.fst _ _ = _
            rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have : IsIso eTgt.hom := eTgt.isIso_hom
    exact categoricalEquivalences.of_isIso eTgt.hom
  let M₀Corr : IntervalCorrespondence (L.obj C) D :=
    { total := (M₀ : SSet.{u + 1})
      projection := p₀
      source := src0
      target := tgt0
      sourceEquivalence := hSrc0Equiv
      targetEquivalence := hTgt0Equiv }
  -- Restrict `Fcyl` along `jC` into `M₀`!
  have hRangeFcyl : Subcomplex.range ((jC ▷ (Δ[1] : SSet.{u + 1})) ≫ Fcyl.hom) ≤ M₀ := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨c, t⟩
    obtain ⟨k, ht⟩ : ∃ k : Fin 2, t = stdSimplex.obj₀Equiv.symm k :=
      ⟨stdSimplex.obj₀Equiv t, (Equiv.symm_apply_apply _ _).symm⟩
    subst ht
    fin_cases k
    · left
      refine ⟨c, ?_⟩
      have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app Fcyl.atSource (op ⦋0⦌))
        (jC.app (op ⦋0⦌) c)
      exact h0.symm
    · right
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app Fcyl.over (op ⦋0⦌))
        (show (PC ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ from
          (jC.app (op ⦋0⦌) c, (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u + 1}) _⦋0⦌)))
      exact h1
  let F₀cyl : M₀Corr.Cylinder M₀Corr.sourceInclusion (f ≫ M₀Corr.targetInclusion) :=
    { hom := Subcomplex.lift ((jC ▷ (Δ[1] : SSet.{u + 1})) ≫ Fcyl.hom) hRangeFcyl
      over := by
        rw [Subcomplex.lift_ι_assoc, Category.assoc, Fcyl.over,
          CartesianMonoidalCategory.whiskerRight_snd]
      atSource := by
        have hAt0 : ι₀ ≫ Fcyl.hom = M.sourceInclusion := Fcyl.atSource
        apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
        change (ι₀ ≫ jC ▷ Δ[1]) ≫ Fcyl.hom = (src0 ≫ pullback.fst _ _) ≫ M₀.ι
        rw [ι₀_whiskerRight, Category.assoc, hAt0, pullback.lift_fst, Subcomplex.lift_ι]
      atTarget := by
        have hAt1 : ι₁ ≫ Fcyl.hom = F ≫ M.targetInclusion := Fcyl.atTarget
        apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
        change (ι₁ ≫ jC ▷ Δ[1]) ≫ Fcyl.hom = (f ≫ tgt0 ≫ pullback.fst _ _) ≫ M₀.ι
        rw [ι₁_whiskerRight, Category.assoc, hAt1, Category.assoc,
          pullback.lift_fst, Subcomplex.lift_ι, Category.assoc] }
  have hco₀ : ∀ c : (L.obj C) _⦋0⦌,
      IsCocartesianEdge p₀ (IntervalCorrespondence.intervalEdge c ≫ F₀cyl.hom) := by
    intro c
    apply hp₀_cocartEdge
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
    have hEdge : IntervalCorrespondence.intervalEdge c ≫ (jC ▷ (Δ[1] : SSet.{u + 1})) =
        IntervalCorrespondence.intervalEdge (jC.app (op ⦋0⦌) c) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]; rfl
      · simp [IntervalCorrespondence.intervalEdge]
    rw [hEdge]
    exact hco (jC.app (op ⦋0⦌) c)
  -- Apply `exists_categoricalCylinderComparison` to `M₀Corr`!
  obtain ⟨k₀, hk₀, hover₀, hprism₀, htarget₀⟩ :=
    M₀Corr.exists_categoricalCylinderComparison hp₀_cocart F₀cyl hco₀
  -- Define `U₀ := M₀.ι ≫ sourceCoordinate G ≫ F : M₀ ⟶ D` and verify factorization + left Kan!
  let U := CartesianIntervalCorrespondence.sourceCoordinate G ≫ F
  let U₀ : (M₀ : SSet.{u + 1}) ⟶ D := M₀.ι ≫ U
  have hFac : k₀ ≫ U₀ = (η.whiskeredLeftExtension jC F).toCylinder := by
    apply (LeftExtensionCylinder.isPushout f).hom_ext
    · rw [← Category.assoc, hprism₀, AdjunctionUnitTransformation.prismIn_whiskeredLeftExtension_toCylinder]
      dsimp only [U₀, U, F₀cyl]
      rw [Subcomplex.lift_ι_assoc, Category.assoc, reassoc_of% hFsrc]
    · rw [← Category.assoc, htarget₀, LeftExtension.targetIn_toCylinder,
        AdjunctionUnitTransformation.whiskeredLeftExtension_target]
      dsimp only [U₀, U, M₀Corr]
      change (tgt0 ≫ pullback.fst _ _) ≫ M₀.ι ≫ CartesianIntervalCorrespondence.sourceCoordinate G ≫ F = _
      rw [pullback.lift_fst, Subcomplex.lift_ι_assoc,
        ← Category.assoc M.targetInclusion,
        CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate G]
  -- Prove `IsLeftKanFromZeroFiber p₀ U₀` via HTT Lemma 5.1.5.5(1) + HTT Proposition 4.3.2.8!
  have hKan₀ : LeftKanExtension.IsLeftKanFromZeroFiber p₀ U₀ := by
    -- Step 1: `U` is pointwise left Kan from `P₁ = zeroVertices p` in `M.total` (HTT 5.2.6.6).
    have hU_P1 := (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p U).1
      (isLeftKanFromZeroFiber_sourceCoordinate G F)
    -- Step 2: `U|_{P₁}` is pointwise left Kan from `P₀` (HTT 5.1.5.5(1)).
    have hF_PLK : FullInclusionKanExtension.IsPointwiseLeftKan
        (printedYonedaRepresentativeVertices C) F :=
      PresheafUniversalProperty.isPointwiseLeftKan_of_preservesSmallColimits C hF
    have hU_P0 : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension P₀
        ((fullSubcategory M.total P₀).ι ≫ U) (terminal.from D) (terminal.from M.total) U := by
      let : (⊤_ SSet.{u + 1}).Quasicategory :=
        (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
      let : InnerFibration (terminal.from D) := (quasicategory_iff_innerFibration D).1 inferInstance
      let S₁ := (fullSubcategory M.total P₁ : SSet.{u + 1})
      let : S₁.Quasicategory := fullSubcategory_quasicategory P₁
      let eP1 : PC ≅ S₁ := asIso M.source ≪≫ LeftKanExtension.zeroFiberIsoFullSubcategory p
      have heP1_ι : eP1.hom ≫ (fullSubcategory M.total P₁).ι = M.sourceInclusion := by
        dsimp only [eP1, Iso.trans_hom, asIso_hom]
        rw [Category.assoc, LeftKanExtension.zeroFiberIsoFullSubcategory_hom_ι]
      have heP1_U : eP1.hom ≫ ((fullSubcategory M.total P₁).ι ≫ U) = F := by
        rw [← Category.assoc, heP1_ι]
        dsimp only [U]
        rw [← Category.assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate,
          Category.id_comp]
      let Q₀ : ObjectProperty S₁.HomotopyCategory :=
        P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory M.total P₁).ι)
      -- Transport `hF_PLK` along `eP1 : PC ≅ S₁`!
      have hMiddle : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension Q₀
          ((fullSubcategory S₁ Q₀).ι ≫ ((fullSubcategory M.total P₁).ι ≫ U))
          (terminal.from D) ((fullSubcategory M.total P₁).ι ≫ terminal.from M.total)
          ((fullSubcategory M.total P₁).ι ≫ U) := by
        refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun z ↦ ?_⟩
        rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
          ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
        let x : PC _⦋0⦌ := eP1.inv.app (op ⦋0⦌) z
        have hxz : eP1.hom.app (op ⦋0⦌) x = z :=
          ConcreteCategory.congr_hom (NatTrans.congr_app eP1.inv_hom_id (op ⦋0⦌)) z
        -- Build an isomorphism `commaLink (printedYonedaRepresentativeVertices C) x ≅ commaLink Q₀ z`!
        let P_rep := printedYonedaRepresentativeVertices C
        have hSub : ∀ (w : PC _⦋0⦌), P_rep (SSet.HomotopyCategory.mk w) ↔
            Q₀ (SSet.HomotopyCategory.mk (eP1.hom.app (op ⦋0⦌) w)) := by
          intro w
          constructor
          · rintro ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heP1_ι (op ⦋0⦌)) w
            change (jC ≫ M.sourceInclusion).app (op ⦋0⦌) c =
              (eP1.hom ≫ (fullSubcategory M.total P₁).ι).app (op ⦋0⦌) w
            rw [h1]
            exact congrArg (M.sourceInclusion.app (op ⦋0⦌)) hc
          · rintro ⟨c, hc⟩
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heP1_ι (op ⦋0⦌)) w
            have hEq : (SSet.const (jC.app (op ⦋0⦌) c) : (Δ[0] : SSet.{u + 1}) ⟶ PC) ≫ M.sourceInclusion =
                SSet.const w ≫ M.sourceInclusion := by
              rw [SSet.const_comp, SSet.const_comp]
              change SSet.const ((jC ≫ M.sourceInclusion).app (op ⦋0⦌) c) =
                SSet.const (M.sourceInclusion.app (op ⦋0⦌) w)
              rw [hc, ← h1]
              rfl
            refine ⟨c, ?_⟩
            have hVal : jC.app (op ⦋0⦌) c = w := by
              simpa only [SSet.yonedaEquiv_const] using
                congrArg SSet.yonedaEquiv ((cancel_mono M.sourceInclusion).1 hEq)
            exact hVal
        have hRangeF : Subcomplex.range ((fullSubcategory PC P_rep).ι ≫ eP1.hom) ≤
            fullSubcategory S₁ Q₀ := by
          apply range_le_fullSubcategory_of_vertices
          intro v
          exact (hSub v.val).1 ((mem_fullSubcategory_obj_zero P_rep _).1 v.property)
        have hRangeB : Subcomplex.range ((fullSubcategory S₁ Q₀).ι ≫ eP1.inv) ≤
            fullSubcategory PC P_rep := by
          apply range_le_fullSubcategory_of_vertices
          intro v
          apply (hSub (eP1.inv.app (op ⦋0⦌) v.val)).2
          have hv : eP1.hom.app (op ⦋0⦌) (eP1.inv.app (op ⦋0⦌) v.val) = v.val :=
            ConcreteCategory.congr_hom (NatTrans.congr_app eP1.inv_hom_id (op ⦋0⦌)) v.val
          rw [hv]
          exact (mem_fullSubcategory_obj_zero Q₀ _).1 v.property
        let eRep : (fullSubcategory PC P_rep : SSet.{u + 1}) ≅ (fullSubcategory S₁ Q₀ : SSet.{u + 1}) :=
          { hom := Subcomplex.lift ((fullSubcategory PC P_rep).ι ≫ eP1.hom) hRangeF
            inv := Subcomplex.lift ((fullSubcategory S₁ Q₀).ι ≫ eP1.inv) hRangeB
            hom_inv_id := by
              apply (cancel_mono (fullSubcategory PC P_rep).ι).1
              rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
                Category.assoc, eP1.hom_inv_id, Category.comp_id, Category.id_comp]
            inv_hom_id := by
              apply (cancel_mono (fullSubcategory S₁ Q₀).ι).1
              rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
                Category.assoc, eP1.inv_hom_id, Category.comp_id, Category.id_comp] }
        -- Overcategory isomorphism `simplicialOvercategory (const x) ≅ simplicialOvercategory (const z)` via `eP1`:
        have hxe : SSet.yonedaEquiv.symm x ≫ eP1.hom = SSet.yonedaEquiv.symm z := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxz]
        have hzx : SSet.yonedaEquiv.symm z ≫ eP1.inv = SSet.yonedaEquiv.symm x := by
          rw [← hxe, Category.assoc, eP1.hom_inv_id, Category.comp_id]
        let eOver : simplicialOvercategory (SSet.yonedaEquiv.symm x) ≅
            simplicialOvercategory (SSet.yonedaEquiv.symm z) :=
          { hom := simplicialOvercategoryChange (SSet.yonedaEquiv.symm x) (𝟙 Δ[0]) eP1.hom
              (by rw [Category.id_comp, hxe])
            inv := simplicialOvercategoryChange (SSet.yonedaEquiv.symm z) (𝟙 Δ[0]) eP1.inv
              (by rw [Category.id_comp, hzx])
            hom_inv_id := by
              apply (simplicialOvercategoryHomEquiv _ _).injective
              apply Subtype.ext
              rw [simplicialOvercategoryHomEquiv_change,
                ← Category.id_comp (simplicialOvercategoryChange (SSet.yonedaEquiv.symm x) _ _ _),
                simplicialOvercategoryHomEquiv_change]
              have hId : simplicialJoinBifunctor.map
                  (𝟙 (simplicialOvercategory (SSet.yonedaEquiv.symm x)) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
                  𝟙 _ := CategoryTheory.Functor.map_id simplicialJoinBifunctor (_, _)
              rw [hId, Category.id_comp, Category.assoc, Category.assoc, Category.id_comp,
                eP1.hom_inv_id, Category.comp_id]
            inv_hom_id := by
              apply (simplicialOvercategoryHomEquiv _ _).injective
              apply Subtype.ext
              rw [simplicialOvercategoryHomEquiv_change,
                ← Category.id_comp (simplicialOvercategoryChange (SSet.yonedaEquiv.symm z) _ _ _),
                simplicialOvercategoryHomEquiv_change]
              have hId : simplicialJoinBifunctor.map
                  (𝟙 (simplicialOvercategory (SSet.yonedaEquiv.symm z)) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) =
                  𝟙 _ := CategoryTheory.Functor.map_id simplicialJoinBifunctor (_, _)
              rw [hId, Category.id_comp, Category.assoc, Category.assoc, Category.id_comp,
                eP1.inv_hom_id, Category.comp_id] }
        have hOverProj : eOver.hom ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm z) =
            simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) ≫ eP1.hom :=
          simplicialOvercategoryChange_projection _ _ _ _
        let eLink : PointwiseKanExtension.commaLink P_rep x ≅ PointwiseKanExtension.commaLink Q₀ z :=
          { hom := pullback.lift (pullback.fst _ _ ≫ eOver.hom) (pullback.snd _ _ ≫ eRep.hom) (by
              rw [Category.assoc, hOverProj, Category.assoc, Subcomplex.lift_ι,
                ← Category.assoc, pullback.condition, Category.assoc])
            inv := pullback.lift (pullback.fst _ _ ≫ eOver.inv) (pullback.snd _ _ ≫ eRep.inv) (by
              have hProjInv : eOver.inv ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
                  simplicialOvercategoryProjection (SSet.yonedaEquiv.symm z) ≫ eP1.inv :=
                simplicialOvercategoryChange_projection _ _ _ _
              rw [Category.assoc, hProjInv, Category.assoc, Subcomplex.lift_ι,
                ← Category.assoc, pullback.condition, Category.assoc])
            hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc]
            inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc] }
        have hConeEq : simplicialJoinBifunctor.map (eLink.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
            PointwiseKanExtension.inducedCommaCone Q₀ ((fullSubcategory M.total P₁).ι ≫ U) z =
            PointwiseKanExtension.inducedCommaCone P_rep F x := by
          rw [← heP1_U]
          have hEval : simplicialJoinBifunctor.map (eLink.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
              PointwiseKanExtension.linkEvaluation (fullSubcategory S₁ Q₀).ι (SSet.yonedaEquiv.symm z) =
              PointwiseKanExtension.linkEvaluation (fullSubcategory PC P_rep).ι (SSet.yonedaEquiv.symm x) ≫
                eP1.hom := by
            rw [PointwiseKanExtension.linkEvaluation_on_probe]
            dsimp only [eLink]
            rw [pullback.lift_fst, simplicialOvercategoryHomEquiv_change]
            change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
            rw [CategoryTheory.Functor.map_id, Category.id_comp]
            rfl
          dsimp only [PointwiseKanExtension.inducedCommaCone]
          rw [← Category.assoc, hEval, Category.assoc]
        have : IsIso eLink.hom := eLink.isIso_hom
        apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso eLink.hom) _).2
        rw [hConeEq]
        exact hF_PLK x
      exact (PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_middleExtension
        hP0_le_P1 U (terminal.from D) (terminal.from M.total) hMiddle).1 hU_P1
    -- Step 3: Since `M₀` is a full subcategory of `M.total` containing `P₀`,
    -- `commaLink (zeroVertices p₀) x ≅ commaLink P₀ x.val` with the same evaluation cone!
    apply (LeftKanExtension.isLeftKanFromZeroFiber_iff_pointwise p₀ U₀).2
    let : (⊤_ SSet.{u + 1}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    refine ⟨rfl, terminalIsTerminal.hom_ext _ _, fun x ↦ ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    let Q_zero := LeftKanExtension.zeroVertices p₀
    have hP0_iff : ∀ (v : (M₀ : SSet.{u + 1}) _⦋0⦌),
        Q_zero (SSet.HomotopyCategory.mk v) ↔ P₀ (SSet.HomotopyCategory.mk v.val) := by
      intro v
      constructor
      · intro hv
        have hmem := (mem_fullSubcategory_obj_zero P_M0 v.val).1 v.property
        rcases hmem with h0 | h1
        · exact h0
        · exfalso
          have h01 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u + 1}) _⦋0⦌) =
              stdSimplex.obj₀Equiv.symm 1 := hv.symm.trans h1
          have h01' := congrArg (fun t ↦ (stdSimplex.obj₀Equiv t).val) h01
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01'
          exact absurd h01' (by decide)
      · intro hv
        exact hP0_le_P1 _ hv
    have hSubF : Subcomplex.range ((fullSubcategory (M₀ : SSet.{u + 1}) Q_zero).ι ≫ M₀.ι) ≤
        fullSubcategory M.total P₀ := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      exact (hP0_iff v.val).1 ((mem_fullSubcategory_obj_zero Q_zero _).1 v.property)
    have hSubB1 : Subcomplex.range (fullSubcategory M.total P₀).ι ≤ M₀ := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      exact Or.inl ((mem_fullSubcategory_obj_zero P₀ _).1 v.property)
    have hSubB2 : Subcomplex.range (Subcomplex.lift (fullSubcategory M.total P₀).ι hSubB1) ≤
        fullSubcategory (M₀ : SSet.{u + 1}) Q_zero := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      exact (hP0_iff _).2 ((mem_fullSubcategory_obj_zero P₀ _).1 v.property)
    let eZero : (fullSubcategory (M₀ : SSet.{u + 1}) Q_zero : SSet.{u + 1}) ≅
        (fullSubcategory M.total P₀ : SSet.{u + 1}) :=
      { hom := Subcomplex.lift ((fullSubcategory _ Q_zero).ι ≫ M₀.ι) hSubF
        inv := Subcomplex.lift (Subcomplex.lift (fullSubcategory M.total P₀).ι hSubB1) hSubB2
        hom_inv_id := by
          apply (cancel_mono (fullSubcategory _ Q_zero).ι).1
          apply (cancel_mono M₀.ι).1
          simp [Category.assoc]
        inv_hom_id := by
          apply (cancel_mono (fullSubcategory M.total P₀).ι).1
          simp [Category.assoc] }
    have hxe : SSet.yonedaEquiv.symm x ≫ M₀.ι = SSet.yonedaEquiv.symm x.val := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    let overMap : simplicialOvercategory (SSet.yonedaEquiv.symm x) ⟶
        simplicialOvercategory (SSet.yonedaEquiv.symm x.val) :=
      simplicialOvercategoryChange (SSet.yonedaEquiv.symm x) (𝟙 Δ[0]) M₀.ι
        (by rw [Category.id_comp, hxe])
    have hOverMap_proj : overMap ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x.val) =
        simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) ≫ M₀.ι :=
      simplicialOvercategoryChange_projection _ _ _ _
    let commaToM : PointwiseKanExtension.commaLink Q_zero x ⟶
        PointwiseKanExtension.commaLink P₀ x.val :=
      pullback.lift (pullback.fst _ _ ≫ overMap) (pullback.snd _ _ ≫ eZero.hom) (by
        rw [Category.assoc, hOverMap_proj, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc, pullback.condition, Category.assoc])
    have hRangeLink : Subcomplex.range
        (PointwiseKanExtension.linkEvaluation (fullSubcategory M.total P₀).ι
          (SSet.yonedaEquiv.symm x.val)) ≤ M₀ := by
      apply range_le_fullSubcategory_of_vertices
      intro v
      rcases simplicialJoin_vertex_mem_range (PointwiseKanExtension.commaLink P₀ x.val) Δ[0] v with
        ⟨w, rfl⟩ | ⟨t, rfl⟩
      · have hL := ConcreteCategory.congr_hom (NatTrans.congr_app
          (PointwiseKanExtension.linkEvaluation_inl (fullSubcategory M.total P₀).ι
            (SSet.yonedaEquiv.symm x.val)) (op ⦋0⦌)) w
        change P_M0 (SSet.HomotopyCategory.mk
          ((simplicialJoinInl _ _ ≫ PointwiseKanExtension.linkEvaluation _ _).app (op ⦋0⦌) w))
        rw [hL]
        exact Or.inl ((mem_fullSubcategory_obj_zero P₀ _).1
          ((PointwiseKanExtension.linkProjection _ _).app (op ⦋0⦌) w).property)
      · have hR := ConcreteCategory.congr_hom (NatTrans.congr_app
          (PointwiseKanExtension.linkEvaluation_inr (fullSubcategory M.total P₀).ι
            (SSet.yonedaEquiv.symm x.val)) (op ⦋0⦌)) t
        change P_M0 (SSet.HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ PointwiseKanExtension.linkEvaluation _ _).app (op ⦋0⦌) t))
        rw [hR]
        have hEq : (SSet.yonedaEquiv.symm x.val).app (op ⦋0⦌) t = x.val := by
          have ht : t = stdSimplex.obj₀Equiv.symm 0 :=
            stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
          rw [ht, SSet.yonedaEquiv_symm_zero, SSet.const_app]
          change M.total.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x.val = x.val
          rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
              by ext i; exact (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm,
            op_id, CategoryTheory.Functor.map_id]
          rfl
        rw [hEq]
        exact (mem_fullSubcategory_obj_zero P_M0 x.val).1 x.property
    let liftedEval : simplicialJoin (PointwiseKanExtension.commaLink P₀ x.val) (Δ[0] : SSet.{u + 1}) ⟶
        (M₀ : SSet.{u + 1}) :=
      Subcomplex.lift (PointwiseKanExtension.linkEvaluation (fullSubcategory M.total P₀).ι
        (SSet.yonedaEquiv.symm x.val)) hRangeLink
    have hLiftedInr : simplicialJoinInr (PointwiseKanExtension.commaLink P₀ x.val) (Δ[0] : SSet.{u + 1}) ≫
        liftedEval = SSet.yonedaEquiv.symm x := by
      apply (cancel_mono M₀.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, PointwiseKanExtension.linkEvaluation_inr, hxe]
    let overInv : PointwiseKanExtension.commaLink P₀ x.val ⟶
        simplicialOvercategory (SSet.yonedaEquiv.symm x) :=
      (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x)
        (PointwiseKanExtension.commaLink P₀ x.val)).symm ⟨liftedEval, hLiftedInr⟩
    let commaFromM : PointwiseKanExtension.commaLink P₀ x.val ⟶
        PointwiseKanExtension.commaLink Q_zero x :=
      pullback.lift overInv (pullback.snd _ _ ≫ eZero.inv) (by
        apply (cancel_mono M₀.ι).1
        rw [Category.assoc, Category.assoc]
        have h1 : overInv ≫ simplicialOvercategoryProjection (SSet.yonedaEquiv.symm x) =
            simplicialJoinInl _ _ ≫ liftedEval := by
          rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        rw [← Category.assoc overInv, h1, Category.assoc, Subcomplex.lift_ι,
          PointwiseKanExtension.linkEvaluation_inl]
        have h2 : eZero.inv ≫ (fullSubcategory (M₀ : SSet.{u + 1}) Q_zero).ι ≫ M₀.ι =
            (fullSubcategory M.total P₀).ι := by
          simp [eZero]
        rw [Category.assoc, h2])
    let eComma : PointwiseKanExtension.commaLink Q_zero x ≅
        PointwiseKanExtension.commaLink P₀ x.val :=
      { hom := commaToM
        inv := commaFromM
        hom_inv_id := by
          apply pullback.hom_ext
          · apply (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x) _).injective
            apply Subtype.ext
            apply (cancel_mono M₀.ι).1
            rw [Category.assoc, pullback.lift_fst, simplicialOvercategoryHomEquiv_naturality,
              Equiv.apply_symm_apply, Category.assoc, Subcomplex.lift_ι,
              PointwiseKanExtension.linkEvaluation_on_probe, pullback.lift_fst,
              simplicialOvercategoryHomEquiv_change]
            change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
            rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
          · simp [commaToM, commaFromM, Category.assoc]
        inv_hom_id := by
          apply pullback.hom_ext
          · apply (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm x.val) _).injective
            apply Subtype.ext
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
              simplicialOvercategoryHomEquiv_change, Equiv.apply_symm_apply]
            change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
            rw [CategoryTheory.Functor.map_id, Category.id_comp, Subcomplex.lift_ι, Category.id_comp]
            rfl
          · simp [commaToM, commaFromM, Category.assoc] }
    have hConeEq : simplicialJoinBifunctor.map (eComma.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
        PointwiseKanExtension.inducedCommaCone P₀ U x.val =
        PointwiseKanExtension.inducedCommaCone Q_zero U₀ x := by
      dsimp only [PointwiseKanExtension.inducedCommaCone, U₀]
      have hEval : simplicialJoinBifunctor.map (eComma.hom ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫
          PointwiseKanExtension.linkEvaluation (fullSubcategory M.total P₀).ι (SSet.yonedaEquiv.symm x.val) =
          PointwiseKanExtension.linkEvaluation (fullSubcategory _ Q_zero).ι (SSet.yonedaEquiv.symm x) ≫
            M₀.ι := by
        rw [PointwiseKanExtension.linkEvaluation_on_probe]
        dsimp only [eComma, commaToM]
        rw [pullback.lift_fst, simplicialOvercategoryHomEquiv_change]
        change simplicialJoinBifunctor.map (𝟙 _) ≫ _ = _
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      rw [← Category.assoc, hEval, Category.assoc]
    have : IsIso eComma.hom := eComma.isIso_hom
    rw [← hConeEq]
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso eComma.hom) _).1
    have hU_P0_x := hU_P0.pointwise x.val
    rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff] at hU_P0_x
  exact ⟨⟨(M₀ : SSet.{u + 1}), inferInstance, p₀, k₀, hk₀, hover₀, U₀, hFac, hKan₀⟩⟩

/-- **HTT Corollary 5.2.6.5.** Let `C` be a small quasicategory, `D` a locally small
quasicategory, `F : P(C) ⟶ D` a small-colimit-preserving functor, `f = j_C ≫ F`, and
`G = j' ≫ pre(f.op) : D ⟶ P(C)` for any locally small Yoneda embedding `j'` of `D`.
Then `F` is left adjoint to `G`, and for every unit `η` of the adjunction, the whiskered
transformation `f = j_C ≫ F ⟹ (j_C ≫ F) ≫ (G ≫ F)` exhibits `G ≫ F` as a left Kan
extension of `f` along `f`. -/
theorem presheafColimitAdjunction {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (F : printedPresheaves C ⟶ D) (hF : PresheafUniversalProperty.PreservesSmallColimits F)
    (j' : D ⟶ (ihom D.op).obj spaces.{u}) (hj' : IsLocallySmallYonedaEmbedding D j') :
    let G := j' ≫ (pre (opFunctor.map (printedYonedaEmbedding C ≫ F))).app spaces.{u}
    IsQuasicategoryLeftAdjoint F G ∧
      ∀ (η : AdjunctionUnitTransformation F G), η.IsUnit →
        (η.whiskeredLeftExtension (printedYonedaEmbedding C) F).IsLeftKan :=
  ⟨isQuasicategoryLeftAdjoint_presheafColimitFunctor F hF j' hj',
    fun η hη ↦ isLeftKan_presheafColimitAdjunction_unit F hF _ η hη⟩

/-- Specialization of **HTT Corollary 5.2.6.5** to the canonical locally small Yoneda
embedding `locallySmallYonedaEmbedding D hLocal`. -/
theorem presheafColimitAdjunction_locallySmallYonedaEmbedding {C : SSet.{u}} [C.Quasicategory]
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hLocal : ∀ x y : D _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (F : printedPresheaves C ⟶ D) (hF : PresheafUniversalProperty.PreservesSmallColimits F) :
    let G := locallySmallYonedaEmbedding D hLocal ≫
      (pre (opFunctor.map (printedYonedaEmbedding C ≫ F))).app spaces.{u}
    IsQuasicategoryLeftAdjoint F G ∧
      ∀ (η : AdjunctionUnitTransformation F G), η.IsUnit →
        (η.whiskeredLeftExtension (printedYonedaEmbedding C) F).IsLeftKan :=
  presheafColimitAdjunction F hF (locallySmallYonedaEmbedding D hLocal)
    (isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D hLocal)

end

end HigherToposTheory
