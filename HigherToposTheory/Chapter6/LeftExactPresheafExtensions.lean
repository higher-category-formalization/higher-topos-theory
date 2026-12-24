module

public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.FreeCocompletionProperty
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.IndKanExtension
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import HigherToposTheory.Chapter7.LeftExactFilteredColimits
import HigherToposTheory.Chapter7.ReflectiveTopos
import all HigherToposTheory.Chapter7.SmallProObjects

/-!
# Left exact extensions to presheaves

Let `C` be a small ∞-category with finite limits, let `X` be an ∞-topos, and let `T : P(C) ⟶ X` be a
functor which preserves small colimits. If the restriction of `T` to `C` along the Yoneda embedding
`j` is left exact, then `T` is left exact:

* `isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_spaces`: for `X = 𝒮`.
* `isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_functorSpaces`: for `X = Fun(S, 𝒮)`.
* `IsInfinityTopos.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp`: for every ∞-topos `X`.

The last statement is [HTT Proposition
6.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=580) for an ∞-topos `X`, that is, an
accessible left exact localization of an ∞-category of presheaves. The source assumes instead that
`X` satisfies the ∞-categorical axioms of Giraud, and uses the proposition to prove that `X` is an
∞-topos. The proof given here does not apply under that hypothesis.

## The proof

For `X = 𝒮`, the left exact functor `j ≫ T` is a small filtered colimit of corepresentable functors
`Map(c, -)`. The extension of `Map(c, -)` to presheaves is the evaluation at `c`. So `T` is a small
filtered colimit of evaluations. Evaluations preserve limits, and filtered colimits of spaces are
left exact. For `X = Fun(S, 𝒮)` finite limits and small colimits are computed pointwise.

Let `X` be a left exact localization `L : P(D) ⟶ X` with fully faithful right adjoint `R`. The
functor `j ≫ T ≫ R` is left exact, so its extension `G : P(C) ⟶ P(D)` is left exact by the previous
case. The functors `G ≫ L` and `T` preserve small colimits and agree on `C`, so they are homotopic.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits PreservesSmallColimits)
open HigherToposTheory.PresheafUniversalProperty (colimitPreservingFunctors yonedaRestriction
  yonedaRestriction_eq categoricalEquivalences_yonedaRestriction)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem nonempty_iso_iff_of_categoricalEquivalences {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y} (hf : categoricalEquivalences f) {x y : X _⦋0⦌} :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) y)) ↔
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  have := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
    hf).isEquivalence_mapHomotopyCategory
  exact ⟨fun ⟨e⟩ ↦ ⟨(mapHomotopyCategory f).preimageIso e⟩,
    fun ⟨e⟩ ↦ ⟨(mapHomotopyCategory f).mapIso e⟩⟩

/-- The presheaf on `C.op` of the functor `Map(x, -)` is the representable presheaf of `x`. -/
private theorem presheafOpOfFunctor_printedCovariantYonedaRestriction {C : SSet.{u}}
    (x : C _⦋0⦌) :
    presheafOpOfFunctor (printedCovariantYonedaRestriction x) =
      printedYonedaVertex (opObjEquiv.symm x) := by
  have h := covariantYonedaFamily_vertex x
  rw [presheafOpOfFunctor, ← h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (functorsIsoPresheavesOp C).inv_hom_id (op ⦋0⦌)) _

private abbrev cocontinuousFunctors (C : SSet.{u}) :
    ((ihom (printedPresheaves C)).obj spaces.{u}).Subcomplex :=
  colimitPreservingFunctors C spaces.{u}

private abbrev cocontinuousProperty (C : SSet.{u}) :
    ObjectProperty ((ihom (printedPresheaves C)).obj spaces.{u}).HomotopyCategory :=
  fun v ↦ PreservesSmallColimits.{u}
    ((functionSpaceVertexEquiv (printedPresheaves C) spaces.{u}).symm (HomotopyCategory.objEquiv v))

private theorem isStableUnderSmallColimits_cocontinuousProperty (C : SSet.{u}) :
    IsStableUnderSmallColimits.{u} (cocontinuousProperty C) :=
  isStableUnderSmallColimits_iff.2 fun K _ c hc hb ↦ by
    have hb' (k : K _⦋0⦌) : PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := hb k
    intro L _ q hq
    exact isColimitDiagram_comp_of_pointwise q c
      (fun _ ↦ (isColimitDiagram_functorSpaces_iff c).1 hc _) (fun k ↦ hb' k q hq)

private theorem cocontinuousProperty_functionSpaceVertexEquiv {C : SSet.{u}}
    {T : printedPresheaves C ⟶ spaces.{u}} (hT : PreservesSmallColimits.{u} T) :
    cocontinuousProperty C (HomotopyCategory.mk (functionSpaceVertexEquiv _ _ T)) := by
  intro K _ q hq
  change IsColimitDiagram (q ≫ (functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ T))
  rw [Equiv.symm_apply_apply]
  exact hT q hq

/-- A colimit-preserving functor `P(C) ⟶ spaces`, as a vertex. -/
private def cocontinuousVertex {C : SSet.{u}} (T : printedPresheaves C ⟶ spaces.{u})
    (hT : PreservesSmallColimits.{u} T) : (cocontinuousFunctors C : SSet.{u + 1}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ _ T, (mem_fullSubcategory_obj_zero (cocontinuousProperty C) _).2
    (cocontinuousProperty_functionSpaceVertexEquiv hT)⟩

private theorem cocontinuousFunctors_ι_vertex {C : SSet.{u}} (T : printedPresheaves C ⟶ spaces.{u})
    (hT : PreservesSmallColimits.{u} T) :
    (cocontinuousFunctors C).ι.app (op ⦋0⦌) (cocontinuousVertex T hT) =
      functionSpaceVertexEquiv _ _ T := rfl

/-- Restriction of colimit-preserving functors `P(C) ⟶ spaces` to `C`, with values in the
presheaves on `C.op`. -/
private abbrev restrictionToPresheavesOp (C : SSet.{u}) :
    (cocontinuousFunctors C : SSet.{u + 1}) ⟶ printedPresheaves C.op :=
  yonedaRestriction C spaces.{u} ≫ (functorsIsoPresheavesOp C).hom

private theorem restrictionToPresheavesOp_vertex {C : SSet.{u}}
    (T : printedPresheaves C ⟶ spaces.{u}) (hT : PreservesSmallColimits.{u} T) :
    (restrictionToPresheavesOp C).app (op ⦋0⦌) (cocontinuousVertex T hT) =
      presheafOpOfFunctor (printedYonedaEmbedding C ≫ T) :=
  congrArg ((functorsIsoPresheavesOp C).hom.app (op ⦋0⦌))
    (functionSpaceVertexEquiv_pre (printedYonedaEmbedding C) T)

private instance (C : SSet.{u}) : (cocontinuousFunctors C : SSet.{u + 1}).Quasicategory :=
  fullSubcategory_quasicategory (cocontinuousProperty C)

private theorem categoricalEquivalences_restrictionToPresheavesOp (C : SSet.{u}) :
    categoricalEquivalences (restrictionToPresheavesOp C) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_yonedaRestriction C fun p ↦ exists_colimitDiagram_spaces p)
    (categoricalEquivalences.of_isIso _)

private theorem nonempty_iso_app_functionSpaceVertexEquiv {A B D : SSet.{u}}
    (F : (ihom A).obj B ⟶ D) {f g : A ⟶ B} (h : AreHomotopic f g) :
    Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌) (functionSpaceVertexEquiv A B f)) ≅
      HomotopyCategory.mk (F.app (op ⦋0⦌) (functionSpaceVertexEquiv A B g))) := by
  obtain ⟨e⟩ := (areHomotopic_iff_nonempty_iso f g).1 h
  exact ⟨(mapHomotopyCategory F).mapIso e⟩

private theorem nonempty_iso_presheafOpOfFunctor {C : SSet.{u}}
    {f g : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u}} (h : AreHomotopic f g) :
    Nonempty (HomotopyCategory.mk (presheafOpOfFunctor f) ≅
      HomotopyCategory.mk (presheafOpOfFunctor g)) :=
  nonempty_iso_app_functionSpaceVertexEquiv (functorsIsoPresheavesOp C).hom h

/-- A colimit-preserving functor is determined by the presheaf on `C.op` of its restriction. -/
private theorem areHomotopic_of_iso_restriction {C : SSet.{u}}
    (m : (cocontinuousFunctors C : SSet.{u + 1}) _⦋0⦌) {T : printedPresheaves C ⟶ spaces.{u}}
    (hT : PreservesSmallColimits.{u} T)
    (h : Nonempty (HomotopyCategory.mk ((restrictionToPresheavesOp C).app (op ⦋0⦌) m) ≅
      HomotopyCategory.mk (presheafOpOfFunctor (printedYonedaEmbedding C ≫ T)))) :
    AreHomotopic ((functionSpaceVertexEquiv (printedPresheaves C) spaces.{u}).symm
      ((cocontinuousFunctors C).ι.app (op ⦋0⦌) m)) T := by
  have : (printedPresheaves C.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := (nonempty_iso_iff_of_categoricalEquivalences
    (categoricalEquivalences_restrictionToPresheavesOp C) (x := m)
      (y := cocontinuousVertex T hT)).1
    ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk (restrictionToPresheavesOp_vertex T hT).symm)⟩
  have h' : Nonempty (HomotopyCategory.mk ((cocontinuousFunctors C).ι.app (op ⦋0⦌) m) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ T)) :=
    ⟨(mapHomotopyCategory (cocontinuousFunctors C).ι).mapIso e'⟩
  rw [areHomotopic_iff_nonempty_iso, Equiv.apply_symm_apply]
  exact h'

/-- Let `C` be a small ∞-category with finite limits. A colimit-preserving functor
`T : P(C) ⟶ spaces` is left exact if its restriction to `C` is left exact. -/
theorem isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_spaces {C : SSet.{u}}
    [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) {T : printedPresheaves C ⟶ spaces.{u}}
    (hT : PreservesSmallColimits.{u} T) (hf : IsLeftExact (printedYonedaEmbedding C ≫ T)) :
    IsLeftExact T := by
  have : C.op.Quasicategory := quasicategory_op
  let X := presheafOpOfFunctor (printedYonedaEmbedding C ≫ T)
  let K := printedYonedaDensityIndex C.op X
  have hK : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C.op X
  have hKf : IsKappaFiltered K Cardinal.aleph0.{u} :=
    (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X).2
      ((isIndObject_op_iff_isLeftExact hC _).2 hf)
  have : (printedPresheaves C.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (categoricalEquivalences_restrictionToPresheavesOp C)
  have hs : categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse _).2 ⟨_, h₂, h₁⟩
  have hsρ (F : (printedPresheaves C.op) _⦋0⦌) : Nonempty (HomotopyCategory.mk
      ((restrictionToPresheavesOp C).app (op ⦋0⦌) (s.app (op ⦋0⦌) F)) ≅ HomotopyCategory.mk F) :=
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂).nonempty_iso_app F
  -- The colimit cone of functors whose cone point is `T`.
  let r : simplicialRightCone K ⟶ (cocontinuousFunctors C : SSet.{u + 1}) :=
    printedYonedaDensityCone C.op X ≫ s
  have hr : IsColimitDiagram r := (isColimitDiagram_comp_iff_of_categoricalEquivalences hs _).2
    (isColimitDiagram_printedYonedaDensityCone C.op X)
  let Q := r ≫ (cocontinuousFunctors C).ι
  have hQ : IsColimitDiagram Q :=
    IsStableUnderSmallColimits.preservesSmallColimits_ι
      (isStableUnderSmallColimits_cocontinuousProperty C)
      (fun p ↦ exists_colimitDiagram_functorSpaces p) r hr
  have hapex : AreHomotopic ((functionSpaceVertexEquiv _ _).symm (colimitConeApex Q)) T := by
    have h := areHomotopic_of_iso_restriction (s.app (op ⦋0⦌) X) hT (hsρ X)
    have hX : colimitConeApex Q =
        (cocontinuousFunctors C).ι.app (op ⦋0⦌) (s.app (op ⦋0⦌) X) := by
      have h := printedYonedaDensityCone_apex C.op X
      change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫
        (printedYonedaDensityCone C.op X ≫ s) ≫ (cocontinuousFunctors C).ι) = _
      rw [Category.assoc, reassoc_of% h, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    rwa [hX]
  have hbase (k : K _⦋0⦌) : ∃ x : C _⦋0⦌, AreHomotopic
      (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
      ((functionSpaceVertexEquiv _ _).symm
        ((simplicialRightConeDiagram.app K ≫ Q).app (op ⦋0⦌) k)) := by
    let x : C _⦋0⦌ := opObjEquiv (printedYonedaDensityVertex k)
    let F := (simplicialRightConeDiagram.app K ≫ printedYonedaDensityCone C.op X).app (op ⦋0⦌) k
    have hF : F = presheafOpOfFunctor (printedCovariantYonedaRestriction x) := by
      rw [presheafOpOfFunctor_printedCovariantYonedaRestriction, Equiv.symm_apply_apply]
      exact densityCone_vertex C.op X k
    have hev : PreservesSmallColimits.{u}
        (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}) := fun _ hq ↦
      (isColimitDiagram_functorSpaces_iff _).1 hq _
    refine ⟨x, (areHomotopic_of_iso_restriction (s.app (op ⦋0⦌) F) hev ?_).symm⟩
    obtain ⟨e⟩ := hsρ F
    obtain ⟨e'⟩ := nonempty_iso_presheafOpOfFunctor
      (areHomotopic_printedYonedaEmbedding_evalAtVertex x)
    exact ⟨e ≪≫ eqToIso (congrArg HomotopyCategory.mk hF) ≪≫ e'.symm⟩
  have hKf' : IsFiltered K := by
    have h := isKappaFiltered_lift_iff.{u + 1, u, u + 1} K Cardinal.aleph0.{u}
    rw [Cardinal.lift_aleph0] at h
    exact h.2 hKf
  obtain ⟨M⟩ := FunctorFilteredColimits.hasLeftExactFilteredColimits_spaces.{u} K hKf'
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_functorSpaces _) T).2 fun N _ c hc ↦ ?_
  refine (isLimitDiagram_iff_of_areHomotopic (hapex.comp_left c)).1
    (M.isLimitDiagram_comp_of_pointwise_colimitDiagram c Q
      (fun _ ↦ (isColimitDiagram_functorSpaces_iff Q).1 hQ _) fun k ↦ ?_)
  obtain ⟨x, hx⟩ := hbase k
  exact (isLimitDiagram_iff_of_areHomotopic (hx.comp_left c)).1
    ((FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff admitsFiniteColimits_op_spaces c).1
      hc _)

private theorem preservesSmallColimits_comp' {A B D : SSet.{u + 1}} {F : A ⟶ B} {G : B ⟶ D}
    (hF : PreservesSmallColimits.{u} F) (hG : PreservesSmallColimits.{u} G) :
    PreservesSmallColimits.{u} (F ≫ G) :=
  fun q hq ↦ (congrArg IsColimitDiagram (Category.assoc q F G)).mp (hG _ (hF q hq))

/-- Left exactness only depends on the functor up to homotopy. -/
theorem isLeftExact_of_areHomotopic_of_finiteLimits {A Z : SSet.{u}} [A.Quasicategory]
    [Z.Quasicategory]
    (hA : AdmitsFiniteColimits A.op) {F G : A ⟶ Z} (h : AreHomotopic F G) (hF : IsLeftExact F) :
    IsLeftExact G := by
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams hA] at hF ⊢
  exact fun K _ q hq ↦ (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1 (hF K q hq)

/-- Let `C` be a small ∞-category with finite limits. A colimit-preserving functor from presheaves
on `C` to an ∞-category of diagrams of spaces is left exact if its restriction to `C` is. -/
theorem isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_functorSpaces {C : SSet.{u}}
    [C.Quasicategory] (hC : AdmitsFiniteColimits C.op) {S : SSet.{u + 1}}
    {T : printedPresheaves C ⟶ (ihom S).obj spaces.{u}} (hT : PreservesSmallColimits.{u} T)
    (hf : IsLeftExact (printedYonedaEmbedding C ≫ T)) : IsLeftExact T := by
  have : ((ihom S).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hP := admitsFiniteColimits_op_functorSpaces.{u} ((SSet.uliftFunctor.{u + 1, u}).obj C.op)
  have hS := admitsFiniteColimits_op_functorSpaces.{u} S
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hP T).2 fun N _ c hc ↦
    isLimitDiagram_functor_of_pointwise _ fun s ↦ ?_
  have hev : IsLeftExact (evalAtVertex s spaces.{u}) :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams hS _).2 fun _ _ q hq ↦
      (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
        admitsFiniteColimits_op_spaces q).1 hq s
  have hcol : PreservesSmallColimits.{u} (T ≫ evalAtVertex s spaces.{u}) :=
    preservesSmallColimits_comp' @hT fun q hq ↦ (isColimitDiagram_functorSpaces_iff q).1 hq s
  have h := isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_spaces hC @hcol
    (by rw [← Category.assoc]; exact IsKappaLeftExact.comp hf hev)
  rw [Category.assoc]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hP _).1 h N c hc

/-- **Left exact extensions to presheaves** ([HTT Proposition
6.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=580), for ∞-topoi). Let
`X` be an ∞-topos, let `C` be a small ∞-category with finite limits, and let `T : P(C) ⟶ X` preserve
small colimits. If the restriction of `T` to `C` along the Yoneda embedding is left exact, then `T`
is left exact. -/
theorem IsInfinityTopos.isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {C : SSet.{u}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {T : printedPresheaves C ⟶ X}
    (hT : PreservesSmallColimits.{u} T) (hf : IsLeftExact (printedYonedaEmbedding C ≫ T)) :
    IsLeftExact T := by
  have := hX.quasicategory_ambient
  have hXC : AdmitsSmallColimits.{u} X := hX.admitsSmallColimits
  have hXL := hX.admitsFiniteColimits_op
  have : C.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).op.Quasicategory := quasicategory_op
  have hLC : AdmitsFiniteColimits ((SSet.uliftFunctor.{u + 1, u}).obj C).op :=
    isKappaClosed_aleph0_iff_admitsFiniteColimits.1
      (isKappaClosed_aleph0_iff_admitsFiniteColimits.2 hC).uliftFunctor
  obtain ⟨D, _, L, R, adj, hR, hL, -⟩ := hX
  let e : printedPresheaves D ≅ PresheafAmbient.presheaves.{u, u + 1} D :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.symm.toIso) (fun _ ↦ rfl)
  have he : SimplicialMap.IsCategoricalEquivalence e.hom := .of_isIso _
  have he' : SimplicialMap.IsCategoricalEquivalence e.inv := .of_isIso _
  have hRL : AreHomotopic (R ≫ L) (𝟙 X) := adj.areHomotopic_counit hR
  -- The extension of `C ⟶ X ⟶ P(D)`.
  obtain ⟨G, hG, hGf⟩ := (isFreeCocompletion_printedYonedaEmbedding C).exists_extension
    (D := printedPresheaves D) (fun {K} hK d ↦ @exists_colimitDiagram_functorSpaces K _ hK d)
    (g := (printedYonedaEmbedding C ≫ T) ≫ R ≫ e.inv) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  have hGlex : IsLeftExact G := by
    refine isLeftExact_of_isLeftExact_printedYonedaEmbedding_comp_functorSpaces hC (@hG) ?_
    refine isLeftExact_of_areHomotopic_of_finiteLimits hLC hGf.symm (IsKappaLeftExact.comp hf
      (IsKappaLeftExact.comp (adj.isLeftExact_right hXL)
        (isLeftExact_of_isCategoricalEquivalence he')))
  -- Its composite with the localization is `T`.
  have hG' : PreservesSmallColimits.{u} (G ≫ e.hom ≫ L) :=
    preservesSmallColimits_comp' (fun {_} hK ↦ hG hK) (preservesSmallColimits_comp'
      (fun q hq ↦ (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he q).2 hq)
      fun q hq ↦ adj.isColimitDiagram_comp q hq)
  have h : AreHomotopic (printedYonedaEmbedding C ≫ G ≫ e.hom ≫ L)
      (printedYonedaEmbedding C ≫ T) := by
    have h₁ := hGf.comp_right (e.hom ≫ L)
    have h₂ := hRL.comp_left (printedYonedaEmbedding C ≫ T)
    simp only [Category.assoc, e.inv_hom_id_assoc, Category.comp_id] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have hGT := (isFreeCocompletion_printedYonedaEmbedding C).areHomotopic_of_comp
    (fun {K} hK d ↦ @hXC K hK d) (fun {K} hK ↦ @hG' K hK) (fun {K} hK ↦ @hT K hK) h
  exact isLeftExact_of_areHomotopic_of_finiteLimits (admitsFiniteColimits_op_functorSpaces _) hGT
    (IsKappaLeftExact.comp hGlex (IsKappaLeftExact.comp
      (isLeftExact_of_isCategoricalEquivalence he) hL))

end

end HigherToposTheory
