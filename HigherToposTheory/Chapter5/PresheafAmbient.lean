module

public import HigherToposTheory.Chapter5.PresheafUniversalProperty
public import HigherToposTheory.Chapter5.IndAmbientArrows
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.PrintedRepresentableArrowColimits
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The universal property of the printed presheaves in a common universe

[HTT §1.2.15, pp. 50–51](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=68)
permits enlarging the ambient universe at a fixed smallness bound.
[HTT Theorem 5.1.5.6, p. 327](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=345)
then uses the same presheaves, representables and small colimit shapes.
The comparison preserves the entire evaluation of the literal comma cones
and gives literal precomposition with the lifted printed Yoneda map.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.PresheafAmbient

noncomputable section

open PointwiseKanExtension PresheafArrowColimit
open LeanFormalizations.Quasicategories (cocartesianFibrations_of_isTerminal fixedSourceArrowsTarget
  rightFibrations)
open IndAmbient (liftComma isIso_liftComma liftComma_projection liftComma_evaluation liftCone
  isColimitDiagram_liftCone_iff small_lift liftFixedSourceIso liftFixedSourceIso_target
  geometric_pullback_liftCone shrinkLiftIso descendCone liftCone_descendCone)

/-- Change the ambient simplicial universe at fixed presheaf-value universe. -/
abbrev ambientLift : SSet.{u + 1} ⥤ SSet.{max (u + 1) w} := SSet.uliftFunctor.{w, u + 1}

/-- The original printed presheaves, regarded in a common ambient universe. -/
abbrev presheaves (A : SSet.{u}) : SSet.{max (u + 1) w} :=
  ambientLift.{u, w}.obj (printedPresheaves A)

/-- The lifted presheaves also have the internal-hom presentation in the
larger simplicial universe, with the lift of the original spaces classifier. -/
def presheavesIso (A : SSet.{u}) :
    presheaves.{u, w} A ≅
      (ihom (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A.op))).obj
        (ambientLift.{u, w}.obj spaces.{u}) := by
  letI := isIso_simplicialULiftExpComparison.{u + 1, w}
    ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u}
  exact asIso (simplicialULiftExpComparison.{u + 1, w} _ _)

/-- The original printed Yoneda map, with both simplicial sets lifted. -/
abbrev yoneda (A : SSet.{u}) :
    ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A) ⟶ presheaves.{u, w} A :=
  ambientLift.{u, w}.map (printedYonedaEmbedding A)

/-- The actual full subcategory on the vertices of the lifted Yoneda map. -/
abbrev representables (A : SSet.{u}) := fullVertexImage (yoneda.{u, w} A)

set_option backward.isDefEq.respectTransparency false in
/-- The original representable subcategory lifts degreewise to the actual full
subcategory spanned by the images of the lifted Yoneda vertices. -/
def representablesIso (A : SSet.{u}) :
    ambientLift.{u, w}.obj (printedYonedaRepresentables A : SSet.{u + 1}) ≅
      (representables.{u, w} A : SSet.{max (u + 1) w}) := by
  let j := printedYonedaEmbedding A
  let p : (printedPresheaves A).HomotopyCategory → Prop :=
    fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (j.app (op ⦋0⦌))
  let p' : (presheaves.{u, w} A).HomotopyCategory → Prop :=
    fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range ((yoneda.{u, w} A).app (op ⦋0⦌))
  have h (d : SimplexCategoryᵒᵖ) (x : (printedPresheaves A).obj d) :
      x ∈ (printedYonedaRepresentables A).obj d ↔ ULift.up.{w} x ∈ (representables.{u, w} A).obj d := by
    rw [mem_fullSubcategory_obj p, mem_fullSubcategory_obj p']
    constructor
    · intro hx a
      obtain ⟨t, ht⟩ := hx a
      exact ⟨ULift.up t, congrArg ULift.up ht⟩
    · intro hx a
      obtain ⟨t, ht⟩ := hx a
      exact ⟨t.down, congrArg ULift.down ht⟩
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, (h d _).1 x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, (h d _).2 x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) ?_
  intros
  rfl

/-- The representable comparison commutes with the actual inclusions. -/
@[reassoc]
theorem representablesIso_inclusion (A : SSet.{u}) :
    (representablesIso.{u, w} A).hom ≫ (representables.{u, w} A).ι =
      ambientLift.{u, w}.map (printedYonedaRepresentables A).ι := by
  unfold representablesIso
  rfl

/-- The lifted corestriction and the actual corestriction have the same map
from the lifted original source. -/
theorem representablesIso_corestriction (A : SSet.{u}) :
    ambientLift.{u, w}.map (toFullVertexImage (printedYonedaEmbedding A)) ≫ (representablesIso.{u, w} A).hom =
      toFullVertexImage (yoneda.{u, w} A) := by
  apply (cancel_mono (representables.{u, w} A).ι).1
  rw [Category.assoc, representablesIso_inclusion, ← Functor.map_comp, toFullVertexImage_ι,
    toFullVertexImage_ι]

set_option maxHeartbeats 600000 in
/-- The original Yoneda factorization gives the categorical equivalence onto
the ambient representables, for every small simplicial set. -/
theorem categoricalEquivalences_yonedaCorestriction (A : SSet.{u}) :
    SSet.categoricalEquivalences (toFullVertexImage (yoneda.{u, w} A)) := by
  rw [← representablesIso_corestriction]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map
      (fullVertexImage_equivalence (printedYonedaEmbedding A) (printedYonedaEmbedding_isFullyFaithful A)).categoricalEquivalences)
    (SSet.categoricalEquivalences.of_isIso _)

/-- Existence of colimits with the indicated smallness bound in the
ambient universe of the target. -/
@[expose] def AdmitsSmallColimits (C : SSet.{v}) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C),
    ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q

/-- Preservation of the specified ambient colimits of small shape. -/
@[expose] def PreservesSmallColimits {B C : SSet.{v}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ B),
    IsColimitDiagram q → IsColimitDiagram (q ≫ f)

/-- The full subcategory of functors preserving colimits of `u`-small shape. -/
def colimitPreservingFunctors (A : SSet.{u}) (C : SSet.{max (u + 1) w}) :
    ((ihom (presheaves.{u, w} A)).obj C).Subcomplex :=
  fullSubcategory _ (fun x ↦ PreservesSmallColimits.{u} ((functionSpaceVertexEquiv _ _).symm
    (SSet.HomotopyCategory.objEquiv x)))

/-- Literal precomposition with the lift of the printed Yoneda map. -/
def yonedaRestriction (A : SSet.{u}) (C : SSet.{max (u + 1) w}) :
    (colimitPreservingFunctors.{u, w} A C : SSet.{max (u + 1) w}) ⟶
      (ihom (ambientLift.{u, w}.obj ((SSet.uliftFunctor.{u + 1, u}).obj A))).obj C :=
  (colimitPreservingFunctors.{u, w} A C).ι ≫ (pre (yoneda.{u, w} A)).app C

/-- The comparison uses the actual Yoneda map and the full-subcategory inclusion. -/
theorem yonedaRestriction_eq (A : SSet.{u}) (C : SSet.{max (u + 1) w}) :
    yonedaRestriction.{u, w} A C =
      (colimitPreservingFunctors.{u, w} A C).ι ≫ (pre (ambientLift.{u, w}.map (printedYonedaEmbedding A))).app C := by
  unfold yonedaRestriction
  rfl

/-- The literal ambient comma index of the original Yoneda map over `X`. -/
abbrev densityIndex (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :=
  relativeLink (yoneda.{u, w} A) (SSet.const (X := Δ[0]) X)

/-- The literal comma cone of the ambient Yoneda map. -/
abbrev densityCone (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :=
  linkEvaluation (yoneda.{u, w} A) (SSet.const (X := Δ[0]) X)

/-- Lift the original density index into the actual ambient comma pullback. -/
def densityIndexIso (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    ambientLift.{u, w}.obj (printedYonedaDensityIndex A X) ≅ densityIndex.{u, w} A (ULift.up X) := by
  letI := isIso_liftComma.{u + 1, w} (printedYonedaEmbedding A) X
  exact asIso (liftComma.{u + 1, w} (printedYonedaEmbedding A) X)

/-- The small index comparison retains the original projection to the source. -/
@[reassoc]
theorem densityIndexIso_projection (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    (densityIndexIso.{u, w} A X).hom ≫
        linkProjection (yoneda.{u, w} A) (SSet.const (X := Δ[0]) (ULift.up X)) =
      ambientLift.{u, w}.map (linkProjection (printedYonedaEmbedding A) (SSet.const (X := Δ[0]) X)) := by
  unfold densityIndexIso
  exact liftComma_projection ..

/-- The whole joined evaluation pulls back to the lift of the original cone. -/
theorem densityIndexIso_evaluation (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightConeFunctor.map (densityIndexIso.{u, w} A X).hom ≫
        densityCone.{u, w} A (ULift.up X) =
      liftCone.{u + 1, w} (printedYonedaDensityCone A X) := by
  unfold densityIndexIso
  exact liftComma_evaluation ..

/-- The actual Yoneda comma pullback keeps its original degreewise smallness. -/
theorem densityIndex_small (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    FunctorToTypes.Small.{u} (densityIndex A X) := by
  obtain ⟨x, rfl⟩ := ULift.up_surjective X
  let := printedYonedaDensityIndex_degreewiseSmall A x
  let := small_lift.{u + 1, w, u} (printedYonedaDensityIndex A x)
  intro d
  exact small_of_injective (((densityIndexIso.{u, w} A x).app d).symm.toEquiv.injective)

instance presheaves_quasicategory (A : SSet.{u}) : (presheaves.{u, w} A).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (printedPresheaves A)).2 inferInstance

/-- The literal ambient small Yoneda comma evaluation is a colimit in the
lifted printed presheaves. -/
theorem isColimitDiagram_densityCone (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    IsColimitDiagram (densityCone A X) := by
  obtain ⟨x, rfl⟩ := ULift.up_surjective X
  let e := densityIndexIso.{u, w} A x
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map e.hom ≫ densityCone A (ULift.up x))
  exact (congrArg (fun c : simplicialRightCone (ambientLift.{u, w}.obj (printedYonedaDensityIndex A x)) ⟶
    presheaves.{u, w} A ↦ IsColimitDiagram c) (densityIndexIso_evaluation A x)).mpr
    ((isColimitDiagram_liftCone_iff.{u + 1, w} _).2 (isColimitDiagram_printedYonedaDensityCone A x))

/-- The ambient comparison to the full representable slice is induced by
the actual Yoneda corestriction. -/
def densityToRepresentables (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    densityIndex A X ⟶ relativeLink (representables.{u, w} A).ι (SSet.const (X := Δ[0]) X) :=
  linkPostcomp
    ((Category.comp_id (yoneda.{u, w} A)).trans (toFullVertexImage_ι _).symm)
    (Category.comp_id (SSet.const (X := Δ[0]) X))

/-- The small comma comparison identifies both evaluations on the whole cone. -/
theorem densityToRepresentables_evaluation (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    simplicialRightConeFunctor.map (densityToRepresentables A X) ≫
        linkEvaluation (representables.{u, w} A).ι (SSet.const (X := Δ[0]) X) =
      densityCone A X := by
  unfold densityToRepresentables
  change simplicialJoinBifunctor.map
    (linkPostcomp ((Category.comp_id (yoneda.{u, w} A)).trans (toFullVertexImage_ι _).symm)
      (Category.comp_id (SSet.const (X := Δ[0]) X)) ×ₘ 𝟙 Δ[0]) ≫ _ = _
  rw [linkPostcomp_evaluation, Category.comp_id]

/-- The literal small comma index and the representable slice are
categorically equivalent. -/
theorem categoricalEquivalences_densityToRepresentables (A : SSet.{u})
    (X : (presheaves.{u, w} A) _⦋0⦌) :
    SSet.categoricalEquivalences (densityToRepresentables A X) := by
  unfold densityToRepresentables
  exact categoricalEquivalences_linkPostcomp_over_identity
    (toFullVertexImage (yoneda.{u, w} A)) (representables.{u, w} A).ι
    (toFullVertexImage_ι _).symm (categoricalEquivalences_yonedaCorestriction A)
    (SSet.const (X := Δ[0]) X)

private theorem liftedRepresentableInclusion_eq (A : SSet.{u}) :
    ambientLift.{u, w}.map (printedYonedaRepresentables A).ι =
      (representablesIso.{u, w} A).hom ≫ (representables.{u, w} A).ι :=
  (representablesIso_inclusion A).symm

private def representableCommaMap (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    relativeLink (ambientLift.{u, w}.map (printedYonedaRepresentables A).ι) (SSet.const (X := Δ[0]) X) ⟶
      relativeLink (representables.{u, w} A).ι (SSet.const (X := Δ[0]) X) :=
  linkPostcomp ((Category.comp_id _).trans (liftedRepresentableInclusion_eq A)) (Category.comp_id _)

private theorem isIso_representableCommaMap (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    IsIso (representableCommaMap A X) := by
  unfold representableCommaMap
  exact (linkPostcomp_over_identity_isPullback (liftedRepresentableInclusion_eq A)
    (SSet.const (X := Δ[0]) X)).isIso_fst_of_isIso

/-- The lift of the original full representable comma index agrees with
the literal comma index of the ambient full vertex image. -/
def representableIndexIso (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    ambientLift.{u, w}.obj (relativeLink (printedYonedaRepresentables A).ι (SSet.const (X := Δ[0]) X)) ≅
      relativeLink (representables.{u, w} A).ι (SSet.const (X := Δ[0]) (ULift.up X)) := by
  letI := isIso_liftComma.{u + 1, w} (printedYonedaRepresentables A).ι X
  letI := isIso_representableCommaMap A (ULift.up X)
  exact asIso (liftComma (printedYonedaRepresentables A).ι X) ≪≫
    asIso (representableCommaMap A (ULift.up X))

set_option backward.isDefEq.respectTransparency false in
/-- The full representable comma comparison identifies the entire evaluation
with the lift of the original representable cone. -/
theorem representableIndexIso_evaluation (A : SSet.{u}) (X : (printedPresheaves A) _⦋0⦌) :
    simplicialRightConeFunctor.map (representableIndexIso.{u, w} A X).hom ≫
        linkEvaluation (representables.{u, w} A).ι (SSet.const (X := Δ[0]) (ULift.up X)) =
      liftCone.{u + 1, w} (printedYonedaRepresentableCone A X) := by
  unfold representableIndexIso
  simp only [Iso.trans_hom, asIso_hom, Functor.map_comp, Category.assoc]
  have he : simplicialRightConeFunctor.map (representableCommaMap A (ULift.up.{w} X)) ≫
      linkEvaluation (representables.{u, w} A).ι (SSet.const (X := Δ[0]) (ULift.up X)) =
    linkEvaluation (ambientLift.{u, w}.map (printedYonedaRepresentables A).ι)
      (SSet.const (X := Δ[0]) (ULift.up X)) := by
    unfold representableCommaMap
    change simplicialJoinBifunctor.map
      (linkPostcomp ((Category.comp_id _).trans (liftedRepresentableInclusion_eq A))
        (Category.comp_id (SSet.const (X := Δ[0]) (ULift.up.{w} X))) ×ₘ 𝟙 Δ[0]) ≫ _ = _
    rw [linkPostcomp_evaluation, Category.comp_id]
  rw [he]
  exact liftComma_evaluation ..

/-- The literal full representable comma evaluation remains a colimit. -/
theorem isColimitDiagram_representableCone (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (representables.{u, w} A).ι (SSet.const (X := Δ[0]) X)) := by
  have hm := categoricalEquivalences_densityToRepresentables A X
  have hc := isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _ hm)
  apply (isColimitDiagram_restrict_iff hc _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map (densityToRepresentables A X) ≫ _)
  exact (congrArg (fun c : simplicialRightCone (densityIndex A X) ⟶ presheaves.{u, w} A ↦
    IsColimitDiagram c) (densityToRepresentables_evaluation A X)).mpr (isColimitDiagram_densityCone A X)

/-- The full subcategory used for the comma tests selects exactly the
images of the lifted Yoneda vertices. -/
abbrev representativeVertices (A : SSet.{u}) : ObjectProperty (presheaves.{u, w} A).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range ((yoneda.{u, w} A).app (op ⦋0⦌))

private theorem isCofinal_densityToRepresentables (A : SSet.{u}) (X : (presheaves.{u, w} A) _⦋0⦌) :
    IsCofinal (densityToRepresentables A X) :=
  isCofinal_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences_densityToRepresentables A X))

/-- Colimit-preserving functors are pointwise left Kan extensions from the
actual ambient full subcategory of representables. -/
theorem isPointwiseLeftKan_of_preservesSmallColimits (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {f : presheaves.{u, w} A ⟶ C}
    (hf : PreservesSmallColimits.{u} f) :
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A) f := by
  intro x
  let i := (representables.{u, w} A).ι
  change IsColimitDiagram (linkEvaluation i (SSet.yonedaEquiv.symm x) ≫ f)
  rw [SSet.yonedaEquiv_symm_zero]
  let m := densityToRepresentables A x
  let := densityIndex_small A x
  apply (isColimitDiagram_restrict_iff (isCofinal_densityToRepresentables A x) _).2
  change IsColimitDiagram (simplicialRightConeFunctor.map m ≫ linkEvaluation i (SSet.const x) ≫ f)
  have h :
      simplicialRightConeFunctor.map m ≫ linkEvaluation i (SSet.const x) ≫ f =
        densityCone A x ≫ f :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (densityToRepresentables_evaluation A x))
  exact (congrArg (fun c : simplicialRightCone (densityIndex A x) ⟶ C ↦ IsColimitDiagram c) h).mpr
    (hf (K := densityIndex A x) (densityCone A x) (isColimitDiagram_densityCone A x))

/-- All diagrams on the actual ambient representables extend pointwise when
the target has colimits at the original smallness bound. -/
theorem hasPointwiseExtensions_representables (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C) :
    HasPointwiseExtensions (representativeVertices.{u, w} A)
      (terminal.from C) (terminal.from (presheaves.{u, w} A)) := by
  let P := representativeVertices.{u, w} A
  let T := (⊤_ SSet.{max (u + 1) w})
  let p : C ⟶ T := terminal.from C
  let g : presheaves.{u, w} A ⟶ T := terminal.from _
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
    (cocartesianFibrations_of_isTerminal p terminalIsTerminal)
  intro f hf
  apply (exists_pointwiseRelativeLeftKanExtension_iff P f p g
    (SSet.categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations) hf).2
  intro x
  let i := (representables.{u, w} A).ι
  have aux (v : (Δ[0] : SSet.{max (u + 1) w}) ⟶ presheaves.{u, w} A)
      (hv : v = SSet.const x) :
      ∃ r : simplicialRightCone (relativeLink i v) ⟶ C,
        simplicialRightConeDiagram.app (relativeLink i v) ≫ r = linkProjection i v ≫ f ∧
          IsColimitDiagram r := by
    subst v
    let m := densityToRepresentables A x
    let := densityIndex_small A x
    let d := linkProjection i (SSet.const (X := Δ[0]) x) ≫ f
    obtain ⟨q, hq, hColim⟩ := hC (m ≫ d)
    have terminalColim {K : SSet.{max (u + 1) w}} (c : simplicialRightCone K ⟶ C) :
        IsColimitDiagram c ↔ trivialKanFibrations
          (simplicialUndercategoryRelativeComparison (simplicialRightConeDiagram.app K) c p) :=
      (isRelativeColimitDiagram_terminal_iff c).symm
    obtain ⟨r, hr, _, hrColim⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
      p hp (isCofinal_densityToRepresentables A x) d (terminal.from _)
        (terminalIsTerminal.hom_ext _ _)
        ⟨q, hq, terminalIsTerminal.hom_ext _ _, (terminalColim q).1 hColim⟩
    exact ⟨r, hr, (terminalColim r).2 hrColim⟩
  obtain ⟨r, hr, hColim⟩ := aux _ (SSet.yonedaEquiv_symm_zero x)
  exact ⟨r, hr, terminalIsTerminal.hom_ext _ _,
    (FullInclusionKanExtension.absolute_iff_relative r).2 hColim⟩

/-- The literal representable inclusion admits a strict pointwise left
Kan extension of every diagram into a target with the original small colimits. -/
theorem exists_isPointwiseLeftKan_representables (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C)
    (f₀ : (representables.{u, w} A : SSet.{max (u + 1) w}) ⟶ C) :
    ∃ f : presheaves.{u, w} A ⟶ C, (representables.{u, w} A).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A) f := by
  obtain ⟨f, h⟩ := hasPointwiseExtensions_representables A hC f₀ (terminalIsTerminal.hom_ext _ _)
  exact ⟨f, h.prefix_eq, fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (h.pointwise x)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient arrow family of a lifted presheaf colimit satisfies
the original contravariant equivalence over the ambient representables. -/
theorem contravariant_arrowFamilyRestriction_liftedCone (A : SSet.{u}) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ printedPresheaves A)
    (hq : IsColimitDiagram q) :
    contravariantHEquivalences _
      (arrowFamilyRestriction (representables.{u, w} A).ι (liftCone.{u + 1, w} q)
        (simplicialRightConeDiagram.app (ambientLift.{u, w}.obj K))) := by
  let i := (representables.{u, w} A).ι
  let q' := liftCone.{u + 1, w} q
  let j := simplicialRightConeDiagram.app (ambientLift.{u, w}.obj K)
  apply contravariant_arrowFamilyRestriction_of_fibers
  intro r
  have hr : r.val ∈ Set.range ((yoneda.{u, w} A).app (op ⦋0⦌)) :=
    (mem_fullSubcategory_obj_zero _ r.val).1 r.property
  obtain ⟨s, hs⟩ := hr
  obtain ⟨s, rfl⟩ := ULift.up_surjective s
  obtain ⟨x, rfl⟩ := ULift.up_surjective s
  let y := printedYonedaVertex x
  let y' : (presheaves.{u, w} A) _⦋0⦌ := ULift.up y
  let v : (Δ[0] : SSet.{max (u + 1) w}) ⟶ (representables.{u, w} A : SSet.{max (u + 1) w}) :=
    SSet.const r
  have hv : v ≫ i = SSet.const y' :=
    (SSet.const_comp r i).trans (congrArg (SSet.const (X := Δ[0])) hs.symm)
  let p := fixedSourceArrowsTarget y'
  let e := (isPullback_fiberFixedSource (q := q') v hv).isoPullback
  let e' := (isPullback_fiberFixedSource (q := j ≫ q') v hv).isoPullback
  let m := ((Over.pullback v).map (arrowFamilyRestriction i q' j)).left
  let n := ((Over.pullback p).map (Over.homMk j rfl : Over.mk (j ≫ q') ⟶ Over.mk q')).left
  have he : m ≫ e.hom = e'.hom ≫ n := fiberFixedSource_iso_naturality v hv j
  change simplicialGeometricWeakEquivalences m
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso m e.hom, he,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  apply (geometric_rightConePullbackBaseInclusion_iff p q').1
  exact geometric_pullback_liftCone (fixedSourceArrowsTarget y) q p
    (liftFixedSourceIso.{u + 1, w} y) (liftFixedSourceIso_target.{u + 1, w} y)
    (geometric_printedYonedaFixedSource_baseInclusion q hq x)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_liftCone_comp_of_isPointwiseLeftKan (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {f : presheaves.{u, w} A ⟶ C} {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A) f)
    (q : simplicialRightCone K ⟶ printedPresheaves A) (hq : IsColimitDiagram q) :
    IsColimitDiagram (liftCone.{u + 1, w} q ≫ f) := by
  let i := (representables.{u, w} A).ι
  let q' := liftCone.{u + 1, w} q
  apply isColimitDiagram_of_arrowFamilySectionComparisons i q' f
    (contravariant_arrowFamilyRestriction_liftedCone A q hq)
  intro y
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  let z := Over.mk p
  have hz : rightFibrations z.hom := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨L⟩ := nonempty_arrowFamilyCylinderLift i q' f z hz
  refine ⟨L.comparison i q' f z, L.pointwiseEquivalence i q' f ?_⟩
  intro v
  have h := hf (SSet.yonedaEquiv (v ≫ q'))
  change IsColimitDiagram (linkEvaluation i (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (v ≫ q'))) ≫ f) at h
  rwa [Equiv.symm_apply_apply] at h

set_option backward.isDefEq.respectTransparency false in
/-- An ambient pointwise left Kan extension preserves the supplied colimits
of every shape small in the original presheaf-value universe. -/
theorem preservesSmallColimits_of_isPointwiseLeftKan (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {f : presheaves.{u, w} A ⟶ C}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A) f) :
    PreservesSmallColimits.{u} f := by
  intro K hK c hc
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
    let : Small.{u} (K.obj d) := hK d
    exact Small.mk' ((equivShrink (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  let J := FunctorToTypes.shrink.{u + 1} K
  let e := shrinkLiftIso.{u + 1, w} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective ((e.app d).toEquiv.injective.comp ULift.up_injective)
  let t := simplicialRightConeFunctor.map e.hom
  let q := descendCone.{u + 1, w} (t ≫ c)
  have hLift : liftCone.{u + 1, w} q = t ≫ c := liftCone_descendCone _
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_liftCone_iff.{u + 1, w} q).1
      (hLift.symm ▸ (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc)
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (c ≫ f)).2
  have h : t ≫ c ≫ f = liftCone.{u + 1, w} q ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hLift.symm)
  exact (congrArg (fun z : simplicialRightCone (ambientLift.{u, w}.obj J) ⟶ C ↦ IsColimitDiagram z) h).mpr
    (isColimitDiagram_liftCone_comp_of_isPointwiseLeftKan A hf q hq)

/-- **HTT Lemma 5.1.5.5(1).** The pointwise left Kan condition along the
ambient representables characterizes preservation at the original bound. -/
theorem isPointwiseLeftKan_iff_preservesSmallColimits (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] (f : presheaves.{u, w} A ⟶ C) :
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A) f ↔
      PreservesSmallColimits.{u} f :=
  ⟨preservesSmallColimits_of_isPointwiseLeftKan A, isPointwiseLeftKan_of_preservesSmallColimits A⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **HTT Theorem 5.1.5.6** in an arbitrary common simplicial universe.
Only the degreewise `u`-small colimits of the target are used. -/
theorem categoricalEquivalences_yonedaRestriction (A : SSet.{u})
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u} C) :
    categoricalEquivalences (yonedaRestriction.{u, w} A C) := by
  unfold yonedaRestriction colimitPreservingFunctors
  exact PresheafUniversalProperty.categoricalEquivalences_restriction_of_pointwiseLeftKan
    (yoneda.{u, w} A) (categoricalEquivalences_yonedaCorestriction A) (PreservesSmallColimits.{u} (C := C))
    (isPointwiseLeftKan_iff_preservesSmallColimits A) (hasPointwiseExtensions_representables A hC)

end

end HigherToposTheory.PresheafAmbient
