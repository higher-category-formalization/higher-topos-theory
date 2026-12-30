module

public import HigherToposTheory.Chapter5.CompactStrictRectification
import all HigherToposTheory.Chapter5.CompactStrictRectification
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.CatInfinityMarkedSimplicialModel
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter4.WeakExponentialLimit.BifibrantCoconeComparison
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter6.CatInfinityStrictLimits
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter1.CatColimitUniverseLift
import all HigherToposTheory.Chapter1.SimplicialQuillenEquivalenceNerve

/-!
# Compactness of small quasicategories

This is (3) ⇒ (5) of [HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=438).
The strict compactness test computes the corepresented functor on the supplied cone by
the enriched mapping complexes. For a `κ`-small source, these complexes are the equivalence
cores of the function simplicial sets, which preserve the ordinary `κ`-filtered colimit.
The strict Kan colimit criterion then gives the colimit in spaces.

The proofs use internal comparisons for the marked enrichment, the lifted right cone, the
opposite coherent nerve, and the filtered strict compactness test. The public statements
use the Book's compactness and essential-smallness predicates.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory MarkedSSet CatInfinityMarkedModel
open scoped Simplicial

universe u

namespace HigherToposTheory.CompactStrictRectification

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem printedCorepresentable_homotopic_coherent
    (B : SmallSimplicialCategory.{u}) (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    (a : B) :
    AreHomotopic
      (printedCovariantYonedaRestriction ((coherentNerveVertexEquiv B).symm a))
      (coherentCovariantYonedaDiagram (coherentNerveRepresentableIso B).hom (Opposite.op a)
        (fun b ↦ hB a b.unop)) := by
  let K := simplicialNerveFunctor.obj B
  let L := SSet.uliftFunctor.{u + 1, u}
  let OB := NativeCoherentOpposite.O B
  let T := (simplicialNerveFunctor.obj (coherentYonedaLift OB)).op
  let x := (coherentNerveVertexEquiv B).symm a
  let i := coherentNerveRepresentableIso B
  let : K.Quasicategory := @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _ hB
  let : (L.obj K).Quasicategory := (quasicategory_ulift_iff K).2 inferInstance
  let : (simplicialNerveFunctor.obj (coherentYonedaLift OB)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift OB)) _ _
      (fun b c ↦ (kanComplex_ulift_iff _).2 (hB c.down.unop b.down.unop))
  let : T.Quasicategory := quasicategory_op
  have hi : SimplicialMap.IsFullyFaithful i.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso i.hom)).1
  have hx : i.hom.app (op ⦋0⦌) (ULift.up x) =
      coherentCovariantYonedaVertex (B := OB) (Opposite.op a) := by
    apply opObjEquiv.injective
    apply (coherentNerveVertexEquiv (coherentYonedaLift OB)).injective
    let y := (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)).hom.app (op ⦋0⦌)
      (opObjEquiv.symm x)
    change coherentNerveVertexEquiv (coherentYonedaLift OB)
      ((coherentYonedaLiftNerveIso OB).hom.app (op ⦋0⦌) (ULift.up y)) =
      coherentNerveVertexEquiv (coherentYonedaLift OB)
        ((coherentNerveVertexEquiv (coherentYonedaLift OB)).symm
          (coherentYonedaLiftObject (Opposite.op a)))
    rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
    have hy : coherentNerveVertexEquiv OB y = Opposite.op (coherentNerveVertexEquiv B x) := by
      rw [coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_eval]
      rfl
    rw [hy, show coherentNerveVertexEquiv B x = a from Equiv.apply_symm_apply _ _]
  let p := simplicialUndercategoryProjection
    (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)
  let q := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex (B := OB) (Opposite.op a)) :
      (Δ[0] : SSet.{u + 1}) ⟶ T)
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hz := pointUnderComparison_pullback_zigzag i.hom (ULift.up x) (𝟙 (L.obj K))
    (fun z ↦ simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
        i.hom).1 hi _ _))
  have hz' : LeftFibrationCovariantZigzag ((Over.pullback (𝟙 (L.obj K))).obj (Over.mk p))
      (Over.mk (pullback.snd q i.hom)) := by
    change LeftFibrationCovariantZigzag ((Over.pullback (𝟙 (L.obj K))).obj (Over.mk p))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (i.hom.app (op ⦋0⦌) (ULift.up x)) : Δ[0] ⟶ T))
        (𝟙 (L.obj K) ≫ i.hom))) at hz
    have hv := congrArg (fun v : T _⦋0⦌ ↦ Over.mk (pullback.snd
      (simplicialUndercategoryProjection (SSet.const v : Δ[0] ⟶ T))
      (𝟙 (L.obj K) ≫ i.hom))) hx
    have hm := congrArg (fun f : L.obj K ⟶ T ↦ Over.mk (pullback.snd q f))
      (Category.id_comp i.hom)
    exact (hv.trans hm) ▸ hz
  have hid := LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app (Over.mk p)) hp
  have hcomp := LeftFibrationCovariantZigzag.of_iso
    (coherentCovariantYonedaDiagramIso i.hom (Opposite.op a) (fun b ↦ hB a b.unop))
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection)
  exact areHomotopic_of_leftFibrationCovariantZigzag
    (Relation.EqvGen.trans _ _ _ (printedCovariantYonedaRestriction_pointUnder_zigzag x)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hid)
        (Relation.EqvGen.trans _ _ _ hz' hcomp)))

private theorem isColimitDiagram_strictKanCocone_of_isColimit {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] {F : J ⥤ SSet.{u}} (c : Cocone F)
    (hF : ∀ j, (F.obj j).KanComplex) (hpt : c.pt.KanComplex) (hc : IsColimit c) :
    IsColimitDiagram (strictKanCoconeNerve c hF hpt) := by
  let : IsIso (colimit.desc F c) :=
    inferInstanceAs (IsIso ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom)
  exact (isColimitDiagram_strictKanCoconeNerve_iff_geometric c hF hpt).2
    (simplicialGeometricWeakEquivalences.of_isIso _)

private abbrev covariantHomFunctor (B : SmallSimplicialCategory.{u})
    (a : ForgetEnrichment SSet.{u} B) :=
  (eHomFunctor SSet.{u} (ForgetEnrichment SSet.{u} B)).obj (op a)

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_compactTestCone_of_colimitHomCocone
    (B : SmallSimplicialCategory.{u}) (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    (a : ForgetEnrichment SSet.{u} B) {J : Type u} [SmallCategory J]
    [CategoryTheory.IsFiltered J] {F : J ⥤ ForgetEnrichment SSet.{u} B} (c : Cocone F)
    (hc : IsColimit ((covariantHomFunctor B a).mapCocone c)) :
    IsColimitDiagram (compactTestCone ((coherentNerveVertexEquiv B).symm a)
      (nerveCoconeDiagram c ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B))) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let F' := coconeJoinExtension ((Functor.const (ULift.{u} (Fin 1))).obj c)
  let hc' := (covariantHomFunctor B a).mapCocone c
  have heq : enrichedDiagramHomFunctor B F' a = coconeExtendToRightCone hc' := by
    refine CategoryTheory.Functor.ext (fun j ↦ by cases j <;> rfl) (fun j k f ↦ ?_)
    cases j <;> cases k <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    case left.left => rfl
    case left.right => rfl
    case right.left => exact (show PEmpty.{u + 1} from f).elim
    case right.right =>
      change eHomWhiskerLeft SSet.{u} a (𝟙 c.pt) = 𝟙 _
      exact eHomWhiskerLeft_id SSet.{u} a c.pt
  have hchart : nerveCoconeDiagram c ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B) =
      WeakExponentialLimit.coconeChart J ≫
        (nerveMap F' ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) := by
    rw [WeakExponentialLimit.nerveCoconeDiagram_eq_coconeChart, Category.assoc]
  unfold compactTestCone
  rw [← Category.assoc]
  apply (isColimitDiagram_comp_iff_of_areHomotopic
    (printedCorepresentable_homotopic_coherent B hB a) _).2
  rw [hchart, Functor.map_comp]
  simp only [Category.assoc]
  rw [ordinaryToSimplicialNerve_comp_covariantYoneda hB]
  change IsColimitDiagram
    ((liftedOrdinaryRightConeIso J).inv ≫
      strictKanDiagramNerve (enrichedDiagramHomFunctor B F' a) _)
  simp only [heq]
  exact isColimitDiagram_strictKanCocone_of_isColimit hc'
    (fun j ↦ hB a (F.obj j)) (hB a c.pt) hc

set_option backward.isDefEq.respectTransparency false in
private theorem liftedBifibrantOrdinary_whiskerLeft {A : Type (u + 1)} [Category.{u} A]
    [ModelCategory A] [EnrichedOrdinaryCategory SSet.{u} A]
    (a : BifibrantObject A) {X Y : BifibrantObject A} (f : X ⟶ Y) :
    eHomWhiskerLeft SSet.{u + 1} ((liftedBifibrantOrdinary A).obj a)
        ((liftedBifibrantOrdinary A).map f) =
      (SSet.uliftFunctor.{u + 1, u}).map (eHomWhiskerLeft SSet.{u} a.obj f.hom) := by
  unfold liftedBifibrantOrdinary
  simp only [Functor.comp_obj, Functor.comp_map]
  rw [SplitUniverseQuillen.whiskerLeft_map]
  rfl

private theorem isCardinalFiltered_of_upperBounds {P : Type u} [PartialOrder P]
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (h : ∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b) :
    IsCardinalFiltered P κ := by
  refine ⟨fun {I} _ F hI ↦ ?_⟩
  obtain ⟨b, hb⟩ := h (Set.range F.obj)
    ((hasCardinalLT_of_hasCardinalLT_arrow hI).of_surjective _ Set.rangeFactorization_surjective)
  exact ⟨{ pt := b, ι := { app := fun i ↦ homOfLE (hb _ ⟨i, rfl⟩) } }⟩

private def raisedIndexEquiv (P : Type u) [PartialOrder P] :
    WeakExponentialLimit.Raised.{u,u+1} P ≌ P where
  functor := WeakExponentialLimit.lower
  inverse := (show Monotone (ULift.up : P → WeakExponentialLimit.Raised.{u,u+1} P) from
    fun _ _ h ↦ h).functor
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; apply Subsingleton.elim)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; apply Subsingleton.elim)
  functor_unitIso_comp _ := Subsingleton.elim _ _

section Marked

variable [ModelCategory MarkedSSet.{u}]
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)

attribute [local instance] sharpEnrichedOrdinaryCategory

local instance sharpModelCategory : ModelCategory SharpEnrichment.{u} :=
  inferInstanceAs (ModelCategory MarkedSSet.{u})

private abbrev absoluteHom (C : SmallQuasicategory.{u}) :=
  (eHomFunctor SSet.{u} SharpEnrichment.{u}).obj (op (markedValue C))

private abbrev absoluteCore (C : SmallQuasicategory.{u}) :
    SharpEnrichment.{u} ⥤ SSet.{u} :=
  MarkedSSet.forget ⋙ ihom C.1 ⋙ equivalenceCoreFunctor

set_option backward.isDefEq.respectTransparency false in
include hC hF in
private def bifibrantSharpHomCoreIso (C : SmallQuasicategory.{u}) :
    BifibrantObject.ι ⋙ absoluteHom C ≅ BifibrantObject.ι ⋙ absoluteCore C := by
  let incl (Y : BifibrantObject SharpEnrichment.{u}) :=
    sharpMapIncl (markedValue C) Y.obj
  have hRange (Y : BifibrantObject SharpEnrichment.{u}) :
      Subcomplex.range (incl Y) = equivalenceCore ((ihom C.1).obj Y.obj.obj) := by
    obtain ⟨D, rfl⟩ := (bifibrantObjectEquiv hF hC).surjective Y
    exact smallHomInclusion_range C D
  let component (Y : BifibrantObject SharpEnrichment.{u}) :
      (absoluteHom C).obj Y.obj ≅ (absoluteCore C).obj Y.obj := by
    have : Mono (incl Y) := by
      dsimp only [incl, sharpMapIncl]
      infer_instance
    exact asIso (Subcomplex.toRange (incl Y)) ≪≫ Subcomplex.eqToIso (hRange Y)
  have hι (Y : BifibrantObject SharpEnrichment.{u}) :
      (component Y).hom ≫ (equivalenceCore ((ihom C.1).obj Y.obj.obj)).ι = incl Y := rfl
  refine NatIso.ofComponents component ?_
  intro Y Z f
  apply (cancel_mono (equivalenceCore ((ihom C.1).obj Z.obj.obj)).ι).1
  change (eHomWhiskerLeft SSet.{u} (C := SharpEnrichment.{u}) (markedValue C) f.hom ≫
      (component Z).hom) ≫ _ =
    ((component Y).hom ≫ equivalenceCoreMap ((ihom C.1).map f.hom.hom)) ≫ _
  have hCore : equivalenceCoreMap ((ihom C.1).map f.hom.hom) ≫
      (equivalenceCore ((ihom C.1).obj Z.obj.obj)).ι =
    (equivalenceCore ((ihom C.1).obj Y.obj.obj)).ι ≫ (ihom C.1).map f.hom.hom := rfl
  simp only [Category.assoc, hCore, ← Category.assoc (component Y).hom, hι]
  rw [absoluteWhiskerLeft]
  change markedCoreMap ((ihom (markedValue C)).map f.hom) ≫
      (markedCore ((ihom (markedValue C)).obj Z.obj)).ι ≫
      (ihomSubcomplex (markedValue C) Z.obj).ι =
    incl Y ≫ (ihom C.1).map f.hom.hom
  rw [markedCoreMap_ι_assoc, ihom_map_hom_ι, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
include hC hF in
private def isColimit_bifibrantSharpHomCocone {J : Type u} [SmallCategory J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hκ₀ : Cardinal.aleph0 < κ) (C : SmallQuasicategory.{u}) (hsmall : IsKappaSmall C.1 κ)
    {F : J ⥤ SharpEnrichment.{u}} (h : ∀ j, IsCofibrant (F.obj j) ∧ IsFibrant (F.obj j))
    (c : Cocone F) (hpt : IsCofibrant c.pt ∧ IsFibrant c.pt) (hc : IsColimit c) :
    IsColimit ((BifibrantObject.ι ⋙ absoluteHom C).mapCocone
      (pointwiseBifibrantCocone h c hpt)) := by
  let c' := pointwiseBifibrantCocone h c hpt
  let e := bifibrantSharpHomCoreIso hC hF C
  let E := Functor.isoWhiskerLeft (pointwiseBifibrantDiagram F h) e
  let d := (BifibrantObject.ι ⋙ absoluteCore C).mapCocone c'
  have hd : IsColimit d := by
    exact isColimit_smallFunctorCoreMapCocone hκ₀ hsmall
      (isColimitOfPreserves MarkedSSet.forget (show IsColimit c from hc))
      (fun j ↦ ((hF (F.obj j)).1 (h j).2).1)
  refine ((IsColimit.precomposeHomEquiv E d).2 hd).ofIsoColimit
    (Cocone.ext (e.app c'.pt).symm ?_)
  intro j
  change e.hom.app ((pointwiseBifibrantDiagram F h).obj j) ≫
    (BifibrantObject.ι ⋙ absoluteCore C).map (c'.ι.app j) ≫ e.inv.app c'.pt =
    (BifibrantObject.ι ⋙ absoluteHom C).map (c'.ι.app j)
  rw [← e.hom.naturality_assoc]
  change _ ≫ e.hom.app c'.pt ≫ e.inv.app c'.pt = _
  rw [Iso.hom_inv_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
include hC hF in
private theorem liftedBifibrantOrdinary_comp_hom (C : SmallQuasicategory.{u}) :
    liftedBifibrantOrdinary SharpEnrichment.{u} ⋙
      covariantHomFunctor (bifibrantSimplicialCategory.{u, u + 1, u, 0} SharpEnrichment.{u})
        ((liftedBifibrantOrdinary SharpEnrichment.{u}).obj (bifibrantObjectEquiv hF hC C)) =
      BifibrantObject.ι ⋙ absoluteHom C ⋙ SSet.uliftFunctor.{u + 1, u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun X Y f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact liftedBifibrantOrdinary_whiskerLeft (A := SharpEnrichment.{u})
    (bifibrantObjectEquiv hF hC C) f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem strictFilteredCompactTest_of_isKappaSmall
    (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (C : SmallQuasicategory.{u}) (hsmall : IsKappaSmall C.1 κ) :
    StrictFilteredCompactTest hC hF κ C := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  intro P _ hP G hG c hc hcol
  let : IsCardinalFiltered P κ := isCardinalFiltered_of_upperBounds hP
  let : CategoryTheory.IsFiltered P := isFiltered_of_isCardinalFiltered P κ
  let e := raisedIndexEquiv P
  let : CategoryTheory.IsFiltered (WeakExponentialLimit.Raised.{u,u+1} P) :=
    CategoryTheory.IsFiltered.of_equivalence e.symm
  let B := bifibrantSimplicialCategory.{u, u + 1, u, 0} SharpEnrichment.{u}
  obtain ⟨T, hT⟩ := absoluteMarked_isSimplicialModelCategory hC hW
  let hB := bifibrant_hom_kan.{u, u+1, u, 0} SharpEnrichment.{u} (T.enrichedModelTensors hT)
  let : (simplicialNerveFunctor.obj B).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} B) _ _ hB
  let M := liftedBifibrantOrdinary SharpEnrichment.{u}
  let a := M.obj (bifibrantObjectEquiv hF hC C)
  let c' := pointwiseBifibrantCocone hG c hc
  let d := (M.mapCocone c').whisker e.functor
  have hd : IsColimit ((covariantHomFunctor B a).mapCocone d) := by
    change IsColimit (((M ⋙ covariantHomFunctor B a).mapCocone c').whisker e.functor)
    rw [liftedBifibrantOrdinary_comp_hom hC hF C]
    exact (isColimitOfPreserves (SSet.uliftFunctor.{u + 1, u})
      (isColimit_bifibrantSharpHomCocone hC hF hκ₀ C hsmall hG c hc hcol)).whiskerEquivalence e
  have hcofinal := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (WeakExponentialLimit.raisedNerveIso P).hom)
  change IsColimitDiagram (compactTestCone ((coherentNerveVertexEquiv B).symm a)
    (bifibrantCoconeNerve c'))
  apply (isColimitDiagram_compactTestCone_reindex_iff hcofinal _ _).1
  rw [← WeakExponentialLimit.raised_bifibrantCoconeNerve]
  exact isColimitDiagram_compactTestCone_of_colimitHomCocone B hB a d hd

end Marked

end

end HigherToposTheory.CompactStrictRectification

namespace HigherToposTheory

open CompactStrictRectification
open EssentiallySmallInfinityCategories

set_option backward.isDefEq.respectTransparency false in
/-- A `κ`-small quasicategory is a `κ`-compact object of `Cat∞` when `κ` is uncountable and
regular. This is the small representative step of HTT Proposition 5.4.1.2, (3) ⇒ (5). -/
public theorem isKappaCompactObject_of_isKappaSmall {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ) (hC : IsKappaSmall C κ) :
    IsKappaCompactObject.{u + 1, u, u} κ (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩) := by
  obtain ⟨M, hCof, hW, -, hFib, -⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  apply isKappaCompactObject_of_strictFilteredCompactTest hCof hW hFib hκ
  rw [Equiv.apply_symm_apply]
  exact strictFilteredCompactTest_of_isKappaSmall hCof hFib hW hκ hκ₀ _ hC

/-- **HTT Proposition 5.4.1.2, (3) ⇒ (5).** For uncountable regular `κ`, a small
quasicategory with a `κ`-small model is a `κ`-compact object of `Cat∞`. -/
public theorem isKappaCompactObject_of_isEssentiallyKappaSmall {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hκ₀ : Cardinal.aleph0 < κ)
    (hC : IsEssentiallyKappaSmall C κ) :
    IsKappaCompactObject.{u + 1, u, u} κ (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩) := by
  obtain ⟨D, f, hD, hsmall, hf⟩ := hC
  let : D.Quasicategory := hD
  let A : SmallQuasicategory.{u} := ⟨D, hD⟩
  let B : SmallQuasicategory.{u} := ⟨C, inferInstance⟩
  let e := (catInfinity.edgeEquiv A B).symm f
  let s := SSet.yonedaEquiv e.val
  have hs : catInfinity.{u}.δ 1 s = catInfinity.vertexEquiv.symm A := by
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h := e.property.1
    rwa [← SSet.yonedaEquiv_naturality] at h
  have ht : catInfinity.{u}.δ 0 s = catInfinity.vertexEquiv.symm B := by
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h := e.property.2
    rwa [← SSet.yonedaEquiv_naturality] at h
  have hsource : IsKappaCompactObject.{u + 1, u, u} κ (catInfinity.{u}.δ 1 s) := by
    rw [hs]
    exact isKappaCompactObject_of_isKappaSmall hκ hκ₀ hsmall
  let : IsIso (HomotopyCategory.homMk (Edge.mk' s)) :=
    (isIso_homMk_catInfinity_iff_categoricalEquivalences (C := A) (D := B) f).2
      hf.categoricalEquivalences
  have htarget := IsKappaCompactObject.of_iso (asIso (HomotopyCategory.homMk (Edge.mk' s))) hsource
  exact ht ▸ htarget

end HigherToposTheory
