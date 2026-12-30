module

public import HigherToposTheory.Chapter6.ClassifyingObjects
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
public import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.RealizationSingularYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter4.RepresentableRightFibrations
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter4.FullSubcategoryComma
import HigherToposTheory.Chapter4.FatJoin
import HigherToposTheory.Chapter4.FatOvercategory
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter4.InitialObjectDuality
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.IndAmbientCones
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence
import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-!
# Core bridges for the classifying-object criterion

Universe-polymorphic lemmas supporting HTT Proposition 6.1.6.3 (April 9, 2017, printed p. 566,
[PDF p. 584](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=584)):

- Essential smallness of the full subcategory `arrowClassSlice S z` of `C_{/z}` spanned by arrows
  in `S` is equivalent (for locally small `C`) to essential smallness of the strict fiber of
  `arrowClassPullbackTarget S : O_C^(S) ⟶ C` over `z`, and to essential smallness of the Kan value
  of the canonical classifying presheaf `arrowClassPresheaf S : U(Cᵒᵖ) ⟶ spaces` at `z`.
- Any classifying object for `S` forces `arrowClassPresheaf S` to preserve all small limits and
  every slice `arrowClassSlice S z` to be essentially small.
- Conversely, if `arrowClassPresheaf S` is represented by a vertex `z` of `C` (homotopic to
  `printedCovariantYonedaRestriction (opObjEquiv.symm z)`), then `z` is a classifying object for
  `S`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

open PointwiseKanExtension

noncomputable section

/-! ### Section 1: Essential smallness of slices and equivalence cores -/

private theorem essentiallySmallQuasicategory_of_equivalence {A B : SSet.{v}}
    {f : A ⟶ B} (hf : categoricalEquivalences f)
    (h : IsEssentiallySmallQuasicategory.{u} A) : IsEssentiallySmallQuasicategory.{u} B := by
  obtain ⟨K, hK, hq, g, hg⟩ := h
  exact ⟨K, hK, hq, g ≫ f, categoricalEquivalences.comp_mem _ _ hg hf⟩

private theorem essentiallySmallSpace_of_homotopyInverse {A B : SSet.{v}}
    [A.KanComplex] [B.KanComplex] {f : A ⟶ B} (hf : HasSimplicialHomotopyInverse f)
    (h : IsEssentiallySmallSpace.{u} A) : IsEssentiallySmallSpace.{u} B := by
  obtain ⟨K, hK, hk, g, hg⟩ := h
  let : K.KanComplex := hk
  have hgeom : simplicialGeometricWeakEquivalences f :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf)
  exact ⟨K, hK, hk, g ≫ f, simplicialGeometricWeakEquivalences.comp_mem _ _ hg hgeom⟩

private theorem essentiallySmallSpace_of_geometricEquivalence {A B : SSet.{v}}
    {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f)
    (h : IsEssentiallySmallSpace.{u} A) : IsEssentiallySmallSpace.{u} B := by
  obtain ⟨K, hK, hk, g, hg⟩ := h
  exact ⟨K, hK, hk, g ≫ f, simplicialGeometricWeakEquivalences.comp_mem _ _ hg hf⟩

/-- A small quasicategory model gives a small model of its equivalence core. -/
theorem IsEssentiallySmallQuasicategory.essentiallySmall_equivalenceCore
    {C : SSet.{v}} [C.Quasicategory] (h : IsEssentiallySmallQuasicategory.{u} C) :
    IsEssentiallySmallSpace.{u} (equivalenceCore C : SSet.{v}) := by
  obtain ⟨D, hd, hD, f, hf⟩ := h
  let : D.Quasicategory := hD
  let : (equivalenceCore D : SSet.{v}).KanComplex := kanComplex_equivalenceCore D
  let : (equivalenceCore C : SSet.{v}).KanComplex := kanComplex_equivalenceCore C
  apply essentiallySmallSpace_of_homotopyInverse
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hf)
  refine ⟨_, ?_, inferInstance, 𝟙 _, simplicialGeometricWeakEquivalences.id_mem _⟩
  intro d
  let := hd d
  exact small_of_injective Subtype.val_injective

/-- Smallness of the equivalence core provides a small set of object representatives; combined
with local smallness, this yields an essentially small quasicategory. -/
theorem essentiallySmallQuasicategory_of_essentiallySmall_equivalenceCore
    {C : SSet.{v}} [C.Quasicategory]
    (hHom : IsLocallySmallQuasicategory.{u, v} C)
    (hCore : IsEssentiallySmallSpace.{u} (equivalenceCore C : SSet.{v})) :
    IsEssentiallySmallQuasicategory.{u} C := by
  obtain ⟨K, hK, hk, f, hf⟩ := hCore
  let : K.KanComplex := hk
  let : (equivalenceCore C : SSet.{v}).KanComplex := kanComplex_equivalenceCore C
  have hSurj : Function.Surjective (mapπ₀ f) :=
    ((isIso_iff_bijective (π₀Functor.map f)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components f hf)).2
  let p := f ≫ (equivalenceCore C).ι
  let V := Set.range (p.app (op ⦋0⦌))
  let P : ObjectProperty C.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ V
  have hs : Small.{u} V := by
    let := hK (op ⦋0⦌)
    exact small_range _
  have hSmall := (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hHom V hs
  apply essentiallySmallQuasicategory_of_equivalence (f := (fullSubcategory C P).ι) _ hSmall
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).2
  refine ⟨⟨fun z ↦ ?_⟩, fun x y ↦ ?_⟩
  · induction z using HomotopyCategory.rec with
    | mk z =>
      obtain ⟨k, hk⟩ := hSurj (π₀.mk (equivalenceCoreVertex z))
      obtain ⟨a, rfl⟩ := π₀.mk_surjective k
      let a' : (fullSubcategory C P : SSet.{v}) _⦋0⦌ :=
        ⟨p.app (op ⦋0⦌) a, (mem_fullSubcategory_obj_zero P _).2 ⟨a, rfl⟩⟩
      refine ⟨HomotopyCategory.mk a', ?_⟩
      change Nonempty (HomotopyCategory.mk (p.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk z)
      exact (nonempty_iso_homotopyCategory_iff_π₀_equivalenceCore _ _).2 hk
  · let := isIso_rightMappingSpaceMap_fullSubcategory_ι P x y
    exact hasSimplicialHomotopyInverse_of_isIso _

private theorem small_pointOvercategory {C : SSet.{v}} (hC : FunctorToTypes.Small.{u} C)
    (p : (Δ[0] : SSet.{v}) ⟶ C) : FunctorToTypes.Small.{u} (simplicialOvercategory p) := by
  intro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let := hC (op ⦋n + 1⦌)
    exact small_of_injective
      (f := fun s ↦ yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
        (simplicialOvercategoryHomEquiv p _ (yonedaEquiv.symm s)).val))
      (fun a b hab ↦ yonedaEquiv.symm.injective
        ((simplicialOvercategoryHomEquiv p _).injective
          (Subtype.ext ((cancel_epi (simplicialJoinStdIso n 0).inv).1
            (yonedaEquiv.injective hab)))))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local smallness passes to the join overcategory `C_{/z}`. -/
theorem essentiallySmall_rightMappingSpace_pointOvercategory {C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C) (z : C _⦋0⦌)
    (a b : (simplicialOvercategory (yonedaEquiv.symm z) : SSet.{v}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace a b) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := yonedaEquiv.symm z
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let q := simplicialOvercategoryProjection p
  let V : Set (C _⦋0⦌) := {q.app (op ⦋0⦌) a, q.app (op ⦋0⦌) b, z}
  let P : ObjectProperty C.HomotopyCategory := fun x ↦ HomotopyCategory.objEquiv x ∈ V
  let D := fullSubcategory C P
  let z' : D.toSSet _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero P _).2 (by change z ∈ V; simp [V])⟩
  let p' : (Δ[0] : SSet.{v}) ⟶ D := yonedaEquiv.symm z'
  have hp' : p' ≫ D.ι = p := by
    apply SSet.yonedaEquiv.injective
    simp only [yonedaEquiv_comp]
    rfl
  let e : simplicialOvercategory p' ≅ (overcategoryFullSubcategory P p : SSet.{v}) :=
    fullSubcategoryLinkIso P p' ≪≫
      eqToIso (congrArg (relativeLink D.ι) hp') ≪≫
      (overcategoryFullSubcategoryIso P p).symm
  let hFinite : Finite V := ((Set.finite_singleton z).insert _).insert _
  obtain ⟨M, hM, hMq, f, hf⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hC V inferInstance
  let : M.Quasicategory := hMq
  let : D.toSSet.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory P
  let : (simplicialOvercategory p').Quasicategory := quasicategory_simplicialOvercategory _
  let : (overcategoryFullSubcategory P p : SSet.{v}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g := (categoricalEquivalences_iff_exists_inverse g).2
    ⟨f, hgf, hfg⟩
  have hSmallM : IsEssentiallySmallQuasicategory.{u} (simplicialOvercategory (p' ≫ g)) :=
    ⟨_, small_pointOvercategory hM _, quasicategory_simplicialOvercategory _, 𝟙 _,
      categoricalEquivalences.id_mem _⟩
  let : (simplicialOvercategory (p' ≫ g)).Quasicategory := quasicategory_simplicialOvercategory _
  let g' := simplicialOvercategoryPostcomp p' g
  obtain ⟨r, hr, hr'⟩ := (categoricalEquivalences_iff_exists_inverse g').1
    (categoricalEquivalences_simplicialOvercategoryPostcomp p' g hg)
  have hSmallD := essentiallySmallQuasicategory_of_equivalence
    ((categoricalEquivalences_iff_exists_inverse r).2 ⟨g', hr', hr⟩) hSmallM
  have hSmall := essentiallySmallQuasicategory_of_equivalence
    (categoricalEquivalences.of_isIso e.hom) hSmallD
  let a' : (overcategoryFullSubcategory P p : SSet.{v}) _⦋0⦌ :=
    ⟨a, (mem_fullSubcategory_obj_zero _ _).2 (by change q.app (op ⦋0⦌) a ∈ V; simp [V])⟩
  let b' : (overcategoryFullSubcategory P p : SSet.{v}) _⦋0⦌ :=
    ⟨b, (mem_fullSubcategory_obj_zero _ _).2 (by change q.app (op ⦋0⦌) b ∈ V; simp [V])⟩
  let i := (overcategoryFullSubcategory P p).ι
  let : IsIso (rightMappingSpaceMap i a' b') :=
    isIso_bookRightMap_full (P.inverseImage (SSet.mapHomotopyCategory q)) a' b'
  exact essentiallySmallSpace_iso (asIso (rightMappingSpaceMap i a' b'))
    (essentiallySmall_rightMappingSpace hSmall a' b')

/-- The full subcategory of the overcategory `C_{/z}` spanned by the arrows belonging to `S`. -/
@[expose] def arrowClassSlice {C : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (z : C _⦋0⦌) :
    (simplicialOvercategory (yonedaEquiv.symm z)).Subcomplex :=
  fullSubcategory _ (fun a ↦ overcategoryPointEdge z (HomotopyCategory.objEquiv a) ∈ S)

/-- In a locally small quasicategory, the full subcategory `arrowClassSlice S z` is locally small. -/
theorem essentiallySmall_rightMappingSpace_arrowClassSlice {C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C)
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (z : C _⦋0⦌) :
    IsLocallySmallQuasicategory.{u, v} (arrowClassSlice S z : SSet.{v}) := by
  intro a b
  let : (simplicialOvercategory (yonedaEquiv.symm z)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let e := @asIso _ _ _ _ (rightMappingSpaceMap (arrowClassSlice S z).ι a b)
    (isIso_bookRightMap_full _ a b)
  exact essentiallySmallSpace_iso e.symm
    (essentiallySmall_rightMappingSpace_pointOvercategory hC z a.val b.val)

/-- Essential smallness of `arrowClassSlice S z` is equivalent to essential smallness of its
equivalence core. -/
theorem essentiallySmall_arrowClassSlice_iff_core {C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C)
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (z : C _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{v}) ↔
      IsEssentiallySmallSpace.{u}
        (equivalenceCore (arrowClassSlice S z : SSet.{v}) : SSet.{v}) := by
  let : (simplicialOvercategory (yonedaEquiv.symm z)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (arrowClassSlice S z : SSet.{v}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  exact ⟨IsEssentiallySmallQuasicategory.essentiallySmall_equivalenceCore,
    essentiallySmallQuasicategory_of_essentiallySmall_equivalenceCore
      (essentiallySmall_rightMappingSpace_arrowClassSlice hC S z)⟩

/-! ### Section 2: Strict fibers, fixed-target slices, and the canonical classifying presheaf -/

/-- The strict fiber of the Cartesian-edge subcomplex of a Cartesian fibration `p : E ⟶ B` is the
equivalence core of the strict fiber of `p`. -/
def cartesianEdgeFiberIsoCore {E B : SSet.{v}} [B.Quasicategory] {p : E ⟶ B}
    (hp : IsCartesianFibration p) (b : (Δ[0] : SSet.{v}) ⟶ B) :
    pullback ((cartesianEdgeSubcomplex p).ι ≫ p) b ≅
      (equivalenceCore (pullback p b) : SSet.{v}) := by
  let : InnerFibration p := hp.1
  let I := (cartesianEdgeSubcomplex p).ι
  let F := pullback p b
  let R := pullback (I ≫ p) b
  let j : R ⟶ F := pullback.lift (pullback.fst _ _ ≫ I) (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition)
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : R.KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 hp.isRightFibration_cartesianEdgeSubcomplex) b
  let e := equivalenceCoreLiftEquiv R F
  let inc := (equivalenceCore F).ι
  let q := inc ≫ pullback.fst p b
  have hRange : Subcomplex.range q ≤ cartesianEdgeSubcomplex p := by
    rintro ⟨d⟩ _ ⟨s, rfl⟩
    have hs := s.property
    intro a
    obtain ⟨J⟩ := hs (stdSimplex.objEquiv (yonedaEquiv a))
    rw [isCartesianEdge_iff_shared]
    apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct p
    refine ⟨(J.map (pullback.fst p b)).ofEq ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge]
    let θ := stdSimplex.objEquiv (yonedaEquiv a)
    have hθ : stdSimplex.map θ = a := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_map]
      exact Equiv.symm_apply_apply _ _
    have hq : yonedaEquiv.symm (q.app (op d) s) =
        yonedaEquiv.symm s.val ≫ pullback.fst p b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [hq, ← Category.assoc, SSet.yonedaEquiv_comp, ← hθ,
      yonedaEquiv_symm_naturality_left]
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
  let l := Subcomplex.lift q hRange
  have hl : l ≫ I = q := Subcomplex.lift_ι _ _
  let m : (equivalenceCore F : SSet.{v}) ⟶ R :=
    pullback.lift l (inc ≫ pullback.snd p b) (by
      rw [← Category.assoc, hl, Category.assoc, Category.assoc, pullback.condition])
  have hj : e.symm j ≫ inc = j := e.apply_symm_apply j
  have hjfst : j ≫ pullback.fst p b = pullback.fst (I ≫ p) b ≫ I :=
    pullback.lift_fst _ _ _
  have hmfst : m ≫ pullback.fst (I ≫ p) b = l :=
    pullback.lift_fst _ _ _
  have hm : m ≫ j = inc := by
    apply pullback.hom_ext
    · rw [Category.assoc, hjfst, ← Category.assoc, hmfst, hl]
    · simp only [j, m, Category.assoc, pullback.lift_snd]
  refine ⟨e.symm j, m, ?_, ?_⟩
  · let : Mono b := stdSimplex.isTerminalObj₀.mono_from b
    let : Mono I := inferInstanceAs (Mono (cartesianEdgeSubcomplex p).ι)
    have : Mono j := mono_of_mono_fac hjfst
    apply (cancel_mono j).1
    rw [Category.assoc, hm, hj, Category.id_comp]
  · apply (cancel_mono inc).1
    rw [Category.assoc, hj, hm, Category.id_comp]

/-- Characterization of a classifying object as a pointwise fiber equivalence from a point
overcategory onto `arrowClassPullbackTarget S`. -/
theorem isClassifyingObject_iff_sliceRepresentative {C : SSet.{v}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (z : C _⦋0⦌) :
    IsClassifyingObject S z ↔
      ∃ x : (arrowClassPullbackSubcategory S : SSet.{v}) _⦋0⦌,
        (arrowClassPullbackTarget S).app (op ⦋0⦌) x = z ∧
        RightFibrationPointwiseEquivalence
          (rightFibrationSliceRepresentative (arrowClassPullbackTarget S)
            ((isRightFibration_iff_rightFibrations _).1
              (isRightFibration_arrowClassPullbackTarget hS
                (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hC))) x) := by
  let p := arrowClassPullbackTarget S
  let hp := isRightFibration_arrowClassPullbackTarget hS
    (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hC)
  let : InnerFibration p := (innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ ((isRightFibration_iff_rightFibrations _).1 hp))
  let : (arrowClassPullbackSubcategory S : SSet.{v}).Quasicategory :=
    quasicategory_of_innerFibration p
  rw [isClassifyingObject_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦
    (SimplicialMap.isHFinal_iff_isFinal x).trans
      (isFinal_iff_rightFibrationPointwiseEquivalence_sliceRepresentative p
        ((isRightFibration_iff_rightFibrations _).1 hp) x)

/-- A classifying object forces all strict fibers of `arrowClassPullbackTarget S` to be
essentially small whenever `C` is locally small. -/
theorem IsClassifyingObject.essentiallySmall_arrowClassPullbackFiber
    {C : SSet.{v}} [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {z : C _⦋0⦌}
    (hz : IsClassifyingObject S z) (b : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (pullback (arrowClassPullbackTarget S)
      (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)) := by
  obtain ⟨x, hx, he⟩ := (isClassifyingObject_iff_sliceRepresentative hS hp z).1 hz
  let p := arrowClassPullbackTarget S
  have hq := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_arrowClassPullbackTarget hS
      (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp))
  let R := rightFibrationBaseSliceToKan p x b
  let T := rightFibrationFiberToKan p hq b
  let : (pullback (rightFibrationBaseSlice p x).hom (SSet.const b)).KanComplex := R.isKan
  let : (pullback p (SSet.const b)).KanComplex := T.isKan
  refine essentiallySmallSpace_of_homotopyInverse (he (SSet.const b)) ?_
  have hR : R.obj ≅ LeanFormalizations.Quasicategories.rightMappingSpace b z := by
    change pullback (leftJoinExtensionsProjection ((SSet.const x : (Δ[0] : SSet.{v}) ⟶ _) ≫ p))
      (SSet.const b) ≅ _
    rw [SSet.const_comp, hx]
    exact Iso.refl _
  exact essentiallySmallSpace_iso ((rightMappingSpaceIso b z) ≪≫ hR.symm) (hC b z)

/-- The full subcategory on `S` inside the strict fixed-target slice model. -/
abbrev arrowClassFixedTargetSlice {C : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ C))
    (b : (Δ[0] : SSet.{v}) ⟶ C) : (fixedTargetArrowFiber b).Subcomplex :=
  (arrowClassFullSubcategory S).preimage (pullback.fst (arrowEndpoint C 1) b)

theorem arrowClassFixedTargetSlice_eq_fullSubcategory
    {C : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (b : (Δ[0] : SSet.{v}) ⟶ C) :
    arrowClassFixedTargetSlice S b = fullSubcategory _ (fun x ↦
      arrowVertexEquiv C ((pullback.fst (arrowEndpoint C 1) b).app (op ⦋0⦌)
        (HomotopyCategory.objEquiv x)) ∈ S) := by
  ext d x
  change (pullback.fst (arrowEndpoint C 1) b).app d x ∈ (arrowClassFullSubcategory S).obj d ↔ _
  simp only [arrowClassFullSubcategory, mem_fullSubcategory_obj]
  refine forall_congr' fun v ↦ ?_
  change arrowVertexEquiv C (((ihom (Δ[1] : SSet.{v})).obj C).map v.op
      ((pullback.fst (arrowEndpoint C 1) b).app d x)) ∈ S ↔
    arrowVertexEquiv C ((pullback.fst (arrowEndpoint C 1) b).app (op ⦋0⦌)
      ((fixedTargetArrowFiber b).map v.op x)) ∈ S
  rw [NatTrans.naturality_apply]

/-- Restricting `arrowClassTarget S` to a point yields `arrowClassFixedTargetSlice S b`. -/
def arrowClassTargetFiberIsoFullSlice {C : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ C))
    (b : (Δ[0] : SSet.{v}) ⟶ C) :
    pullback (arrowClassTarget S) b ≅ (arrowClassFixedTargetSlice S b : SSet.{v}) := by
  let I := (arrowClassFullSubcategory S).ι
  let p := arrowEndpoint C 1
  let j : pullback (arrowClassTarget S) b ⟶ pullback p b :=
    pullback.lift (pullback.fst _ _ ≫ I) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have hj : j ≫ pullback.fst p b = pullback.fst (arrowClassTarget S) b ≫ I :=
    pullback.lift_fst _ _ _
  have hj' : j ≫ pullback.snd p b = pullback.snd (arrowClassTarget S) b :=
    pullback.lift_snd _ _ _
  have hFull : IsPullback (pullback.fst (arrowClassTarget S) b) (j ≫ pullback.snd p b)
      (I ≫ p) b := by
    rw [hj']
    exact IsPullback.of_hasPullback (arrowClassTarget S) b
  have h := IsPullback.of_bot hFull hj.symm (IsPullback.of_hasPullback p b)
  exact h.flip.isoPullback ≪≫
    ((arrowClassFullSubcategory S).preimageIsoPullback (pullback.fst p b)).symm

/-- The strict fiber of `arrowClassPullbackTarget S : O_C^(S) ⟶ C` over `b` is the equivalence
core of `arrowClassFixedTargetSlice S b`. -/
def arrowClassPullbackFiberIsoCore {C : SSet.{v}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (b : (Δ[0] : SSet.{v}) ⟶ C) :
    pullback (arrowClassPullbackTarget S) b ≅
      (equivalenceCore (arrowClassFixedTargetSlice S b : SSet.{v}) : SSet.{v}) :=
  cartesianEdgeFiberIsoCore
    (isCartesianFibration_arrowClassTarget hS (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp)) b ≪≫
      equivalenceCoreFunctor.mapIso (arrowClassTargetFiberIsoFullSlice S b)

/-- The canonical spaces-valued classifying presheaf `s : U(Cᵒᵖ) ⟶ spaces.{v}` of the right
fibration `O_C^(S) ⟶ C` (HTT Proposition 6.1.6.3). -/
def arrowClassPresheaf {C : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) :
    (SSet.uliftFunctor.{v + 1, v}).obj C.op ⟶ spaces.{v} :=
  smallLeftFibrationDiagram (SSet.opFunctor.map (arrowClassPullbackTarget S))

/-- `arrowClassPresheaf S` classifies the opposite of `arrowClassPullbackTarget S` via the
pointed-spaces pullback. -/
theorem arrowClassPresheaf_classifies {C : SSet.{v}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) :
    LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{v + 1, v}).map (SSet.opFunctor.map (arrowClassPullbackTarget S))))
      (Over.mk (pullback.snd pointedSpacesProjection (arrowClassPresheaf S))) :=
  smallLeftFibration_classification _
    ((rightFibrations_iff_op_leftFibrations _).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_arrowClassPullbackTarget hS (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp))))

private theorem locallySmall_of_categoricalEquivalence {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : categoricalEquivalences f)
    (hA : IsLocallySmallQuasicategory.{u, v} A) :
    IsLocallySmallQuasicategory.{u, v} B := by
  intro x y
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  obtain ⟨r, hr, hr'⟩ := (rightMappingInverse_iff_shared g x y).2
    (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse g).1 hg).2 x y)
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact essentiallySmallSpace_of_homotopyInverse ⟨rightMappingSpaceMap g x y, hr', hr⟩ (hA _ _)

/-- The strict fixed-target slice model is locally small whenever `C` is locally small. -/
theorem essentiallySmall_rightMappingSpace_fixedTargetSlice {C : SSet.{v}} [C.Quasicategory]
    (hC : IsLocallySmallQuasicategory.{u, v} C) (b : C _⦋0⦌) :
    IsLocallySmallQuasicategory.{u, v} (fixedTargetArrowFiber (yonedaEquiv.symm b)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := yonedaEquiv.symm b
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) p) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 inferInstance))
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (fixedTargetArrowFiber p).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  exact locallySmall_of_categoricalEquivalence (categoricalEquivalences_overcategoryToFixedTargetArrowFiber p)
    (essentiallySmall_rightMappingSpace_pointOvercategory hC b)

/-- Essential smallness of `arrowClassFixedTargetSlice S (const b)` is equivalent to essential
smallness of the strict fiber of `arrowClassPullbackTarget S` over `b`. -/
theorem essentiallySmall_arrowClassFixedTargetSlice_iff_pullbackFiber
    {C : SSet.{v}} [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (b : C _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u}
        (arrowClassFixedTargetSlice S (SSet.const b) : SSet.{v}) ↔
      IsEssentiallySmallSpace.{u} (pullback (arrowClassPullbackTarget S)
        (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const b
  let D := arrowClassFixedTargetSlice S p
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) p) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 (arrowTarget_innerFibration (X := C))))
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (fixedTargetArrowFiber p).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let e := arrowClassPullbackFiberIsoCore hS hp p
  have hFull : D = fullSubcategory _ (fun x ↦ arrowVertexEquiv C
      ((pullback.fst (arrowEndpoint C 1) p).app (op ⦋0⦌) (HomotopyCategory.objEquiv x)) ∈ S) :=
    arrowClassFixedTargetSlice_eq_fullSubcategory S p
  have hD : D.toSSet.Quasicategory := by
    rw [hFull]
    exact PointwiseKanExtension.quasicategory_fullSubcategory _
  let : D.toSSet.Quasicategory := hD
  have hHom : IsLocallySmallQuasicategory.{u, v} D.toSSet := by
    rw [hFull]
    intro x y
    let e' := @asIso _ _ _ _ (rightMappingSpaceMap _ x y) (isIso_bookRightMap_full _ x y)
    have hsmall := essentiallySmall_rightMappingSpace_fixedTargetSlice hC b
    rw [yonedaEquiv_symm_zero] at hsmall
    exact essentiallySmallSpace_iso e'.symm (hsmall x.val y.val)
  exact ⟨fun h ↦ essentiallySmallSpace_iso e.symm h.essentiallySmall_equivalenceCore,
    fun h ↦ essentiallySmallQuasicategory_of_essentiallySmall_equivalenceCore hHom
      (essentiallySmallSpace_iso e h)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The join-to-fixed-target comparison preserves the underlying arrow of each vertex. -/
theorem arrowVertexEquiv_fixedTargetSliceComparison {C : SSet.{v}} (z : C _⦋0⦌)
    (a : (simplicialOvercategory (yonedaEquiv.symm z) : SSet.{v}) _⦋0⦌) :
    arrowVertexEquiv C
      ((overcategoryToFixedTargetArrowFiber (yonedaEquiv.symm z) ≫
        pullback.fst (arrowEndpoint C 1) (yonedaEquiv.symm z)).app (op ⦋0⦌) a) =
      overcategoryPointEdge z a := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := yonedaEquiv.symm z
  let T := (Δ[0] : SSet.{v})
  let a' : T ⟶ simplicialOvercategory p := yonedaEquiv.symm a
  let g := a' ≫ fatOvercategoryComparison p
  let k := CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{v}))
    (stdSimplex.isTerminalObj₀.from Δ[1])
  let l := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd (Δ[1] : SSet.{v}) T)
      (stdSimplex.isTerminalObj₀.from _))
    (CartesianMonoidalCategory.fst (Δ[1] : SSet.{v}) T)
  have hl : (k ≫ l) ≫ fatJoinCylinderComparison T T =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom).1
    have h := fatJoinCylinderComparison_comp_projection T T
    have hi : stdSimplex.isTerminalObj₀.from T = 𝟙 T := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hi, show Prod.mkHom (𝟙 T) (𝟙 T) = 𝟙 (T, T) from rfl, CategoryTheory.Functor.map_id] at h
    rw [Category.id_comp] at h
    rw [Category.assoc, h, Iso.inv_hom_id]
    rw [Category.assoc]
    dsimp only [k, l]
    rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
  have hFat := fatOvercategoryFixedTargetIso_hom_fst p g
  change arrowVertexEquiv C ((overcategoryToFixedTargetArrowFiber p ≫
    pullback.fst (arrowEndpoint C 1) p).app (op ⦋0⦌) a) = _
  rw [← show yonedaEquiv a' = a from Equiv.apply_symm_apply _ _,
    ← SSet.yonedaEquiv_comp]
  dsimp only [overcategoryToFixedTargetArrowFiber]
  rw [← Category.assoc]
  change arrowVertexEquiv C (yonedaEquiv ((g ≫ (fatOvercategoryFixedTargetIso p).hom) ≫
    pullback.fst (arrowEndpoint C 1) p)) = _
  rw [Category.assoc, ← curry_uncurry (g ≫ _), arrowVertexEquiv_yonedaEquiv_curry, hFat]
  change k ≫ (l ≫ fatJoinCylinder T T ≫ (fatOvercategoryHomEquiv p T g).val) = _
  rw [show g = a' ≫ fatOvercategoryComparison p from rfl, fatOvercategoryHomEquiv_comparison]
  rw [← Category.assoc (fatJoinCylinder T T), fatJoinCylinder_comparison,
    ← Category.assoc l, ← Category.assoc k, ← Category.assoc k l, hl]
  dsimp only [overcategoryPointEdge]
  rw [simplicialOvercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The join-to-fixed-target comparison is surjective on vertices. -/
theorem overcategoryToFixedTargetArrowFiber_surjective_vertices
    {C : SSet.{v}} (z : C _⦋0⦌) :
    Function.Surjective ((overcategoryToFixedTargetArrowFiber (yonedaEquiv.symm z)).app (op ⦋0⦌)) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := yonedaEquiv.symm z
  let π := pullback.fst (arrowEndpoint C 1) p
  intro x
  let f := arrowVertexEquiv C (π.app (op ⦋0⦌) x)
  have hp : stdSimplex.δ (0 : Fin 2) ≫ f = p := by
    rw [← edgeEndpointPoint_one]
    let a := yonedaEquiv.symm x
    have h := arrowEndpoint_of_point (a ≫ π) 1
    have ha : yonedaEquiv (a ≫ π) = π.app (op ⦋0⦌) x := by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [ha, Category.assoc, pullback.condition] at h
    exact h.symm.trans (by
      rw [← Category.assoc]
      rw [show a ≫ pullback.snd (arrowEndpoint C 1) p = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp])
  let y := (overcategoryPointEdgeEquiv z).symm ⟨f, hp⟩
  let : Mono p := stdSimplex.isTerminalObj₀.mono_from p
  let : Mono π := inferInstanceAs (Mono (pullback.fst (arrowEndpoint C 1) p))
  refine ⟨y, ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app π).1 inferInstance _) ?_)⟩
  apply (arrowVertexEquiv C).injective
  change arrowVertexEquiv C ((overcategoryToFixedTargetArrowFiber p ≫ π).app (op ⦋0⦌) y) = f
  rw [arrowVertexEquiv_fixedTargetSliceComparison, ← overcategoryPointEdgeEquiv_apply_val,
    Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- Restricting `overcategoryToFixedTargetArrowFiber` yields a categorical equivalence between
the join model `arrowClassSlice S z` and the strict fixed-target model
`arrowClassFixedTargetSlice S (yonedaEquiv.symm z)`. -/
theorem exists_categoricalEquivalence_arrowClassSlice_fixedTarget
    {C : SSet.{v}} [C.Quasicategory] (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (z : C _⦋0⦌) :
    ∃ f : (arrowClassSlice S z : SSet.{v}) ⟶ arrowClassFixedTargetSlice S (yonedaEquiv.symm z),
      f ≫ (arrowClassFixedTargetSlice S (yonedaEquiv.symm z)).ι =
        (arrowClassSlice S z).ι ≫ overcategoryToFixedTargetArrowFiber (yonedaEquiv.symm z) ∧
      categoricalEquivalences f := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := yonedaEquiv.symm z
  let A := arrowClassSlice S z
  let j := overcategoryToFixedTargetArrowFiber p
  let π := pullback.fst (arrowEndpoint C 1) p
  let B := arrowClassFixedTargetSlice S p
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : A.toSSet.Quasicategory := PointwiseKanExtension.quasicategory_fullSubcategory _
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) p) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 (arrowTarget_innerFibration (X := C))))
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (fixedTargetArrowFiber p).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have heq : fullVertexImage (A.ι ≫ j) = B := by
    change fullVertexImage (A.ι ≫ j) = arrowClassFixedTargetSlice S p
    rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
    apply congrArg (fullSubcategory (fixedTargetArrowFiber p))
    funext x
    apply propext
    let y := HomotopyCategory.objEquiv x
    change y ∈ Set.range ((A.ι ≫ j).app (op ⦋0⦌)) ↔ arrowVertexEquiv C (π.app (op ⦋0⦌) y) ∈ S
    constructor
    · rintro ⟨a, ha⟩
      rw [← ha, show (A.ι ≫ j).app (op ⦋0⦌) a = j.app (op ⦋0⦌) a.val from rfl]
      change arrowVertexEquiv C ((j ≫ π).app (op ⦋0⦌) a.val) ∈ S
      rw [arrowVertexEquiv_fixedTargetSliceComparison]
      exact (mem_fullSubcategory_obj_zero _ _).1 a.property
    · intro hy
      obtain ⟨a, ha⟩ := overcategoryToFixedTargetArrowFiber_surjective_vertices z y
      have ha' : overcategoryPointEdge z a ∈ S := by
        rw [← arrowVertexEquiv_fixedTargetSliceComparison]
        change arrowVertexEquiv C (π.app (op ⦋0⦌) (j.app (op ⦋0⦌) a)) ∈ S
        rwa [ha]
      exact ⟨⟨a, (mem_fullSubcategory_obj_zero _ _).2 ha'⟩, ha⟩
  let j' := toFullVertexImage (A.ι ≫ j)
  have hjFF : SimplicialMap.IsFullyFaithful j :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).2
      ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse j).1
        (categoricalEquivalences_overcategoryToFixedTargetArrowFiber p)).2
  have hj' : categoricalEquivalences j' :=
    ((isCategoricalEquivalence_toFullVertexImage_iff _).2
      (SimplicialMap.IsFullyFaithful.comp (isFullyFaithful_fullSubcategory_ι _) hjFF)).categoricalEquivalences
  refine ⟨j' ≫ (Subcomplex.eqToIso heq).hom, ?_, categoricalEquivalences.comp_mem _ _ hj'
    (categoricalEquivalences.of_isIso _)⟩
  rw [Category.assoc]
  exact toFullVertexImage_ι _

/-- Essential smallness of `arrowClassSlice S z` is equivalent to essential smallness of the strict
fiber of `arrowClassPullbackTarget S` over `z`. -/
theorem essentiallySmall_arrowClassSlice_iff_pullbackFiber
    {C : SSet.{v}} [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (z : C _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{v}) ↔
      IsEssentiallySmallSpace.{u} (pullback (arrowClassPullbackTarget S)
        (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) := by
  obtain ⟨f, _, hf⟩ := exists_categoricalEquivalence_arrowClassSlice_fixedTarget S z
  have h := essentiallySmall_arrowClassFixedTargetSlice_iff_pullbackFiber hC hS hp z
  rw [← h, ← yonedaEquiv_symm_zero (x := z)]
  let p : (Δ[0] : SSet.{v}) ⟶ C := yonedaEquiv.symm z
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (arrowClassSlice S z : SSet.{v}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) p) := (innerFibration_iff _).2
    (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff _).1 (arrowTarget_innerFibration (X := C))))
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (fixedTargetArrowFiber p).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  let : (arrowClassFixedTargetSlice S p : SSet.{v}).Quasicategory := by
    rw [arrowClassFixedTargetSlice_eq_fullSubcategory]
    exact PointwiseKanExtension.quasicategory_fullSubcategory _
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨essentiallySmallQuasicategory_of_equivalence hf,
    essentiallySmallQuasicategory_of_equivalence
      ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩)⟩

/-- A classifying object forces essential smallness of `arrowClassSlice S b` for every `b : C₀`. -/
theorem IsClassifyingObject.essentiallySmall_arrowClassSlice
    {C : SSet.{v}} [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {z : C _⦋0⦌}
    (hz : IsClassifyingObject S z) (b : C _⦋0⦌) :
    IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S b : SSet.{v}) :=
  (essentiallySmall_arrowClassSlice_iff_pullbackFiber hC hS hp b).2
    (hz.essentiallySmall_arrowClassPullbackFiber hC hS hp b)

/-! ### Section 3: Comparison between values of `arrowClassPresheaf` and slice fibers -/

set_option backward.isDefEq.respectTransparency false in
/-- The opposite of the strict fiber of `arrowClassPullbackTarget S` over `b` is geometrically
weakly equivalent to the Kan value of `arrowClassPresheaf S` at `b`. -/
theorem exists_geometricEquivalence_arrowClassFiber_value
    {C : SSet.{v}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) (hp : IsCartesianFibration (arrowEndpoint C 1))
    (b : C _⦋0⦌) :
    ∃ f : (pullback (arrowClassPullbackTarget S) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)).op ⟶
        (spaces.vertexEquiv ((arrowClassPresheaf S).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm b)))).obj,
      simplicialGeometricWeakEquivalences f := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let O := SSet.opFunctor.{v}
  let p := arrowClassPullbackTarget S
  let p' := O.map p
  let b' : (Δ[0] : SSet.{v}) ⟶ C := SSet.const b
  let a : (Δ[0] : SSet.{v + 1}) ⟶ L.obj C.op := SSet.const (ULift.up (SSet.opObjEquiv.symm b))
  let V := arrowClassPresheaf S
  let t := pullback.snd pointedSpacesProjection V
  let y := V.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm b))
  let Y := spaces.vertexEquiv y
  let k : (Δ[0] : SSet.{v + 1}) ≅ (O ⋙ L).obj (Δ[0] : SSet.{v}) :=
    (uliftStdIso.{v, v + 1} ⦋0⦌).symm ≪≫ L.mapIso (stdSimplex.opIso.{v} ⦋0⦌).symm
  let : O.IsEquivalence := opEquivalence.isEquivalence_functor
  let : PreservesLimitsOfShape WalkingCospan L := by unfold L SSet.uliftFunctor; infer_instance
  have hconst : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ O.map b' =
      SSet.const (SSet.opObjEquiv.symm b) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  have hLift : L.map (SSet.const (X := (Δ[0] : SSet.{v})) (SSet.opObjEquiv.symm b)) =
      (SSet.const (X := L.obj (Δ[0] : SSet.{v})) (ULift.up (SSet.opObjEquiv.symm b))) := by
    ext d s
    rfl
  have ha : k.hom ≫ (O ⋙ L).map b' = a := by
    change (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ L.map (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ L.map (O.map b') = a
    rw [← Functor.map_comp, hconst, hLift, SSet.comp_const]
  have hpb : IsPullback ((O ⋙ L).map (pullback.fst p b'))
      ((O ⋙ L).map (pullback.snd p b') ≫ k.inv) (L.map p') a := by
    refine ((IsPullback.of_hasPullback p b').map (O ⋙ L)).of_iso
      (Iso.refl _) (Iso.refl _) k.symm (Iso.refl _)
      (Category.id_comp _).symm (Category.id_comp _).symm (Category.comp_id _) ?_
    change (O ⋙ L).map b' ≫ 𝟙 _ = k.inv ≫ a
    rw [← ha, Iso.inv_hom_id_assoc, Category.comp_id]
  have hqr := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_arrowClassPullbackTarget hS (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp))
  have hl := (rightFibrations_iff_op_leftFibrations _).1 hqr
  have hlL := (rightFibrations_iff_op_leftFibrations _).1 (rightFibrations_ulift hqr)
  have hleft : leftFibrations (L.map p') := hlL
  have hright : leftFibrations t := leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    leftFibrations_pointedSpacesProjection
  let g := ((Over.pullback a).map (smallLeftFibrationComparison p')).left
  have hg : simplicialGeometricWeakEquivalences g :=
    (covariantHEquivalences_iff_geometric_vertexFibres _ hleft hright).1
      (smallLeftFibrationComparison_covariantHEquivalence p' hl) a
  have hay : a ≫ V = SSet.const y := SSet.const_comp _ _
  let e : pullback t a ≅ pointedSpaceFiber (spaces.ofKan Y) :=
    pullbackLeftPullbackSndIso pointedSpacesProjection V a ≪≫
      pullbackSymmetry pointedSpacesProjection (a ≫ V) ≪≫
      eqToIso (congrArg (fun f : (Δ[0] : SSet.{v + 1}) ⟶ spaces.{v} ↦
        pullback f pointedSpacesProjection) hay) ≪≫
      eqToIso (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv y).symm)
  obtain ⟨s, hs, hs'⟩ := liftedSpaceToPointedFiber_inverse Y
  let A := (pullback p b').op
  let m : L.obj A ⟶ L.obj Y.obj := hpb.isoPullback.hom ≫ g ≫ e.hom ≫ s
  have hsG : simplicialGeometricWeakEquivalences s :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨liftedSpaceToPointedFiber Y, hs', hs⟩
  have hm : simplicialGeometricWeakEquivalences m :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _) (simplicialGeometricWeakEquivalences.comp_mem _ _ hg
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences.of_isIso _) hsG))
  let ff := fullyFaithfulSSetULift.{v, v + 1}
  refine ⟨ff.preimage m, (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).1 ?_⟩
  rwa [ff.map_preimage]

/-- For each object `b`, the Kan value of `arrowClassPresheaf S` at `b` is essentially `u`-small
if and only if the strict fiber of `arrowClassPullbackTarget S` over `b` is essentially `u`-small. -/
theorem essentiallySmall_arrowClassPresheaf_value_iff_fiber
    {C : SSet.{v}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) (hp : IsCartesianFibration (arrowEndpoint C 1))
    (b : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv ((arrowClassPresheaf S).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm b)))).obj ↔
      IsEssentiallySmallSpace.{u}
        (pullback (arrowClassPullbackTarget S) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)) := by
  obtain ⟨f, hf⟩ := exists_geometricEquivalence_arrowClassFiber_value hS hp b
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let : (pullback (arrowClassPullbackTarget S) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_arrowClassPullbackTarget hS
          (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp))) _
  let : (pullback (arrowClassPullbackTarget S) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)).op.KanComplex :=
    kanComplex_op
  let : (spaces.vertexEquiv ((arrowClassPresheaf S).app (op ⦋0⦌)
      (ULift.up (SSet.opObjEquiv.symm b)))).obj.KanComplex :=
    (spaces.vertexEquiv _).property
  constructor
  · intro h
    obtain ⟨g, hg⟩ :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
    have hOp : IsEssentiallySmallSpace.{u}
        (pullback (arrowClassPullbackTarget S) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ C)).op :=
      essentiallySmallSpace_of_homotopyInverse ⟨f, hg.2, hg.1⟩ h
    obtain ⟨K, hK, hk, m, hm⟩ := hOp
    let : K.KanComplex := hk
    refine ⟨K.op, fun d ↦ hK d, kanComplex_op,
      SSet.opFunctor.map m ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom, ?_⟩
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hm)
      (simplicialGeometricWeakEquivalences.of_isIso _)
  · intro h
    obtain ⟨K, hK, hk, g, hg⟩ := h
    let : K.KanComplex := hk
    refine ⟨K.op, fun d ↦ hK d, kanComplex_op, SSet.opFunctor.map g ≫ f, ?_⟩
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hg) hf

/-- Final observation of HTT Proposition 6.1.6.3: for each object `b` of a locally small
quasicategory `C`, the space `s(b)` is essentially small if and only if the full subcategory
`arrowClassSlice S b` of `C_{/b}` spanned by `S` is essentially small. -/
theorem essentiallySmall_arrowClassPresheaf_value_iff_slice
    {C : SSet.{v}} [C.Quasicategory] (hC : IsLocallySmallQuasicategory.{u, v} C)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ C)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (b : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv ((arrowClassPresheaf S).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm b)))).obj ↔
      IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S b : SSet.{v}) :=
  (essentiallySmall_arrowClassPresheaf_value_iff_fiber hS hp b).trans
    (essentiallySmall_arrowClassSlice_iff_pullbackFiber hC hS hp b).symm

/-! ### Section 4: Limit preservation and representability of `arrowClassPresheaf` -/

/-- `arrowClassPresheaf S` is represented by `z : C₀` when it is homotopic to the printed
covariant Yoneda restriction at `opObjEquiv.symm z`. -/
@[expose] def ArrowClassPresheafRepresentedBy {C : SSet.{v}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) (z : C _⦋0⦌) : Prop :=
  AreHomotopic (arrowClassPresheaf S)
    (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm z : C.op _⦋0⦌))

/-- The covariant Yoneda restriction at `x : C₀` classifies the point undercategory projection
over `U(C)`. -/
theorem printedCovariantYonedaRestriction_classifiedBy_undercategory
    {C : SSet.{v}} [C.Quasicategory] (x : C _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up x) : (Δ[0] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj C)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction x))) := by
  let B := (SSet.uliftFunctor.{v + 1, v}).obj C
  let a : B _⦋0⦌ := ULift.up x
  let P := Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
  let i := realizationSingularCovariantPresentation C
  let : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let D := coherentYonedaLift (realizationSingularCategory C.op)
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v + 1} D) _ _
      (fun a b ↦ (kanComplex_ulift_iff _).2 (realizationSingularCategory_kan C.op a.down b.down))
  let : (simplicialNerveFunctor.obj D).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  have h := pointUnderComparison_pullback_zigzag i a (𝟙 B) (fun z ↦
    geometric_rightMap_of_categorical i
      (realizationSingularCovariantPresentation_isCategoricalEquivalence C).categoricalEquivalences a z)
  have h' := castZigzagPullbackTarget (Category.id_comp i) ((Over.pullback (𝟙 B)).obj P)
    (Over.mk (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (i.app (op ⦋0⦌) a)))) h
  have hp := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := B)).app P).symm
      (leftFibration_pullback hp (𝟙 B)))
    (Relation.EqvGen.trans _ _ _ h'
      (Relation.EqvGen.symm _ _ (printedCovariantYonedaRestriction_zigzag x
        (AreHomotopic.refl _))))

/-- Two spaces-valued functors classifying covariant-equivalent left fibrations preserve the exact
same limit diagrams. -/
theorem isLimitDiagram_iff_of_pointedPullbackZigzag {B K : SSet.{v + 1}}
    {f g : B ⟶ spaces.{v}} (q : simplicialLeftCone K ⟶ B)
    (h : LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd pointedSpacesProjection g))) :
    IsLimitDiagram (q ≫ f) ↔ IsLimitDiagram (q ≫ g) := by
  let i := simplicialLeftConeDiagram.app K
  have test (a : B ⟶ spaces.{v}) :
      IsLimitDiagram (q ≫ a) ↔ HasSimplicialHomotopyInverse
        (sectionSpaceRestriction i (pullback.snd pointedSpacesProjection a) q) := by
    have hp := leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection a)
      leftFibrations_pointedSpacesProjection
    let e := (Over.pullbackComp q a).app (Over.mk pointedSpacesProjection)
    exact (isLimitDiagram_iff_classifiedSectionRestriction (q ≫ a) _
      (LeftFibrationCovariantZigzag.of_iso e.symm (leftFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))).trans
      (sectionRestriction_iff_baseChange hp q i).symm
  exact (test f).trans ((h.sectionRestriction_iff q i).trans (test g).symm)

/-- Small-limit preservation depends only on the `LeftFibrationCovariantZigzag` equivalence class
of the classified left fibration. -/
theorem preservesSmallLimits_iff_of_pointedPullbackZigzag {B : SSet.{v + 1}}
    {f g : B ⟶ spaces.{v}}
    (h : LeftFibrationCovariantZigzag (Over.mk (pullback.snd pointedSpacesProjection f))
      (Over.mk (pullback.snd pointedSpacesProjection g))) :
    PreservesSmallLimits.{u, v + 1} f ↔ PreservesSmallLimits.{u, v + 1} g := by
  constructor
  · intro hf K _ q hq
    exact (isLimitDiagram_iff_of_pointedPullbackZigzag q h).1 (hf q hq)
  · intro hg K _ q hq
    exact (isLimitDiagram_iff_of_pointedPullbackZigzag q h).2 (hg q hq)

private theorem oppositePointTarget {C : SSet.{v}} (z : C _⦋0⦌) :
    (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const z) =
      (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{v}) ⟶ C.op) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]

private def undercategoryIsoOfIso {K K' C : SSet.{v}}
    (e : K' ≅ K) (p : K ⟶ C) :
    simplicialUndercategory p ≅ simplicialUndercategory (e.hom ≫ p) where
  hom := simplicialUndercategoryChange (r := e.hom ≫ p) p e.hom (𝟙 C) (by rw [Category.comp_id])
  inv := simplicialUndercategoryChange (r := p) (e.hom ≫ p) e.inv (𝟙 C) (by
    rw [Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  hom_inv_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv p T.unop).injective; apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      show (e.inv ×ₘ 𝟙 T.unop) ≫ (e.hom ×ₘ 𝟙 T.unop) = 𝟙 (K, T.unop) by
        ext <;> simp, CategoryTheory.Functor.map_id, Category.id_comp]
  inv_hom_id := by
    apply Yoneda.fullyFaithful.map_injective; ext T x
    change (x ≫ _) ≫ _ = x
    apply (simplicialUndercategoryHomEquiv (e.hom ≫ p) T.unop).injective; apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
      Category.comp_id, Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      show (e.hom ×ₘ 𝟙 T.unop) ≫ (e.inv ×ₘ 𝟙 T.unop) = 𝟙 (K', T.unop) by
        ext <;> simp, CategoryTheory.Functor.map_id, Category.id_comp]

private theorem undercategoryIsoOfIso_projection {K K' C : SSet.{v}}
    (e : K' ≅ K) (p : K ⟶ C) :
    (undercategoryIsoOfIso e p).hom ≫ simplicialUndercategoryProjection (e.hom ≫ p) =
      simplicialUndercategoryProjection p :=
  (simplicialUndercategoryChange_projection (r := e.hom ≫ p) p e.hom (𝟙 C)
    (by rw [Category.comp_id])).trans (Category.comp_id _)

private def oppositeRightPointSliceIso {C : SSet.{v}} (z : C _⦋0⦌) :
    (leftJoinExtensions (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialUndercategory (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{v}) ⟶ C.op) :=
  leftJoinExtensionsOpIso (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C) ≪≫
    (simplicialUndercategoryIsoShared _).symm ≪≫
    undercategoryIsoOfIso (stdSimplex.opIso.{v} ⦋0⦌).symm _ ≪≫
    eqToIso (congrArg simplicialUndercategory (oppositePointTarget z))

private theorem oppositeRightPointSliceIso_projection {C : SSet.{v}} (z : C _⦋0⦌) :
    (oppositeRightPointSliceIso z).hom ≫
      simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm z) : (Δ[0] : SSet.{v}) ⟶ C.op) =
    SSet.opFunctor.map (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)) := by
  have transport {D T : SSet.{v}} {p q : T ⟶ D} (h : p = q) :
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection q =
        simplicialUndercategoryProjection p := by subst q; simp
  let t := SSet.opFunctor.map (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C)
  let e := (stdSimplex.opIso.{v} ⦋0⦌).symm
  have hReindex : (undercategoryIsoOfIso e t).hom ≫
      simplicialUndercategoryProjection ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ t) =
      simplicialUndercategoryProjection t := undercategoryIsoOfIso_projection e t
  simp only [oppositeRightPointSliceIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [transport (oppositePointTarget z), hReindex, ← simplicialUndercategoryIsoShared_projection,
    Iso.inv_hom_id_assoc, leftJoinExtensionsOpIso_projection]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedJoinProjectionAtPoint {J C : SSet.{v}} (p : J ⟶ C) :
    (uliftJoinExtensionsIso.{v, v + 1} p).hom ≫ joinExtensionsProjection ((SSet.uliftFunctor.{v + 1, v}).map p) =
      (SSet.uliftFunctor.{v + 1, v}).map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{v, v + 1} J d.unop
  let T := SSet.stdSimplex.{v}.obj d.unop
  let δ := uliftStdIso.{v, v + 1} d.unop
  have h : (SSet.uliftFunctor.{v + 1, v}).map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) ≫ e.hom =
      δ.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinInr
        ((SSet.uliftFunctor.{v + 1, v}).obj J) (SSet.stdSimplex.obj d.unop) := by
    change (SSet.uliftFunctor.{v + 1, v}).map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) ≫
      ((uliftJoinIso.{v, v + 1} J T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{v, v + 1} J T)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 _) δ.hom)
  change SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    e.inv ≫ (SSet.uliftFunctor.{v + 1, v}).map s.down.right) = _
  have h' : LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫ e.inv =
      δ.inv ≫ (SSet.uliftFunctor.{v + 1, v}).map (LeanFormalizations.Quasicategories.simplicialJoinInr J T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h', Category.assoc, ← (SSet.uliftFunctor.{v + 1, v}).map_comp]
  rfl

private abbrev liftPoint {C : SSet.{v}} (t : (Δ[0] : SSet.{v}) ⟶ C) :
    (Δ[0] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj C :=
  (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map t

private theorem liftPoint_const {C : SSet.{v}} (a : C _⦋0⦌) :
    liftPoint (SSet.const a : (Δ[0] : SSet.{v}) ⟶ C) =
      SSet.const (X := (Δ[0] : SSet.{v + 1})) (Y := (SSet.uliftFunctor.{v + 1, v}).obj C) (ULift.up a) := by
  ext d s
  rfl

private def liftedOriginalPointSliceIso {C : SSet.{v}} (t : (Δ[0] : SSet.{v}) ⟶ C) :
    (SSet.uliftFunctor.{v + 1, v}).obj (simplicialUndercategory t) ≅
      simplicialUndercategory (liftPoint t) :=
  (SSet.uliftFunctor.{v + 1, v}).mapIso (simplicialUndercategoryIsoShared t) ≪≫
    uliftJoinExtensionsIso t ≪≫
    (simplicialUndercategoryIsoShared ((SSet.uliftFunctor.{v + 1, v}).map t)).symm ≪≫
    undercategoryIsoOfIso (uliftStdIso.{v, v + 1} ⦋0⦌).symm
      ((SSet.uliftFunctor.{v + 1, v}).map t)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOriginalPointSliceIso_projection {C : SSet.{v}} (t : (Δ[0] : SSet.{v}) ⟶ C) :
    (liftedOriginalPointSliceIso t).hom ≫ simplicialUndercategoryProjection (liftPoint t) =
      (SSet.uliftFunctor.{v + 1, v}).map (simplicialUndercategoryProjection t) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  have h := simplicialUndercategoryIsoShared_projection (L.map t)
  rw [← Iso.eq_inv_comp] at h
  have hr : (undercategoryIsoOfIso (uliftStdIso.{v, v + 1} ⦋0⦌).symm (L.map t)).hom ≫
        simplicialUndercategoryProjection (liftPoint t) =
      simplicialUndercategoryProjection (L.map t) := undercategoryIsoOfIso_projection _ _
  simp only [liftedOriginalPointSliceIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hr, ← h, liftedJoinProjectionAtPoint]
  change L.map (simplicialUndercategoryIsoShared t).hom ≫ L.map (joinExtensionsProjection t) = _
  rw [← Functor.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
/-- A classifying object forces `arrowClassPresheaf S` to preserve all `u`-small limits. -/
theorem IsClassifyingObject.preservesSmallLimits_arrowClassPresheaf
    {C : SSet.{v}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) (hp : IsCartesianFibration (arrowEndpoint C 1))
    {z : C _⦋0⦌} (hz : IsClassifyingObject S z) :
    PreservesSmallLimits.{u, v + 1} (arrowClassPresheaf S) := by
  let p := arrowClassPullbackTarget S
  let L := SSet.uliftFunctor.{v + 1, v}
  let O := SSet.opFunctor.{v}
  let a : C.op _⦋0⦌ := SSet.opObjEquiv.symm z
  let t : (Δ[0] : SSet.{v}) ⟶ C.op := SSet.const a
  let : C.op.Quasicategory := quasicategory_op
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨x, hx, hre⟩ := (isClassifyingObject_iff_sliceRepresentative hS hp z).1 hz
  let qr := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_arrowClassPullbackTarget hS (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp))
  let F := rightFibrationSliceRepresentative p qr x
  let G := (overOpFunctor C).map F
  let J := (Over.post L).map G
  have hx' : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ _) ≫ p = SSet.const z := by rw [SSet.const_comp, hx]
  have hr : rightFibrations (rightFibrationBaseSlice p x).hom := rightFibrations_leftJoinExtensionsProjection _
  have hs : leftFibrations (O.map ((rightFibrationBaseSlice p x).hom)) :=
    (rightFibrations_iff_op_leftFibrations _).1 hr
  have ht : leftFibrations (O.map p) := (rightFibrations_iff_op_leftFibrations _).1 qr
  have hG := (contravariantHEquivalences_iff F).1
    ((contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence F hr qr).2 hre)
  have hCat := categoricalEquivalences_of_leftFibrations_of_vertexFibers G hs ht fun v ↦
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      ((covariantHEquivalences_iff_geometric_vertexFibres G hs ht).1 hG v)
  have hJ : covariantHEquivalences (L.obj C.op) J :=
    covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence J
      (categoricalEquivalences_uliftFunctor_map hCat)
  have hl {U : SSet.{v}} {k : U ⟶ C.op} (h : leftFibrations k) : leftFibrations (L.map k) :=
    (leftFibrations_iff_op_rightFibrations _).2
      (rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations _).1 h))
  have hzig : LeftFibrationCovariantZigzag
      (Over.mk (L.map (O.map ((rightFibrationBaseSlice p x).hom))))
      (Over.mk (L.map (O.map p))) :=
    Relation.EqvGen.rel _ _ ⟨hl hs, hl ht, J, hJ⟩
  let I := L.mapIso (oppositeRightPointSliceIso z) ≪≫ liftedOriginalPointSliceIso t
  let B0 := Over.mk (L.map (O.map (leftJoinExtensionsProjection (SSet.const z : (Δ[0] : SSet.{v}) ⟶ C))))
  have hi : I.hom ≫ simplicialUndercategoryProjection (liftPoint t) = B0.hom := by
    change L.map _ ≫ (liftedOriginalPointSliceIso t).hom ≫ _ = _
    rw [liftedOriginalPointSliceIso_projection, ← Functor.map_comp,
      oppositeRightPointSliceIso_projection]
    rfl
  have hB : Over.mk (L.map (O.map ((rightFibrationBaseSlice p x).hom))) = B0 :=
    congrArg (fun q : (Δ[0] : SSet.{v}) ⟶ C ↦
      Over.mk (L.map (O.map (leftJoinExtensionsProjection q)))) hx'
  have hLiftEq : Over.mk (simplicialUndercategoryProjection (liftPoint t)) =
      Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up a) : (Δ[0] : SSet.{v + 1}) ⟶ L.obj C.op)) :=
    congrArg (fun q : (Δ[0] : SSet.{v + 1}) ⟶ L.obj C.op ↦
      Over.mk (simplicialUndercategoryProjection q)) (liftPoint_const a)
  let baseIso : B0 ≅ Over.mk (simplicialUndercategoryProjection (liftPoint t)) :=
    Over.isoMk I hi
  let overI : Over.mk (L.map (O.map ((rightFibrationBaseSlice p x).hom))) ≅
      Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up a) : (Δ[0] : SSet.{v + 1}) ⟶ L.obj C.op)) :=
    eqToIso hB ≪≫ baseIso ≪≫ eqToIso hLiftEq
  have hY := printedCovariantYonedaRestriction_classifiedBy_undercategory a
  have href : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (ULift.up a) : (Δ[0] : SSet.{v + 1}) ⟶ L.obj C.op)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hZ := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (arrowClassPresheaf_classifies hS hp))
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hzig)
      (Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso overI href) hY))
  intro K _ q hq
  exact (isLimitDiagram_iff_of_pointedPullbackZigzag q hZ).2
    (isLimitDiagram_comp_printedCovariantYonedaRestriction a q hq)

private def InitialAbove {B : SSet.{v}} (P : Over B) (b : B _⦋0⦌) : Prop :=
  ∃ x : P.left _⦋0⦌, P.hom.app (op ⦋0⦌) x = b ∧ SimplicialMap.IsHInitial x

private theorem initialAbove_iff_of_fiberEquivalence {B : SSet.{v}} [B.Quasicategory]
    {P Q : Over B} (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences B f) (b : B _⦋0⦌) : InitialAbove P b ↔ InitialAbove Q b := by
  let b' : (Δ[0] : SSet.{v}) ⟶ B := SSet.const b
  let r := pullback.fst P.hom b'
  let s := pullback.fst Q.hom b'
  let m := ((Over.pullback b').map f).left
  have hgeom := (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf
  have he := categoricalEquivalences_of_leftFibrations_of_vertexFibers f hp hq fun a ↦
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (hgeom a)
  have hInit := SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
  constructor
  · rintro ⟨x, hx, hxi⟩
    exact ⟨f.left.app (op ⦋0⦌) x, (congrArg (fun g : P.left ⟶ B ↦ g.app (op ⦋0⦌) x)
      f.w).trans hx, (hInit x).2 hxi⟩
  · rintro ⟨y, hy, hyi⟩
    let y' := SSet.yonedaEquiv (pullback.lift
      (SSet.const y : (Δ[0] : SSet.{v}) ⟶ Q.left) (𝟙 _) (by rw [SSet.const_comp, hy, Category.id_comp]))
    have hy' : s.app (op ⦋0⦌) y' = y := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
    let : ((Over.pullback b').obj P).left.KanComplex := kanComplex_pullback_of_leftFibrations P.hom hp b'
    let : ((Over.pullback b').obj Q).left.KanComplex := kanComplex_pullback_of_leftFibrations Q.hom hq b'
    let : ((Over.pullback b').obj P).left.Quasicategory := inferInstanceAs
      ((Over.pullback b').obj P).left.Quasicategory
    let : ((Over.pullback b').obj Q).left.Quasicategory := inferInstanceAs
      ((Over.pullback b').obj Q).left.Quasicategory
    have hm : categoricalEquivalences m := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan m).2
      ((isIso_toKanHomotopyCategory_map_iff_of_kan m).1
        (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ (hgeom b')))
    obtain ⟨a, ⟨e⟩⟩ := ((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse m).1 hm).1.mem_essImage
      (HomotopyCategory.mk y')
    let a' := HomotopyCategory.objEquiv a
    let x := r.app (op ⦋0⦌) a'
    have hx : P.hom.app (op ⦋0⦌) x = b := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        pullback.condition, ← Category.assoc]
      rw [show SSet.yonedaEquiv.symm a' ≫ pullback.snd P.hom b' = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, SSet.yonedaEquiv_symm_zero]
    have hms : m ≫ s = r ≫ f.left := pullback.lift_fst _ _ _
    let e' := (mapHomotopyCategory s).mapIso e
    have ex : Nonempty (HomotopyCategory.mk (f.left.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y) := by
      have hL : (mapHomotopyCategory s).obj ((mapHomotopyCategory m).obj a) =
          HomotopyCategory.mk (f.left.app (op ⦋0⦌) x) := by
        have ha : a = HomotopyCategory.mk a' := (HomotopyCategory.objEquiv.symm_apply_apply a).symm
        rw [ha]
        change HomotopyCategory.mk ((m ≫ s).app (op ⦋0⦌) a') = _
        rw [hms]
        rfl
      have hR : (mapHomotopyCategory s).obj (HomotopyCategory.mk y') = HomotopyCategory.mk y :=
        congrArg HomotopyCategory.mk hy'
      exact ⟨eqToIso hL.symm ≪≫ e' ≪≫ eqToIso hR⟩
    obtain ⟨j⟩ := ex
    exact ⟨x, hx, (hInit x).1 ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso j).2 hyi)⟩

private theorem initialAbove_iff_of_zigzag {B : SSet.{v}} [B.Quasicategory]
    {P Q : Over B} (h : LeftFibrationCovariantZigzag P Q) (b : B _⦋0⦌) :
    InitialAbove P b ↔ InitialAbove Q b := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel _ _ h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    exact initialAbove_iff_of_fiberEquivalence f hp hq hf b

private theorem simplicialUndercategory_initialAbove {B : SSet.{v}} [B.Quasicategory] (b : B _⦋0⦌) :
    InitialAbove (Over.mk (simplicialUndercategoryProjection (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B))) b := by
  let pt : (Δ[0] : SSet.{v}) ⟶ B := SSet.const b
  let e := simplicialUndercategoryIsoShared pt
  let x := e.inv.app (op ⦋0⦌) (pointUndercategoryIdentity b)
  refine ⟨x, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    have hx : (SSet.const x : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategory pt) =
        SSet.const (pointUndercategoryIdentity b) ≫ e.inv :=
      (SSet.const_comp (X := (Δ[0] : SSet.{v})) (pointUndercategoryIdentity b) e.inv).symm
    change (SSet.const x : (Δ[0] : SSet.{v}) ⟶ _) ≫ simplicialUndercategoryProjection pt = pt
    rw [hx, Category.assoc, ← simplicialUndercategoryIsoShared_projection]
    change SSet.const (pointUndercategoryIdentity b) ≫ e.inv ≫ e.hom ≫ joinExtensionsProjection pt = pt
    rw [Iso.inv_hom_id_assoc, pointUndercategoryIdentity_comp_projection]
  · have hq := SimplicialMap.IsHInitial.of_isInitial (isInitial_pointUndercategoryIdentity b)
    exact (SimplicialMap.isHInitial_iff_of_iso e.symm _).2 hq

set_option backward.isDefEq.respectTransparency false in
/-- If `arrowClassPresheaf S` is represented by `z : C₀`, then `z` is a classifying object for `S`. -/
theorem ArrowClassPresheafRepresentedBy.isClassifyingObject
    {C : SSet.{v}} [C.Quasicategory] {S : Set ((Δ[1] : SSet.{v}) ⟶ C)}
    (hS : IsPullbackStableArrowClass S) (hp : IsCartesianFibration (arrowEndpoint C 1))
    {z : C _⦋0⦌} (hz : ArrowClassPresheafRepresentedBy S z) : IsClassifyingObject S z := by
  let p := arrowClassPullbackTarget S
  let O := SSet.opFunctor.{v}
  let L := SSet.uliftFunctor.{v + 1, v}
  let a : C.op _⦋0⦌ := SSet.opObjEquiv.symm z
  let b : (L.obj C.op) _⦋0⦌ := ULift.up a
  let : C.op.Quasicategory := quasicategory_op
  let : (L.obj C.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hYon := printedCovariantYonedaRestriction_classifiedBy_undercategory a
  have hZ := Relation.EqvGen.trans _ _ _ (arrowClassPresheaf_classifies hS hp)
    (Relation.EqvGen.trans _ _ _ (pointedSpacesPullback_zigzag_of_areHomotopic hz)
      (Relation.EqvGen.symm _ _ hYon))
  obtain ⟨x, hx, hxi⟩ := (initialAbove_iff_of_zigzag hZ b).2
    (simplicialUndercategory_initialAbove b)
  let r := O.map p
  let : InnerFibration r := (innerFibration_iff _).2 (leftFibrations_le_innerFibrations _
    ((rightFibrations_iff_op_leftFibrations p).1 ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_arrowClassPullbackTarget hS (isCartesianFibration_arrowTarget_iff_cospanLimits.1 hp)))))
  let : (O.obj (arrowClassPullbackSubcategory S : SSet.{v})).Quasicategory :=
    quasicategory_of_innerFibration r
  let : (L.obj (O.obj (arrowClassPullbackSubcategory S : SSet.{v}))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hxi' := IndAmbient.isInitial_lift_iff.{v, v + 1} x.down
  let : (Over.mk (L.map (O.map p))).left.Quasicategory :=
    inferInstanceAs (L.obj (O.obj (arrowClassPullbackSubcategory S : SSet.{v}))).Quasicategory
  have hxi'' := (SimplicialMap.isHInitial_iff_isInitial _).1 hxi
  have hfinal := (SimplicialMap.isHInitial_iff_isHFinal_op _).1
    ((SimplicialMap.isHInitial_iff_isInitial _).2 (hxi'.1 hxi''))
  apply (isClassifyingObject_iff (S := S) z).2
  let y : (arrowClassPullbackSubcategory S : SSet.{v}) _⦋0⦌ := SSet.opObjEquiv x.down
  refine ⟨y, ?_, ?_⟩
  · exact congrArg (fun c : (L.obj C.op) _⦋0⦌ ↦ SSet.opObjEquiv c.down) hx
  · have he := SimplicialMap.isHFinal_iff_of_iso (SSet.opFunctorCompOpFunctorIso.app
      (arrowClassPullbackSubcategory S : SSet.{v})) (SSet.opObjEquiv.symm x.down)
    exact he.2 hfinal

end

end HigherToposTheory
