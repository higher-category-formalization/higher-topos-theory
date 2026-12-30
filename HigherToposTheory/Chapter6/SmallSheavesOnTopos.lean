module

public import HigherToposTheory.Chapter6.CategoryValuedSheaves
public import HigherToposTheory.Chapter6.LargeSheafTopoi
public import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointFunctorPairings
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import HigherToposTheory.Chapter6.ToposRepresentability

/-!
# An ∞-topos is equivalent to its sheaves of small spaces

Let `X` be an ∞-topos in the universe `u`, and let `Shv_C(X)` be the full subcategory of
`Fun(Xᵒᵖ, C)` on the functors which preserve `u`-small limits ([HTT Notation
6.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=644), April 9, 2017, printed p. 626).
For every ∞-category `C` this is `limitPreservingFunctors X C`. It is `smallSpaceSheaves X` for the
∞-category `S` of `u`-small spaces, and `largeSheaves X` for the ∞-category `Ŝ` of spaces in the
universe `u + 1`; there `X` is replaced by its lift to the universe of `Ŝ`. This module proves the
parts of [HTT Remark 6.3.5.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=644) which
concern `Shv_S(X)`:

* `categoricalEquivalences_yonedaToSmallSheaves`: the Yoneda embedding `X ⟶ Shv_S(X)` is an
  equivalence of ∞-categories.
* `preservesSmallColimits_smallSheavesInclusion`: the inclusion `Shv_S(X) ⟶ Shv_{Ŝ}(X)` preserves
  `u`-small colimits.

The first statement is Proposition 5.5.2.2 for `X`. The Yoneda embedding exists and is fully
faithful for every locally small `X` (`isFullyFaithful_yonedaToSmallSheaves`). It is essentially
surjective because every sheaf of small spaces on an ∞-topos is representable
(`exists_representingObject_of_isInfinityTopos`).

For the second statement, the composition `X ⟶ Shv_S(X) ⟶ Shv_{Ŝ}(X)` is homotopic to the embedding
`smallToLargeSheaves X` (`areHomotopic_yonedaToSmallSheaves_smallSheavesInclusion`), which preserves
`u`-small colimits by `preservesSmallColimits_smallToLargeSheaves`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open HigherToposTheory.UniversalToposSheafMorphisms (mem_limitPreservingFunctors_obj_zero)
open scoped Simplicial

universe u

namespace HigherToposTheory.LargeUniverseToposSheaves

noncomputable section

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

/-! ### Universe lifts and full faithfulness -/

private theorem isFullyFaithful_of_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hg : SimplicialMap.IsFullyFaithful g) (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) :
    SimplicialMap.IsFullyFaithful f := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hg hfg ⊢
  intro x y
  let v := coherentRealizationObjectsIso
  let k := toSimplicialGeometricHomotopyCategory.map (RightMappingComparison.realizedHomMap
    coherentRealization v g (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl)
  have : IsIso k := hg _ _
  have h : IsIso (toSimplicialGeometricHomotopyCategory.map (RightMappingComparison.realizedHomMap
    coherentRealization v (f ≫ g) (x := x) (y := y) rfl rfl)) := hfg x y
  rw [← RightMappingComparison.realizedHomMap_comp coherentRealization v (f := f) (g := g) rfl
    (x := x) (y := y) rfl rfl rfl rfl rfl rfl, Functor.map_comp] at h
  exact IsIso.of_isIso_comp_right _ k

/-- A functor preserves `u`-small limits if and only if its universe lift does. -/
theorem preservesSmallLimits_uliftFunctor_map_iff {B C : SSet.{u + 1}} [B.Quasicategory]
    [C.Quasicategory] (f : B ⟶ C) :
    PreservesSmallLimits.{u} ((SSet.uliftFunctor.{u + 2, u + 1}).map f) ↔
      PreservesSmallLimits.{u} f := by
  have : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  have : (U.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  have : B.op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have : (U.obj B).op.Quasicategory := quasicategory_op
  have : (U.obj C).op.Quasicategory := quasicategory_op
  have : (U.obj B.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have : (U.obj C.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  rw [preservesSmallLimits_iff_op_preservesSmallColimits,
    preservesSmallLimits_iff_op_preservesSmallColimits,
    ← preservesSmallColimits_ulift_iff.{u, u + 1} (SSet.opFunctor.map f)]
  refine (preservesSmallColimits_iff_of_homotopic_equivalences
    (categoricalEquivalences.of_isIso (ToposRepresentability.uliftOpIso.{u + 1, u + 2} B).hom)
    (categoricalEquivalences.of_isIso (ToposRepresentability.uliftOpIso.{u + 1, u + 2} C).hom)
    ?_).symm
  rw [ToposRepresentability.uliftOpIso_naturality]
  exact .refl _

/-- The value of `presheavesValueLift D` at a presheaf of small spaces. -/
private theorem presheavesValueLift_app_vertex {D : SSet.{u + 1}} (F : D.op ⟶ spaces.{u}) :
    (presheavesValueLift D).app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv D.op spaces.{u} F)) =
      functionSpaceVertexEquiv _ _ (U.map F ≫ spacesValueUniverseLift.{u}) := by
  unfold presheavesValueLift
  refine (congrArg (((ihom (U.obj D.op)).map spacesValueUniverseLift.{u}).app (op ⦋0⦌))
    (simplicialULiftExpComparison_vertex F)).trans ?_
  exact functionSpaceVertexEquiv_post _ _

/-- Regarding presheaves of small spaces as presheaves of large spaces is fully faithful. -/
theorem isFullyFaithful_presheavesValueLift (D : SSet.{u + 1}) :
    SimplicialMap.IsFullyFaithful (presheavesValueLift D) := by
  have : (printedPresheaves D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ι := (ihom (U.obj D.op)).map essSmallSpaces.{u}.ι
  have : ((ihom (U.obj D.op)).obj (essSmallSpaces.{u} : SSet.{u + 2})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hfac : presheavesValueLift D = (simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
      (ihom (U.obj D.op)).map spacesValueUniverseLiftToEssSmall.{u}) ≫ ι := by
    unfold presheavesValueLift
    rw [Category.assoc, ← Functor.map_comp, spacesValueUniverseLiftToEssSmall_ι]
  have : IsIso (toFullVertexImage ι) := isIso_toFullVertexImage_ihom_fullSubcategory _ _
  have hι : SimplicialMap.IsFullyFaithful ι :=
    (isCategoricalEquivalence_toFullVertexImage_iff ι).1 (.of_isIso _)
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_presheavesValueLiftToEssSmall D)
  rw [hfac]
  exact ((SimplicialMap.isGeometricEquivalence_iff _).1 he).1.comp hι

/-! ### The representable presheaf of an object -/

/-- The functor `Map(-, x)` on `Xᵒᵖ`, corepresented by the vertex `x` of `Xᵒᵖ`, is the presheaf
represented by `x`. -/
private theorem areHomotopic_printedCovariantYonedaRestriction_printedYonedaPresheaf
    {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    AreHomotopic (printedCovariantYonedaRestriction (opObjEquiv.symm x))
      (printedYonedaPresheaf x) := by
  have : X.op.Quasicategory := quasicategory_op
  have : X.op.op.Quasicategory := quasicategory_op
  let e : X ≅ X.op.op := (opFunctorCompOpFunctorIso.app X).symm
  have h := (isQuasicategoryLeftAdjoint_of_iso e).areHomotopic_printedYonedaPresheaf
    (e.hom.app (op ⦋0⦌) x)
  have hx : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  rw [hx] at h
  refine Eq.mpr (congrArg (AreHomotopic · _) ?_) h
  rw [printedYonedaPresheaf_eq_mappingSpaceDiagram, map_mappingSpaceDiagram, Category.comp_id,
    SSet.comp_const]
  unfold printedCovariantYonedaRestriction
  rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram]
  exact congrArg₂ mappingSpaceDiagram (CartesianMonoidalCategory.lift_fst _ _)
    (CartesianMonoidalCategory.lift_snd _ _)

/-! ### The embedding of `Shv_S(X)` in `Shv_{Ŝ}(X)` -/

/-- A presheaf of small spaces is a sheaf if and only if it is a sheaf of large spaces. -/
theorem presheavesValueLift_mem_largeSheaves_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (F : ((ihom X.op).obj spaces.{u}) _⦋0⦌) :
    (presheavesValueLift X).app (op ⦋0⦌) (ULift.up F) ∈ (largeSheaves.{u} X).obj (op ⦋0⦌) ↔
      F ∈ (smallSpaceSheaves.{u} X).obj (op ⦋0⦌) := by
  have : X.op.Quasicategory := quasicategory_op
  obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv X.op spaces.{u}).surjective F
  rw [presheavesValueLift_app_vertex, mem_largeSheaves_obj_zero,
    mem_limitPreservingFunctors_obj_zero, Equiv.symm_apply_apply]
  change PreservesSmallLimits.{u} ((functionSpaceVertexEquiv _ _).symm _) ↔ _
  rw [Equiv.symm_apply_apply]
  have : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  refine (Iff.trans ?_ (preservesSmallLimits_uliftFunctor_map_iff F)).trans
    (universalToposSheafMorphisms_preservesSmallLimits_iff F).symm
  refine ⟨fun h K hK q hq ↦ isLimitDiagram_of_fullyFaithful
    spacesValueUniverseLift_isFullyFaithful _ ?_, fun h ↦ preservesSmallLimits_comp h
      preservesSmallLimits_spacesValueUniverseLift⟩
  exact (congrArg IsLimitDiagram (Category.assoc _ _ _)).mpr (h q hq)

/-- The inclusion `Shv_S(X) ⟶ Shv_{Ŝ}(X)` of the sheaves of small spaces in the sheaves of large
spaces. It carries a sheaf `F` to the composition of `F` with `S ⟶ Ŝ`. -/
def smallSheavesInclusion (X : SSet.{u + 1}) [X.Quasicategory] :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (smallSpaceSheaves.{u} X : SSet.{u + 1}) ⟶
      (largeSheaves.{u} X : SSet.{u + 2}) :=
  Subcomplex.lift ((SSet.uliftFunctor.{u + 2, u + 1}).map (smallSpaceSheaves.{u} X).ι ≫
    presheavesValueLift X) (range_le_fullSubcategory_of_vertices _ _ fun ⟨F⟩ ↦
      (mem_fullSubcategory_obj_zero _ _).1 ((presheavesValueLift_mem_largeSheaves_iff F.1).2 F.2))

@[reassoc (attr := simp)]
theorem smallSheavesInclusion_ι (X : SSet.{u + 1}) [X.Quasicategory] :
    smallSheavesInclusion.{u} X ≫ (largeSheaves.{u} X).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (smallSpaceSheaves.{u} X).ι ≫
        presheavesValueLift X :=
  Subcomplex.lift_ι _ _

/-- `Shv_S(X)` is a full subcategory of `Shv_{Ŝ}(X)`. -/
theorem isFullyFaithful_smallSheavesInclusion (X : SSet.{u + 1}) [X.Quasicategory] :
    SimplicialMap.IsFullyFaithful (smallSheavesInclusion.{u} X) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom X.op).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine isFullyFaithful_of_comp (g := (largeSheaves.{u} X).ι)
    (isFullyFaithful_fullSubcategory_ι _) ?_
  rw [smallSheavesInclusion_ι]
  exact (isFullyFaithful_uliftFunctor_map (isFullyFaithful_fullSubcategory_ι _)).comp
    (isFullyFaithful_presheavesValueLift X)

/-! ### The Yoneda embedding into `Shv_S(X)` -/

/-- Every ∞-topos in the universe `u` is locally `u`-small. -/
theorem isLocallySmallQuasicategory_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : IsLocallySmallQuasicategory.{u, u + 1} X :=
  hX.isPresentableQuasicategory.1.1

/-- A presheaf which is equivalent to a sheaf is a sheaf. -/
private theorem mem_largeSheaves_of_iso {X : SSet.{u + 1}} [X.Quasicategory]
    {F G : (printedPresheaves X) _⦋0⦌} (e : HomotopyCategory.mk F ≅ HomotopyCategory.mk G)
    (hG : G ∈ (largeSheaves.{u} X).obj (op ⦋0⦌)) : F ∈ (largeSheaves.{u} X).obj (op ⦋0⦌) := by
  rw [mem_largeSheaves_obj_zero] at hG ⊢
  refine (preservesSmallLimits_iff_of_areHomotopic
    ((areHomotopic_iff_nonempty_iso _ _).2 ⟨?_⟩)).2 hG
  exact eqToIso (congrArg _ (Equiv.apply_symm_apply _ _)) ≪≫ e ≪≫
    eqToIso (congrArg _ (Equiv.apply_symm_apply _ _).symm)

/-- The representable presheaves of small spaces are sheaves. -/
private theorem range_locallySmallYonedaEmbedding_le (X : SSet.{u + 1}) [X.Quasicategory]
    (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    Subcomplex.range (locallySmallYonedaEmbedding X hX) ≤ smallSpaceSheaves.{u} X := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ (mem_fullSubcategory_obj_zero _ _).1
    ((presheavesValueLift_mem_largeSheaves_iff _).1 ?_)
  exact mem_largeSheaves_of_iso
    ((isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding X hX).nonempty_iso_app
      (ULift.up x)).some (printedYonedaEmbedding_range_le_largeSheaves X _ ⟨ULift.up x, rfl⟩)

/-- The Yoneda embedding `X ⟶ Shv_S(X)` of a locally small ∞-category `X`. -/
def yonedaToSmallSheaves (X : SSet.{u + 1}) [X.Quasicategory]
    (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    X ⟶ (smallSpaceSheaves.{u} X : SSet.{u + 1}) :=
  Subcomplex.lift (locallySmallYonedaEmbedding X hX) (range_locallySmallYonedaEmbedding_le X hX)

@[reassoc (attr := simp)]
theorem yonedaToSmallSheaves_ι (X : SSet.{u + 1}) [X.Quasicategory]
    (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    yonedaToSmallSheaves X hX ≫ (smallSpaceSheaves.{u} X).ι = locallySmallYonedaEmbedding X hX :=
  Subcomplex.lift_ι _ _

/-- The composition `X ⟶ Shv_S(X) ⟶ Shv_{Ŝ}(X)` is the embedding `smallToLargeSheaves X`. -/
theorem areHomotopic_yonedaToSmallSheaves_smallSheavesInclusion (X : SSet.{u + 1})
    [X.Quasicategory] (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map (yonedaToSmallSheaves X hX) ≫
      smallSheavesInclusion.{u} X) (smallToLargeSheaves.{u} X) := by
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  refine SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ ?_
  change AreHomotopic ((_ ≫ _) ≫ (largeSheaves.{u} X).ι) (_ ≫ (largeSheaves.{u} X).ι)
  rw [Category.assoc, smallSheavesInclusion_ι, smallToLargeSheaves_ι, ← Functor.map_comp_assoc,
    yonedaToSmallSheaves_ι]
  exact isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding X hX

/-- The Yoneda embedding `X ⟶ Shv_S(X)` is fully faithful. -/
theorem isFullyFaithful_yonedaToSmallSheaves (X : SSet.{u + 1}) [X.Quasicategory]
    (hX : IsLocallySmallQuasicategory.{u, u + 1} X) :
    SimplicialMap.IsFullyFaithful (yonedaToSmallSheaves X hX) := by
  have : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isFullyFaithful_ulift_iff _).1 (isFullyFaithful_of_comp
    (isFullyFaithful_smallSheavesInclusion X) (isFullyFaithful_of_areHomotopic
      (areHomotopic_yonedaToSmallSheaves_smallSheavesInclusion X hX).symm
      (smallToLargeSheaves_isFullyFaithful X)))

/-- **HTT Remark 6.3.5.17, first sentence.** For every ∞-topos `X`, the Yoneda embedding
`X ⟶ Shv_S(X)` is an equivalence of ∞-categories. -/
theorem categoricalEquivalences_yonedaToSmallSheaves {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    categoricalEquivalences
      (yonedaToSmallSheaves X (isLocallySmallQuasicategory_of_isInfinityTopos hX)) := by
  have hsm := isLocallySmallQuasicategory_of_isInfinityTopos hX
  have : (printedPresheaves X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hff := isFullyFaithful_yonedaToSmallSheaves X hsm
  have hes : (mapHomotopyCategory (yonedaToSmallSheaves X hsm)).EssSurj := ⟨fun F' ↦ by
    let F : (smallSpaceSheaves.{u} X : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv F'
    obtain ⟨x, hx⟩ := exists_representingObject_of_isInfinityTopos hX
      ((functionSpaceVertexEquiv X.op spaces.{u}).symm F.1) fun q hq ↦
        (mem_limitPreservingFunctors_obj_zero.{u} X spaces.{u} F.1).1 F.2 q hq
    have h := (areHomotopic_iff_nonempty_iso _ _).1
      (hx.trans (areHomotopic_printedCovariantYonedaRestriction_printedYonedaPresheaf x))
    rw [← presheavesValueLift_app_vertex, Equiv.apply_symm_apply,
      ← printedYonedaPresheaf_asVertex] at h
    have hy := (isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding X hsm).nonempty_iso_app
      (ULift.up x)
    have hG : SimplicialMap.IsFullyFaithful (smallSheavesInclusion.{u} X ≫
        (largeSheaves.{u} X).ι) :=
      (isFullyFaithful_smallSheavesInclusion X).comp (isFullyFaithful_fullSubcategory_ι _)
    have hx' : (smallSpaceSheaves.{u} X).ι.app (op ⦋0⦌)
        ((yonedaToSmallSheaves X hsm).app (op ⦋0⦌) x) =
          (locallySmallYonedaEmbedding X hsm).app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (yonedaToSmallSheaves_ι X hsm) (op ⦋0⦌)) x
    rw [smallSheavesInclusion_ι] at hG
    have e : (mapHomotopyCategory (U.map (smallSpaceSheaves.{u} X).ι ≫
        presheavesValueLift X)).obj (HomotopyCategory.mk
          (ULift.up ((yonedaToSmallSheaves X hsm).app (op ⦋0⦌) x))) ≅
        (mapHomotopyCategory (U.map (smallSpaceSheaves.{u} X).ι ≫
          presheavesValueLift X)).obj (HomotopyCategory.mk (ULift.up F)) :=
      eqToIso (congrArg (fun z ↦ HomotopyCategory.mk
        ((presheavesValueLift X).app (op ⦋0⦌) (ULift.up z))) hx') ≪≫ hy.some ≪≫ h.some.symm
    exact ⟨HomotopyCategory.mk x, ⟨(homotopyCategoryULiftDown _).mapIso
      (hG.ordinary.some.preimageIso e)⟩⟩⟩
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hff, hes⟩)

/-- **HTT Remark 6.3.5.17 (b).** For every ∞-topos `X`, the inclusion `Shv_S(X) ⟶ Shv_{Ŝ}(X)`
preserves `u`-small colimits. -/
theorem preservesSmallColimits_smallSheavesInclusion {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) :
    PreservesSmallColimits.{u} (smallSheavesInclusion.{u} X) := by
  have hsm := isLocallySmallQuasicategory_of_isInfinityTopos hX
  have : (U.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (U.obj (smallSpaceSheaves.{u} X : SSet.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have : (largeSheaves.{u} X : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  have h : AreHomotopic (U.map (yonedaToSmallSheaves X hsm) ≫ smallSheavesInclusion.{u} X)
      (smallToLargeSheaves.{u} X ≫ 𝟙 _) := by
    rw [Category.comp_id]
    exact areHomotopic_yonedaToSmallSheaves_smallSheavesInclusion X hsm
  rw [← preservesSmallColimits_iff_of_homotopic_equivalences
    (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences_yonedaToSmallSheaves hX))
    (categoricalEquivalences.of_isIso _) h]
  exact preservesSmallColimits_smallToLargeSheaves hX

end

end HigherToposTheory.LargeUniverseToposSheaves
