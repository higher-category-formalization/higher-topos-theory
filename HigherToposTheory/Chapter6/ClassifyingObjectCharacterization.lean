module

public import HigherToposTheory.Chapter6.ClassifyingObjectCharacterization.Core
public import HigherToposTheory.Chapter6.LocalMorphismClasses.Compatibility
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter5.YonedaValueUniverse
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.ToposRepresentability
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import all HigherToposTheory.Chapter5.IndAmbientCones
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Characterization of classifying objects

Formalization of [HTT Proposition 6.1.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=584)
(April 9, 2017, printed p. 566): let `X` be a presentable ∞-category in which colimits are
universal and let `S` be a pullback-stable class of morphisms in `X`. There exists a classifying
object for `S` if and only if:
1. `S` is local (HTT Definition 6.1.3.8, `LocalMorphismClasses.IsLocalMorphismClass` /
   `HigherToposTheory.IsLocalMorphismClass`), and
2. for every object `x` of `X`, the full subcategory `arrowClassSlice S x` of `X_{/x}` spanned by
   the elements of `S` is essentially small.

## Structure and disclosed prerequisites

The proof follows Lurie's printed argument directly, using the canonical classifying presheaf
`arrowClassPresheaf S : U(Xᵒᵖ) ⟶ spaces.{u + 1}` of the right fibration `O_X^(S) ⟶ X`:
- `exists_smallArrowClassPresheaf`: when every slice `arrowClassSlice S z` is essentially small,
  `arrowClassPresheaf S` lands in `essSmallSpaces.{u}` and therefore factors (via
  `categoricalEquivalences_spacesValueUniverseLiftToEssSmall`) through a small-spaces presheaf
  `F : Xᵒᵖ ⟶ spaces.{u}`.
- `preservesSmallLimits_of_comp_spacesValueUniverseLift`: full faithfulness of
  `spacesValueUniverseLift.{u}` reflects `u`-small limit preservation from `arrowClassPresheaf S`
  to `F`.
- `exists_classifyingObject_iff_preservesSmallLimits_and_essentiallySmall`: proved unconditionally
  for every presentable ∞-category `X` and pullback-stable arrow class `S` by combining
  `ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable` with
  `exists_representingObject_of_localization`.
- `exists_classifyingObject_iff_local_and_essentiallySmall` and
  `exists_classifyingObject_iff_rootLocal_and_essentiallySmall`: full HTT Proposition 6.1.6.3
  taking only `ArrowClassLocalityPreservesLimits S` (the `(2) ↔ (3)` limit-preservation clause of
  HTT Lemma 6.1.3.7) as an explicit checked hypothesis.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Explicit checked hypothesis for HTT Lemma 6.1.3.7 `(2) ↔ (3)` -/

/-- Checked hypothesis capturing the `(2) ↔ (3)` equivalence of HTT Lemma 6.1.3.7 for the
canonical classifying presheaf `arrowClassPresheaf S`: `S` is local (Definition 6.1.3.8,
`LocalMorphismClasses.IsLocalMorphismClass`) if and only if `arrowClassPresheaf S` preserves
`u`-small limits. -/
@[expose] def ArrowClassLocalityPreservesLimits {X : SSet.{u + 1}}
    (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)) : Prop :=
  LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S ↔
    PreservesSmallLimits.{u, u + 2} (arrowClassPresheaf S)

/-! ### Section 2: Small-space factorization and limit reflection -/

private theorem small_stdSimplex_zero : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := fun d ↦ by
  let : Finite ((Δ[0] : SSet.{v}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-- Universal small colimits include the pullback assumption (`IsCartesianFibration` of target
evaluation), witnessed on the `u`-small shape `Δ[0]`. -/
theorem arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits {X : SSet.{v}}
    (hU : HasSmallUniversalColimits.{v, u} X) :
    IsCartesianFibration (arrowEndpoint X 1) := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := small_stdSimplex_zero
  exact (hU (Δ[0] : SSet.{v})).1

/-- Any spaces-valued functor `s` classifying `O_X^(S) ⟶ X` via a covariant zigzag has the exact
same small-limit preservation behavior as the canonical classifier `arrowClassPresheaf S`. -/
theorem preservesSmallLimits_arrowClassPresheaf_iff_of_classifies {X : SSet.{v}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{v}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (s : (SSet.uliftFunctor.{v + 1, v}).obj X.op ⟶ spaces.{v})
    (hs : LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{v + 1, v}).map (SSet.opFunctor.map (arrowClassPullbackTarget S))))
      (Over.mk (pullback.snd pointedSpacesProjection s))) :
    PreservesSmallLimits.{u, v + 1} (arrowClassPresheaf S) ↔ PreservesSmallLimits.{u, v + 1} s :=
  preservesSmallLimits_iff_of_pointedPullbackZigzag
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (arrowClassPresheaf_classifies hS hp)) hs)

set_option backward.isDefEq.respectTransparency false in
/-- When every full slice `arrowClassSlice S z` is essentially `u`-small, the canonical
classifying presheaf `arrowClassPresheaf S : U(Xᵒᵖ) ⟶ spaces.{u + 1}` factors up to homotopy
through `spacesValueUniverseLift.{u}` via a small-spaces presheaf `F : Xᵒᵖ ⟶ spaces.{u}`. -/
theorem exists_smallArrowClassPresheaf {X : SSet.{u + 1}} [X.Quasicategory]
    (hLoc : IsLocallySmallQuasicategory.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (hSmall : ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1})) :
    ∃ F : X.op ⟶ spaces.{u},
      AreHomotopic
        ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u})
        (arrowClassPresheaf S) := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  have hRange : Subcomplex.range (arrowClassPresheaf S) ≤ essSmallSpaces.{u} := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let b : X _⦋0⦌ := SSet.opObjEquiv x.down
    have hx : x = ULift.up (SSet.opObjEquiv.symm b) :=
      ULift.down_injective (Equiv.symm_apply_apply _ _).symm
    change IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv ((arrowClassPresheaf S).app (op ⦋0⦌) x)).obj
    rw [hx]
    exact (essentiallySmall_arrowClassPresheaf_value_iff_slice hLoc hS hp b).2 (hSmall b)
  let f' : U.obj X.op ⟶ (essSmallSpaces.{u} : SSet.{u + 2}) :=
    Subcomplex.lift (arrowClassPresheaf S) hRange
  have hf' : f' ≫ essSmallSpaces.{u}.ι = arrowClassPresheaf S := Subcomplex.lift_ι _ _
  obtain ⟨r, _, hr⟩ :=
    (categoricalEquivalences_iff_exists_inverse spacesValueUniverseLiftToEssSmall.{u}).1
      categoricalEquivalences_spacesValueUniverseLiftToEssSmall.{u}
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let F : X.op ⟶ spaces.{u} := ff.preimage (f' ≫ r)
  have hF : U.map F = f' ≫ r := ff.map_preimage _
  refine ⟨F, ?_⟩
  have hHom := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr).comp_left f'
  have hPost := hHom.comp_right essSmallSpaces.{u}.ι
  change AreHomotopic (U.map F ≫ spacesValueUniverseLift.{u}) (arrowClassPresheaf S)
  rw [hF, Category.assoc]
  simpa only [Category.assoc, spacesValueUniverseLiftToEssSmall_ι, Category.comp_id, hf']
    using hPost

private theorem sharedOvercategoryVertex_eq {K A : SSet.{v}} (p : K ⟶ A)
    (q : simplicialLeftCone K ⟶ A) (hq : simplicialLeftConeDiagram.app K ≫ q = p) :
    (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌)
      ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) = Under.homMk q hq := by
  apply Under.UnderMorphism.ext
  rw [sharedOvercategoryVertex_right, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a left cone from `SSet.{u + 1}` to `SSet.{u + 2}` preserves and reflects being a
limit diagram. -/
theorem isLimitDiagram_printedYonedaLiftedCone_iff {K A : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ A) :
    IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map q) ↔
      IsLimitDiagram q := by
  refine ⟨fun h' ↦ ?_, isLimitDiagram_printedYonedaLiftedCone q⟩
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let p := simplicialLeftConeDiagram.app K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  let x := (simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c
  let q' := (printedYonedaLiftedConeIso K).inv ≫ L.map q
  have hq' : simplicialLeftConeDiagram.app (L.obj K) ≫ q' = L.map p := by
    rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp]
  let e := uliftLeftJoinExtensionsIso.{u + 1, u + 2} p
  have he : e.hom.app (op ⦋0⦌) (ULift.up x) =
      (Under.homMk q' hq' : (leftJoinExtensions (L.map p)) _⦋0⦌) := by
    apply Under.UnderMorphism.ext
    rw [show x = Under.homMk q rfl from sharedOvercategoryVertex_eq _ _ _]
    simp only [e, uliftLeftJoinExtensionsIso]
    change (q' ≫ 𝟙 _ : _ ⟶ _) = q'
    exact Category.comp_id _
  let c' := (simplicialOvercategoryVertexEquiv (L.map p)).symm ⟨q', hq'⟩
  have hv := sharedOvercategoryVertex_eq (L.map p) q' hq'
  have hc' : IsInfinityLimit (L.map p) c' := by
    rw [isInfinityLimit_iff_isLimitDiagram (L.map p) c']
    dsimp only [c']
    rwa [Equiv.apply_symm_apply]
  have hf : IsFinal (leftJoinExtensions (L.map p)) (e.hom.app (op ⦋0⦌) (ULift.up x)) := by
    rw [he, ← hv]
    exact IsFinal.map_iso hc' (simplicialOvercategoryIsoShared (L.map p))
  have hLift : IsFinal (L.obj (leftJoinExtensions p)) (ULift.up x) := by
    have hInv := IsFinal.map_iso hf e.symm
    change IsFinal _ (e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (ULift.up x))) at hInv
    rwa [Iso.hom_inv_id_app_apply] at hInv
  have hx : IsFinal (leftJoinExtensions p) x := by
    rw [isFinal_iff_isInitial_op] at hLift ⊢
    exact (IndAmbient.isInitial_lift_iff.{u + 1, u + 2} (SSet.opObjEquiv.symm x)).1 hLift
  have hc : IsFinal (simplicialOvercategory p) c := by
    have hInv := IsFinal.map_iso hx (simplicialOvercategoryIsoShared p).symm
    change IsFinal _ ((simplicialOvercategoryIsoShared p).inv.app (op ⦋0⦌)
      ((simplicialOvercategoryIsoShared p).hom.app (op ⦋0⦌) c)) at hInv
    rwa [Iso.hom_inv_id_app_apply] at hInv
  have hl := (isInfinityLimit_iff_isLimitDiagram p c).1 hc
  dsimp only [c] at hl
  rwa [Equiv.apply_symm_apply] at hl

set_option backward.isDefEq.respectTransparency false in
/-- If a small-spaces presheaf `F : Xᵒᵖ ⟶ spaces.{u}` lifts along `spacesValueUniverseLift.{u}`
to a `u`-small-limit-preserving presheaf `G : U(Xᵒᵖ) ⟶ spaces.{u + 1}`, then `F` itself preserves
all `u`-small limits. -/
theorem preservesSmallLimits_of_comp_spacesValueUniverseLift
    {X : SSet.{u + 1}} [X.Quasicategory]
    {F : X.op ⟶ spaces.{u}}
    {G : (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op ⟶ spaces.{u + 1}}
    (hFG : AreHomotopic
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u}) G)
    (hG : PreservesSmallLimits.{u, u + 2} G) :
    PreservesSmallLimits.{u, u + 1} F := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let : (U.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
  intro K hK q hq
  let r := (printedYonedaLiftedConeIso K).inv ≫ U.map q
  have hr : IsLimitDiagram r := isLimitDiagram_printedYonedaLiftedCone q hq
  have hK' : FunctorToTypes.Small.{u} (U.obj K) := IndAmbient.small_lift.{u + 1, u + 2, u} K
  have hGr : IsLimitDiagram (r ≫ G) := @hG (U.obj K) hK' r hr
  have hComp : IsLimitDiagram ((r ≫ U.map F) ≫ spacesValueUniverseLift.{u}) := by
    have h1 := (isLimitDiagram_iff_of_areHomotopic (hFG.comp_left r)).2 hGr
    simpa only [Category.assoc] using h1
  have hRefl : IsLimitDiagram (r ≫ U.map F) :=
    isLimitDiagram_of_fullyFaithful spacesValueUniverseLift_isFullyFaithful (r ≫ U.map F) hComp
  apply (isLimitDiagram_printedYonedaLiftedCone_iff (q ≫ F)).1
  simpa only [r, Functor.map_comp, Category.assoc] using hRefl

/-! ### Section 3: Main characterization theorems (HTT Proposition 6.1.6.3) -/

/-- **HTT Proposition 6.1.6.3 (unconditional representability characterization).**
In a presentable ∞-category `X`, a pullback-stable arrow class `S` has a classifying object if and
only if its canonical presheaf `arrowClassPresheaf S` preserves `u`-small limits and every full
slice `arrowClassSlice S z` is essentially `u`-small. -/
theorem exists_classifyingObject_iff_preservesSmallLimits_and_essentiallySmall
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S) :
    (∃ z, IsClassifyingObject S z) ↔
      PreservesSmallLimits.{u, u + 2} (arrowClassPresheaf S) ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1}) := by
  have hp := ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable hX
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨hz.preservesSmallLimits_arrowClassPresheaf hS hp, fun b ↦
      hz.essentiallySmall_arrowClassSlice hX.1.1 hS hp b⟩
  · rintro ⟨hLim, hSmall⟩
    obtain ⟨F, hF⟩ := exists_smallArrowClassPresheaf hX.1.1 hS hp hSmall
    have hFLim : PreservesSmallLimits.{u, u + 1} F :=
      preservesSmallLimits_of_comp_spacesValueUniverseLift hF hLim
    obtain ⟨A, _, L, R, hAdj, hRFF, -⟩ :=
      ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hX
    obtain ⟨z, hz⟩ := exists_representingObject_of_localization hAdj hRFF F hFLim
    exact ⟨z, ArrowClassPresheafRepresentedBy.isClassifyingObject hS hp (hF.symm.trans hz)⟩

/-- **HTT Proposition 6.1.6.3 (conditional on Lemma 6.1.3.7).** Let `X` be a presentable
∞-category in which colimits are universal and let `S` be a pullback-stable class of morphisms in
`X`. Under the limit-preservation clause of HTT Lemma 6.1.3.7
(`ArrowClassLocalityPreservesLimits S`), there exists a classifying object for `S` if and only if:
1. `S` is local (`LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S`), and
2. for every object `z` of `X`, the full subcategory `arrowClassSlice S z` of `X_{/z}` spanned by
   `S` is essentially small. -/
theorem exists_classifyingObject_iff_local_and_essentiallySmall
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (_hU : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hLocal : ArrowClassLocalityPreservesLimits S) :
    (∃ z, IsClassifyingObject S z) ↔
      LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1}) := by
  rw [exists_classifyingObject_iff_preservesSmallLimits_and_essentiallySmall hX hS]
  exact and_congr_left fun _ ↦ hLocal.symm

/-- **HTT Proposition 6.1.6.3 (mounted root local-class interface, conditional on Lemma 6.1.3.7).**
Same statement expressed with `HigherToposTheory.IsLocalMorphismClass.{u + 1, u} S`, bridged
unconditionally to `LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u} S` under pullbacks and
universal small colimits. -/
theorem exists_classifyingObject_iff_rootLocal_and_essentiallySmall
    {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X)
    (hU : HasSmallUniversalColimits.{u + 1, u} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    (hLocal : ArrowClassLocalityPreservesLimits S) :
    (∃ z, IsClassifyingObject S z) ↔
      HigherToposTheory.IsLocalMorphismClass.{u + 1, u} S ∧
        ∀ z : X _⦋0⦌, IsEssentiallySmallQuasicategory.{u} (arrowClassSlice S z : SSet.{u + 1}) := by
  have hp := arrowTarget_isCartesianFibration_of_hasSmallUniversalColimits hU
  rw [exists_classifyingObject_iff_local_and_essentiallySmall hX hU hS hLocal,
    LocalMorphismClasses.rootIsLocalMorphismClass_iff_isLocalMorphismClass hp hX.2 hU]

end

end HigherToposTheory
