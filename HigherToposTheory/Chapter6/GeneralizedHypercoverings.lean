module

public import HigherToposTheory.Chapter5.LocalizationAtMorphisms
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter6.Hypercoverings
public import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
public import HigherToposTheory.Chapter6.SliceConnectivity

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PresheafRecognition
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Localizations of ∞-topoi and generalized hypercoverings

[HTT Remark 6.5.3.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=698)
(April 9, 2017, printed p. 680). Let `L : X ⟶ Y` be a left exact localization of ∞-topoi. A
simplicial object `U` of `X_{/x}` with colimit has an associated morphism `|U| ⟶ x` of `X`. Let `S`
be the class of the morphisms `|U| ⟶ x` such that `L ∘ U` is an effective hypercovering of
`Y_{/L x}`. Then `L` induces an equivalence from `S⁻¹ X` to `Y`.

* `realizationArrows 𝓤` is the class of the morphisms `|U| ⟶ x` for `U` in a given collection `𝓤`
  of simplicial objects of the slices of `X`, and `effectiveHypercoveringArrows L` is the class `S`.
* `IsQuasicategoryLeftAdjoint.effectiveHypercoveringArrows_eq_invertedArrows`: the class `S`
  consists of all the morphisms of `X` that `L` sends to equivalences.
* `GeometricMorphism.isLocal_effectiveHypercoveringArrows_iff`: the `S`-local objects are those in
  the essential image of the right adjoint of `L`.
* `GeometricMorphism.isCategoricalEquivalence_localObjects_comp`: `L` restricts to an equivalence
  from the full subcategory of the `S`-local objects to `Y`.
* `GeometricMorphism.isLocalizationAt_effectiveHypercoveringArrows`: `L` is also the localization of
  `X` at `S` in the sense of its universal property.
* `IsInfinityTopos.exists_localization_augmentedRealizationArrows`: every ∞-topos arises from
  presheaves on a small ∞-category by inverting the morphisms `|U| ⟶ U₋₁` for a collection of
  augmented simplicial objects `U`.

If `L` inverts `f : a ⟶ x`, then `f` is the colimit of the constant simplicial object of `X_{/x}`
with value `f`, and the image of this simplicial object is constant at a final object of
`Y_{/L x}`. Conversely `L` preserves colimits, so for `f = |U|` in `S` the object `L f` of
`Y_{/L x}` is the colimit of an effective hypercovering, hence final.
-/

public section

open CategoryTheory Limits SSet
open Opposite (op)
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

open LocalEquivalences

noncomputable section

variable {X Y : SSet.{u}}

/-! ### The morphisms given by simplicial objects of slices -/

/-- Let `𝓤` be a collection of simplicial objects `U` of the slices `X_{/x}`. This is the class of
the morphisms `|U| ⟶ x` of `X`: a morphism `e : a ⟶ x` belongs to it if, as an object of `X_{/x}`,
it is a colimit of some `U` in `𝓤`. -/
@[expose] def realizationArrows
    (𝓤 : ∀ x : X _⦋0⦌, Set (SimplicialObjectIn
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)))) :
    Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  {f | ∃ (a x : X _⦋0⦌) (e : Edge a x), SSet.yonedaEquiv f = e.edge ∧
    ∃ U ∈ 𝓤 x, ∃ V, IsGeometricRealization U V ∧
      V.app (op ⦋0⦌) augmentedEmptyVertex = overcategoryVertex e}

/-- The class `S` of HTT Remark 6.5.3.14: the morphisms `|U| ⟶ x` of `X`, where `U` is a simplicial
object of `X_{/x}` such that `L ∘ U` is an effective hypercovering of `Y_{/L x}`. -/
@[expose] def effectiveHypercoveringArrows (L : X ⟶ Y) : Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  realizationArrows fun x ↦ {U | IsEffectiveHypercovering (U ≫ pointSliceMap L x)}

/-- An augmented simplicial object `W` with `W₋₁ = x` is the same as a simplicial object of the
slice `X_{/x}`. -/
def augmentedSimplicialObjectSliceEquiv (x : X _⦋0⦌) :
    {W : AugmentedSimplicialObjectIn X // W.augmentationVertex = SSet.const x} ≃
      SimplicialObjectIn (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) :=
  ((augmentedSimplicialObjectConeEquiv X).subtypeEquiv fun W ↦ by
    rw [augmentedSimplicialObjectConeEquiv_inr]).trans
      (simplicialOvercategoryHomEquiv (SSet.const x) (simplexCategoryNerve.{u}).op).symm

/-- The simplicial object of `X_{/x}` given by an augmented simplicial object `W` lies over the
simplicial object of `X` underlying `W`. -/
theorem augmentedSimplicialObjectSliceEquiv_projection (x : X _⦋0⦌)
    (W : {W : AugmentedSimplicialObjectIn X // W.augmentationVertex = SSet.const x}) :
    augmentedSimplicialObjectSliceEquiv x W ≫ simplicialOvercategoryProjection _ = W.1.forget := by
  rw [simplicialOvercategoryProjection_homEquiv, augmentedSimplicialObjectSliceEquiv,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  exact augmentedSimplicialObjectConeEquiv_inl W.1

/-- For a collection `𝒲` of augmented simplicial objects of `X`, the class of the morphisms
`|W| ⟶ W₋₁` of `X` with `W` in `𝒲`. -/
@[expose] def augmentedRealizationArrows (𝒲 : Set (AugmentedSimplicialObjectIn X)) :
    Set ((Δ[1] : SSet.{u}) ⟶ X) :=
  realizationArrows fun x ↦ {U | ((augmentedSimplicialObjectSliceEquiv x).symm U).1 ∈ 𝒲}

/-- Every collection of simplicial objects of slices comes from a collection of augmented simplicial
objects. -/
theorem exists_augmentedRealizationArrows_eq
    (𝓤 : ∀ x : X _⦋0⦌, Set (SimplicialObjectIn
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)))) :
    ∃ 𝒲 : Set (AugmentedSimplicialObjectIn X),
      augmentedRealizationArrows 𝒲 = realizationArrows 𝓤 := by
  refine ⟨{W | ∃ x, ∃ U ∈ 𝓤 x, W = ((augmentedSimplicialObjectSliceEquiv x).symm U).1},
    congrArg realizationArrows (funext fun x ↦ Set.ext fun U ↦
      ⟨fun ⟨x', U', hU', h⟩ ↦ ?_, fun hU ↦ ⟨x, U, hU, rfl⟩⟩)⟩
  obtain rfl : x = x' := by
    have hx := ((augmentedSimplicialObjectSliceEquiv x).symm U).2.symm.trans
      ((congrArg AugmentedSimplicialObjectIn.augmentationVertex h).trans
        ((augmentedSimplicialObjectSliceEquiv x').symm U').2)
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hx
  rwa [(augmentedSimplicialObjectSliceEquiv x).symm.injective (Subtype.ext h)]

/-! ### Colimits and final objects in slices -/

/-- A morphism `e : a ⟶ x` is an equivalence if and only if it is a final object of `X_{/x}`. -/
private theorem isFinal_overcategoryVertex_iff [X.Quasicategory] {a x : X _⦋0⦌} (e : Edge a x) :
    IsFinal (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (overcategoryVertex e) ↔ IsIso (homMk e) := by
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  rw [← isTruncatedObject_neg_two_iff_isFinal,
    ← isTruncatedMorphism_iff_isTruncatedObject_overcategory, isTruncatedMorphism_neg_two_iff_isIso]

private theorem isWeaklyContractible_simplicialObjectIndex :
    IsWeaklyContractible (simplexCategoryNerve.{u}).op := by
  have h : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun z ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj z.unop))).op)
      fun _ _ ↦ Quiver.Hom.unop_inj
        (congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact (isWeaklyContractible_iff_of_iso (nerveOpIso (AsSmall.{u} SimplexCategory)).symm).2
    (isWeaklyContractible_nerve_of_isInitial h)

/-- An object is the colimit of the constant simplicial object that it defines. -/
private theorem isGeometricRealization_const [X.Quasicategory] (x : X _⦋0⦌) :
    IsGeometricRealization (SSet.const x : SimplicialObjectIn X)
      (SSet.const x : AugmentedSimplicialObjectIn X) := by
  refine ⟨by rw [AugmentedSimplicialObjectIn.forget_eq, SSet.comp_const], ?_⟩
  rw [augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const]
  exact isColimitDiagram_const_of_isWeaklyContractible isWeaklyContractible_simplicialObjectIndex x

/-- If `X` has colimits of simplicial objects and `L : X ⟶ Y` preserves them, then so does the
functor `X_{/x} ⟶ Y_{/L x}` induced by `L`. -/
private theorem isGeometricRealization_comp_pointSliceMap [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (adj : IsQuasicategoryLeftAdjoint L R)
    (hX : ∀ U : SimplicialObjectIn X, ∃ c, IsInfinityColimit U c) {x : X _⦋0⦌}
    {U : SimplicialObjectIn (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))}
    {V} (hV : IsGeometricRealization U V) :
    IsGeometricRealization (U ≫ pointSliceMap L x) (V ≫ pointSliceMap L x) := by
  obtain ⟨rfl, hV⟩ := hV
  refine ⟨by simp only [AugmentedSimplicialObjectIn.forget_eq, Category.assoc], ?_⟩
  have h := adj.isColimitDiagram_comp _
    ((isColimitDiagram_iff_isColimitDiagram_comp_projection _ _ (hX _)).1 hV)
  apply isColimitDiagram_of_isColimitDiagram_comp_projection
  simpa only [augmentedSimplicialObjectConeEquiv_apply, Category.assoc, pointSliceMap_projection]
    using h

/-! ### The class `S` consists of the inverted morphisms -/

private theorem mem_invertedArrows_iff [Y.Quasicategory] {L : X ⟶ Y} {f : (Δ[1] : SSet.{u}) ⟶ X}
    {a x : X _⦋0⦌} {e : Edge a x} (he : SSet.yonedaEquiv f = e.edge) :
    f ∈ invertedArrows L ↔ IsIso (homMk (e.map L)) := by
  have h : (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge = (e.map L).edge := by
    rw [Edge.mk'_edge, SSet.yonedaEquiv_comp, he, Edge.map_edge]
  exact (isIso_homMk_iff_nonempty_invStruct _).symm.trans
    ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

/-- Every morphism inverted by a functor `L` is of the form `|U| ⟶ x` with `L ∘ U` an effective
hypercovering of `Y_{/L x}`. -/
theorem invertedArrows_subset_effectiveHypercoveringArrows [X.Quasicategory] [Y.Quasicategory]
    (L : X ⟶ Y) : invertedArrows L ⊆ effectiveHypercoveringArrows L := by
  intro f hf
  let e := Edge.mk' (SSet.yonedaEquiv f)
  let x := X.δ 0 (SSet.yonedaEquiv f)
  let := quasicategory_simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)
  let := quasicategory_simplicialOvercategory
    (SSet.const (L.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ Y)
  have hv : (SSet.const (overcategoryVertex e) : AugmentedSimplicialObjectIn _).app (op ⦋0⦌)
      augmentedEmptyVertex = overcategoryVertex e := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
  refine ⟨_, _, e, rfl, SSet.const (overcategoryVertex e), ?_, _,
    isGeometricRealization_const _, hv⟩
  rw [Set.mem_ofPred_eq, SSet.const_comp, pointSliceMap_overcategoryVertex]
  exact isEffectiveHypercovering_const_of_isFinal
    ((isFinal_overcategoryVertex_iff _).2 ((mem_invertedArrows_iff rfl).1 hf))

/-- Let `L : X ⟶ Y` be a left adjoint functor, where `X` has colimits of simplicial objects. The
class `S` of HTT Remark 6.5.3.14 consists of the morphisms of `X` that `L` sends to equivalences. -/
theorem IsQuasicategoryLeftAdjoint.effectiveHypercoveringArrows_eq_invertedArrows
    [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {R : Y ⟶ X}
    (adj : IsQuasicategoryLeftAdjoint L R)
    (hX : ∀ U : SimplicialObjectIn X, ∃ c, IsInfinityColimit U c) :
    effectiveHypercoveringArrows L = invertedArrows L := by
  refine Set.Subset.antisymm ?_ (invertedArrows_subset_effectiveHypercoveringArrows L)
  rintro f ⟨a, x, e, he, U, hU, V, hV, hVe⟩
  let := quasicategory_simplicialOvercategory
    (SSet.const (L.app (Opposite.op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ Y)
  have h := IsEffectiveHypercovering.isFinal_of_isGeometricRealization hU
    (isGeometricRealization_comp_pointSliceMap adj hX hV)
  refine (mem_invertedArrows_iff he).2 ((isFinal_overcategoryVertex_iff _).1 ?_)
  rw [← pointSliceMap_overcategoryVertex, ← hVe]
  exact h

/-! ### The localization at `S` -/

/-- A fully faithful functor does not change the class of inverted morphisms. -/
private theorem invertedArrows_comp_eq [Y.Quasicategory] [X.Quasicategory] (L : X ⟶ Y) {R : Y ⟶ X}
    (hR : SimplicialMap.IsFullyFaithful R) : invertedArrows (L ≫ R) = invertedArrows L := by
  ext f
  let e := Edge.mk' (SSet.yonedaEquiv f)
  obtain ⟨hR⟩ := hR.ordinary
  rw [mem_invertedArrows_iff (e := e) rfl, mem_invertedArrows_iff (e := e) rfl]
  exact ⟨fun h ↦ @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ hR _ _ (homMk (e.map L)) h,
    fun _ ↦ (SSet.mapHomotopyCategory R).map_isIso (homMk (e.map L))⟩

/-- The essential image of a localization, seen as an endofunctor, is that of its fully faithful
right adjoint. -/
private theorem essentialImageProperty_comp_eq [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} {R : Y ⟶ X} (adj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) :
    essentialImageProperty (L ≫ R) = essentialImageProperty R := by
  ext z
  constructor
  · rintro ⟨x, ⟨i⟩⟩
    induction x using SSet.HomotopyCategory.rec with
    | mk x => exact ⟨SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x), ⟨i⟩⟩
  · rintro ⟨y, ⟨i⟩⟩
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      obtain ⟨j⟩ := (adj.areHomotopic_counit hR).nonempty_iso_app y
      exact ⟨SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y),
        ⟨(SSet.mapHomotopyCategory R).mapIso j ≪≫ i⟩⟩

variable [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y} {R : Y ⟶ X}

/-- Let `L : X ⟶ Y` be a localization with fully faithful right adjoint `R`, where `X` has colimits
of simplicial objects, and let `S` be the class of HTT Remark 6.5.3.14. An object of `X` is
`S`-local if and only if it belongs to the essential image of `R`. -/
theorem IsQuasicategoryLeftAdjoint.isLocal_effectiveHypercoveringArrows_iff
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hX : ∀ U : SimplicialObjectIn X, ∃ c, IsInfinityColimit U c) (z : X _⦋0⦌) :
    IsLocal (effectiveHypercoveringArrows L) z ↔
      essentialImageProperty R (SSet.HomotopyCategory.mk z) := by
  have hL : IsLocalizationEndofunctor (L ≫ R) := ⟨Y, ‹_›, L, R, adj, hR, .refl _⟩
  rw [adj.effectiveHypercoveringArrows_eq_invertedArrows hX, ← invertedArrows_comp_eq L hR,
    hL.isLocal_invertedArrows_iff, essentialImageProperty_comp_eq adj hR]

/-- Let `L : X ⟶ Y` be a localization, where `X` has colimits of simplicial objects, and let `S` be
the class of HTT Remark 6.5.3.14. Then `L` restricts to an equivalence from the full subcategory
`S⁻¹ X` of the `S`-local objects of `X` to `Y`. -/
theorem IsQuasicategoryLeftAdjoint.isCategoricalEquivalence_localObjects_comp
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hX : ∀ U : SimplicialObjectIn X, ∃ c, IsInfinityColimit U c) :
    SimplicialMap.IsCategoricalEquivalence
      ((fullSubcategory X fun z ↦ IsLocal (effectiveHypercoveringArrows L)
        (SSet.HomotopyCategory.objEquiv z)).ι ≫ L) := by
  have hP : (fun z ↦ IsLocal (effectiveHypercoveringArrows L) (SSet.HomotopyCategory.objEquiv z)) =
      essentialImageProperty (L ≫ R) := by
    rw [essentialImageProperty_comp_eq adj hR]
    funext z
    induction z using SSet.HomotopyCategory.rec with
    | mk z => exact propext (adj.isLocal_effectiveHypercoveringArrows_iff hR hX z)
  rw [hP]
  obtain ⟨q, hq, hqe⟩ := exists_equivalence_to_essentialImage_of_localization adj hR (.refl _)
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hqe ⊢
  refine categoricalEquivalences.of_precomp q _ hqe ?_
  rw [← Category.assoc, hq]
  exact categoricalEquivalences_of_areHomotopic (adj.areHomotopic_counit hR).symm
    (categoricalEquivalences.id_mem _)

/-- Let `L : X ⟶ Y` be a localization, where `X` has colimits of simplicial objects, and let `S` be
the class of HTT Remark 6.5.3.14. Then `L` has the universal property of the localization of `X` at
`S`: composition with `L` identifies the functors `Y ⟶ E` with the functors `X ⟶ E` that send the
morphisms in `S` to equivalences. -/
theorem IsQuasicategoryLeftAdjoint.isLocalizationAt_effectiveHypercoveringArrows
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hX : ∀ U : SimplicialObjectIn X, ∃ c, IsInfinityColimit U c) :
    IsLocalizationAt (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows L)
      L := by
  have h : (fun ⦃a b : X _⦋0⦌⦄ (e : Edge a b) ↦
      SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows L) =
        fun _ _ e ↦ IsIso (homMk (e.map L)) := by
    funext a b e
    rw [adj.effectiveHypercoveringArrows_eq_invertedArrows hX]
    exact propext (mem_invertedArrows_iff (Equiv.apply_symm_apply _ _))
  rw [h]
  exact IsLocalizationFunctor.isLocalizationAt ⟨R, adj, hR⟩

end

/-! ### Left exact localizations of ∞-topoi -/

section Topos

variable {X Y : SSet.{max (u + 1) v}}

private theorem small_simplicialObjectIndex :
    FunctorToTypes.Small.{u} (simplexCategoryNerve.{max (u + 1) v}).op := by
  intro d
  change Small.{u} (ComposableArrows (AsSmall.{max (u + 1) v} SimplexCategory)
    (SimplexCategory.rev.obj d.unop).len)
  let e : ComposableArrows (AsSmall.{max (u + 1) v} SimplexCategory)
      (SimplexCategory.rev.obj d.unop).len ≃
        ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
    { toFun F := F ⋙ AsSmall.down
      invFun G := G ⋙ AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }
  exact small_of_injective e.injective

private theorem IsInfinityTopos.exists_simplicialColimit (hX : IsInfinityTopos.{u, v} X)
    (U : SimplicialObjectIn X) : ∃ c, IsInfinityColimit U c := by
  have := small_simplicialObjectIndex.{u, v}
  obtain ⟨c, hc, h⟩ := hX.admitsSmallColimits U
  exact ⟨(simplicialUndercategoryVertexEquiv U).symm ⟨c, hc⟩,
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- **HTT Remark 6.5.3.14**, the class `S`. Let `L : X ⟶ Y` be a left exact localization of ∞-topoi,
that is, the inverse image of a geometric morphism from `Y` to `X`. A morphism of `X` is of the form
`|U| ⟶ x`, where `U` is a simplicial object of `X_{/x}` such that `L ∘ U` is an effective
hypercovering of `Y_{/L x}`, if and only if `L` sends it to an equivalence. -/
theorem GeometricMorphism.effectiveHypercoveringArrows_eq_invertedArrows
    (f : GeometricMorphism.{u, v} Y X) :
    effectiveHypercoveringArrows f.inverseImage = invertedArrows f.inverseImage := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.adjunction.effectiveHypercoveringArrows_eq_invertedArrows
    f.targetTopos.exists_simplicialColimit

/-- **HTT Remark 6.5.3.14**, the local objects. Let `L : X ⟶ Y` be a left exact localization of
∞-topoi with fully faithful right adjoint `R`, and let `S` be the class of the morphisms `|U| ⟶ x`
such that `L ∘ U` is an effective hypercovering of `Y_{/L x}`. An object of `X` is `S`-local if and
only if it belongs to the essential image of `R`. -/
theorem GeometricMorphism.isLocal_effectiveHypercoveringArrows_iff
    (f : GeometricMorphism.{u, v} Y X) (hf : SimplicialMap.IsFullyFaithful f.pushforward)
    (z : X _⦋0⦌) :
    IsLocal (effectiveHypercoveringArrows f.inverseImage) z ↔
      essentialImageProperty f.pushforward (SSet.HomotopyCategory.mk z) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.adjunction.isLocal_effectiveHypercoveringArrows_iff hf
    f.targetTopos.exists_simplicialColimit z

/-- **HTT Remark 6.5.3.14.** Let `L : X ⟶ Y` be a left exact localization of ∞-topoi, and let `S` be
the class of the morphisms `|U| ⟶ x` of `X`, where `U` is a simplicial object of `X_{/x}` such that
`L ∘ U` is an effective hypercovering of `Y_{/L x}`. Then `L` induces an equivalence from the full
subcategory `S⁻¹ X` of the `S`-local objects of `X` to `Y`. -/
theorem GeometricMorphism.isCategoricalEquivalence_localObjects_comp
    (f : GeometricMorphism.{u, v} Y X) (hf : SimplicialMap.IsFullyFaithful f.pushforward) :
    SimplicialMap.IsCategoricalEquivalence
      ((fullSubcategory X fun z ↦ IsLocal (effectiveHypercoveringArrows f.inverseImage)
        (SSet.HomotopyCategory.objEquiv z)).ι ≫ f.inverseImage) := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.adjunction.isCategoricalEquivalence_localObjects_comp hf
    f.targetTopos.exists_simplicialColimit

/-- **HTT Remark 6.5.3.14**, the universal property. Let `L : X ⟶ Y` be a left exact localization of
∞-topoi, and let `S` be as in `GeometricMorphism.isCategoricalEquivalence_localObjects_comp`. Then
`L` is the localization of `X` at `S` in the sense of HTT Warning 5.2.7.3. -/
theorem GeometricMorphism.isLocalizationAt_effectiveHypercoveringArrows
    (f : GeometricMorphism.{u, v} Y X) (hf : SimplicialMap.IsFullyFaithful f.pushforward) :
    IsLocalizationAt (fun _ _ e ↦
      SSet.yonedaEquiv.symm e.edge ∈ effectiveHypercoveringArrows f.inverseImage)
      f.inverseImage := by
  have := f.sourceTopos.quasicategory_ambient
  have := f.targetTopos.quasicategory_ambient
  exact f.adjunction.isLocalizationAt_effectiveHypercoveringArrows hf
    f.targetTopos.exists_simplicialColimit

/-- **HTT Remark 6.5.3.14**, the consequence. Every ∞-topos `Y` is obtained from the ∞-category of
presheaves on a small ∞-category `C` by selecting a collection `𝒲` of augmented simplicial objects
and inverting the morphisms `|W| ⟶ W₋₁` for `W` in `𝒲`: some functor `L` from presheaves to `Y`
restricts to an equivalence on the objects that are local for these morphisms, and it is the
localization at them. -/
theorem IsInfinityTopos.exists_localization_augmentedRealizationArrows
    (hY : IsInfinityTopos.{u, v} Y) :
    ∃ C : SSet.{u}, C.Quasicategory ∧
      ∃ (𝒲 : Set (AugmentedSimplicialObjectIn (PresheafAmbient.presheaves.{u, v} C)))
        (L : PresheafAmbient.presheaves.{u, v} C ⟶ Y),
        SimplicialMap.IsCategoricalEquivalence
          ((fullSubcategory _ fun z ↦ IsLocal (augmentedRealizationArrows 𝒲)
            (SSet.HomotopyCategory.objEquiv z)).ι ≫ L) ∧
        IsLocalizationAt
          (fun _ _ e ↦ SSet.yonedaEquiv.symm e.edge ∈ augmentedRealizationArrows 𝒲) L := by
  have := hY.quasicategory_ambient
  obtain ⟨C, hC, L, R, adj, hR, -⟩ := hY
  obtain ⟨M, -, -⟩ := id adj
  have := M.sourceQuasicategory
  have hcolim (U : SimplicialObjectIn (PresheafAmbient.presheaves.{u, v} C)) :
      ∃ c, IsInfinityColimit U c := by
    have := small_simplicialObjectIndex.{u, v}
    obtain ⟨c, hc, h⟩ := admitsSmallColimits_presheaves C U
    exact ⟨(simplicialUndercategoryVertexEquiv U).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  obtain ⟨𝒲, h𝒲⟩ := exists_augmentedRealizationArrows_eq
    fun x ↦ {U | IsEffectiveHypercovering (U ≫ pointSliceMap L x)}
  refine ⟨C, hC, 𝒲, L, ?_⟩
  rw [h𝒲]
  exact ⟨adj.isCategoricalEquivalence_localObjects_comp hR hcolim,
    adj.isLocalizationAt_effectiveHypercoveringArrows hR hcolim⟩

end Topos

end HigherToposTheory
