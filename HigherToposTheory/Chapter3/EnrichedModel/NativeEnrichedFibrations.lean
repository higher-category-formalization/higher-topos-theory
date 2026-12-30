module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleInjectiveReplacement
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFibrations
public import HigherToposTheory.Chapter3.EnrichedModel.SharedCoreModelComparison

import HigherToposTheory.Appendix.TerminalExtension
import HigherToposTheory.Chapter3.EnrichedModel.BoundedInjectiveReplacement

/-! # Local and diagram tests for native enriched fibrancy -/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel

universe w v u u' j k

namespace HigherToposTheory.EnrichedModel.SharedSmallCore

attribute [local instance] enrichedCategory

variable {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
  [MonoidalCategory S] [MonoidalCategory T] [HasInitial S] [HasInitial T]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
  [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
  [IsLocallyPresentable.{w} (EnrichedCat.{w, u, w} S)]
  [HasColimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} T)]
  {F : S ⥤ T} [F.Monoidal] [PreservesColimit (Functor.empty.{0} S) F]
  (core : SharedSmallCore (changeBaseLift.{w, v} F))

include core

/-- The enlarged enriched right lifting class tests every actual Hom map
against the image base family when the original walking-arrow tests belong to
the original enriched left class. -/
theorem imageGenerators_rlp_on_enrichedHom
    (B : MorphismProperty S) (G : MorphismProperty (EnrichedCat.{w, u, w} S))
    (hG : Small.{w} G.toSet)
    (hWalk : ∀ {X Y : S} (b : X ⟶ Y), B b → G.rlp.llp (walkingArrowMap b))
    {C D : EnrichedCat.{max w v, u', max w v} T} (p : C ⟶ D)
    (hp : (imageGenerators (changeBaseLift.{w, v} F) G).rlp p) (x y : C) :
    (imageGenerators F B).rlp (p.map x y) := by
  rintro X Y _ ⟨b⟩
  have himage := (core.imageGenerators_rlp_llp_map_iff G hG (walkingArrowMap b.1.hom)).2
    (hWalk b.1.hom b.2)
  have htest := ((imageGenerators (changeBaseLift.{w, v} F) G).rlp.llp.arrow_iso_iff
    (changeBaseLift_walkingArrowMap_arrowIso F b.1.hom)).2 himage
  exact lifts_on_hom_of_lifts_walkingArrow p (F.map b.1.hom) (htest p hp) x y

/-- With the actual image right classes installed as fibrations, generated
enriched fibrations are fibrations on all mapping objects. -/
theorem hasHomFibrations_of_imageGeneratedFibration
    [ModelCategory T] [ModelCategory (EnrichedCat.{max w v, u', max w v} T)]
    (B : MorphismProperty S) (G : MorphismProperty (EnrichedCat.{w, u, w} S))
    (hG : Small.{w} G.toSet)
    (hBase : (imageGenerators F B).rlp = fibrations T)
    (hEnriched : (imageGenerators (changeBaseLift.{w, v} F) G).rlp = fibrations _)
    (hWalk : ∀ {X Y : S} (b : X ⟶ Y), B b → G.rlp.llp (walkingArrowMap b))
    {C D : EnrichedCat.{max w v, u', max w v} T} (p : C ⟶ D) (hp : Fibration p) :
    HasHomFibrations p := fun x y ↦
  (fibration_iff _).2 (hBase ▸ core.imageGenerators_rlp_on_enrichedHom B G hG hWalk p
    (hEnriched.symm ▸ (fibration_iff p).1 hp) x y)

/-- If the original point-to-interval endpoint is an original left test, the
generated right class lifts against the actual transported endpoint. -/
theorem hasLiftingProperty_transportedIntervalEndpoint
    (G : MorphismProperty (EnrichedCat.{w, u, w} S)) (hG : Small.{w} G.toSet)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    (hi : G.rlp.llp (selectObject S (show walkingArrow (𝟙_ S) from WalkingArrow.Obj.source) ≫ i))
    {C D : EnrichedCat.{max w v, u', max w v} T} (p : C ⟶ D)
    (hp : (imageGenerators (changeBaseLift.{w, v} F) G).rlp p) :
    HasLiftingProperty
      (selectObject T (show walkingArrow (𝟙_ T) from WalkingArrow.Obj.source) ≫
        liftLocalizationInterval.{w, v} F i) p := by
  let L := changeBaseLift.{w, v} F
  let e := changeBaseLift_pointIso.{w, v} F
  let a := selectObject S (show walkingArrow (𝟙_ S) from WalkingArrow.Obj.source)
  have hmap := (core.imageGenerators_rlp_llp_map_iff G hG (a ≫ i)).2 hi
  have hEndpoint : selectObject T (show walkingArrow (𝟙_ T) from WalkingArrow.Obj.source) ≫
      (walkingArrowUnitIso.{w, v} F).hom = e.inv ≫ L.map a := by
    exact point_hom_ext rfl
  rw [liftLocalizationInterval, ← Category.assoc, hEndpoint, Category.assoc, ← L.map_comp]
  let H := (imageGenerators L G).rlp.llp
  exact H.comp_mem _ _ (H.of_isIso e.inv) hmap p hp

end HigherToposTheory.EnrichedModel.SharedSmallCore

namespace HigherToposTheory

variable {K : Type k} [Category.{j} K]
  {M N : Type*} [Category* M] [Category* N] [ModelCategory M]

/-- Native right lifting tests with old endpoints are also detected by the
generated fibrations when the tests reflect and preserve trivial cofibrations
on old arrows. -/
theorem fibrations_le_of_descendedNativeTests
    (generated native : ModelCategory N) (L : M ⥤ N) (hL : L.FullyFaithful)
    (G : MorphismProperty N) (hG : G.rlp = (letI := native; fibrations N))
    (hReflect : (letI := native; (trivialCofibrations N).inverseImage L) ≤ trivialCofibrations M)
    (hPreserve : trivialCofibrations M ≤ (letI := generated; (trivialCofibrations N).inverseImage L))
    (hImage : ∀ a : G.toSet, L.essImage a.val.left ∧ L.essImage a.val.right) :
    (letI := generated; fibrations N) ≤ (letI := native; fibrations N) := by
  intro X Y p hp
  rw [← hG]
  intro A B g hg
  obtain ⟨A₀, ⟨eA⟩⟩ := (hImage ⟨Arrow.mk g, hg⟩).1
  obtain ⟨B₀, ⟨eB⟩⟩ := (hImage ⟨Arrow.mk g, hg⟩).2
  let a := hL.preimage (eA.hom ≫ g ≫ eB.inv)
  let iso : CategoryTheory.Arrow.mk (L.map a) ≅ CategoryTheory.Arrow.mk g :=
    Arrow.isoMk' _ _ eA eB (by rw [hL.map_preimage]; simp)
  have hNative : (letI := native; trivialCofibrations N) (L.map a) := by
    let := native
    apply ((trivialCofibrations N).arrow_iso_iff iso).2
    rw [← fibrations_llp, ← hG]
    exact le_llp_rlp _ _ hg
  have hGenerated : (letI := generated; trivialCofibrations N) (L.map a) :=
    hPreserve a (hReflect a hNative)
  apply (HasLiftingProperty.iff_of_arrow_iso_left iso _).1
  let := generated
  have hRight : (trivialCofibrations N).rlp p := by
    rwa [trivialCofibrations_rlp]
  exact hRight _ hGenerated

/-- A particular injectively fibrant diagram keeps its fibrancy whenever the
native diagram tests descend to old tests and their images are pointwise
trivial cofibrations in the generated model. -/
theorem isInjectivelyFibrant_of_descendedNativeTests
    (generated native : ModelCategory N) (L : M ⥤ N) (hL : L.FullyFaithful)
    (G : MorphismProperty (K ⥤ N)) (hG : G.rlp ≤ (letI := native; injectiveFibrations K N))
    (hTriv : G ≤ (letI := native; (trivialCofibrations N).functorCategory K))
    (hReflect : (letI := native; (trivialCofibrations N).inverseImage L) ≤ trivialCofibrations M)
    (hPreserve : trivialCofibrations M ≤ (letI := generated; (trivialCofibrations N).inverseImage L))
    (hImage : ∀ a : G.toSet, ∀ k : K,
      L.essImage (a.val.left.obj k) ∧ L.essImage (a.val.right.obj k))
    {P : K ⥤ N} (hP : letI := generated; IsInjectivelyFibrant P) :
    letI := native; IsInjectivelyFibrant P := by
  let sourceTerminal := (letI := generated; Functor.isTerminalConst K (terminalIsTerminal (C := N)))
  let := native
  let targetTerminal := Functor.isTerminalConst K (terminalIsTerminal (C := N))
  let W := (Functor.whiskeringRight K M N).obj L
  have hLift := diagramGenerators_le_map_of_pointwise_essImage L hL G hReflect hTriv hImage
  apply hG (targetTerminal.from P)
  intro X Y i hi
  obtain ⟨X₀, Y₀, i₀, hi₀, ⟨iso⟩⟩ := hLift i hi
  apply (HasLiftingProperty.iff_of_arrow_iso_left iso _).1
  apply (TerminalExtension.hasLiftingProperty_iff_surjective_precomp _ _ targetTerminal).2
  have hMem (a : K) : (letI := generated; trivialCofibrations N) ((W.map i₀).app a) :=
    hPreserve _ ⟨hi₀.1 a, hi₀.2 a⟩
  let := generated
  have hGen : HasLiftingProperty (W.map i₀) (sourceTerminal.from P) :=
    (injectiveFibrations_iff _).1 hP _ (fun a ↦ (hMem a).1) (fun a ↦ (hMem a).2)
  exact (TerminalExtension.hasLiftingProperty_iff_surjective_precomp _ _ sourceTerminal).1 hGen

/-- The values of any injectively fibrant diagram on a small shape are
fibrant, by the comparison of injective and projective right classes. -/
theorem isFibrant_obj_of_isInjectivelyFibrant
    {J : Type w} [SmallCategory J] [ModelCategory N] [HasCoproducts.{w} N]
    {P : J ⥤ N} (hP : IsInjectivelyFibrant P) (a : J) : IsFibrant (P.obj a) := by
  let t := (Functor.isTerminalConst J (terminalIsTerminal (C := N))).from P
  have hF := injectiveFibrations_le_projectiveFibrations J N t hP
  exact (isFibrant_iff_of_isTerminal (t.app a) terminalIsTerminal).2
    ((projectiveFibrations_iff _).1 hF a)

namespace EnrichedModel.SharedSmallCore

variable {C : Type u} {D : Type u'} [Category.{w} C] [Category.{max w v} D]
  [IsLocallyPresentable.{w} C] [HasColimitsOfSize.{max w v, max w v} D] [ModelCategory C]
  {L : C ⥤ D} (core : SharedSmallCore L)

/-- Native generators with endpoints bounded by an old rank suffice to test
the same injectively fibrant diagram on any original-small shape. -/
theorem isInjectivelyFibrant_of_boundedNativeGenerators
    {J : Type w} [SmallCategory J] (generated native : ModelCategory D)
    (μ : Cardinal.{w}) [Fact μ.IsRegular] (hμ : core.rank ≤ μ)
    (G : MorphismProperty D) [IsSmall.{max w v} G]
    (hG : (letI := native; trivialCofibrations D) = weakSaturation.{max w v} G)
    (hEndpoints : letI : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩;
      ∀ a : G.toSet, IsCardinalPresentable a.val.left (Cardinal.lift.{v, w} μ) ∧
        IsCardinalPresentable a.val.right (Cardinal.lift.{v, w} μ))
    (hReflect : (letI := native; (trivialCofibrations D).inverseImage L) ≤ trivialCofibrations C)
    (hPreserve : trivialCofibrations C ≤ (letI := generated; (trivialCofibrations D).inverseImage L))
    {P : J ⥤ D} (hP : letI := generated; IsInjectivelyFibrant P) :
    letI := native; IsInjectivelyFibrant P := by
  have : Fact (Cardinal.lift.{v, w} core.rank).IsRegular := ⟨Cardinal.IsRegular.lift core.rank_regular.out⟩
  have : Fact (Cardinal.lift.{v, w} μ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have := core.isCardinalLocallyPresentable_target
  have : IsCardinalLocallyPresentable D (Cardinal.lift.{v, w} μ) :=
    IsCardinalLocallyPresentable.of_le _ (Cardinal.lift_le.2 hμ)
  let := native
  obtain ⟨κ, _, _, hμκ, H, _, hH, hTriv, hBound⟩ :=
    exists_injectiveFibrationGenerators_at_lifted_rank (K := J) μ G hG hEndpoints
  refine isInjectivelyFibrant_of_descendedNativeTests generated native L core.fullyFaithful
    H hH.le hTriv hReflect hPreserve (fun a k ↦ ?_) hP
  let := (hBound a k).1
  let := (hBound a k).2
  exact ⟨core.mem_essImage_of_isCardinalPresentable κ (hμ.trans hμκ) _,
    core.mem_essImage_of_isCardinalPresentable κ (hμ.trans hμκ) _⟩

end EnrichedModel.SharedSmallCore

end HigherToposTheory
