module

public import HigherToposTheory.Chapter3.EnrichedModel.LargeLocalizedDiagram
public import HigherToposTheory.Chapter3.EnrichedModel.TransportedLocalizationInterval
public import HigherToposTheory.Chapter3.EnrichedModel.KanUniverseLiftHomotopyLimits
public import HigherToposTheory.Chapter3.EnrichedModel.KanSmallStabilityCardinal

/-!
# Universe-enlarged HTT Corollary A.3.6.18 for Kan–Quillen simplicial categories

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 9, 2017,
printed p. 905; Hub `#3707`.

Building on PR `#2161` (`LocalizedChunkLimits`), `UnconditionalChunkLimits` (dropping the
cofibrancy hypothesis on `C_a`), `LargeLocalizedDiagram` (general excellent-base enlargement
for the transported pushout relative to `hlift` and `hstab`), and
`TransportedLocalizationInterval` (walking-isomorphism transport, enlarged A.3.5.1 localization
intervals under explicit preservation comparisons, and A.3.5.1 interval-comparison recognition),
this module discharges every enlargement assumption for the one-step Kan–Quillen universe
enlargement `SSet.uliftFunctor.{u + 1, u} : SSet.{u} ⥤ SSet.{u + 1}` with `[Small.{u + 1} 𝒜]`
and a `u`-small index poset `A`:

* `cofibration_liftLocalizationInterval_sset`, `weakEquivalence_liftLocalizationEquivalence_sset`,
  and `kanTransportLocalizationInterval`: reuse `cofibrations_ssetChangeBaseLift` and
  `enrichedWeakEquivalences_ssetChangeBaseLift_iff` to transport any A.3.5.1 localization
  interval from `Cat_{SSet.{u}}` to an actual A.3.5.1 localization interval in
  `Cat_{SSet.{max u v}}`;
* `kanLargeLocalizedDiagram_exists_extension_iff`, `kanLargeLocalizedDiagram_precomp_injective`,
  and `kanLargeLocalizedDiagram_precomp_range`: recognize each value of
  `largeLocalizedDiagram` formed with the transported interval as the intended HTT A.3.5.1 /
  A.3.5.4 / A.3.5.5 localization in `Cat_{SSet.{u + 1}}`;
* `changeBaseLift_ssetULift_preservesHomotopyLimit_topCone` (`KanUniverseLiftHomotopyLimits`):
  `ssetChangeBaseLift.{u, u + 1} : Cat_{SSet.{u}} ⥤ Cat_{SSet.{u + 1}}` preserves `u`-small
  homotopy limit cones at `⊤`;
* `exists_small_stabilityCardinal_kanEnrichedCat` (`KanSmallStabilityCardinal`):
  homotopy limit cones in `Aᵒᵖ ⥤ Cat_{SSet.{u + 1}}` admit a `u`-small regular stability
  cardinal `κ_stab : Cardinal.{u}`;

to obtain both `kanLargeLocalizedDiagram_isHomotopyLimit` (for the transported interval) and
`kanLargeLocalizedDiagram_isHomotopyLimit_of_interval` (for any A.3.5.1 localization interval
chosen directly in `Cat_{SSet.{u + 1}}`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe u v a

attribute [local instance] enrichedCategory kanQuillenModelCategory
  kanQuillen_isMonoidalModelCategory isMonoidal_weakEquivalences_kan

set_option backward.isDefEq.respectTransparency false

/-! ### Discharging the A.3.5.1 interval-preservation comparisons for Kan–Quillen enlargement -/

section KanTransportedInterval

/-- `SSet.uliftFunctor` preserves the initial object. -/
theorem preservesColimit_empty_ssetULift :
    PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{v, u} := by
  have : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{v, u} :=
    preservesColimits_ssetULift.{u, v}
  have : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{v, u} :=
    preservesSmallestColimits_of_preservesColimits SSet.uliftFunctor.{v, u}
  infer_instance

/-- Reusing `cofibrations_ssetChangeBaseLift`, the Kan–Quillen universe enlargement carries a
cofibration `i : [1] ⟶ E` in `Cat_{SSet.{u}}` to a cofibration
`liftLocalizationInterval SSet.uliftFunctor i` in `Cat_{SSet.{max u v}}`. -/
theorem cofibration_liftLocalizationInterval_sset
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E)
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i) :
    letI := isExcellentModelCategory_kan.{max u v}.enrichedModel
    letI : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{v, u} :=
      preservesColimit_empty_ssetULift.{u, v}
    Cofibration (liftLocalizationInterval.{u, v} SSet.uliftFunctor.{v, u} i) := by
  let := isExcellentModelCategory_kan.{max u v}.enrichedModel
  have : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{v, u} :=
    preservesColimit_empty_ssetULift.{u, v}
  have hi_enr : enrichedCofibrations SSet.{u} i := by
    let := isExcellentModelCategory_kan.{u}.enrichedModel
    rw [← isExcellentModelCategory_kan.{u}.enrichedModel_cofibrations]
    exact (cofibration_iff i).1 hi
  have hi_lift : Cofibration ((changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}).map i) := by
    rw [cofibration_iff, isExcellentModelCategory_kan.{max u v}.enrichedModel_cofibrations]
    exact cofibrations_ssetChangeBaseLift.{u, v} hi_enr
  exact cofibration_liftLocalizationInterval.{u, v} SSet.uliftFunctor.{v, u} i hi_lift

/-- Reusing `enrichedWeakEquivalences_ssetChangeBaseLift_iff`, the Kan–Quillen universe
enlargement carries a weak equivalence `e : E ⟶ [1]~` in `Cat_{SSet.{u}}` to a weak equivalence
`liftLocalizationEquivalence SSet.uliftFunctor e` in `Cat_{SSet.{max u v}}`. -/
theorem weakEquivalence_liftLocalizationEquivalence_sset
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (e : E ⟶ walkingIsomorphism.{u} SSet.{u})
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e) :
    letI := isExcellentModelCategory_kan.{max u v}.enrichedModel
    WeakEquivalence (liftLocalizationEquivalence.{u, v} SSet.uliftFunctor.{v, u} e) := by
  let := isExcellentModelCategory_kan.{max u v}.enrichedModel
  have hwe_enr : enrichedWeakEquivalences SSet.{u} e := by
    let := isExcellentModelCategory_kan.{u}.enrichedModel
    rw [← isExcellentModelCategory_kan.{u}.enrichedModel_weakEquivalences]
    exact (weakEquivalence_iff e).1 hwe
  have hwe_lift : WeakEquivalence ((changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}).map e) := by
    rw [weakEquivalence_iff, isExcellentModelCategory_kan.{max u v}.enrichedModel_weakEquivalences]
    exact (enrichedWeakEquivalences_ssetChangeBaseLift_iff.{u, v} e).2 hwe_enr
  exact weakEquivalence_liftLocalizationEquivalence.{u, v} SSet.uliftFunctor.{v, u} e hwe_lift

/-- Transport any HTT Notation A.3.5.1 localization interval from `Cat_{SSet.{u}}` to an actual
A.3.5.1 localization interval in `Cat_{SSet.{max u v}}` along `SSet.uliftFunctor.{v, u}`. -/
def kanTransportLocalizationInterval
    (I : letI := isExcellentModelCategory_kan.{u}.enrichedModel
      EnrichedLocalizationInterval SSet.{u}) :
    letI := isExcellentModelCategory_kan.{max u v}.enrichedModel
    EnrichedLocalizationInterval SSet.{max u v} :=
  @EnrichedLocalizationInterval.rec SSet.{u} _ _ _ _ _
    isExcellentModelCategory_kan.{u}.enrichedModel
    (fun _ ↦ @EnrichedLocalizationInterval SSet.{max u v} _ _ _ _ _
      isExcellentModelCategory_kan.{max u v}.enrichedModel)
    (fun E i e fac cof we ↦
      letI : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{v, u} :=
        preservesColimit_empty_ssetULift.{u, v}
      @EnrichedLocalizationInterval.mk SSet.{max u v} _ _ _ _ _
        isExcellentModelCategory_kan.{max u v}.enrichedModel
        ((changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}).obj E)
        (liftLocalizationInterval.{u, v} SSet.uliftFunctor.{v, u} i)
        (liftLocalizationEquivalence.{u, v} SSet.uliftFunctor.{v, u} e)
        (liftLocalizationInterval_comp_liftLocalizationEquivalence.{u, v}
          SSet.uliftFunctor.{v, u} i e fac)
        (cofibration_liftLocalizationInterval_sset.{u, v} i cof)
        (weakEquivalence_liftLocalizationEquivalence_sset.{u, v} e we))
    I

end KanTransportedInterval

/-! ### Recognizing `largeLocalizedDiagram` as the intended A.3.5.1 localization for Kan–Quillen -/

section KanLocalizationRecognition

private theorem cofibration_ssetChangeBaseLift_map
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E)
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i) :
    letI := isExcellentModelCategory_kan.{max u v}.enrichedModel
    Cofibration ((changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}).map i) := by
  let := isExcellentModelCategory_kan.{max u v}.enrichedModel
  rw [cofibration_iff, isExcellentModelCategory_kan.{max u v}.enrichedModel_cofibrations]
  refine cofibrations_ssetChangeBaseLift.{u, v} ?_
  let := isExcellentModelCategory_kan.{u}.enrichedModel
  rw [← isExcellentModelCategory_kan.{u}.enrichedModel_cofibrations]
  exact (cofibration_iff i).1 hi

private theorem weakEquivalence_ssetChangeBaseLift_map
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (e : E ⟶ walkingIsomorphism.{u} SSet.{u})
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e) :
    letI := isExcellentModelCategory_kan.{max u v}.enrichedModel
    WeakEquivalence ((changeBaseLift.{u, v} SSet.uliftFunctor.{v, u}).map e) := by
  let := isExcellentModelCategory_kan.{max u v}.enrichedModel
  rw [weakEquivalence_iff, isExcellentModelCategory_kan.{max u v}.enrichedModel_weakEquivalences]
  refine (enrichedWeakEquivalences_ssetChangeBaseLift_iff.{u, v} e).2 ?_
  let := isExcellentModelCategory_kan.{u}.enrichedModel
  rw [← isExcellentModelCategory_kan.{u}.enrichedModel_weakEquivalences]
  exact (weakEquivalence_iff e).1 hwe

/-- **HTT Lemma A.3.5.4 recognition for the Kan–Quillen large localized diagram**:
each value `(largeLocalizedDiagram SSet.uliftFunctor hAe C hP (liftLocalizationInterval _ i)).obj a`
satisfies `exists_extension_enrichedLocalization_iff` in `Cat_{SSet.{u + 1}}`. -/
theorem kanLargeLocalizedDiagram_exists_extension_iff
    (𝒜 : Type a) [Category.{u} 𝒜] [EnrichedOrdinaryCategory SSet.{u} 𝒜] [ModelCategory 𝒜]
    [Small.{u + 1} 𝒜]
    (hAe : IsEnrichedModelCategory SSet.{u} 𝒜)
    {A : Type u} [PartialOrder A] (C : A ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    [∀ a, ModelCategory (EnrichedFunctorCategory SSet.{u} (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel SSet.{u} (C.obj a) 𝒜)
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E) (e : E ⟶ walkingIsomorphism.{u} SSet.{u})
    (he : i ≫ e = walkingArrowToIsomorphism.{u} SSet.{u})
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i)
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e)
    (a : Aᵒᵖ) {D : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}}
    (hD : letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel; IsFibrant D)
    (f₀ : largeFibrantDiagram.{u, u + 1} (𝒜 := 𝒜) SSet.uliftFunctor.{u + 1, u} (C.obj a.unop) ⟶ D) :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{u + 1, u} :=
      preservesColimit_empty_ssetULift.{u, u + 1}
    (∃ f : (largeLocalizedDiagram.{u, u + 1} SSet.uliftFunctor.{u + 1, u} hAe C hP
        (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i)).obj a ⟶ D,
      toEnrichedLocalization
        (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i)
        (largeFamily (𝒜 := 𝒜) SSet.uliftFunctor.{u + 1, u} (C.obj a.unop)) ≫ f = f₀) ↔
      ∀ w, IsIso (localizedClassifiedEdge
        (largeFamily (𝒜 := 𝒜) SSet.uliftFunctor.{u + 1, u} (C.obj a.unop) w ≫ f₀)) := by
  have : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{u + 1, u} :=
    preservesColimit_empty_ssetULift.{u, u + 1}
  exact isExcellentModelCategory_kan.{u + 1}.exists_extension_largeLocalizedDiagram_iff
    SSet.uliftFunctor.{u + 1, u} hAe C hP i e he
    (cofibration_ssetChangeBaseLift_map.{u, u + 1} i hi)
    (weakEquivalence_ssetChangeBaseLift_map.{u, u + 1} e hwe) a hD f₀

/-- **HTT Proposition A.3.5.5 (injectivity) for the Kan–Quillen large localized diagram**
formed with the transported interval. -/
theorem kanLargeLocalizedDiagram_precomp_injective
    (𝒜 : Type a) [Category.{u} 𝒜] [EnrichedOrdinaryCategory SSet.{u} 𝒜] [ModelCategory 𝒜]
    [Small.{u + 1} 𝒜]
    (hAe : IsEnrichedModelCategory SSet.{u} 𝒜)
    {A : Type u} [PartialOrder A] (C : A ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    [∀ a, ModelCategory (EnrichedFunctorCategory SSet.{u} (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel SSet.{u} (C.obj a) 𝒜)
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E) (e : E ⟶ walkingIsomorphism.{u} SSet.{u})
    (he : i ≫ e = walkingArrowToIsomorphism.{u} SSet.{u})
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i)
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e)
    (a : Aᵒᵖ) (D : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{u + 1, u} :=
      preservesColimit_empty_ssetULift.{u, u + 1}
    Function.Injective fun φ :
      (toHoEnrichedCat SSet.{u + 1}).obj ((largeLocalizedDiagram.{u, u + 1}
        SSet.uliftFunctor.{u + 1, u} hAe C hP
        (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i)).obj a) ⟶
        (toHoEnrichedCat SSet.{u + 1}).obj D ↦
      (toHoEnrichedCat SSet.{u + 1}).map (toEnrichedLocalization
        (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i)
        (largeFamily (𝒜 := 𝒜) SSet.uliftFunctor.{u + 1, u} (C.obj a.unop))) ≫ φ := by
  have : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{u + 1, u} :=
    preservesColimit_empty_ssetULift.{u, u + 1}
  exact isExcellentModelCategory_kan.{u + 1}.largeLocalizedDiagram_precomp_injective
    SSet.uliftFunctor.{u + 1, u} hAe C hP i e he
    (cofibration_ssetChangeBaseLift_map.{u, u + 1} i hi)
    (weakEquivalence_ssetChangeBaseLift_map.{u, u + 1} e hwe) a D

/-- **HTT Proposition A.3.5.5 (image characterization) for the Kan–Quillen large localized
diagram** formed with the transported interval. -/
theorem kanLargeLocalizedDiagram_precomp_range
    (𝒜 : Type a) [Category.{u} 𝒜] [EnrichedOrdinaryCategory SSet.{u} 𝒜] [ModelCategory 𝒜]
    [Small.{u + 1} 𝒜]
    (hAe : IsEnrichedModelCategory SSet.{u} 𝒜)
    {A : Type u} [PartialOrder A] (C : A ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    [∀ a, ModelCategory (EnrichedFunctorCategory SSet.{u} (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel SSet.{u} (C.obj a) 𝒜)
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E) (e : E ⟶ walkingIsomorphism.{u} SSet.{u})
    (he : i ≫ e = walkingArrowToIsomorphism.{u} SSet.{u})
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i)
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e)
    (a : Aᵒᵖ) (D : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{u + 1, u} :=
      preservesColimit_empty_ssetULift.{u, u + 1}
    Set.range (fun φ :
      (toHoEnrichedCat SSet.{u + 1}).obj ((largeLocalizedDiagram.{u, u + 1}
        SSet.uliftFunctor.{u + 1, u} hAe C hP
        (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i)).obj a) ⟶
        (toHoEnrichedCat SSet.{u + 1}).obj D ↦
      (toHoEnrichedCat SSet.{u + 1}).map (toEnrichedLocalization
        (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i)
        (largeFamily (𝒜 := 𝒜) SSet.uliftFunctor.{u + 1, u} (C.obj a.unop))) ≫ φ) =
    {φ | ∀ w, IsIso ((inducedHoFunctor
        isExcellentModelCategory_kan.{u + 1}.enrichedModel_weakEquivalences φ).map
      (localizedClassifiedEdge
        (largeFamily (𝒜 := 𝒜) SSet.uliftFunctor.{u + 1, u} (C.obj a.unop) w)))} := by
  have : PreservesColimit (Functor.empty.{0} SSet.{u}) SSet.uliftFunctor.{u + 1, u} :=
    preservesColimit_empty_ssetULift.{u, u + 1}
  exact isExcellentModelCategory_kan.{u + 1}.largeLocalizedDiagram_precomp_range
    SSet.uliftFunctor.{u + 1, u} hAe C hP i e he
    (cofibration_ssetChangeBaseLift_map.{u, u + 1} i hi)
    (weakEquivalence_ssetChangeBaseLift_map.{u, u + 1} e hwe) a D

end KanLocalizationRecognition

/-! ### Universe-enlarged HTT Corollary A.3.6.18 for Kan–Quillen simplicial categories -/

/-- **HTT Corollary A.3.6.18 (one-step universe-enlarged Kan–Quillen form, printed p. 905).**
Let `𝒜` be a `u`-combinatorial simplicial model category with `[Small.{u + 1} 𝒜]`, let
`A : Type u` be a poset with top element `⊤`, and let `C : A ⥤ Cat_{SSet.{u}}` be any diagram
exhibiting `C(⊤)` as a homotopy colimit of `C|_{A \ {⊤}}` (with no cofibrancy assumption on the
values `C(a)`).

Enlarging along `SSet.uliftFunctor.{u + 1, u} : SSet.{u} ⥤ SSet.{u + 1}`, the large localized
diagram `a ↦ (J_!(𝒜_f^{C(a)}))[(W_a)⁻¹]` in `Aᵒᵖ ⥤ Cat_{SSet.{u + 1}}` formed with the
transported A.3.5.1 localization interval `liftLocalizationInterval SSet.uliftFunctor i`
(verified as an actual A.3.5.1 interval by `kanTransportLocalizationInterval`) is a homotopy
limit diagram at `⊤` (`IsHomotopyLimit (topCone ...)`). -/
theorem kanLargeLocalizedDiagram_isHomotopyLimit
    (𝒜 : Type a) [Category.{u} 𝒜] [EnrichedOrdinaryCategory SSet.{u} 𝒜] [ModelCategory 𝒜]
    [Small.{u + 1} 𝒜]
    (hA : IsCombinatorialModelCategory.{u} 𝒜) (hAe : IsEnrichedModelCategory SSet.{u} 𝒜)
    {A : Type u} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    [∀ a, ModelCategory (EnrichedFunctorCategory SSet.{u} (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel SSet.{u} (C.obj a) 𝒜)
    {E : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (i : walkingArrow (𝟙_ SSet.{u}) ⟶ E) (e : E ⟶ walkingIsomorphism SSet.{u})
    (he : i ≫ e = walkingArrowToIsomorphism SSet.{u})
    (hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration i)
    (hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence e)
    (hb : letI := isExcellentModelCategory_kan.{u}.enrichedModel
      letI := isExcellentModelCategory_kan.{u}.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable
      (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    letI : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    letI := isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    letI : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{u + 1, u} :=
      preservesColimits_ssetULift.{u, u + 1}
    letI : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, u} :=
      preservesSmallestColimits_of_preservesColimits SSet.uliftFunctor.{u + 1, u}
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{u, u + 1}
      SSet.uliftFunctor.{u + 1, u} hAe C hP
      (liftLocalizationInterval.{u, u + 1} SSet.uliftFunctor.{u + 1, u} i))) := by
  have : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{u + 1, u} :=
    preservesColimits_ssetULift.{u, u + 1}
  exact isExcellentModelCategory_kan.{u}.largeLocalizedDiagram_isHomotopyLimit
    isExcellentModelCategory_kan.{u + 1}
    SSet.uliftFunctor.{u + 1, u} 𝒜 hA hAe C hP i e he hi hwe hb
    changeBaseLift_ssetULift_preservesHomotopyLimit_topCone
    exists_small_stabilityCardinal_kanEnrichedCat

/-- **HTT Corollary A.3.6.18 (one-step universe-enlarged Kan–Quillen form for any A.3.5.1
localization interval in `Cat_{SSet.{u + 1}}`)**: for any A.3.5.1 localization interval
`i' : [1] ⟶ E'`, `e' : E' ⟶ [1]~` chosen directly in `Cat_{SSet.{u + 1}}` (not required to be
transported from `Cat_{SSet.{u}}`), the large localized diagram
`a ↦ (J_!(𝒜_f^{C(a)}))[(W_a)⁻¹]` in `Aᵒᵖ ⥤ Cat_{SSet.{u + 1}}` is a homotopy limit diagram at
`⊤` (`IsHomotopyLimit (topCone ...)`), for `[Small.{u + 1} 𝒜]` and `A : Type u`. -/
theorem kanLargeLocalizedDiagram_isHomotopyLimit_of_interval
    (𝒜 : Type a) [Category.{u} 𝒜] [EnrichedOrdinaryCategory SSet.{u} 𝒜] [ModelCategory 𝒜]
    [Small.{u + 1} 𝒜]
    (hA : IsCombinatorialModelCategory.{u} 𝒜) (hAe : IsEnrichedModelCategory SSet.{u} 𝒜)
    {A : Type u} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{u, u + 1, u} SSet.{u})
    [∀ a, ModelCategory (EnrichedFunctorCategory SSet.{u} (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel SSet.{u} (C.obj a) 𝒜)
    {E' : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}}
    (i' : walkingArrow (𝟙_ SSet.{u + 1}) ⟶ E') (e' : E' ⟶ walkingIsomorphism.{u + 1} SSet.{u + 1})
    (he' : i' ≫ e' = walkingArrowToIsomorphism.{u + 1} SSet.{u + 1})
    (hi' : letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel; Cofibration i')
    (hwe' : letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel; WeakEquivalence e')
    (hb : letI := isExcellentModelCategory_kan.{u}.enrichedModel
      letI := isExcellentModelCategory_kan.{u}.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C)) :
    letI := isExcellentModelCategory_kan.{u + 1}.enrichedModel
    letI := isExcellentModelCategory_kan.{u + 1}.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable
      (C := EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1})
    letI : HasLimitsOfSize.{u, u} (EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1}) :=
      hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
    letI := isExcellentModelCategory_kan.{u + 1}.hasColimitsOfSize_enrichedCat
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{u, u + 1}
      SSet.uliftFunctor.{u + 1, u} hAe C hP i')) := by
  have : PreservesColimitsOfSize.{u, u} SSet.uliftFunctor.{u + 1, u} :=
    preservesColimits_ssetULift.{u, u + 1}
  -- Choose an A.3.5.1 localization interval in `Cat_{SSet.{u}}` by model factorization.
  let d :=
    letI := isExcellentModelCategory_kan.{u}.enrichedModel
    MorphismProperty.factorizationData
      (cofibrations (EnrichedCat.{u, u + 1, u} SSet.{u}))
      (trivialFibrations (EnrichedCat.{u, u + 1, u} SSet.{u}))
      (walkingArrowToIsomorphism.{u} SSet.{u})
  have hi : letI := isExcellentModelCategory_kan.{u}.enrichedModel; Cofibration d.i := by
    let := isExcellentModelCategory_kan.{u}.enrichedModel
    exact (cofibration_iff _).2 d.hi
  have hwe : letI := isExcellentModelCategory_kan.{u}.enrichedModel; WeakEquivalence d.p := by
    let := isExcellentModelCategory_kan.{u}.enrichedModel
    exact (weakEquivalence_iff _).2 d.hp.2
  exact isExcellentModelCategory_kan.{u}.largeLocalizedDiagram_isHomotopyLimit_of_interval
    isExcellentModelCategory_kan.{u + 1} SSet.uliftFunctor.{u + 1, u} 𝒜 hA hAe C hP
    d.i d.p d.fac hi hwe
    (cofibration_ssetChangeBaseLift_map.{u, u + 1} d.i hi)
    (weakEquivalence_ssetChangeBaseLift_map.{u, u + 1} d.p hwe)
    i' e' he' hi' hwe' hb
    changeBaseLift_ssetULift_preservesHomotopyLimit_topCone
    exists_small_stabilityCardinal_kanEnrichedCat

end

end HigherToposTheory.EnrichedModel
