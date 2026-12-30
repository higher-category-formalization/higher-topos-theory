module

public import HigherToposTheory.Chapter5.IndAmbientCones
public import HigherToposTheory.Chapter5.IndFreeCocompletion
public import HigherToposTheory.Chapter5.KappaClosed
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactColimitClosure
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter3.MarkedCartesianMappingSimplexEquivalence
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter5.ContinuousFunctorLimits
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Ind-objects as a free cocompletion relative to `κ`-small colimits

[HTT Example 5.3.6.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=433), April 2017, printed
p. 415.

Let `κ` be a regular cardinal and let `C` be a small `∞`-category with `κ`-small colimits. The
Yoneda embedding `C ⟶ Ind_κ(C)` freely adjoins all small colimits, subject to the relation that the
`κ`-small colimits of `C` stay colimits: in the notation of HTT Definition 5.3.6.5, `Ind_κ(C)` is
`P^{𝒦'}_{𝒦}(C)` for `𝒦` the class of `κ`-small simplicial sets and `𝒦'` the class of all small ones.

* `admitsColimitsIndexedBy_smallShapes_indObjects`: `Ind_κ(C)` has small colimits.
* `preservesColimitsIndexedBy_indYonedaEmbedding`: the Yoneda embedding preserves `κ`-small
  colimits.
* `preservesColimitsIndexedBy_smallShapes_indObjects_iff`: a functor out of `Ind_κ(C)` preserves
  small colimits exactly when it is `κ`-continuous and its restriction to `C` preserves `κ`-small
  colimits.
* `isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed` is the universal property, and
  `isFreeCocompletion_smallShapes_iff_exists_categoricalEquivalence` compares any other map with the
  same universal property with the Yoneda embedding into `Ind_κ(C)`.

## The proof

HTT deduces the example from Theorem 5.5.1.1, by which `Ind_κ(C)` is an accessible localization of
the presheaves `P(C)`, and from Proposition 5.5.1.9. We use neither statement.

A small diagram in `C` is the union of its `κ`-small subdiagrams. These have colimits in `C`, which
are colimits in `Ind_κ(C)`, and they form a `κ`-filtered diagram. So the small diagrams of
representable objects have colimits in `Ind_κ(C)`, and the Yoneda embedding extends to a functor
`R : P(C) ⟶ Ind_κ(C)` which preserves small colimits. The restriction of `R` to `Ind_κ(C)` is
`κ`-continuous and extends the Yoneda embedding, so it is homotopic to the identity by Example
5.3.6.7. Hence the colimit of any small diagram in `Ind_κ(C)` is the image under `R` of its colimit
in `P(C)`.

If `f` is `κ`-continuous and its restriction to `C` preserves `κ`-small colimits, then by the same
decomposition `f` preserves the colimits of small diagrams of representable objects. So `R ≫ f` is a
left Kan extension of its restriction to the representable presheaves and preserves small colimits,
and then so does `f`. This last step follows the proof of HTT Proposition 5.5.1.9 in
`HigherToposTheory.Chapter5.ColimitPreservationOnCompacts`, whose lemma on `κ`-small subdiagrams is
used here. With `C` in place of the `κ`-compact objects of `Ind_κ(C)` no idempotent completion
occurs, also for `κ = ω`.

## Universes

The category `C` lies in `SSet.{u}` and `κ` is a cardinal in universe `u`, so `κ`-small simplicial
sets are `u`-small. `Ind_κ(C)` and the targets of the universal property lie in `SSet.{u + 1}`. The
relations are stated for the lift of `C` to `SSet.{u + 1}`; by
`preservesColimitsIndexedBy_isKappaSmall_lift_iff` they are the `κ`-small colimits of `C` itself.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsKappaSmall cocartesianFibrations_of_isTerminal)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension

private theorem isColimitDiagram_comp_assoc_iff {K X Y Z : SSet.{v}} (c : simplicialRightCone K ⟶ X)
    (f : X ⟶ Y) (g : Y ⟶ Z) : IsColimitDiagram ((c ≫ f) ≫ g) ↔ IsColimitDiagram (c ≫ f ≫ g) :=
  Iff.of_eq (congrArg (IsColimitDiagram (K := K)) (Category.assoc c f g))

/-! ### Colimits assembled from `κ`-small subdiagrams -/

open DiagramDecomposition in
set_option backward.isDefEq.respectTransparency false in
/-- Let `D` have small `κ`-filtered colimits. A small diagram in `D` has a colimit if each of its
`κ`-small subdiagrams has one. -/
private theorem exists_colimit_of_smallSubcomplexes {D K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    {κ : Cardinal.{w}} (hD : HasSmallKappaFilteredColimits.{v, w, u} D κ) (p : K ⟶ D)
    (hstage : ∀ V : SmallSubcomplex K κ, ∃ q : simplicialRightCone V.val.toSSet ⟶ D,
      simplicialRightConeDiagram.app V.val.toSSet ≫ q = V.val.ι ≫ p ∧ IsColimitDiagram q) :
    ∃ c : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ c = p ∧
      IsColimitDiagram c := by
  have := hD.quasicategory
  have hκ := hD.isRegular
  let T := subcomplexDiagram (smallSubcomplexFamily K κ)
  choose q hq hqc using hstage
  obtain ⟨r, hr, hcones⟩ := exists_decomposition_extension T p q hq hqc
  have hrc (V : SmallSubcomplex K κ) : IsColimitDiagram (coneMap T V ≫ r) :=
    (hcones V).symm ▸ hqc V
  have := small_nerve_smallSubcomplex.{u} K κ
  obtain ⟨c, hc, hcc⟩ := hD.exists_colimit (SmallSubcomplex.isKappaFiltered_nerve hκ)
    (nerveInclusion T ≫ r)
  obtain ⟨h₀, h₁⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
  let c' := (simplicialUndercategoryVertexEquiv _).symm ⟨c, hc⟩
  have hc' : IsInfinityColimit _ c' :=
    (isInfinityColimit_iff_isColimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])
  obtain ⟨b, -, hb⟩ := (exists_colimit_at_iff_of_simplexLiftConditions T p r hr hrc h₀ h₁
    ((simplicialUndercategoryProjection _).app (op ⦋0⦌) c')).2
      ⟨c', rfl, (isInfinityColimit_iff_isHInitial _ c').1 hc'⟩
  exact ⟨_, (simplicialUndercategoryVertexEquiv p b).property,
    (isInfinityColimit_iff_isColimitDiagram p b).1 ((isInfinityColimit_iff_isHInitial p b).2 hb)⟩

/-- A diagram has a colimit if its restriction along a cofinal map has one. -/
private theorem exists_colimit_of_isCofinal {K L D : SSet.{v}} [D.Quasicategory] {i : L ⟶ K}
    (hi : IsCofinal i) (g : K ⟶ D) (h : ∃ s : simplicialRightCone L ⟶ D,
      simplicialRightConeDiagram.app L ≫ s = i ≫ g ∧ IsColimitDiagram s) :
    ∃ q : simplicialRightCone K ⟶ D, simplicialRightConeDiagram.app K ≫ q = g ∧
      IsColimitDiagram q := by
  obtain ⟨s, hs, hc⟩ := h
  let : (⊤_ SSet.{v}).Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  obtain ⟨q, hq, _, hqc⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    (terminal.from D) ((isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isTerminal _ terminalIsTerminal))
    hi g (terminal.from _) (terminalIsTerminal.hom_ext _ _)
    ⟨s, hs, terminalIsTerminal.hom_ext _ _, (isRelativeColimitDiagram_terminal_iff s).2 hc⟩
  exact ⟨q, hq, (isRelativeColimitDiagram_terminal_iff q).1 hqc⟩

/-- A `κ`-small diagram in the lift of an `∞`-category with `κ`-small colimits has a colimit. -/
private theorem exists_colimit_lift_of_isKappaClosed {C : SSet.{u}} {κ : Cardinal.{u}}
    (hC : IsKappaClosed C κ) {K : SSet.{u + 1}} (hK : IsKappaSmall K κ)
    (d : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    ∃ c : simplicialRightCone K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c := by
  have := hC.quasicategory
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  have := small_of_isKappaSmall hK
  let e := IndAmbient.shrinkLiftIso.{u, u + 1} K
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  obtain ⟨c, hbase, hc⟩ := hC.exists_colimitDiagram
    ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ _).1 (hK.of_mono e.hom))
    (ff.preimage (e.hom ≫ d))
  have h : simplicialRightConeDiagram.app _ ≫ IndAmbient.liftCone.{u, u + 1} c = e.hom ≫ d :=
    (IndAmbient.liftCone_diagram.{u, u + 1} c).trans
      ((congrArg (SSet.uliftFunctor.{u + 1, u}).map hbase).trans (ff.map_preimage _))
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} c, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c).2 hc)⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc]
  exact (congrArg (e.inv ≫ ·) h).trans (e.inv_hom_id_assoc d)

section

variable {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{u}}

/-- A functor on the lift of `C` preserves `κ`-small colimits if and only if it preserves the lifts
of the colimit cones in `C` on `κ`-small simplicial sets in the universe of `C`. -/
theorem preservesColimitsIndexedBy_isKappaSmall_lift_iff {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) f ↔
      ∀ ⦃J : SSet.{u}⦄, IsKappaSmall J κ → ∀ q : simplicialRightCone J ⟶ C, IsColimitDiagram q →
        IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} q ≫ f) := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  refine ⟨fun h J hJ q hq ↦
    h ((LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff J κ).2 hJ) _
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q).2 hq), fun h K hK c hc ↦ ?_⟩
  have := small_of_isKappaSmall hK
  obtain ⟨J, _, e, q, hq⟩ := exists_cone_descent.{u, u} c
  have he := isCofinal_of_isIso e.hom
  refine (isColimitDiagram_restrict_iff he (c ≫ f)).2 ((isColimitDiagram_comp_assoc_iff _ c f).1 ?_)
  have hqc : IsColimitDiagram q := by
    rw [← IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q, hq]
    exact (isColimitDiagram_restrict_iff he c).1 hc
  have hJ := (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff _ _).1 (hK.of_mono e.hom)
  exact (congrArg (fun t ↦ IsColimitDiagram (t ≫ f)) hq).mp (h hJ q hqc)

/-- The Yoneda embedding `C ⟶ Ind_κ(C)` preserves the `κ`-small colimits which exist in `C`
(**HTT Proposition 5.3.5.14**). -/
theorem preservesColimitsIndexedBy_indYonedaEmbedding (hκ : κ.IsRegular) :
    PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ) (indYonedaEmbedding C κ hκ) :=
  fun _ hK _ hc ↦ isColimitDiagram_yoneda_indObjects_of_lift hκ (indYonedaEmbedding_ι C κ hκ) hK hc

/-- If `C` has `κ`-small colimits, then every small diagram of representable objects has a colimit
in `Ind_κ(C)`. -/
private theorem exists_colimit_yoneda_indObjects (hC : IsKappaClosed C κ) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (d : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) :
    ∃ c : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1}),
      simplicialRightConeDiagram.app K ≫ c = d ≫ indYonedaEmbedding C κ hC.isRegular ∧
        IsColimitDiagram c := by
  refine exists_colimit_of_smallSubcomplexes.{u}
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hC.isRegular) _ fun V ↦ ?_
  obtain ⟨c, hbase, hc⟩ := exists_colimit_lift_of_isKappaClosed hC V.property (V.val.ι ≫ d)
  refine ⟨c ≫ indYonedaEmbedding C κ hC.isRegular, ?_,
    preservesColimitsIndexedBy_indYonedaEmbedding hC.isRegular V.property c hc⟩
  rw [← Category.assoc, hbase, Category.assoc]

/-- If `C` has `κ`-small colimits, the Yoneda embedding into `Ind_κ(C)` extends to a functor on all
presheaves which preserves small colimits. -/
private theorem exists_presheafExtension (hC : IsKappaClosed C κ) :
    ∃ R : printedPresheaves C ⟶ (indObjects C κ : SSet.{u + 1}),
      PresheafUniversalProperty.PreservesSmallColimits R ∧
      printedYonedaEmbedding C ≫ R = indYonedaEmbedding C κ hC.isRegular := by
  let X : SSet.{u + 1} := indObjects C κ
  let P := printedYonedaRepresentativeVertices C
  let g₀ : (printedYonedaRepresentables C : SSet.{u + 1}) ⟶ X :=
    Subcomplex.lift (printedYonedaRepresentables C).ι (range_le_fullSubcategory_of_vertices _ _ (by
      rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := (mem_fullSubcategory_obj_zero _ _).1 hx
      exact isIndObject_printedYonedaVertex_indKanExtension hC.isRegular y.down))
  have hg₀ : g₀ ≫ (indObjects C κ).ι = (printedYonedaRepresentables C).ι := Subcomplex.lift_ι _ _
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations (terminal.from X) :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared _).2
        (cocartesianFibrations_of_isTerminal _ terminalIsTerminal)).quasicategoryIsofibrations
  obtain ⟨R, hR⟩ := (exists_pointwiseRelativeLeftKanExtension_iff P g₀ (terminal.from X)
    (terminal.from (printedPresheaves C)) hp (terminalIsTerminal.hom_ext _ _)).2 (fun F ↦ by
      have aux (z : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C) (hz : z = SSet.const F) :
          ∃ q : simplicialRightCone (relativeLink (printedYonedaRepresentables C).ι z) ⟶ X,
            simplicialRightConeDiagram.app _ ≫ q =
              linkProjection (printedYonedaRepresentables C).ι z ≫ g₀ ∧ IsColimitDiagram q := by
        subst z
        have := printedYonedaDensityIndex_degreewiseSmall C F
        refine exists_colimit_of_isCofinal (isCofinal_of_isCategoricalEquivalence
          (.of_categoricalEquivalences _
            (categoricalEquivalences_printedYonedaDensityToRepresentables_any C F))) _ ?_
        obtain ⟨s, hs, hc⟩ := exists_colimit_yoneda_indObjects hC
          (linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) F))
        refine ⟨s, hs.trans ?_, hc⟩
        apply (cancel_mono (indObjects C κ).ι).1
        simp only [Category.assoc, hg₀, indYonedaEmbedding_ι]
        exact ((linkPostcomp_projection_assoc ((Category.comp_id _).trans
          (toFullVertexImage_ι (printedYonedaEmbedding C)).symm) (Category.comp_id _) _).trans
            (congrArg (linkProjection _ _ ≫ ·) (toFullVertexImage_ι _))).symm
      obtain ⟨q, hq, hc⟩ := aux _ (SSet.yonedaEquiv_symm_zero F)
      exact ⟨q, hq, terminalIsTerminal.hom_ext _ _,
        (FullInclusionKanExtension.absolute_iff_relative q).2 hc⟩)
  refine ⟨R, PresheafUniversalProperty.preservesSmallColimits_of_isPointwiseLeftKan C fun x ↦
    (FullInclusionKanExtension.absolute_iff_relative _).1 (hR.pointwise x), ?_⟩
  rw [← toFullVertexImage_ι (printedYonedaEmbedding C), Category.assoc]
  apply (cancel_mono (indObjects C κ).ι).1
  refine (congrArg (fun t ↦ (toFullVertexImage _ ≫ t) ≫ (indObjects C κ).ι) hR.prefix_eq).trans ?_
  rw [Category.assoc, hg₀, indYonedaEmbedding_ι]
  exact toFullVertexImage_ι _

/-- A functor `P(C) ⟶ Ind_κ(C)` under `C` which preserves small colimits is a left inverse of the
inclusion. -/
private theorem areHomotopic_ι_comp_presheafExtension (hκ : κ.IsRegular)
    {R : printedPresheaves C ⟶ (indObjects C κ : SSet.{u + 1})}
    (hR : PresheafUniversalProperty.PreservesSmallColimits R)
    (hj : printedYonedaEmbedding C ≫ R = indYonedaEmbedding C κ hκ) :
    AreHomotopic ((indObjects C κ).ι ≫ R) (𝟙 _) := by
  have hX := hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ
  have hι := isSmallKappaContinuous_indObjects_ι C κ hκ
  refine (isFreeCocompletion_indYonedaEmbedding C hκ).areHomotopic_of_comp
    (admitsColimitsIndexedBy_indObjects C hκ) ?_ (.id _ _) ?_
  · refine (preservesColimitsIndexedBy_smallFilteredShapes_iff hX _).2
      ⟨hX, inferInstance, fun hK c hc ↦ ?_⟩
    exact (isColimitDiagram_comp_assoc_iff _ _ _).1 (hR _ (hι.preserves_colimit hK c hc))
  · rw [← Category.assoc, indYonedaEmbedding_ι, hj, Category.comp_id]
    exact .refl _

/-- Let `C` be a small `∞`-category with `κ`-small colimits. Then `Ind_κ(C)` has all small
colimits. -/
theorem admitsColimitsIndexedBy_smallShapes_indObjects (hC : IsKappaClosed C κ) :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1} (indObjects C κ : SSet.{u + 1}) := by
  intro K hK d
  have : FunctorToTypes.Small.{u} K := hK
  obtain ⟨R, hR, hj⟩ := exists_presheafExtension hC
  obtain ⟨q, hq, hqc⟩ : ∃ q : simplicialRightCone K ⟶ printedPresheaves C,
      simplicialRightConeDiagram.app K ≫ q = d ≫ (indObjects C κ).ι ∧ IsColimitDiagram q :=
    exists_colimitDiagram_functorSpaces _
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_inl _ _
  obtain ⟨c, hbase, hc⟩ := exists_homotopic_extension_of_base (simplicialRightConeDiagram.app K)
    (q ≫ R) (b := d) (by
      have h := (areHomotopic_ι_comp_presheafExtension hC.isRegular hR hj).comp_left d
      rw [← Category.assoc, hq, Category.assoc]
      rwa [Category.comp_id] at h)
  exact ⟨c, hbase, (isColimitDiagram_iff_of_areHomotopic hc).1 (hR q hqc)⟩

/-- Let `C` be a small `∞`-category with `κ`-small colimits. A functor out of `Ind_κ(C)` preserves
small colimits if and only if it is `κ`-continuous and its restriction to `C` preserves `κ`-small
colimits. Nothing is assumed about colimits in the target. -/
theorem preservesColimitsIndexedBy_smallShapes_indObjects_iff (hC : IsKappaClosed C κ)
    {D : SSet.{u + 1}} [D.Quasicategory] (f : (indObjects C κ : SSet.{u + 1}) ⟶ D) :
    PreservesColimitsIndexedBy smallShapes.{u, u + 1} f ↔
      PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, u} κ) f ∧
        PreservesColimitsIndexedBy (fun K ↦ IsKappaSmall K κ)
          (indYonedaEmbedding C κ hC.isRegular ≫ f) := by
  have hκ := hC.isRegular
  have hX := hasSmallKappaFilteredColimits_indObjects_indKanExtension C κ hκ
  refine ⟨fun h ↦ ⟨fun K hK ↦ h hK.1, fun K hK c hc ↦ ?_⟩, fun ⟨hf, hj⟩ ↦ ?_⟩
  · exact (isColimitDiagram_comp_assoc_iff _ _ _).1 (h (small_of_isKappaSmall hK) _
      (preservesColimitsIndexedBy_indYonedaEmbedding hκ hK c hc))
  replace hf := (preservesColimitsIndexedBy_smallFilteredShapes_iff hX f).1 hf
  obtain ⟨R, hR, hy⟩ := exists_presheafExtension hC
  -- Colimits of small diagrams of representable objects are preserved.
  have hdiag {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
      (c : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1})) (hc : IsColimitDiagram c)
      (hbase : simplicialRightConeDiagram.app K ≫ c = p ≫ indYonedaEmbedding C κ hκ) :
      IsColimitDiagram (c ≫ f) := by
    refine isColimitDiagram_comp_of_smallSubcomplexes hκ
      (fun hJ c hc ↦ hf.preserves_colimit hJ c hc) c hc fun V ↦ ?_
    obtain ⟨q, hq, hqc⟩ := exists_colimit_lift_of_isKappaClosed hC V.property (V.val.ι ≫ p)
    refine ⟨q ≫ indYonedaEmbedding C κ hκ, ?_,
      preservesColimitsIndexedBy_indYonedaEmbedding hκ V.property q hqc, ?_⟩
    · rw [← Category.assoc, hq, hbase, Category.assoc]
    · exact (isColimitDiagram_comp_assoc_iff _ _ _).2 (hj V.property q hqc)
  -- Hence `R ≫ f` is a left Kan extension of its restriction to the representable presheaves.
  have hRf : PresheafUniversalProperty.PreservesSmallColimits (R ≫ f) := by
    apply PresheafUniversalProperty.preservesSmallColimits_of_isPointwiseLeftKan C
    intro F
    have := printedYonedaDensityIndex_degreewiseSmall C F
    have h := hdiag (linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) F))
      (printedYonedaDensityCone C F ≫ R)
      (hR _ (isColimitDiagram_printedYonedaDensityCone C F)) (by
        rw [← hy, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ R) (linkEvaluation_inl ..))
    change IsColimitDiagram (linkEvaluation (printedYonedaRepresentables C).ι
      (SSet.yonedaEquiv.symm F) ≫ R ≫ f)
    rw [SSet.yonedaEquiv_symm_zero]
    apply (isColimitDiagram_restrict_iff (isCofinal_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _
        (categoricalEquivalences_printedYonedaDensityToRepresentables_any C F))) _).2
    have he := congrArg (· ≫ R ≫ f) (printedYonedaDensityToRepresentables_evaluation C F)
    simp only [Category.assoc] at he h
    exact (congrArg (IsColimitDiagram (K := printedYonedaDensityIndex C F)) he).mpr h
  intro K hK c hc
  have : FunctorToTypes.Small.{u} K := hK
  obtain ⟨q, hq, hqc⟩ : ∃ q : simplicialRightCone K ⟶ printedPresheaves C,
      simplicialRightConeDiagram.app K ≫ q =
        (simplicialRightConeDiagram.app K ≫ c) ≫ (indObjects C κ).ι ∧ IsColimitDiagram q :=
    exists_colimitDiagram_functorSpaces _
  have h : AreHomotopic (q ≫ R) c := areHomotopic_cones_of_base (hR q hqc) hc (by
    have h := (areHomotopic_ι_comp_presheafExtension hκ hR hy).comp_left
      (simplicialRightConeDiagram.app K ≫ c)
    rw [Category.comp_id] at h
    rw [← Category.assoc, hq]
    simpa only [Category.assoc] using h)
  exact (isColimitDiagram_iff_of_areHomotopic (h.comp_right f)).1
    ((isColimitDiagram_comp_assoc_iff _ _ _).2 (hRf q hqc))

/-! ### The universal property -/

/-- Let `C` have `κ`-small colimits and let `D` have small colimits. Composition with the Yoneda
embedding `C ⟶ Ind_κ(C)` is an equivalence from the functors `Ind_κ(C) ⟶ D` which preserve small
colimits to the functors `C ⟶ D` which preserve `κ`-small colimits. -/
theorem exists_smallColimit_restriction_equivalence (hC : IsKappaClosed C κ) {D : SSet.{u + 1}}
    [D.Quasicategory] (hD : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} D) :
    ∃ r : (functorsPreservingColimits smallShapes.{u, u + 1} (indObjects C κ : SSet.{u + 1}) D :
        SSet.{u + 1}) ⟶ functorsPreservingColimits (fun K ↦ IsKappaSmall K κ)
          ((SSet.uliftFunctor.{u + 1, u}).obj C) D,
      r ≫ (functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) _ D).ι =
        (functorsPreservingColimits smallShapes.{u, u + 1} _ D).ι ≫
          (pre (indYonedaEmbedding C κ hC.isRegular)).app D ∧
      categoricalEquivalences r := by
  have hκ := hC.isRegular
  let X : SSet.{u + 1} := indObjects C κ
  let j := indYonedaEmbedding C κ hκ
  let A := functorsPreservingColimits (smallFilteredShapes.{u, u + 1, u} κ) X D
  let S := functorsPreservingColimits smallShapes.{u, u + 1} X D
  let B := functorsPreservingColimits (fun K ↦ IsKappaSmall K κ)
    ((SSet.uliftFunctor.{u + 1, u}).obj C) D
  let F : (A : SSet.{u + 1}) ⟶ (ihom _).obj D := A.ι ≫ (pre j).app D
  have hF : categoricalEquivalences F := categoricalEquivalences_kappaContinuous_restriction C hκ
    ⟨inferInstance, hκ, fun {K} hK _ d ↦ hD (K := K) hK d⟩
  let : (A : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  -- The small-colimit-preserving functors as a full subcategory of the `κ`-continuous ones.
  let P : ObjectProperty (A : SSet.{u + 1}).HomotopyCategory := fun x ↦
    F.app (op ⦋0⦌) (HomotopyCategory.objEquiv x) ∈ B.obj (op ⦋0⦌)
  have hP (x : (A : SSet.{u + 1}) _⦋0⦌) : F.app (op ⦋0⦌) x ∈ B.obj (op ⦋0⦌) ↔
      x.val ∈ S.obj (op ⦋0⦌) := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv X D).surjective x
    rw [functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx
    change ((pre j).app D).app _ (functionSpaceVertexEquiv X D f) ∈ _ ↔ _
    rw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_mem_functorsPreservingColimits,
      functionSpaceVertexEquiv_mem_functorsPreservingColimits,
      preservesColimitsIndexedBy_smallShapes_indObjects_iff hC]
    exact (and_iff_right hx).symm
  let g : (fullSubcategory A P : SSet.{u + 1}) ⟶ B :=
    Subcomplex.lift ((fullSubcategory A P).ι ≫ F) (range_le_fullSubcategory_of_vertices _ _
      fun x ↦ (mem_fullSubcategory_obj_zero _ _).1
        ((mem_fullSubcategory_obj_zero P _).1 x.property))
  have hg : g ≫ B.ι = (fullSubcategory A P).ι ≫ F := Subcomplex.lift_ι _ _
  have hgw : categoricalEquivalences g := categoricalEquivalence_of_fullSubcategory_square P _ F hF
    g hg (fun x hx ↦ (mem_fullSubcategory_obj_zero _ _).2 hx)
    (saturated PreservesColimitsIndexedBy.of_areHomotopic)
  have hSA (x : ((ihom X).obj D) _⦋0⦌) (hx : x ∈ S.obj (op ⦋0⦌)) : x ∈ A.obj (op ⦋0⦌) := by
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv X D).surjective x
    rw [functionSpaceVertexEquiv_mem_functorsPreservingColimits] at hx ⊢
    exact fun K hK q hq ↦ hx hK.1 q hq
  let a : (S : SSet.{u + 1}) ⟶ A := Subcomplex.lift S.ι (range_le_fullSubcategory_of_vertices _ _
    fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 (hSA x.val x.property))
  have ha : a ≫ A.ι = S.ι := Subcomplex.lift_ι _ _
  let b : (S : SSet.{u + 1}) ⟶ fullSubcategory A P :=
    Subcomplex.lift a (range_le_fullSubcategory_of_vertices _ _ fun x ↦ (hP _).2 x.property)
  have hb : b ≫ (fullSubcategory A P).ι = a := Subcomplex.lift_ι _ _
  let b' : (fullSubcategory A P : SSet.{u + 1}) ⟶ S :=
    Subcomplex.lift ((fullSubcategory A P).ι ≫ A.ι) (range_le_fullSubcategory_of_vertices _ _
      fun x ↦ (mem_fullSubcategory_obj_zero _ _).1
        ((hP x.val).1 ((mem_fullSubcategory_obj_zero P _).1 x.property)))
  have hb' : b' ≫ S.ι = (fullSubcategory A P).ι ≫ A.ι := Subcomplex.lift_ι _ _
  have : IsIso b := by
    refine ⟨b', ?_, ?_⟩
    · rw [← cancel_mono S.ι, Category.assoc, hb', ← Category.assoc, hb, ha, Category.id_comp]
    · rw [← cancel_mono (fullSubcategory A P).ι, ← cancel_mono A.ι, Category.assoc b' b, hb,
        Category.assoc, ha, hb', Category.id_comp]
  refine ⟨b ≫ g, ?_, categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hgw⟩
  rw [Category.assoc, hg, ← Category.assoc, hb]
  change a ≫ A.ι ≫ _ = _
  rw [← Category.assoc, ha]

/-- **HTT Example 5.3.6.8.** Let `κ` be a regular cardinal and `C` a small `∞`-category with
`κ`-small colimits. The Yoneda embedding `C ⟶ Ind_κ(C)` freely adjoins all small colimits, subject
to the relation that the colimit diagrams in `C` indexed by `κ`-small simplicial sets become colimit
diagrams. In the notation of HTT Definition 5.3.6.5 it exhibits `Ind_κ(C)` as `P^{𝒦'}_{𝒦}(C)`, where
`𝒦` consists of the `κ`-small and `𝒦'` of all small simplicial sets. -/
theorem isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed (hC : IsKappaClosed C κ) :
    IsFreeCocompletion smallShapes.{u, u + 1} {x | IsKappaSmall x.1 κ ∧ IsColimitDiagram x.2}
      (indYonedaEmbedding C κ hC.isRegular) := by
  refine ⟨inferInstance, admitsColimitsIndexedBy_smallShapes_indObjects hC, fun D _ hD ↦ ?_⟩
  let R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj C) :=
    {x | IsKappaSmall x.1 κ ∧ IsColimitDiagram x.2}
  have h : functorsCarryingToColimits R D =
      functorsPreservingColimits (fun K ↦ IsKappaSmall K κ) _ D := by
    refine congrArg (fullSubcategory _) (funext fun x ↦ propext ?_)
    exact ⟨fun h K hK q hq ↦ h q ⟨hK, hq⟩, fun h K q hq ↦ h hq.1 q hq.2⟩
  change ∃ r : _ ⟶ (functorsCarryingToColimits R D : SSet.{u + 1}), _
  rw [h]
  exact exists_smallColimit_restriction_equivalence hC hD

/-- **HTT Example 5.3.6.8**, the canonical equivalence. A map from `C` to an `∞`-category `P` freely
adjoins small colimits relative to the `κ`-small ones if and only if there is an equivalence
`Ind_κ(C) ⟶ P` under `C`, up to homotopy. -/
theorem isFreeCocompletion_smallShapes_iff_exists_categoricalEquivalence (hC : IsKappaClosed C κ)
    {P : SSet.{u + 1}} [P.Quasicategory] (j : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ P) :
    IsFreeCocompletion smallShapes.{u, u + 1} {x | IsKappaSmall x.1 κ ∧ IsColimitDiagram x.2} j ↔
      ∃ e : (indObjects C κ : SSet.{u + 1}) ⟶ P, categoricalEquivalences e ∧
        AreHomotopic (indYonedaEmbedding C κ hC.isRegular ≫ e) j :=
  (isFreeCocompletion_indYonedaEmbedding_of_isKappaClosed hC).iff_exists_categoricalEquivalence j

end

end

end HigherToposTheory
