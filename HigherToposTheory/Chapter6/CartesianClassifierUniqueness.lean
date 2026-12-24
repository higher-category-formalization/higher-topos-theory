module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter3.EquivalentCartesianFibrations
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
public import HigherToposTheory.Chapter6.UniversalColimitsClassification
public import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
public import HigherToposTheory.Chapter6.UnstraighteningCorrespondences
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter3.MarkedLabelDiagrams
import HigherToposTheory.Chapter3.FullyFaithfulNerve
import HigherToposTheory.Chapter3.PrescribedVertexHomotopies
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter6.FunctorFamilies
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Uniqueness of the functor classifying a Cartesian fibration

This file formalizes
[HTT Remark 3.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=229) (April 9, 2017,
printed p. 211, PDF p. 229) for Cartesian fibrations. `Cat_∞ᵒᵖ` is `ambientOppositeCatInfinity`.

* `areHomotopic_iff_pullbacks_equivalent`: two functors to `Cat_∞ᵒᵖ` are homotopic if and only if
  the pullbacks of the universal Cartesian fibration along them are equivalent over the source.
* `ClassifiesCartesianFibration.areHomotopic`: the functor that classifies a Cartesian fibration in
  the sense of HTT Definition 3.3.2.2 is unique up to homotopy.
* Statement (∗): `exists_classifiesCartesianFibration_kappa_iff` says that a Cartesian fibration of
  small simplicial sets is classified by a functor to `Cat_∞(κ)ᵒᵖ` if and only if its fibers are
  essentially `κ`-small, and `ClassifiesCartesianFibration.areHomotopic_kappa` is the uniqueness.
* Statement (∗'): `exists_classifiesLargeCartesianFibration_iff` says that a Cartesian fibration of
  simplicial sets in the larger universe is classified by a functor to `Cat_∞ᵒᵖ` if and only if its
  fibers are essentially small, and `ClassifiesLargeCartesianFibration.areHomotopic` is the
  uniqueness.
* `IsUniversalCartesianFibration.exists_equivalence`: the property (∗') determines `Cat_∞ᵒᵖ` and
  the universal Cartesian fibration up to equivalence.

## Method

Let `χ₀` and `χ₁` classify `p`. The two diagrams of quasicategories that they give receive pointwise
equivalences from one diagram `R` (`exists_common_diagram`). The values of `R` lie in the larger
universe, so `R` is a functor to an enlargement of the simplicial category of small quasicategories.
There the equivalences of diagrams are enriched transformations, so `χ₀` and `χ₁` become homotopic
to the functor given by `R`. The enlargement is fully faithful, so `χ₀` and `χ₁` are homotopic.

For the existence, `R` is a straightening of `p`. Its values are equivalent to the fibers, so the
functor given by `R` is homotopic to one with values in small quasicategories
(`exists_areHomotopic_of_vertices`), which lifts to `Cat_∞ᵒᵖ`.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section Pullbacks

variable {S : SSet.{u}} {D : SmallSimplicialCategory.{u}}

/-- The projection over the coherent nerve of `D` given by a marked diagram on `D`. -/
abbrev nerveProjection (E : MarkedSimplicialPresheafDiagram D) :
    ((coherentMarkedUnstraighteningFunctor (coherentRealizationAdjunction.counit.app D)).obj
      E).left.obj ⟶ simplicialNerveFunctor.obj D :=
  unstraighteningProjection (coherentRealizationAdjunction.counit.app D) E

/-- The pullback of the projection given by a diagram along a map to the coherent nerve is the
unstraightening of the restricted diagram. -/
theorem nerveProjection_pullback_equivalent (E : MarkedSimplicialPresheafDiagram D)
    (Φ : coherentRealization.obj S ⟶ D) :
    ∃ e : pullback (nerveProjection E) (coherentRealizationAdjunction.homEquiv S D Φ) ≅
        ((coherentMarkedUnstraighteningFunctor (𝟙 _)).obj
          ((MarkedSimplicialPresheafDiagram.restrict Φ).obj E)).left.obj,
      e.hom ≫ unstraighteningProjection (𝟙 _)
        ((MarkedSimplicialPresheafDiagram.restrict Φ).obj E) = pullback.snd _ _ := by
  let χ := coherentRealizationAdjunction.homEquiv S D Φ
  let ψ := coherentRealizationAdjunction.counit.app D
  have h : coherentRealization.map χ ≫ ψ = 𝟙 _ ≫ Φ := by
    rw [Category.id_comp]
    exact (coherentRealizationAdjunction.homEquiv_counit _ _ χ).symm.trans
      (Equiv.symm_apply_apply _ _)
  let e := (forgetMarkedPullbackIso χ ((coherentMarkedUnstraighteningFunctor ψ).obj E)).symm ≪≫
    (MarkedSSet.forgetOver S).mapIso
      ((coherentMarkedUnstraighteningPullbackIso χ Φ (𝟙 _) ψ h).app E)
  exact ⟨(Over.forget _).mapIso e, Over.w e.hom⟩

/-- A map to a coherent nerve is the unit followed by the nerve of its transpose. -/
private theorem unit_comp_nerve (Φ : coherentRealization.obj S ⟶ D) :
    coherentRealizationAdjunction.homEquiv S D Φ =
      coherentRealizationAdjunction.unit.app S ≫ simplicialNerveFunctor.map Φ :=
  coherentRealizationAdjunction.homEquiv_unit S D Φ

end Pullbacks

instance quasicategory_ambientOppositeCatInfinity :
    ambientOppositeCatInfinity.{v}.Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{v + 1} ambientOppositeQuasicategories.{v}) _ _
    ambientOppositeQuasicategories_kanComplex

/-- The pullback of the universal Cartesian fibration along a map is a Cartesian fibration. -/
theorem isCartesianFibration_ambientPullback {S : SSet.{v + 1}}
    (χ : S ⟶ ambientOppositeCatInfinity.{v}) :
    IsCartesianFibration (pullback.snd ambientUniversalProjection.{v}.hom χ) :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ χ)
    isCartesianFibration_ambientUniversalProjection

/-- Two functors to `Cat_∞ᵒᵖ` are homotopic if the Cartesian fibrations that they classify are
equivalent over the source. -/
theorem areHomotopic_of_pullbacks_equivalent {S : SSet.{v + 1}}
    {χ₀ χ₁ : S ⟶ ambientOppositeCatInfinity.{v}}
    (h : CartesianFibrationsEquivalent (pullback.snd ambientUniversalProjection.{v}.hom χ₀)
      (pullback.snd ambientUniversalProjection.{v}.hom χ₁)) : AreHomotopic χ₀ χ₁ := by
  obtain ⟨Φ₀, rfl⟩ := (coherentRealizationAdjunction.homEquiv S
    ambientOppositeQuasicategories.{v}).surjective χ₀
  obtain ⟨Φ₁, rfl⟩ := (coherentRealizationAdjunction.homEquiv S
    ambientOppositeQuasicategories.{v}).surjective χ₁
  obtain ⟨e₀, h₀⟩ := nerveProjection_pullback_equivalent ambientMarkedEvaluation.{v} Φ₀
  obtain ⟨e₁, h₁⟩ := nerveProjection_pullback_equivalent ambientMarkedEvaluation.{v} Φ₁
  let P : Bool → MarkedSimplicialPresheafDiagram (coherentRealization.obj S) := fun i ↦
    (MarkedSimplicialPresheafDiagram.restrict (cond i Φ₁ Φ₀)).obj ambientMarkedEvaluation.{v}
  obtain ⟨R, hR, -, a⟩ := exists_common_diagram (isCartesianFibration_ambientPullback _) P
    (fun i b ↦ ⟨_, (quasicategory_ulift_iff _).2
      ((cond i Φ₁ Φ₀).obj b).unop.2, rfl⟩) (by
    rintro (_ | _)
    · exact .of_iso e₀ h₀
    · exact h.trans (.of_iso e₁ h₁))
  obtain ⟨a₀, ha₀⟩ := a false
  obtain ⟨a₁, ha₁⟩ := a true
  rw [unit_comp_nerve, unit_comp_nerve]
  exact (areHomotopic_nerve_of_common_diagram Φ₀ Φ₁ R hR a₀ a₁ ha₀ ha₁).comp_left _

/-- Two functors to `Cat_∞ᵒᵖ` are homotopic if and only if they classify equivalent Cartesian
fibrations. -/
theorem areHomotopic_iff_pullbacks_equivalent {S : SSet.{v + 1}}
    (χ₀ χ₁ : S ⟶ ambientOppositeCatInfinity.{v}) :
    AreHomotopic χ₀ χ₁ ↔
      CartesianFibrationsEquivalent (pullback.snd ambientUniversalProjection.{v}.hom χ₀)
        (pullback.snd ambientUniversalProjection.{v}.hom χ₁) :=
  ⟨.pullback_of_areHomotopic isCartesianFibration_ambientUniversalProjection,
    areHomotopic_of_pullbacks_equivalent⟩

/-! ### Existence of classifying functors with prescribed values -/

private theorem exists_equivalence_inverse {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (hf : SimplicialMap.IsCategoricalEquivalence f) :
    ∃ g : B ⟶ A, SimplicialMap.IsCategoricalEquivalence g := by
  obtain ⟨g, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  exact ⟨g, .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse g).2 ⟨f, h₂, h₁⟩)⟩

private theorem quasicategory_fiber {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : (pullback p s).Quasicategory := by
  let : InnerFibration p := hp.innerFibration
  exact quasicategory_of_innerFibration (pullback.snd p s)

/-- Equivalent Cartesian fibrations have equivalent fibers. -/
theorem CartesianFibrationsEquivalent.exists_fiber_equivalence {X Y S : SSet.{u}} {p : X ⟶ S}
    {q : Y ⟶ S} (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    ∃ f : pullback p s ⟶ pullback q s, SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨f, hf, hfe, hfc⟩ := h
  have key := (cartesianFibrationEquivalence_tfae hp hq f hf hfe).out 1 2
  exact ⟨_, key.1 hfc s⟩

private theorem isCategoricalEquivalence_comp {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g) :
    SimplicialMap.IsCategoricalEquivalence (f ≫ g) :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    hf.categoricalEquivalences hg.categoricalEquivalences)

private theorem exists_marked_map {X Y : MarkedSSet.{u}} (hX : X.IsNaturallyMarked)
    (hY : Y.IsNaturallyMarked) (f : X.obj ⟶ Y.obj) : ∃ m : X ⟶ Y, m.hom = f := by
  obtain ⟨A, hA, rfl⟩ := hX
  obtain ⟨B, hB, rfl⟩ := hY
  exact ⟨naturalOverPointMap f, rfl⟩

/-- The vertex of `Cat_∞ᵒᵖ` given by a functor at a vertex, in terms of simplices. -/
private theorem realizationVertex_eq {S : SSet.{u}} (x : S _⦋0⦌) :
    realizationVertex (SSet.yonedaEquiv.symm x) =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x := by
  refine (RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
    (SSet.yonedaEquiv.symm x) _).trans (congrArg _ ?_)
  have h := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u})) (SSet.yonedaEquiv.symm x)
  rw [Category.id_comp, Equiv.apply_symm_apply] at h
  exact h.symm

private theorem nerveVertex_homEquiv {S : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    (Φ : coherentRealization.obj S ⟶ D) (x : S _⦋0⦌) :
    coherentNerveVertexEquiv D
      ((coherentRealizationAdjunction.homEquiv S D Φ).app (op ⦋0⦌) x) =
      Φ.obj (realizationVertex (SSet.yonedaEquiv.symm x)) := by
  rw [unit_comp_nerve, realizationVertex_eq, ← coherentNerveVertexEquiv_realizationUnit,
    ← coherentNerveVertexEquiv_naturality]
  rfl

private theorem of_diagramIso {S : SSet.{u}}
    {F G : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (e : F ≅ G) :
    CartesianFibrationsEquivalent (unstraighteningProjection (𝟙 _) F)
      (unstraighteningProjection (𝟙 _) G) :=
  let e' := (MarkedSSet.forgetOver S).mapIso
    ((coherentMarkedUnstraighteningFunctor (𝟙 _)).mapIso e)
  .of_iso ((Over.forget _).mapIso e') (Over.w e'.hom)

/-- A Cartesian fibration whose fibers are equivalent to small quasicategories with a property `P`
is classified by a functor to `Cat_∞ᵒᵖ` whose values have the property `P`. -/
theorem exists_ambient_classifier {X S : SSet.{v + 1}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (P : SmallQuasicategory.{v} → Prop)
    (hP : ∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, ∃ C : SmallQuasicategory.{v}, P C ∧
      ∃ f : (SSet.uliftFunctor.{v + 1, v}).obj C.1 ⟶ pullback p s,
        SimplicialMap.IsCategoricalEquivalence f) :
    ∃ χ : S ⟶ ambientOppositeCatInfinity.{v},
      (∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, P (ambientOppositeVertex (s ≫ χ))) ∧
      CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{v}.hom χ) := by
  obtain ⟨R, hR, hpR, -⟩ := exists_common_diagram hp (ι := Empty) Empty.elim (fun i ↦ i.elim)
    (fun i ↦ i.elim)
  let D := labelCategory (ambientSum.{v} R.value)
  have hval := isNaturallyMarked_ambientSum R.value hR
  let E : MarkedSimplicialPresheafDiagram D := labelEvaluation (ambientSum.{v} R.value)
  have hE : ∀ d, (E.value d).IsNaturallyMarked := fun d ↦ hval _
  let : (simplicialNerveFunctor.obj D).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v + 1} D) _ _
      (labelCategory_kanComplex hval)
  let ΦR : coherentRealization.obj S ⟶ D := diagramLabel smallQuasicategoryMarkedValue.{v} R
  let χR := coherentRealizationAdjunction.homEquiv S D ΦR
  have hRC := isCartesianFibration_unstraightening (𝟙 _) R hR
  choose C hC f hf using hP
  -- The values of `χR` are equivalent to the chosen small quasicategories.
  obtain ⟨χ', hχ', hv⟩ := exists_areHomotopic_of_vertices χR
    (fun x ↦ (coherentNerveVertexEquiv D).symm ((ambientInclusion.{v} R.value).obj
      (op (C (SSet.yonedaEquiv.symm x))))) (by
    intro x
    let s := SSet.yonedaEquiv.symm x
    have hx : χR.app (op ⦋0⦌) x =
        (coherentNerveVertexEquiv D).symm (ΦR.obj (realizationVertex s)) :=
      (Equiv.eq_symm_apply _).2 (nerveVertex_homEquiv ΦR x)
    rw [hx]
    obtain ⟨g, hg⟩ := hpR.exists_fiber_equivalence hp hRC s
    obtain ⟨k, hk⟩ := exists_unstraightening_fiber_equivalence R hR s
    let := quasicategory_fiber hRC s
    obtain ⟨Q, hQ, hQe⟩ := hR (realizationVertex s)
    let : (R.value (realizationVertex s)).obj.Quasicategory := by rw [hQe]; exact hQ
    obtain ⟨l, hl⟩ := exists_equivalence_inverse k hk
    obtain ⟨m, hm⟩ := exists_marked_map (hval (Sum.inl (C s))) (hR (realizationVertex s))
      (f s ≫ g ≫ l)
    refine nonempty_iso_of_labelMap (val := ambientSum.{v} R.value) (hval _) (hval _) m ?_
    rw [hm]
    exact isCategoricalEquivalence_comp (hf s) (isCategoricalEquivalence_comp hg hl))
  obtain ⟨χ, rfl⟩ := exists_nerve_lift (ambientInclusion.{v} R.value)
    (isIso_ambientInclusion_map R.value) χ' fun x ↦ ⟨op (C (SSet.yonedaEquiv.symm x)), by
      rw [hv, Equiv.apply_symm_apply]⟩
  refine ⟨χ, fun s ↦ ?_, ?_⟩
  · have h : (ambientInclusion.{v} R.value).obj
        (coherentNerveVertexEquiv _ (SSet.yonedaEquiv (s ≫ χ))) =
        (ambientInclusion.{v} R.value).obj (op (C s)) := by
      refine (coherentNerveVertexEquiv_naturality _ _).symm.trans ?_
      rw [SSet.yonedaEquiv_comp]
      have h₁ := hv (SSet.yonedaEquiv s)
      rw [Equiv.symm_apply_apply] at h₁
      exact (congrArg (coherentNerveVertexEquiv D) h₁).trans (Equiv.apply_symm_apply _ _)
    have h' := congrArg Opposite.unop (ambientInclusion_obj_injective R.value h)
    change P (Opposite.unop _)
    rw [h']
    exact hC s
  · obtain ⟨Φ, rfl⟩ := (coherentRealizationAdjunction.homEquiv S
      ambientOppositeQuasicategories.{v}).surjective χ
    have hΦ : coherentRealizationAdjunction.homEquiv S _ Φ ≫
        simplicialNerveFunctor.map (ambientInclusion.{v} R.value) =
        coherentRealizationAdjunction.homEquiv S D (Φ ≫ ambientInclusion.{v} R.value) :=
      (coherentRealizationAdjunction.homEquiv_naturality_right _ _).symm
    rw [hΦ] at hχ'
    have hEC : IsCartesianFibration (nerveProjection E) :=
      isCartesianFibration_unstraightening _ E hE
    obtain ⟨e₀, h₀⟩ := nerveProjection_pullback_equivalent E ΦR
    obtain ⟨e₁, h₁⟩ := nerveProjection_pullback_equivalent E (Φ ≫ ambientInclusion.{v} R.value)
    obtain ⟨e₂, h₂⟩ := nerveProjection_pullback_equivalent ambientMarkedEvaluation.{v} Φ
    refine hpR.trans ((of_diagramIso (restrictDiagramLabelIso
      smallQuasicategoryMarkedValue.{v} R).symm).trans ?_)
    refine (CartesianFibrationsEquivalent.of_iso e₀.symm
      (by rw [Iso.symm_hom, Iso.inv_comp_eq, h₀])).trans ?_
    refine (CartesianFibrationsEquivalent.pullback_of_areHomotopic hEC hχ').trans ?_
    refine (CartesianFibrationsEquivalent.of_iso e₁ h₁).trans ?_
    refine (of_diagramIso (restrictAmbientInclusionIso R.value Φ)).trans ?_
    exact .of_iso e₂.symm ((Iso.inv_comp_eq e₂).2 h₂.symm)

/-! ### Classification of Cartesian fibrations between large simplicial sets -/

/-- A functor `χ : S ⟶ Cat_∞ᵒᵖ` classifies a map `p : X ⟶ S` of not necessarily small simplicial
sets if `p` is a Cartesian fibration that is equivalent over `S` to the pullback of the universal
Cartesian fibration along `χ`. Here `X` and `S` are simplicial sets in the universe that contains
`Cat_∞`. -/
@[expose] def ClassifiesLargeCartesianFibration {X S : SSet.{v + 1}} (p : X ⟶ S)
    (χ : S ⟶ ambientOppositeCatInfinity.{v}) : Prop :=
  IsCartesianFibration p ∧
    CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{v}.hom χ)

namespace ClassifiesLargeCartesianFibration

variable {X S : SSet.{v + 1}} {p : X ⟶ S} {χ χ₀ χ₁ : S ⟶ ambientOppositeCatInfinity.{v}}

/-- The functor classifying a Cartesian fibration is unique up to homotopy. -/
theorem areHomotopic (h₀ : ClassifiesLargeCartesianFibration p χ₀)
    (h₁ : ClassifiesLargeCartesianFibration p χ₁) : AreHomotopic χ₀ χ₁ :=
  areHomotopic_of_pullbacks_equivalent
    ((h₀.2.symm h₀.1 (isCartesianFibration_ambientPullback χ₀)).trans h₁.2)

/-- A functor homotopic to a classifying functor is a classifying functor. -/
theorem of_areHomotopic (h₀ : ClassifiesLargeCartesianFibration p χ₀)
    (h : AreHomotopic χ₀ χ₁) : ClassifiesLargeCartesianFibration p χ₁ :=
  ⟨h₀.1, h₀.2.trans ((areHomotopic_iff_pullbacks_equivalent χ₀ χ₁).1 h)⟩

/-- The value of a classifying functor at a vertex is equivalent to the fiber. -/
theorem exists_fiber_equivalence (h : ClassifiesLargeCartesianFibration p χ)
    (s : (Δ[0] : SSet.{v + 1}) ⟶ S) :
    ∃ f : (SSet.uliftFunctor.{v + 1, v}).obj (ambientOppositeVertex (s ≫ χ)).1 ⟶ pullback p s,
      SimplicialMap.IsCategoricalEquivalence f := by
  let q := ambientUniversalProjection.{v}.hom
  have hχ := isCartesianFibration_ambientPullback χ
  obtain ⟨g, hg⟩ := h.2.exists_fiber_equivalence h.1 hχ s
  let := quasicategory_fiber h.1 s
  let := quasicategory_fiber hχ s
  obtain ⟨k, hk⟩ := exists_equivalence_inverse g hg
  let e : pullback q (s ≫ χ) ≅ pullback (pullback.snd q χ) s :=
    (((IsPullback.of_hasPullback (pullback.snd q χ) s).flip.paste_vert
      (IsPullback.of_hasPullback q χ).flip).flip.isoPullback).symm
  exact ⟨ambientUniversalFiberComparison (s ≫ χ) ≫ e.hom ≫ k, isCategoricalEquivalence_comp
    (.of_categoricalEquivalences _ (categoricalEquivalences_ambientUniversalFiberComparison _))
    (isCategoricalEquivalence_comp (.of_isIso e.hom) hk)⟩

end ClassifiesLargeCartesianFibration

/-- A quasicategory is essentially small if and only if it is equivalent to the lift of a
quasicategory in the smaller universe. -/
theorem isEssentiallySmallQuasicategory_iff_exists_ulift (C : SSet.{v + 1}) :
    IsEssentiallySmallQuasicategory.{v} C ↔ ∃ (Q : SmallQuasicategory.{v})
      (f : (SSet.uliftFunctor.{v + 1, v}).obj Q.1 ⟶ C),
        SimplicialMap.IsCategoricalEquivalence f := by
  constructor
  · rintro ⟨D, hD, hDq, f, hf⟩
    let e : (SSet.uliftFunctor.{v + 1, v}).obj (FunctorToTypes.shrink.{v} D) ≅ D :=
      simplicialShrinkLiftIso D
    let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
    exact ⟨⟨FunctorToTypes.shrink.{v} D, (quasicategory_ulift_iff _).1
      (quasicategory_of_innerFibration e.hom)⟩, e.hom ≫ f,
        isCategoricalEquivalence_comp (.of_isIso e.hom)
        (.of_categoricalEquivalences _ hf)⟩
  · rintro ⟨Q, f, hf⟩
    exact ⟨_, fun d ↦ inferInstanceAs (Small.{v} (ULift.{v + 1} (Q.1.obj d))),
      (quasicategory_ulift_iff _).2 Q.2, f, hf.categoricalEquivalences⟩

/-- **HTT Remark 3.3.2.3, statement (∗').** A Cartesian fibration between not necessarily small
simplicial sets is classified by a functor to `Cat_∞ᵒᵖ` if and only if its fibers are essentially
small. The functor is unique up to homotopy by
`ClassifiesLargeCartesianFibration.areHomotopic`. -/
theorem exists_classifiesLargeCartesianFibration_iff {X S : SSet.{v + 1}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) :
    (∃ χ : S ⟶ ambientOppositeCatInfinity.{v}, ClassifiesLargeCartesianFibration p χ) ↔
      ∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, IsEssentiallySmallQuasicategory.{v} (pullback p s) := by
  constructor
  · rintro ⟨χ, h⟩ s
    exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
      ⟨_, h.exists_fiber_equivalence s⟩
  · intro h
    obtain ⟨χ, -, hχ⟩ := exists_ambient_classifier hp (fun _ ↦ True) fun s ↦ by
      obtain ⟨Q, f, hf⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift _).1 (h s)
      exact ⟨Q, trivial, f, hf⟩
    exact ⟨χ, hp, hχ⟩

/-! ### The universal property determines `Cat_∞ᵒᵖ` -/

/-- The property (∗') of a map `r : Z ⟶ T`: it is a Cartesian fibration, a Cartesian fibration `p`
is equivalent to a pullback of `r` if and only if the fibers of `p` are essentially small, and the
map along which `r` is pulled back is unique up to homotopy. -/
@[expose] def IsUniversalCartesianFibration {Z T : SSet.{v + 1}} (r : Z ⟶ T) : Prop :=
  IsCartesianFibration r ∧ ∀ ⦃X S : SSet.{v + 1}⦄ (p : X ⟶ S), IsCartesianFibration p →
    ((∃ χ : S ⟶ T, CartesianFibrationsEquivalent p (pullback.snd r χ)) ↔
      ∀ s : (Δ[0] : SSet.{v + 1}) ⟶ S, IsEssentiallySmallQuasicategory.{v} (pullback p s)) ∧
    ∀ χ₀ χ₁ : S ⟶ T, CartesianFibrationsEquivalent p (pullback.snd r χ₀) →
      CartesianFibrationsEquivalent p (pullback.snd r χ₁) → AreHomotopic χ₀ χ₁

/-- The universal Cartesian fibration over `Cat_∞ᵒᵖ` has the property (∗'). -/
theorem isUniversalCartesianFibration_ambient :
    IsUniversalCartesianFibration.{v} ambientUniversalProjection.{v}.hom :=
  ⟨isCartesianFibration_ambientUniversalProjection, fun _ _ _ hp ↦
    ⟨(exists_congr fun _ ↦ ⟨fun h ↦ ⟨hp, h⟩, fun h ↦ h.2⟩).trans
      (exists_classifiesLargeCartesianFibration_iff hp),
    fun _ _ h₀ h₁ ↦ ClassifiesLargeCartesianFibration.areHomotopic ⟨hp, h₀⟩ ⟨hp, h₁⟩⟩⟩

namespace IsUniversalCartesianFibration

variable {Z T Z' T' : SSet.{v + 1}} {r : Z ⟶ T} {r' : Z' ⟶ T'}

private theorem equivalent_pullback_id {X S : SSet.{u}} (p : X ⟶ S) :
    CartesianFibrationsEquivalent p (pullback.snd p (𝟙 S)) :=
  .of_iso (asIso (pullback.fst p (𝟙 S))).symm (by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, pullback.condition, Category.comp_id])

private theorem exists_classifier (hr : IsUniversalCartesianFibration.{v} r)
    (hr' : IsUniversalCartesianFibration.{v} r') :
    ∃ f : T ⟶ T', CartesianFibrationsEquivalent r (pullback.snd r' f) :=
  ((hr'.2 r hr.1).1).2 (((hr.2 r hr.1).1).1 ⟨𝟙 T, equivalent_pullback_id r⟩)

private theorem comp_areHomotopic_id (hr : IsUniversalCartesianFibration.{v} r)
    (hr' : IsUniversalCartesianFibration.{v} r') {f : T ⟶ T'} {g : T' ⟶ T}
    (hf : CartesianFibrationsEquivalent r (pullback.snd r' f))
    (hg : CartesianFibrationsEquivalent r' (pullback.snd r g)) : AreHomotopic (f ≫ g) (𝟙 T) := by
  have hg' := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback r g) hr.1
  refine (hr.2 r hr.1).2 _ _ ?_ (equivalent_pullback_id r)
  exact (hf.trans (hg.pullback_snd hr'.1 hg' f)).trans
    (.of_iso (pullbackLeftPullbackSndIso r g f) (pullbackLeftPullbackSndIso_hom_snd r g f))

/-- **The last statement of HTT Remark 3.3.2.3.** The property (∗') determines the base and the
fibration up to equivalence. In particular it characterizes `Cat_∞ᵒᵖ` and the universal Cartesian
fibration, by `isUniversalCartesianFibration_ambient`. -/
theorem exists_equivalence [T.Quasicategory] [T'.Quasicategory]
    (hr : IsUniversalCartesianFibration.{v} r) (hr' : IsUniversalCartesianFibration.{v} r') :
    ∃ f : T ⟶ T', SimplicialMap.IsCategoricalEquivalence f ∧
      CartesianFibrationsEquivalent r (pullback.snd r' f) := by
  obtain ⟨f, hf⟩ := hr.exists_classifier hr'
  obtain ⟨g, hg⟩ := hr'.exists_classifier hr
  exact ⟨f, .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse f).2 ⟨g,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hr.comp_areHomotopic_id hr' hf hg),
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (hr'.comp_areHomotopic_id hr hg hf)⟩), hf⟩

end IsUniversalCartesianFibration

/-! ### Small Cartesian fibrations -/

section Small

variable {E S : SSet.{v}} {p : E ⟶ S}
  {χ χ₀ χ₁ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ ambientOppositeCatInfinity.{v}}

/-- A functor classifies a Cartesian fibration between small simplicial sets if and only if it
classifies the lift of the fibration to the larger universe. -/
theorem classifiesCartesianFibration_iff (hp : IsCartesianFibration p) :
    ClassifiesCartesianFibration p χ ↔
      ClassifiesLargeCartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map p) χ :=
  ⟨fun h ↦ ⟨isCartesianFibration_uliftFunctor_map hp, h.2⟩, fun h ↦ ⟨hp, h.2⟩⟩

theorem ClassifiesCartesianFibration.classifiesLarge (h : ClassifiesCartesianFibration p χ) :
    ClassifiesLargeCartesianFibration ((SSet.uliftFunctor.{v + 1, v}).map p) χ :=
  (classifiesCartesianFibration_iff h.1).1 h

/-- **HTT Remark 3.3.2.3.** The functor classifying a Cartesian fibration, in the sense of HTT
Definition 3.3.2.2, is unique up to homotopy. -/
theorem ClassifiesCartesianFibration.areHomotopic (h₀ : ClassifiesCartesianFibration p χ₀)
    (h₁ : ClassifiesCartesianFibration p χ₁) : AreHomotopic χ₀ χ₁ :=
  h₀.classifiesLarge.areHomotopic h₁.classifiesLarge

/-- A functor homotopic to a classifying functor is a classifying functor. -/
theorem ClassifiesCartesianFibration.of_areHomotopic (h₀ : ClassifiesCartesianFibration p χ₀)
    (h : AreHomotopic χ₀ χ₁) : ClassifiesCartesianFibration p χ₁ :=
  (classifiesCartesianFibration_iff h₀.1).2 (h₀.classifiesLarge.of_areHomotopic h)

private instance : PreservesLimitsOfShape WalkingCospan SSet.uliftFunctor.{v + 1, v} := by
  unfold SSet.uliftFunctor
  infer_instance

/-- The point of the lift of `S` given by a point of `S`. -/
private def liftPoint (s : (Δ[0] : SSet.{v}) ⟶ S) :
    (Δ[0] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj S :=
  (uliftStdIso.{v, v + 1} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map s

private theorem liftPoint_surjective : Function.Surjective (liftPoint (S := S)) := fun t ↦
  ⟨fullyFaithfulSSetULift.{v, v + 1}.preimage ((uliftStdIso.{v, v + 1} ⦋0⦌).hom ≫ t), by
    rw [liftPoint, fullyFaithfulSSetULift.map_preimage, Iso.inv_hom_id_assoc]⟩

private def liftPointFiberIso (p : E ⟶ S) (s : (Δ[0] : SSet.{v}) ⟶ S) :
    (SSet.uliftFunctor.{v + 1, v}).obj (pullback p s) ≅
      pullback ((SSet.uliftFunctor.{v + 1, v}).map p) (liftPoint s) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  have pb : IsPullback (L.map (pullback.fst p s))
      (L.map (pullback.snd p s) ≫ (uliftStdIso.{v, v + 1} ⦋0⦌).hom) (L.map p) (liftPoint s) :=
    ((IsPullback.of_hasPullback p s).map L).of_iso
      (Iso.refl _) (Iso.refl _) (uliftStdIso.{v, v + 1} ⦋0⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [liftPoint, L])
  exact pb.isoPullback

/-- The universe lift reflects categorical equivalences of quasicategories. -/
private theorem isCategoricalEquivalence_of_ulift {A B : SSet.{v}} [A.Quasicategory]
    [B.Quasicategory] (f : A ⟶ B)
    (hf : SimplicialMap.IsCategoricalEquivalence ((SSet.uliftFunctor.{v + 1, v}).map f)) :
    SimplicialMap.IsCategoricalEquivalence f := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let : (L.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨g', h₁, h₂⟩ :=
    (categoricalEquivalences_iff_exists_inverse (L.map f)).1 hf.categoricalEquivalences
  obtain ⟨g, rfl⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective g'
  refine .of_categoricalEquivalences _
    ((categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩) <;>
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_of_uliftFunctor_map
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ?_))
  · rw [L.map_comp, L.map_id]
    exact h₁
  · rw [L.map_comp, L.map_id]
    exact h₂

/-- The value of the functor classifying a Cartesian fibration `p` at a vertex is equivalent to the
fiber of `p`. -/
private theorem exists_fiber_equivalence_liftPoint (h : ClassifiesCartesianFibration p χ)
    (s : (Δ[0] : SSet.{v}) ⟶ S) :
    ∃ f : (ambientOppositeVertex (liftPoint s ≫ χ)).1 ⟶ pullback p s,
      SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨f, hf⟩ := h.classifiesLarge.exists_fiber_equivalence (liftPoint s)
  obtain ⟨g, hg⟩ := fullyFaithfulSSetULift.{v, v + 1}.map_surjective
    (f ≫ (liftPointFiberIso p s).inv)
  let := (ambientOppositeVertex (liftPoint s ≫ χ)).2
  let := quasicategory_fiber h.1 s
  refine ⟨g, isCategoricalEquivalence_of_ulift g ?_⟩
  rw [hg]
  exact isCategoricalEquivalence_comp hf (.of_isIso _)

universe w

/-- A simplicial set is essentially `κ`-small if it is categorically equivalent to a `κ`-small
quasicategory. For uncountable regular `κ` this is the notion of HTT Section 5.4.1. -/
@[expose] def IsEssentiallyKappaSmallQuasicategory (C : SSet.{u}) (κ : Cardinal.{w}) : Prop :=
  ∃ Q : SSet.{u}, Q.Quasicategory ∧ IsKappaSmall Q κ ∧
    ∃ f : Q ⟶ C, SimplicialMap.IsCategoricalEquivalence f

/-- The opposite of the quasicategory `Cat_∞(κ)`: the full subcategory of `Cat_∞ᵒᵖ` on the
`κ`-small quasicategories. -/
@[expose] def ambientOppositeCatInfinityKappa (κ : Cardinal.{w}) :
    ambientOppositeCatInfinity.{v}.Subcomplex :=
  fullSubcategory _ fun x ↦ IsKappaSmall (coherentNerveVertexEquiv
    ambientOppositeQuasicategories.{v} (HomotopyCategory.objEquiv x)).unop.1 κ

/-- **HTT Remark 3.3.2.3, statement (∗).** A Cartesian fibration between small simplicial sets is
classified by a functor to `Cat_∞(κ)ᵒᵖ` if and only if its fibers are essentially `κ`-small. The
cardinal `κ` of the printed statement is uncountable and regular; the proof does not use this. -/
theorem exists_classifiesCartesianFibration_kappa_iff (hp : IsCartesianFibration p)
    (κ : Cardinal.{w}) :
    (∃ χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (ambientOppositeCatInfinityKappa.{v} κ : SSet),
      ClassifiesCartesianFibration p (χ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι)) ↔
      ∀ s : (Δ[0] : SSet.{v}) ⟶ S, IsEssentiallyKappaSmallQuasicategory (pullback p s) κ := by
  constructor
  · rintro ⟨χ, h⟩ s
    refine ⟨_, (ambientOppositeVertex (liftPoint s ≫ χ ≫ Subcomplex.ι _)).2, ?_,
      exists_fiber_equivalence_liftPoint h s⟩
    have h₁ := ((liftPoint s ≫ χ).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet)))).2
    exact (mem_fullSubcategory_obj_zero _ _).1 h₁
  · intro h
    obtain ⟨χ, hκ, hχ⟩ := exists_ambient_classifier (isCartesianFibration_uliftFunctor_map hp)
      (fun C ↦ IsKappaSmall C.1 κ) fun s ↦ by
        obtain ⟨s, rfl⟩ := liftPoint_surjective s
        obtain ⟨Q, hQ, hQκ, f, hf⟩ := h s
        exact ⟨⟨Q, hQ⟩, hQκ, (SSet.uliftFunctor.{v + 1, v}).map f ≫ (liftPointFiberIso p s).hom,
          isCategoricalEquivalence_comp (.of_categoricalEquivalences _
            (categoricalEquivalences_uliftFunctor_map hf.categoricalEquivalences)) (.of_isIso _)⟩
    refine ⟨Subcomplex.lift χ (range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_), ?_⟩
    · have h₁ := hκ (SSet.yonedaEquiv.symm x)
      rw [ambientOppositeVertex, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h₁
      exact h₁
    · exact (congrArg (ClassifiesCartesianFibration p) (Subcomplex.lift_ι _ _)).mpr ⟨hp, hχ⟩

/-- **HTT Remark 3.3.2.3, uniqueness in statement (∗).** The functor to `Cat_∞(κ)ᵒᵖ` that
classifies a Cartesian fibration is unique up to homotopy of functors to `Cat_∞(κ)ᵒᵖ`. -/
theorem ClassifiesCartesianFibration.areHomotopic_kappa {κ : Cardinal.{w}}
    {χ₀ χ₁ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (ambientOppositeCatInfinityKappa.{v} κ : SSet)}
    (h₀ : ClassifiesCartesianFibration p (χ₀ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι))
    (h₁ : ClassifiesCartesianFibration p (χ₁ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι)) :
    AreHomotopic χ₀ χ₁ :=
  SliceClassification.areHomotopic_of_comp_fullSubcategory_ι ⟨_, rfl⟩ (h₀.areHomotopic h₁)

end Small

end

end HigherToposTheory
