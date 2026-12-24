module

public import HigherToposTheory.Chapter5.CorepresentedGenerators
public import HigherToposTheory.Chapter5.FiniteCoproductObjects
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.CorepresentedGenerators
import all HigherToposTheory.Chapter5.IdempotentCompletionUniversalProperty
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter5.SiftedColimitCriterion
import all HigherToposTheory.Chapter5.SiftedCorepresentables
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Compact projective generators

This file formalizes
[HTT Proposition 5.5.8.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=531), Definition
5.5.8.23 and Proposition 5.5.8.25, April 2017, printed pp. 513-514. They
recognize the ∞-categories of the form `P_Σ(C)`.

## Main definitions

* `IsSetOfCompactProjectiveGenerators`: a collection of compact projective objects whose full
  subcategory is essentially small and which generates under small colimits.
* `IsProjectivelyGenerated`: small colimits exist and there is a set of compact projective
  generators.

## Main results

* `isFullyFaithful_of_compactProjective`: a functor `F : P_Σ(C) ⟶ D` which preserves small filtered
  colimits and geometric realizations is fully faithful, if its restriction `f` to `C` is fully
  faithful with compact projective values.
* `categoricalEquivalences_iff_compactProjective`: `F` is an equivalence exactly when moreover the
  image of `f` generates `D`.
* `IsSetOfCompactProjectiveGenerators.isEquivalence_of_isSmallModel`: the left derived functor
  `P_Σ(D) ⟶ C` of a small model `D` of the finite coproducts of the generators is an equivalence.
* `IsSetOfCompactProjectiveGenerators.exists_equivalence`: such a model exists if `C` is locally
  small.
* `IsSetOfCompactProjectiveGenerators.tfae`: the compact projective objects are the retracts of
  finite coproducts of generators.

## Sizes

Corepresented functors are tested by mapping spaces in the large universe, as for compact objects in
`CompactObjects`, so Proposition 5.5.8.22 does not need `D` to be locally small.

In Proposition 5.5.8.25, HTT takes a minimal model `D` of the full subcategory `C⁰` on the finite
coproducts of objects of `S`. For `P_Σ(D)` to make sense `D` has to be small. This holds if
Definition 5.5.8.18 is read with functors to small spaces, because then all mapping spaces out of
objects of `S` are essentially small. Our `IsProjectiveObject` allows large mapping spaces, and
that the full subcategory on `S` is essentially small bounds only the mapping spaces between objects
of `S`. We therefore prove part (1) for a given small model, and assume that `C` is locally small
where a model has to be found.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.IndAmbient
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Representables

variable {C : SSet.{u}} [C.Quasicategory]

private theorem isFullyFaithful_productPreservingYoneda :
    SimplicialMap.IsFullyFaithful (productPreservingYoneda C) := by
  let P := productPreservingPresheaves C
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have hi : SimplicialMap.IsFullyFaithful P.ι := isFullyFaithful_fullSubcategory_ι _
  have hj : SimplicialMap.IsFullyFaithful (productPreservingYoneda C ≫ P.ι) := by
    rw [productPreservingYoneda_ι]
    exact printedYonedaEmbedding_isFullyFaithful C
  exact SimplicialMap.IsFullyFaithful.of_comp hj hi

/-- The functor corepresented by a representable presheaf preserves the small sifted colimits of
`P_Σ(C)`. This is the first part of the proof of HTT Proposition 5.5.8.22. -/
theorem corepresentedPreservesColimits_productPreservingYoneda
    (c : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌) :
    CorepresentedPreservesColimits smallSiftedShapes.{u}
      ((productPreservingYoneda C).app (op ⦋0⦌) c) := by
  intro K hK q hq
  have := hK.1
  let P := productPreservingPresheaves C
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  refine (isColimitDiagram_compactTestCone_comp_iff
    (isFullyFaithful_fullSubcategory_ι (productPreservingPresheafObjects C)) _ q).1 ?_
  exact (compactTestCone_iff_fixedSource _ _).2 (isCompletelyCompact_printedYonedaVertex c.down _
    (isColimitDiagram_productPreservingPresheaves_ι hK.2 hq))

end Representables

/-! ## Functors on `P_Σ(C)` -/

section Recognition

variable {C : SSet.{u}} [C.Quasicategory] {D : SSet.{u + 1}} [D.Quasicategory]
  {F : (productPreservingPresheaves C : SSet.{u + 1}) ⟶ D}

/-- **HTT Proposition 5.5.8.22, first part.** Let `C` be a small ∞-category with finite coproducts
and `D` an ∞-category with small filtered colimits and geometric realizations. Let
`F : P_Σ(C) ⟶ D` preserve small filtered colimits and geometric realizations, and let `f` be its
restriction along the Yoneda embedding. If `f` is fully faithful and its values are compact
projective objects of `D`, then `F` is fully faithful. -/
theorem isFullyFaithful_of_compactProjective
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    (hF : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} F)
    (h₁ : SimplicialMap.IsFullyFaithful (productPreservingYoneda C ≫ F))
    (h₂ : ∀ c, IsCompactObject.{u + 1, u} ((productPreservingYoneda C ≫ F).app (op ⦋0⦌) c) ∧
      IsProjectiveObject ((productPreservingYoneda C ≫ F).app (op ⦋0⦌) c)) :
    SimplicialMap.IsFullyFaithful F := by
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff C).2 inferInstance
  exact isFullyFaithful_of_isGeneratedUnderColimits
    (isGeneratedCocompletion_productPreservingYoneda hC le_rfl
      filteredOrRealizationShapes_le).generated hF isFullyFaithful_productPreservingYoneda h₁
    (fun c ↦ (corepresentedPreservesColimits_productPreservingYoneda c).mono
      filteredOrRealizationShapes_le)
    fun c ↦ (h₂ c).2.corepresentedPreservesColimits (h₂ c).1

/-- **HTT Proposition 5.5.8.22, second part.** Let `C`, `D` and `F` be as in the first part. Then
`F` is an equivalence if and only if

1. the restriction `f` of `F` along the Yoneda embedding is fully faithful,
2. the values of `f` are compact projective objects of `D`, and
3. `D` is generated by the image of `f` under small filtered colimits and geometric realizations. -/
theorem categoricalEquivalences_iff_compactProjective
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u})
    (hD : AdmitsColimitsIndexedBy filteredOrRealizationShapes.{u} D)
    (hF : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} F) :
    categoricalEquivalences F ↔
      SimplicialMap.IsFullyFaithful (productPreservingYoneda C ≫ F) ∧
      (∀ c, IsCompactObject.{u + 1, u} ((productPreservingYoneda C ≫ F).app (op ⦋0⦌) c) ∧
        IsProjectiveObject ((productPreservingYoneda C ≫ F).app (op ⦋0⦌) c)) ∧
      IsGeneratedUnderColimits filteredOrRealizationShapes.{u} (productPreservingYoneda C ≫ F) := by
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hgen := (isGeneratedCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le).generated
  constructor
  · intro h
    refine ⟨isFullyFaithful_comp isFullyFaithful_productPreservingYoneda
      ((SimplicialMap.isGeometricEquivalence_iff F).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F h)).1, fun c ↦ ?_,
      hgen.comp_categoricalEquivalence
        (Or.inl ⟨?_, isKappaFiltered_point Cardinal.isRegular_aleph0⟩) h⟩
    · exact (isCompactObject_and_isProjectiveObject_iff_preserves hD).2
        (((corepresentedPreservesColimits_productPreservingYoneda c).mono
          filteredOrRealizationShapes_le).map_categoricalEquivalence h)
    · intro n
      infer_instance
  · rintro ⟨h₁, h₂, h₃⟩
    exact categoricalEquivalences_of_isGeneratedUnderColimits
      (isFullyFaithful_of_compactProjective hC hF h₁ h₂)
      (fun K hK ↦ admitsColimitsIndexedBy_productPreservingPresheaves
        (filteredOrRealizationShapes_le K hK)) hF h₃

end Recognition

/-! ## Compact projective generators -/

/-- **HTT Definition 5.5.8.23.** Let `C` be an ∞-category with small colimits. A collection `S` of
objects of `C` is a set of compact projective generators if

1. every object of `S` is compact and projective,
2. the full subcategory on `S` is essentially small, and
3. `S` generates `C` under small colimits. -/
structure IsSetOfCompactProjectiveGenerators {C : SSet.{u + 1}}
    (S : ObjectProperty C.HomotopyCategory) : Prop where
  /-- The generators are compact. -/
  isCompactObject (x : C _⦋0⦌) : S (HomotopyCategory.mk x) → IsCompactObject.{u + 1, u} x
  /-- The generators are projective. -/
  isProjectiveObject (x : C _⦋0⦌) : S (HomotopyCategory.mk x) → IsProjectiveObject x
  /-- The full subcategory on the generators is essentially small. -/
  essentiallySmall : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C S)
  /-- The generators generate `C` under small colimits. -/
  generates : IsGeneratedUnderColimits smallShapes.{u, u + 1} (fullSubcategory C S).ι

/-- **HTT Definition 5.5.8.23.** An ∞-category is projectively generated if it has small colimits
and a set of compact projective generators. -/
structure IsProjectivelyGenerated (C : SSet.{u + 1}) : Prop where
  /-- The simplicial set is an ∞-category. -/
  quasicategory : C.Quasicategory
  /-- Small colimits exist. -/
  admitsColimits : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C
  /-- There is a set of compact projective generators. -/
  exists_generators : ∃ S : ObjectProperty C.HomotopyCategory, IsSetOfCompactProjectiveGenerators S

section Generators

variable {C : SSet.{u + 1}} [C.Quasicategory] {S : ObjectProperty C.HomotopyCategory}

/-- The nerve of a finite set is small. -/
private theorem small_of_finite {A : Type (u + 1)} [Finite A] :
    smallShapes.{u, u + 1} (nerve (Discrete A)) :=
  @small_nerve_of_thin (Discrete A) _ _ (Countable.toSmall _)

/-- Finite coproducts of compact projective objects are compact and projective. -/
theorem corepresentedPreservesColimits_of_finiteCoproductsOf
    (hS : ∀ x : C _⦋0⦌, S (HomotopyCategory.mk x) →
      CorepresentedPreservesColimits smallSiftedShapes.{u} x)
    {x : C _⦋0⦌} (hx : finiteCoproductsOf S (HomotopyCategory.mk x)) :
    CorepresentedPreservesColimits smallSiftedShapes.{u} x := by
  obtain ⟨A, _, q, hq, hqx, h⟩ := hx
  have := CorepresentedPreservesColimits.coproduct (fun K hK ↦ hK.2) hq fun a ↦ hS _ (h a)
  rwa [hqx] at this

/-- A fully faithful functor reflects colimit cones. -/
private theorem isColimitDiagram_of_comp {K A : SSet.{u + 1}} [A.Quasicategory]
    {i : A ⟶ C} (hi : SimplicialMap.IsFullyFaithful i) {q : simplicialRightCone K ⟶ A}
    (hq : IsColimitDiagram (q ≫ i)) : IsColimitDiagram q := by
  let : (essentialImageSubcategory i : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have he := toEssentialImage_isCategoricalEquivalence i hi
  refine (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he q).1
    (isColimitDiagram_of_fullSubcategory _ _ ?_)
  have h : (q ≫ toEssentialImage i) ≫ (essentialImageSubcategory i).ι = q ≫ i := by
    rw [Category.assoc, toEssentialImage_ι]
  exact h ▸ hq

section Model

variable {D : SSet.{u}} [D.Quasicategory] {i : (SSet.uliftFunctor.{u + 1, u}).obj D ⟶ C}
  (hi : IsSmallModel (finiteCoproductsOf S) i)
  (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)

include hi hC

/-- Finite coproducts exist in a small model of the finite coproducts of `S`, and the functor to `C`
preserves them. -/
private theorem exists_coproduct_model {A : Type (u + 1)} [Finite A]
    (d : nerve (Discrete A) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj D) :
    ∃ q : simplicialRightCone (nerve (Discrete A)) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj D,
      simplicialRightConeDiagram.app _ ≫ q = d ∧ IsColimitDiagram q ∧ IsColimitDiagram (q ≫ i) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨t, ht, htc⟩ := hC small_of_finite (d ≫ i)
  have hv (a) : finiteCoproductsOf S
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ t).app (op ⦋0⦌) a)) := by
    rw [ht]
    exact (hi.mem_iff _).2 ⟨d.app (op ⦋0⦌) a, ⟨Iso.refl _⟩⟩
  have hx := finiteCoproductsOf_coproduct (S := S) htc hv
  obtain ⟨t', ht'⟩ := exists_areHomotopic_comp_of_forall_iso hi.isFullyFaithful t fun k ↦ by
    rcases SiftedCorepresentables.rightCone_vertex_cases k with ⟨a, rfl⟩ | rfl
    · exact (hi.mem_iff _).1 (hv a)
    · have := (hi.mem_iff _).1 hx
      rwa [show colimitConeApex t = t.app (op ⦋0⦌) _ from SSet.yonedaEquiv_comp _ t] at this
  have hb : AreHomotopic (simplicialRightConeDiagram.app _ ≫ t') d :=
    AreHomotopic.of_comp_isFullyFaithful hi.isFullyFaithful (by
      have := ht'.comp_left (simplicialRightConeDiagram.app (nerve (Discrete A)))
      rwa [ht, ← Category.assoc] at this)
  have : Mono (simplicialRightConeDiagram.app (nerve (Discrete A))) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion _
  obtain ⟨q, hq, hqq⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app _) t' hb
  have hqi : IsColimitDiagram (q ≫ i) :=
    (isColimitDiagram_iff_of_areHomotopic ((hqq.comp_right i).symm.trans ht')).2 htc
  exact ⟨q, hq, isColimitDiagram_of_comp hi.isFullyFaithful hqi, hqi⟩

private theorem admitsFiniteCoproducts_model :
    AdmitsKappaSmallCoproducts D Cardinal.aleph0.{u} := by
  refine SiftedColimitCriterion.admitsKappaSmallCoproducts_of_lift ?_
  rintro _ ⟨n, rfl⟩ d
  obtain ⟨q, hq, hqc, -⟩ := exists_coproduct_model hi hC d
  exact ⟨q, hq, hqc⟩

private theorem isCoproductDiagram_comp_model {A : Type (u + 1)} [Finite A]
    {q : simplicialRightCone (nerve (Discrete A)) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj D}
    (hq : IsCoproductDiagram q) : IsCoproductDiagram (q ≫ i) := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj D).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff D).2 inferInstance
  obtain ⟨t, ht, htc, hti⟩ := exists_coproduct_model hi hC (simplicialRightConeDiagram.app _ ≫ q)
  exact (isColimitDiagram_iff_of_areHomotopic
    ((htc.areHomotopic hq (ht ▸ AreHomotopic.refl _)).comp_right i)).1 hti

end Model

/-- The ∞-category `P_Σ(D)` has all small colimits. -/
theorem admitsSmallColimits_productPreservingPresheaves {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsKappaSmallCoproducts D Cardinal.aleph0.{u}) :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 1}
      (productPreservingPresheaves D : SSet.{u + 1}) := by
  intro K hK d
  have : FunctorToTypes.Small.{u} K := hK
  let P := productPreservingPresheaves D
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (printedPresheaves D).Quasicategory := quasicategory_ihom _ _
  obtain ⟨R, hR⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hD
  obtain ⟨t, ht, htc⟩ := ProductPreservingLocalization.admitsSmallColimits (K := K) (d ≫ P.ι)
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨q, hq, hqq⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) (t ≫ R)
    (b := d) (by
      rw [← Category.assoc, ht]
      simpa only [Category.assoc, Category.comp_id] using
        (areHomotopic_ι_comp_reflector hR).comp_left d)
  exact ⟨q, hq, (isColimitDiagram_iff_of_areHomotopic hqq).1 (hR.isColimitDiagram_comp t htc)⟩

/-- **HTT Proposition 5.5.8.25 (1).** Let `C` be an ∞-category with small colimits and `S` a set of
compact projective generators for `C`. Let `D` be a small ∞-category and let
`F : P_Σ(D) ⟶ C` preserve small filtered colimits and geometric realizations. Suppose that the
restriction of `F` along the Yoneda embedding is an equivalence from `D` to the full subcategory of
`C` on the finite coproducts of objects of `S`. Then `F` is an equivalence. -/
theorem IsSetOfCompactProjectiveGenerators.isEquivalence_of_isSmallModel
    (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) {D : SSet.{u}} [D.Quasicategory]
    {F : (productPreservingPresheaves D : SSet.{u + 1}) ⟶ C}
    (hF : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} F)
    (hi : IsSmallModel (finiteCoproductsOf S) (productPreservingYoneda D ≫ F)) :
    categoricalEquivalences F := by
  let : (productPreservingPresheaves D : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hD := admitsFiniteCoproducts_model hi hC
  have hFs := (preservesSmallColimits_iff_preservesFiniteCoproducts hD hF).2 fun A _ q hq ↦
    isCoproductDiagram_comp_model hi hC hq
  have hSp (x : C _⦋0⦌) (hx : S (HomotopyCategory.mk x)) :=
    (isCompactObject_and_isProjectiveObject_iff hC).1
      ⟨hS.isCompactObject x hx, hS.isProjectiveObject x hx⟩
  have hff := isFullyFaithful_of_compactProjective hD hF hi.isFullyFaithful fun c ↦
    (isCompactObject_and_isProjectiveObject_iff hC).2
      (corepresentedPreservesColimits_of_finiteCoproductsOf hSp
        ((hi.mem_iff _).2 ⟨c, ⟨Iso.refl _⟩⟩))
  suffices hgen :
      IsGeneratedUnderColimits smallShapes.{u, u + 1} (productPreservingYoneda D ≫ F) from
    categoricalEquivalences_of_isGeneratedUnderColimits hff
      (admitsSmallColimits_productPreservingPresheaves hD) hFs hgen
  intro T hT hcol x
  have hpt : smallShapes.{u, u + 1} (Δ[0] : SSet.{u + 1}) := fun n ↦ inferInstance
  refine hS.generates T (fun s ↦ ?_) hcol x
  obtain ⟨d, ⟨e⟩⟩ := (hi.mem_iff _).1
    (le_finiteCoproductsOf _ ((mem_fullSubcategory_obj_zero S _).1 s.property))
  exact prop_of_iso_of_filtered (stableUnderColimitsOfShape_iff.2 (hcol _ hpt)) e (hT d)

/-- **HTT Proposition 5.5.8.25 (1), existence.** Let `C` be a locally small ∞-category with small
colimits and with a set `S` of compact projective generators. Then `C` is equivalent to `P_Σ(D)` for
a small ∞-category `D` with finite coproducts, which is a small model of the full subcategory of
`C` on the finite coproducts of objects of `S`. -/
theorem IsSetOfCompactProjectiveGenerators.exists_equivalence
    (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (hloc : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) :
    ∃ (D : SSet.{u}) (_ : D.Quasicategory)
      (F : (productPreservingPresheaves D : SSet.{u + 1}) ⟶ C),
      AdmitsKappaSmallCoproducts D Cardinal.aleph0.{u} ∧
      IsSmallModel (finiteCoproductsOf S) (productPreservingYoneda D ≫ F) ∧
      PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} F ∧
      categoricalEquivalences F := by
  obtain ⟨D, _, i, hi⟩ := exists_smallModel_finiteCoproductsOf hloc hC hS.essentiallySmall
  have hD := admitsFiniteCoproducts_model hi hC
  obtain ⟨F, hF, hFi⟩ := (isGeneratedCocompletion_productPreservingYoneda hD le_rfl
    filteredOrRealizationShapes_le).exists_extension
      (fun K hK ↦ hC (filteredOrRealizationShapes_le K hK).1) i
  have hi' := hi.of_areHomotopic hFi.symm
  exact ⟨D, inferInstance, F, hD, hi', hF, hS.isEquivalence_of_isSmallModel hC hF hi'⟩

/-- **HTT Proposition 5.5.8.25 (2).** Let `C` be a locally small ∞-category with small colimits and
with a set `S` of compact projective generators. For an object `x` of `C` the following are
equivalent:

1. `x` is compact and projective;
2. the functor corepresented by `x` preserves small sifted colimits;
3. `x` is a retract of a finite coproduct of objects of `S`, in the homotopy category. -/
theorem IsSetOfCompactProjectiveGenerators.tfae
    (hS : IsSetOfCompactProjectiveGenerators S)
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C)
    (hloc : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) (x : C _⦋0⦌) :
    [IsCompactObject.{u + 1, u} x ∧ IsProjectiveObject x,
      CorepresentedPreservesColimits smallSiftedShapes.{u} x,
      ∃ y, finiteCoproductsOf S y ∧ Nonempty (Retract (HomotopyCategory.mk x) y)].TFAE := by
  tfae_have 1 ↔ 2 := isCompactObject_and_isProjectiveObject_iff hC
  tfae_have 3 → 2 := by
    rintro ⟨y, hy, ⟨r⟩⟩
    exact (corepresentedPreservesColimits_of_finiteCoproductsOf (fun x hx ↦
      (isCompactObject_and_isProjectiveObject_iff hC).1
        ⟨hS.isCompactObject x hx, hS.isProjectiveObject x hx⟩)
          (x := HomotopyCategory.objEquiv y) hy).of_retract r
  tfae_have 2 → 3 := by
    intro hx
    obtain ⟨D, _, F, hD, hi, -, hF⟩ := hS.exists_equivalence hC hloc
    let : (productPreservingPresheaves D : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hgen := (isGeneratedCocompletion_productPreservingYoneda hD le_rfl
      filteredOrRealizationShapes_le).generated.comp_categoricalEquivalence
        (Or.inl ⟨fun n ↦ inferInstance, isKappaFiltered_point Cardinal.isRegular_aleph0⟩) hF
    obtain ⟨d, hd⟩ := hgen.exists_retract (hx.mono filteredOrRealizationShapes_le)
    exact ⟨_, (hi.mem_iff _).2 ⟨d, ⟨Iso.refl _⟩⟩, hd⟩
  tfae_finish

end Generators

end

end HigherToposTheory
