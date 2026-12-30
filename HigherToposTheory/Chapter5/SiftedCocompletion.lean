module

public import HigherToposTheory.Chapter5.FullSubcategoryCocompletion
public import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import all HigherToposTheory.Chapter5.GeneratedCocompletion
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.ProductPreservingLocalization
import all HigherToposTheory.Chapter5.PresheafSimplicialResolution
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter5.HomotopyReflection
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# The universal property of `P_Σ(C)`

[HTT Proposition 5.5.8.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=528) and
[Remark 5.5.8.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=529),
April 2017, printed pp. 510 and 511.

Let `C` be a small ∞-category with finite coproducts, and let `j : C ⟶ P_Σ(C)` be the Yoneda
embedding.

* `categoricalEquivalences_productPreservingYonedaRestriction`, part (1): restriction along `j` is
  an equivalence from the functors which preserve small filtered colimits and geometric realizations
  to all functors on `C`.
* `preservesSmallSiftedColimits_of_filtered_of_realization`, part (2): such functors preserve all
  small sifted colimits.
* `preservesSmallColimits_iff_preservesFiniteCoproducts`, part (3): such a functor `g` preserves
  small colimits exactly when `j ≫ g` preserves finite coproducts.
* `isFreeCocompletion_productPreservingYoneda`, HTT Remark 5.5.8.16 (1) and (2).

Parts (1) and (2) follow from HTT Lemma 5.5.8.14 and Remark 5.3.5.9
(`HigherToposTheory.Chapter5.GeneratedCocompletion`). For part (3), embed the target in an
∞-category `E` with small colimits as in HTT and let `F` be the extension of `j ≫ g` to a functor
`𝒫(C) ⟶ E` which preserves small colimits. HTT uses a right adjoint of `F`. Here we show instead
that the canonical transformation from `F` to its composite with the reflection `𝒫(C) ⟶ P_Σ(C)` is
an equivalence. It is one on the representable presheaves, on their finite coproducts by the
hypothesis on `j ≫ g`, and then on all presheaves, by HTT Lemma 5.5.8.13. A colimit cone in
`P_Σ(C)` is the reflection of a colimit cone of presheaves, so `g` preserves it.

The target `D` is any quasicategory in `SSet.{u + 1}`, for `C` in `SSet.{u}`. It need not be locally
small. Diagram shapes lie in `SSet.{u + 1}` and are degreewise `u`-small.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension IndAmbient

set_option backward.isDefEq.respectTransparency false

/-- Let `q` and `r` be colimit cones with homotopic bases. A functor carries `q` to a colimit cone
exactly when it carries `r` to a colimit cone. -/
theorem IsColimitDiagram.comp_iff_of_areHomotopic_base {K X Y : SSet.{v}} [X.Quasicategory]
    [Y.Quasicategory] {q r : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q)
    (hr : IsColimitDiagram r) (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (simplicialRightConeDiagram.app K ≫ r)) (g : X ⟶ Y) :
    IsColimitDiagram (q ≫ g) ↔ IsColimitDiagram (r ≫ g) := by
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨q', hq', hqq⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) q h
  have hcol := (isColimitDiagram_iff_of_areHomotopic hqq).1 hq
  obtain ⟨T, rfl, rfl⟩ := exists_joinInterval_of_isColimitDiagram q' r hq' rfl hcol
  refine (isColimitDiagram_iff_of_areHomotopic (hqq.comp_right g)).trans ?_
  rw [Category.assoc, Category.assoc]
  refine colimitCones_iff_of_apexEquivalence (T ≫ g) ?_
  have := apexEquivalence_of_colimitCones T hcol hr
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 this
  exact (isIso_homMk_iff_nonempty_invStruct _).2
    ⟨(I.map g).ofEq (SSet.yonedaEquiv_comp (simplicialJoinInr K Δ[1] ≫ T) g).symm⟩

/-- The shapes of HTT Proposition 5.5.8.15: small filtered simplicial sets,
and the shape `N(Δ)ᵒᵖ` of geometric realizations. -/
@[expose] def filteredOrRealizationShapes : ObjectProperty SSet.{u + 1} := fun K ↦
  (FunctorToTypes.Small.{u} K ∧ IsKappaFiltered K Cardinal.aleph0.{u}) ∨
    K = (simplexCategoryNerve.{u + 1}).op

/-- The small sifted shapes. -/
@[expose] def smallSiftedShapes : ObjectProperty SSet.{u + 1} := fun K ↦
  FunctorToTypes.Small.{u} K ∧ IsSifted K

/-- Small filtered simplicial sets and `N(Δ)ᵒᵖ` are small and sifted. -/
theorem filteredOrRealizationShapes_le : filteredOrRealizationShapes.{u} ≤ smallSiftedShapes := by
  rintro K (⟨hs, hK⟩ | rfl)
  · exact ⟨hs, hK.isSifted⟩
  · exact ⟨ProductPreservingLocalization.small_simplexCategoryNerve_op,
      isSifted_op_nerve_asSmall_simplexCategory⟩

section

variable {C : SSet.{u}} [C.Quasicategory]

/-- `P_Σ(C)` is stable under small sifted colimits in the presheaves on `C`. -/
theorem stableUnderColimitsOfShape_productPreservingPresheafObjects {K : SSet.{u + 1}}
    (hK : smallSiftedShapes.{u} K) :
    StableUnderColimitsOfShape (productPreservingPresheafObjects C) K :=
  let := hK.1
  stableUnderColimitsOfShape_iff.2 fun _ hq hP ↦
    productPreservingPresheafObjects_colimitConeApex hK.2.1 hK.2.2 hq hP

/-- `P_Σ(C)` has small sifted colimits. -/
theorem admitsColimitsIndexedBy_productPreservingPresheaves :
    AdmitsColimitsIndexedBy smallSiftedShapes.{u}
      (productPreservingPresheaves C : SSet.{u + 1}) :=
  admitsColimitsIndexedBy_fullSubcategory_presheaves (fun _ hK ↦ hK.1)
    fun _ ↦ stableUnderColimitsOfShape_productPreservingPresheafObjects

/-- Let `𝒦` be a collection of small sifted shapes which contains the small filtered simplicial
sets and `N(Δ)ᵒᵖ`. Then `P_Σ(C)` is the cocompletion of `C` under the colimits indexed by `𝒦`,
generated by the representable presheaves. -/
theorem isGeneratedCocompletion_productPreservingYoneda
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) {𝒦 : ObjectProperty SSet.{u + 1}}
    (h₁ : filteredOrRealizationShapes.{u} ≤ 𝒦) (h₂ : 𝒦 ≤ smallSiftedShapes.{u}) :
    IsGeneratedCocompletion 𝒦 (productPreservingYoneda C) (productPreservingPresheaves C).ι :=
  isGeneratedCocompletion_fullSubcategory (fun K hK ↦ (h₂ K hK).1) (productPreservingYoneda_ι C)
    (fun K hK ↦ stableUnderColimitsOfShape_productPreservingPresheafObjects (h₂ K hK))
    fun _ hT hcl ↦ productPreservingPresheafObjects_le hC hT
      (fun K hs hK ↦ hcl K (h₁ K (Or.inl ⟨hs, hK⟩))) (hcl _ (h₁ _ (Or.inr rfl)))

/-- **HTT Proposition 5.5.8.15 (1).** Let `C` be a small ∞-category with finite coproducts, and
let `D` be an ∞-category with small filtered colimits and geometric realizations. Composition with
the Yoneda embedding `j : C ⟶ P_Σ(C)` is an equivalence from the functors `P_Σ(C) ⟶ D` which
preserve small filtered colimits and geometric realizations to all functors `C ⟶ D`. -/
theorem categoricalEquivalences_productPreservingYonedaRestriction
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : AdmitsColimitsIndexedBy filteredOrRealizationShapes.{u} D) :
    categoricalEquivalences ((functorsPreservingColimits filteredOrRealizationShapes.{u}
      (productPreservingPresheaves C : SSet.{u + 1}) D).ι ≫
        (pre (productPreservingYoneda C)).app D) :=
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (isGeneratedCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le).categoricalEquivalences_restriction hD

/-- **HTT Remark 5.5.8.16 (1) and (2).** The ∞-category `P_Σ(C)` is obtained from `C` by freely
adjoining small filtered colimits and geometric realizations. It is also obtained by freely
adjoining small sifted colimits. Any collection of shapes between these two gives the same. -/
theorem isFreeCocompletion_productPreservingYoneda
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) {𝒦 : ObjectProperty SSet.{u + 1}}
    (h₁ : filteredOrRealizationShapes.{u} ≤ 𝒦) (h₂ : 𝒦 ≤ smallSiftedShapes.{u}) :
    IsFreeCocompletion 𝒦 ∅ (productPreservingYoneda C) :=
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (isGeneratedCocompletion_productPreservingYoneda hC h₁ h₂).isFreeCocompletion
    fun K hK ↦ admitsColimitsIndexedBy_productPreservingPresheaves (h₂ K hK)

/-- **HTT Proposition 5.5.8.15 (2).** A functor on `P_Σ(C)` which preserves small filtered colimits
and geometric realizations preserves all small sifted colimits. The target need not have any
colimits. -/
theorem preservesSmallSiftedColimits_of_filtered_of_realization
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    {g : (productPreservingPresheaves C : SSet.{u + 1}) ⟶ D}
    (hg : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} g) :
    PreservesColimitsIndexedBy smallSiftedShapes.{u} g := fun _ hK _ hq ↦
  let : (productPreservingPresheaves C : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let := hK.1
  (isGeneratedCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le).isColimitDiagram_comp hg
      (isColimitDiagram_productPreservingPresheaves_ι hK.2 hq)

open IsGeneratedCocompletion in
/-- **HTT Proposition 5.5.8.15 (3).** Let `g` be a functor on `P_Σ(C)` which preserves small
filtered colimits and geometric realizations. Then `g` preserves small colimits if and only if its
restriction along the Yoneda embedding `j : C ⟶ P_Σ(C)` preserves finite coproducts. HTT assumes
that the target has finite coproducts; this is not needed. -/
theorem preservesSmallColimits_iff_preservesFiniteCoproducts
    (hC : AdmitsKappaSmallCoproducts C Cardinal.aleph0.{u}) {D : SSet.{u + 1}} [D.Quasicategory]
    {g : (productPreservingPresheaves C : SSet.{u + 1}) ⟶ D}
    (hg : PreservesColimitsIndexedBy filteredOrRealizationShapes.{u} g) :
    PreservesColimitsIndexedBy smallShapes.{u, u + 1} g ↔
      ∀ (A : Type (u + 1)) [Finite A]
        (q : simplicialJoin (nerve (Discrete A)) (Δ[0] : SSet.{u + 1}) ⟶
          (SSet.uliftFunctor.{u + 1, u}).obj C), IsCoproductDiagram q →
            IsCoproductDiagram (q ≫ productPreservingYoneda C ≫ g) := by
  let P := productPreservingPresheaves C
  let j := productPreservingYoneda C
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : (printedPresheaves C).Quasicategory := quasicategory_ihom _ _
  have hsmall (A : Type (u + 1)) [Finite A] : FunctorToTypes.Small.{u} (nerve (Discrete A)) :=
    @small_nerve_of_thin (Discrete A) _ _ (Countable.toSmall _)
  constructor
  · intro h A _ q hq
    exact (congrArg (IsColimitDiagram (K := nerve (Discrete A))) (Category.assoc q j g)).mp
      (h (hsmall A) _ (isCoproductDiagram_productPreservingYoneda hq))
  intro hfin
  have hgen := isGeneratedCocompletion_productPreservingYoneda hC le_rfl
    filteredOrRealizationShapes_le
  obtain ⟨E, _, e, F, -, he, hF, hgF⟩ := exists_ambient D (j ≫ g)
  have hiF := hgen.areHomotopic_lift he hF hg hgF
  -- The functors `ι ≫ F` and `g` carry the same cones to colimit cones.
  have key {K : SSet.{u + 1}} (c : simplicialRightCone K ⟶ (P : SSet.{u + 1})) :
      IsColimitDiagram (liftCone.{u + 1, u + 2} (c ≫ P.ι) ≫ F) ↔ IsColimitDiagram (c ≫ g) := by
    rw [liftCone_comp, Category.assoc, isColimitDiagram_comp_iff_of_areHomotopic hiF,
      ← Category.assoc, ← liftCone_comp]
    exact he _
  have hFq {K : SSet.{u + 1}} (hK : FunctorToTypes.Small.{u} K)
      {q : simplicialRightCone K ⟶ printedPresheaves C} (hq : IsColimitDiagram q) :
      IsColimitDiagram (liftCone.{u + 1, u + 2} q ≫ F) :=
    hF (small_lift.{u + 1, u + 2, u} K) _ ((isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2 hq)
  obtain ⟨R, hR⟩ := isReflectiveSubcategory_productPreservingPresheafObjects hC
  let L := lift.{u + 1, u + 2}
  have hιR := areHomotopic_ι_comp_reflector hR
  have hy : AreHomotopic (printedYonedaEmbedding C ≫ R) j := by
    have := hιR.comp_left j
    rwa [Category.comp_id, ← Category.assoc, productPreservingYoneda_ι] at this
  -- `F` inverts the reflection to `P_Σ(C)`.
  have hRF : AreHomotopic F (L.map (R ≫ P.ι) ≫ F) := by
    have hyF : AreHomotopic (PresheafAmbient.yoneda.{u, u + 2} C ≫ L.map (R ≫ P.ι) ≫ F)
        (PresheafAmbient.yoneda.{u, u + 2} C ≫ F) := by
      have h₁ := hiF.comp_left (L.map (printedYonedaEmbedding C ≫ R))
      have h₂ := ((hy.comp_right g).uliftFunctor_map).comp_right e
      refine AreHomotopic.trans ?_ (h₂.trans hgF.symm)
      simpa only [PresheafAmbient.yoneda, L, Functor.map_comp, Category.assoc] using h₁
    obtain ⟨H, hH₀, hH, hiso⟩ := LeftKanExtensionComparison.exists_cylinder
      (PresheafAmbient.categoricalEquivalences_yonedaCorestriction.{u, u + 2} C)
      (fun x ↦ hF (PresheafAmbient.densityIndex_small.{u, u + 2} C x) _
        (PresheafAmbient.isColimitDiagram_densityCone.{u, u + 2} C x)) hyF
    subst hH₀
    have hstep {K : SSet.{u + 1}} (hK : FunctorToTypes.Small.{u} K)
        {q : simplicialRightCone K ⟶ printedPresheaves C} (hq : IsColimitDiagram q)
        (hq' : IsColimitDiagram (q ≫ R ≫ g))
        (hk : ∀ k, LeftKanExtensionComparison.IsIsoAt H
          (ULift.up ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) :
        LeftKanExtensionComparison.IsIsoAt H (ULift.up (colimitConeApex q)) := by
      rw [← colimitConeApex_liftCone]
      refine LeftKanExtensionComparison.isIsoAt_colimitConeApex (hFq hK hq)
        ((isColimitDiagram_comp_iff_of_areHomotopic hH _).1 ?_) fun k ↦ ?_
      · have h := (key (q ≫ R)).2 ((congrArg (IsColimitDiagram (K := K))
          (Category.assoc q R g)).mpr hq')
        rw [Category.assoc q R P.ι, liftCone_comp, Category.assoc] at h
        exact h
      · rw [liftCone_diagram]
        exact hk k.down
    have hsift {K : SSet.{u + 1}} (hK : filteredOrRealizationShapes.{u} K)
        {q : simplicialRightCone K ⟶ printedPresheaves C} (hq : IsColimitDiagram q) :
        IsColimitDiagram (q ≫ R ≫ g) := by
      rw [← Category.assoc]
      exact hg hK _ (hR.isColimitDiagram_comp q hq)
    refine (LeftKanExtensionComparison.areHomotopic_of_forall_isIsoAt fun x ↦ ?_).trans hH.symm
    refine ProductPreservingLocalization.of_printedPresheaf (C := C)
      (T := fun y ↦ LeftKanExtensionComparison.IsIsoAt H (ULift.up (HomotopyCategory.objEquiv y)))
      (fun {K} hs hK q hq hk ↦ hstep hs hq (hsift (Or.inl ⟨hs, hK⟩) hq) hk)
      (fun q hq hk ↦ hstep ProductPreservingLocalization.small_simplexCategoryNerve_op hq
        (hsift (Or.inr rfl) hq) hk) (fun {A} _ d t ht hb ↦ ?_) x.down
    refine hstep (hsmall A) ht ?_ fun k ↦ ?_
    · obtain ⟨q, hq, hcol⟩ := ProductPreservingLocalization.exists_isCoproductDiagram_lift hC d
      have h₁ : AreHomotopic (simplicialRightConeDiagram.app _ ≫ t ≫ R)
          (simplicialRightConeDiagram.app _ ≫ q ≫ j) := by
        rw [← Category.assoc, hb, ← Category.assoc, hq, Category.assoc]
        exact hy.comp_left d
      rw [← Category.assoc, (hR.isColimitDiagram_comp t ht).comp_iff_of_areHomotopic_base
        (isCoproductDiagram_productPreservingYoneda hcol) h₁, Category.assoc]
      exact hfin A q hcol
    · rw [hb]
      exact hiso (ULift.up (d.app (op ⦋0⦌) k))
  -- A colimit cone in `P_Σ(C)` is the reflection of a colimit cone of presheaves.
  intro K hK q hq
  have hK' : FunctorToTypes.Small.{u} K := hK
  obtain ⟨t, ht, htc⟩ := ProductPreservingLocalization.admitsSmallColimits (K := K)
    (simplicialRightConeDiagram.app K ≫ q ≫ P.ι)
  have h₁ : AreHomotopic (simplicialRightConeDiagram.app K ≫ t ≫ R)
      (simplicialRightConeDiagram.app K ≫ q) := by
    rw [← Category.assoc, ht]
    simpa only [Category.assoc, Category.comp_id] using
      hιR.comp_left (simplicialRightConeDiagram.app K ≫ q)
  rw [← (hR.isColimitDiagram_comp t htc).comp_iff_of_areHomotopic_base hq h₁, ← key, Category.assoc,
    liftCone_comp, Category.assoc, ← isColimitDiagram_comp_iff_of_areHomotopic hRF]
  exact hFq hK' htc

end

end

end HigherToposTheory
