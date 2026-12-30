module

public import HigherToposTheory.Chapter5.CompactObjectRetracts
public import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
public import HigherToposTheory.Chapter5.SiftedColimitCriterion
public import HigherToposTheory.Chapter5.SiftedCorepresentables
import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter6.UniversalColimits

/-!
# Projective objects and compact projective objects

This file formalizes
[HTT Definition 5.5.8.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=530) and Remarks
5.5.8.19 and 5.5.8.20, April 2017, printed p. 512. Let `C` be an ∞-category with geometric
realizations of simplicial objects. An object `P` of `C` is projective if the functor `Map(P, -)`
with values in spaces preserves geometric realizations.

* `IsProjectiveObject`, Definition 5.5.8.18.
* `IsProjectiveObject.coproduct`, Remark 5.5.8.19: projective objects are stable under the finite
  coproducts which exist in `C`.
* `isCompactObject_and_isProjectiveObject_iff`, Remark 5.5.8.20: in an ∞-category with small
  colimits, `P` is compact and projective exactly when `Map(P, -)` preserves small sifted colimits.

As for compact objects (`HigherToposTheory.Chapter5.AdjointCompactObjects`), the functor
`Map(P, -)` takes values in the ∞-category of spaces in the universe of `C`, and preservation is
tested on the lifts of the colimit cones of `C`. So `C` need not be locally small. HTT prints `S`,
which denotes the small spaces when sizes are distinguished
([HTT Remark 1.2.16.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70)). The two readings
agree if the mapping spaces out of `P` are essentially small. The existence of geometric
realizations is part of the condition.

For Remark 5.5.8.20, HTT applies Corollary 5.5.8.17 to the functor `Map(P, -)`. That functor is
defined on a lift of `C` to a larger universe. We prove the corollary for functors `f` from the lift
of `C` to an ∞-category `E` with small colimits (`isColimitDiagram_liftCone_comp_of_sifted`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (uliftJoinStdIso)
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Definitions -/

/-- The functor corepresented by `x` preserves the colimits indexed by the shapes in `𝒦`. -/
@[expose] def CorepresentedPreservesColimits (𝒦 : ObjectProperty SSet.{v}) {C : SSet.{v}}
    (x : C _⦋0⦌) : Prop :=
  ∀ ⦃K : SSet.{v}⦄, 𝒦 K → ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
    IsColimitDiagram (compactTestCone x c)

/-- The shape `N(Δ)ᵒᵖ` of geometric realizations. -/
@[expose] def realizationShape : ObjectProperty SSet.{v} := fun K ↦
  K = (simplexCategoryNerve.{v}).op

/-- **HTT Definition 5.5.8.18.** Let `C` be an ∞-category with geometric realizations of simplicial
objects. An object `x` of `C` is projective if the functor which it corepresents preserves geometric
realizations. The assumptions on `C` are part of the condition. The mapping spaces out of `x` may be
large: if the definition is read with values in small spaces, they are in addition essentially
small. -/
structure IsProjectiveObject {C : SSet.{v}} (x : C _⦋0⦌) : Prop where
  /-- The ambient simplicial set is an ∞-category. -/
  quasicategory : C.Quasicategory
  /-- Simplicial objects have geometric realizations. -/
  admits_realizations : AdmitsColimitsIndexedBy realizationShape C
  /-- The corepresented functor preserves geometric realizations. -/
  preserves_realizations : CorepresentedPreservesColimits realizationShape x

section Closure

variable {𝒦 : ObjectProperty SSet.{v}} {C : SSet.{v}} [C.Quasicategory]

omit [C.Quasicategory] in
theorem CorepresentedPreservesColimits.mono {𝒦' : ObjectProperty SSet.{v}} (h𝒦 : 𝒦' ≤ 𝒦)
    {x : C _⦋0⦌} (h : CorepresentedPreservesColimits 𝒦 x) : CorepresentedPreservesColimits 𝒦' x :=
  fun K hK ↦ h (h𝒦 K hK)

/-- The objects whose corepresented functor preserves given colimits are stable under retracts. -/
theorem CorepresentedPreservesColimits.of_retract {x y : C _⦋0⦌}
    (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    (hy : CorepresentedPreservesColimits 𝒦 y) : CorepresentedPreservesColimits 𝒦 x :=
  fun _ hK c hc ↦ isColimitDiagram_compactTestCone_of_retract h (hy hK c hc)

/-- The objects whose corepresented functor preserves the colimits indexed by certain sifted shapes
are stable under finite coproducts. -/
theorem CorepresentedPreservesColimits.coproduct (h𝒦 : ∀ K, 𝒦 K → IsSifted K)
    {A : Type v} [Finite A]
    {q : simplicialRightCone (nerve (Discrete A)) ⟶ C} (hq : IsCoproductDiagram q)
    (h : ∀ a, CorepresentedPreservesColimits 𝒦
      ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) a)) :
    CorepresentedPreservesColimits 𝒦 (colimitConeApex q) :=
  fun K hK c hc ↦ isColimitDiagram_compactTestCone_coproduct (h𝒦 K hK) c hq
    fun a ↦ h a hK c hc

/-- A retract of a projective object is projective. -/
theorem IsProjectiveObject.of_retract {x y : C _⦋0⦌}
    (h : Retract (HomotopyCategory.mk x) (HomotopyCategory.mk y))
    (hy : IsProjectiveObject y) : IsProjectiveObject x :=
  ⟨hy.1, hy.2, hy.3.of_retract h⟩

/-- **HTT Remark 5.5.8.19.** Let `C` be an ∞-category with geometric realizations. A coproduct in
`C` of finitely many projective objects is projective. The other finite coproducts of `C` need not
exist. -/
theorem IsProjectiveObject.coproduct (hC : AdmitsColimitsIndexedBy realizationShape C)
    {A : Type v} [Finite A] {q : simplicialRightCone (nerve (Discrete A)) ⟶ C}
    (hq : IsCoproductDiagram q)
    (h : ∀ a, IsProjectiveObject ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) a)) :
    IsProjectiveObject (colimitConeApex q) where
  quasicategory := inferInstance
  admits_realizations := hC
  preserves_realizations := .coproduct
    (fun K (hK : K = _) ↦ hK ▸ isSifted_op_nerve_asSmall_simplexCategory) hq fun a ↦ (h a).3

end Closure

/-! ## Sifted colimits -/

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

private theorem isColimitDiagram_liftCone_comp_congr {K C : SSet.{u + 1}} [C.Quasicategory]
    {E : SSet.{u + 2}} [E.Quasicategory] {q q' : simplicialRightCone K ⟶ C} (h : AreHomotopic q q')
    (f : L.obj C ⟶ E) : IsColimitDiagram (liftCone.{u + 1, u + 2} q ≫ f) ↔
      IsColimitDiagram (liftCone.{u + 1, u + 2} q' ≫ f) := by
  have h₁ : AreHomotopic (L.map q ≫ f) (L.map q' ≫ f) :=
    h.uliftFunctor_map.{u + 1, u + 2}.comp_right f
  have h₂ := h₁.comp_left (uliftJoinStdIso.{u + 1, u + 2} K ⦋0⦌).inv
  exact isColimitDiagram_iff_of_areHomotopic h₂

/-- **HTT Corollary 5.5.8.17** for functors on the lift of an ∞-category `C` to a larger universe.
Let `C` have small colimits and let `E` have small colimits. If the functor `f` carries the lifts of
small filtered colimit cones and of geometric realizations in `C` to colimit cones, then it
carries the lifts of all small sifted colimit cones to colimit cones. -/
theorem isColimitDiagram_liftCone_comp_of_sifted {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) {E : SSet.{u + 2}} [E.Quasicategory]
    (hE : AdmitsColimitsIndexedBy smallShapes.{u, u + 2} E)
    {f : (SSet.uliftFunctor.{u + 2, u + 1}).obj C ⟶ E}
    (hf : ∀ K, filteredOrRealizationShapes.{u} K → ∀ q : simplicialRightCone K ⟶ C,
      IsColimitDiagram q → IsColimitDiagram (liftCone.{u + 1, u + 2} q ≫ f))
    {K : SSet.{u + 1}} (hK : smallSiftedShapes.{u} K) {q : simplicialRightCone K ⟶ C}
    (hq : IsColimitDiagram q) : IsColimitDiagram (liftCone.{u + 1, u + 2} q ≫ f) := by
  have := hK.1
  let I : SSet.{u} := FunctorToTypes.shrink.{u} K
  let s := shrinkLiftIso.{u, u + 1} K
  obtain ⟨F, -, hF⟩ := (isFreeCocompletion_printedYonedaEmbedding I).exists_extension hC
    (g := s.hom ≫ simplicialRightConeDiagram.app K ≫ q) (fun _ _ h ↦ h.elim)
  obtain ⟨J, _, k, l, hJ, hkl⟩ := SiftedColimitCriterion.exists_small_admitsFiniteCoproducts I
  let P := productPreservingPresheaves J
  let : (P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hgen := isGeneratedCocompletion_productPreservingYoneda hJ le_rfl
    filteredOrRealizationShapes_le
  obtain ⟨g, hg, hgF⟩ := hgen.exists_extension
      (fun K hK ↦ hC (filteredOrRealizationShapes_le K hK).1) (l ≫ F)
  have hL {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ (P : SSet.{u + 1})) :
      liftCone.{u + 1, u + 2} q ≫ L.map g ≫ f = liftCone.{u + 1, u + 2} (q ≫ g) ≫ f := by
    unfold liftCone
    rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  obtain ⟨t, ht, htc⟩ := admitsColimitsIndexedBy_productPreservingPresheaves (C := J) hK
    (s.inv ≫ k ≫ productPreservingYoneda J)
  have h₁ := preservesSmallSiftedColimits_of_filtered_of_realization hJ hg hK t htc
  have h₂ := hgen.isColimitDiagram_liftCone_comp_of_preserves hE (f := L.map g ≫ f)
    (fun K hK q hq ↦ by rw [hL]; exact hf K hK _ (hg hK q hq))
    (isColimitDiagram_productPreservingPresheaves_ι hK.2 htc)
  rw [hL] at h₂
  have h₃ := hkl.comp_right F
  rw [Category.assoc] at h₃
  have h₄ := (((hgF.comp_left k).trans h₃).trans hF).comp_left s.inv
  rw [Iso.inv_hom_id_assoc] at h₄
  have hqt : AreHomotopic (t ≫ g) q := h₁.areHomotopic hq (by
    rw [← Category.assoc, ht]
    simpa only [Category.assoc] using h₄)
  exact (isColimitDiagram_liftCone_comp_congr hqt f).1 h₂

private theorem admitsColimits_spaces :
    AdmitsColimitsIndexedBy smallShapes.{u, u + 2} spaces.{u + 1} := fun K hK b ↦
  have : FunctorToTypes.Small.{u} K := hK
  have : FunctorToTypes.Small.{u + 1} K := fun d ↦
    Small.mk' ((equivShrink.{u} (K.obj d)).trans Equiv.ulift.{u + 1}.symm)
  exists_colimitDiagram_spaces b

/-- Let `C` have small colimits. A corepresented functor on `C` preserves small sifted colimits
exactly when it preserves small filtered colimits and geometric realizations. -/
theorem corepresentedPreservesColimits_smallSiftedShapes_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) {x : C _⦋0⦌} :
    CorepresentedPreservesColimits smallSiftedShapes.{u} x ↔
      CorepresentedPreservesColimits filteredOrRealizationShapes.{u} x := by
  refine ⟨fun h ↦ h.mono filteredOrRealizationShapes_le, fun h K hK c hc ↦ ?_⟩
  exact isColimitDiagram_liftCone_comp_of_sifted hC admitsColimits_spaces h hK hc

/-- The functor corepresented by a compact projective object preserves small filtered colimits and
geometric realizations. -/
theorem IsProjectiveObject.corepresentedPreservesColimits {C : SSet.{u + 1}} {x : C _⦋0⦌}
    (h : IsProjectiveObject x) (h' : IsCompactObject.{u + 1, u} x) :
    CorepresentedPreservesColimits filteredOrRealizationShapes.{u} x := by
  rw [isCompactObject_iff_isKappaCompactObject.{u + 1, u, u}] at h'
  rintro K (⟨_, hK⟩ | hK) c hc
  · exact h'.2 hK c hc
  · exact h.3 hK c hc

/-- Compactness and projectivity in terms of the shapes of HTT Proposition 5.5.8.15. The existence
of the colimits is not a consequence of the condition on the right-hand side. -/
theorem isCompactObject_and_isProjectiveObject_iff_preserves {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsColimitsIndexedBy filteredOrRealizationShapes.{u} C) {x : C _⦋0⦌} :
    IsCompactObject.{u + 1, u} x ∧ IsProjectiveObject x ↔
      CorepresentedPreservesColimits filteredOrRealizationShapes.{u} x := by
  refine ⟨fun h ↦ h.2.corepresentedPreservesColimits h.1, ?_⟩
  rw [isCompactObject_iff_isKappaCompactObject.{u + 1, u, u}]
  exact fun h ↦ ⟨⟨⟨inferInstance, Cardinal.isRegular_aleph0, fun hK p ↦
      hC (Or.inl ⟨inferInstance, hK⟩) p⟩, fun hK c hc ↦ h (Or.inl ⟨inferInstance, hK⟩) c hc⟩,
      inferInstance, fun K hK ↦ hC (Or.inr hK), fun K hK ↦ h (Or.inr hK)⟩

/-- **HTT Remark 5.5.8.20.** Let `C` be an ∞-category with small colimits. An object of `C` is
compact and projective if and only if the functor which it corepresents preserves small sifted
colimits. -/
theorem isCompactObject_and_isProjectiveObject_iff {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsColimitsIndexedBy smallShapes.{u, u + 1} C) {x : C _⦋0⦌} :
    IsCompactObject.{u + 1, u} x ∧ IsProjectiveObject x ↔
      CorepresentedPreservesColimits smallSiftedShapes.{u} x := by
  rw [isCompactObject_and_isProjectiveObject_iff_preserves
      fun K hK ↦ hC (filteredOrRealizationShapes_le K hK).1,
    corepresentedPreservesColimits_smallSiftedShapes_iff hC]

end

end HigherToposTheory
