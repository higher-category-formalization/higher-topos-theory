module

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.AccessibleBousfieldLocalizations
import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import all Mathlib.CategoryTheory.Functor.FunctorHom
import all Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Model structures for truncated spaces

For the Kan–Quillen model structure on simplicial sets, `N(A°)` is the ∞-category of spaces, which
is accessible. So `exists_bousfieldLocalization_of_isAccessibleLocalization` applies to every
accessible localization of the ∞-category of spaces, without a further hypothesis.

Let `n ≥ -2`. The `n`-truncated spaces form a reflective subcategory of the ∞-category of spaces.
Filtered colimits of `n`-truncated spaces are `n`-truncated, so the localization is accessible. This
argument names no small set of maps. HTT A.3.7.8 gives a localization of the Kan–Quillen
model structure. Its fibrant objects are the `n`-truncated Kan complexes. Its weak equivalences are
the maps `X ⟶ Y` such that `Z^Y ⟶ Z^X` is a weak homotopy equivalence for every `n`-truncated Kan
complex `Z`.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.BifibrantNerve HigherToposTheory.IsInfinityTopos Limits MonoidalClosed
open MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace AccessibleBousfieldLocalizationsExamples

/-! ### Two simplicial enrichments of `SSet`

`spaces` uses Mathlib's enrichment of simplicial objects, and the simplicial model category
`SSet` uses the enrichment of a closed monoidal category in itself. They are equal. -/

private theorem enrichment_ext {V C : Type*} [Category* V] [MonoidalCategory V] [Category* C]
    {I J : EnrichedOrdinaryCategory V C}
    (h : I.toEnrichedCategory.Hom = J.toEnrichedCategory.Hom)
    (hid : HEq I.toEnrichedCategory.id J.toEnrichedCategory.id)
    (hcomp : HEq I.toEnrichedCategory.comp J.toEnrichedCategory.comp)
    (he : HEq (@I.homEquiv) (@J.homEquiv)) : I = J := by
  obtain @⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := I
  obtain @⟨⟨_, _, _, _, _, _⟩, _, _, _⟩ := J
  cases h
  cases hid
  cases hcomp
  cases he
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem enrichment_eq : (SimplicialObject.instSimplicialCategorySSet :
    EnrichedOrdinaryCategory SSet.{0} SSet.{0}) =
      MonoidalClosed.enrichedOrdinaryCategorySelf _ := by
  refine enrichment_ext rfl ?_ ?_ ?_
  · refine heq_of_eq (funext fun x ↦ ?_)
    rfl
  · refine heq_of_eq (funext fun x ↦ funext fun y ↦ funext fun z ↦ ?_)
    apply MonoidalClosed.uncurry_injective
    refine Eq.trans ?_ ((congrArg _ (MonoidalClosed.comp_eq x y z)).trans
      (MonoidalClosed.uncurry_curry _)).symm
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨t, a, b⟩
    rfl
  · refine heq_of_eq (funext fun x ↦ funext fun y ↦ Equiv.ext fun f ↦ ?_)
    rfl

/-! ### Truncated spaces -/

private theorem closed_of_iso {C D : SSet.{1}} [C.Quasicategory] [D.Quasicategory] (e : C ≅ D)
    {n : ℤ} {κ : Cardinal.{0}} (h : TruncatedClosedUnderFilteredColimits.{0} D n κ) :
    TruncatedClosedUnderFilteredColimits.{0} C n κ := by
  intro K _ hK q hq hx
  refine (isTruncatedObject_iff_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso e.hom) _).1 ?_
  exact h hK (q ≫ e.hom) ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom) q).2 hq) fun x ↦
      (isTruncatedObject_iff_of_categoricalEquivalence
        (categoricalEquivalences.of_isIso e.hom) _).2 (hx x)

/-- Filtered colimits of `n`-truncated spaces are `n`-truncated. -/
private theorem closed_spaces (n : ℤ) (κ : Cardinal.{0}) :
    TruncatedClosedUnderFilteredColimits.{0} spaces.{0} n κ := by
  let e : PresheafAmbient.presheaves.{0, 1} (Δ[0] : SSet.{0}) ≅ spaces.{0} :=
    uliftFunctorSelfIso.{1} _ ≪≫ presheaves.pointIso
  intro K _ hK
  exact closed_of_iso e.symm (PresheafAmbient.truncatedClosedUnderFilteredColimits _ n κ) hK

/-! ### The ∞-category `N(A°)` is the ∞-category of spaces

The lemmas are stated for an enrichment `I` of `SSet` and an object property `E`, which are equal to
those used for `spaces`. -/

section Nerve

variable {I : EnrichedOrdinaryCategory SSet.{0} SSet.{0}} {E : ObjectProperty SSet.{0}}
  (hI : SimplicialObject.instSimplicialCategorySSet = I) (hE : SSet.KanComplex = E)

include hI hE

private theorem isIndAccessible_nerve :
    IsIndAccessible.{0} (SimplicialNerve E.FullSubcategory) := by
  subst hI hE
  exact isIndAccessible_spaces

private theorem admitsSmallColimits_nerve :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (SimplicialNerve E.FullSubcategory) := by
  subst hI hE
  exact admitsSmallColimits_spaces

private theorem isReflective_nerve {n : ℤ} (hn : -2 ≤ n) :
    IsReflectiveSubcategory (truncatedObjectProperty n (SimplicialNerve E.FullSubcategory)) := by
  subst hI hE
  exact isInfinityTopos_spaces.isReflectiveSubcategory_truncated hn

private theorem closed_nerve (n : ℤ) (κ : Cardinal.{0}) :
    TruncatedClosedUnderFilteredColimits.{0} (SimplicialNerve E.FullSubcategory) n κ := by
  subst hI hE
  exact closed_spaces n κ

private theorem isTruncatedObject_nerve_iff (n : ℤ)
    (z : (SimplicialNerve E.FullSubcategory) _⦋0⦌) :
    IsTruncatedObject n z ↔ IsHomotopyTruncated n (simplicialNerveVertexEquiv _ z).obj := by
  subst hI hE
  obtain ⟨X, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective z
  have : X.obj.KanComplex := X.property
  exact isTruncatedObject_spaces_iff n X.obj

end Nerve

/-! ### The Kan–Quillen model structure -/

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private theorem simplicial : IsSimplicialModelCategory.{0} SSet.{0} :=
  ⟨simplicialSetTensorCotensor.{0}, simplicialSetTensorCotensor_isModelCompatible⟩

private theorem combinatorial : IsCombinatorialModelCategory.{0} SSet.{0} := by
  obtain ⟨_, _, _, hI, hJ⟩ := KanModelStructure.combinatorial.{0}
  exact .of_generators hI hJ

private theorem isCofibrant (X : SSet.{0}) : IsCofibrant X :=
  (isCofibrant_iff X).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private theorem kan_eq :
    (SSet.KanComplex : ObjectProperty SSet.{0}) = bifibrantObjects SSet.{0} := by
  ext X
  exact ⟨fun h ↦ ⟨isCofibrant X, (isFibrant_iff X).2 h⟩, fun h ↦ (isFibrant_iff X).1 h.2⟩

/-! ### The localization -/

private abbrev P (n : ℤ) : ObjectProperty (bifibrantNerve SSet.{0}).HomotopyCategory :=
  truncatedObjectProperty n (bifibrantNerve SSet.{0})

private theorem isClosedUnderIsomorphisms (n : ℤ) : (P n).IsClosedUnderIsomorphisms := by
  have : (bifibrantNerve SSet.{0}).Quasicategory := quasicategory simplicial
  exact ⟨fun {x y} e hx ↦ (isTruncatedObject_iff_of_iso (c₁ := SSet.HomotopyCategory.objEquiv x)
    (c₂ := SSet.HomotopyCategory.objEquiv y) e n).1 hx⟩

private theorem isAccessible (n : ℤ) {L : bifibrantNerve SSet.{0} ⟶
      (fullSubcategory (bifibrantNerve SSet.{0}) (P n) : SSet.{1})}
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory (bifibrantNerve SSet.{0}) (P n)).ι) :
    IsSmallKappaContinuous.{1, 0, 0}
      (L ≫ (fullSubcategory (bifibrantNerve SSet.{0}) (P n)).ι) Cardinal.aleph0 := by
  have : (bifibrantNerve SSet.{0}).Quasicategory := quasicategory simplicial
  have hc : PresheafAmbient.AdmitsSmallColimits.{0, 1} (bifibrantNerve SSet.{0}) :=
    admitsSmallColimits_nerve enrichment_eq kan_eq
  refine ⟨⟨this, Cardinal.isRegular_aleph0, fun _ p ↦ hc p⟩, this, fun hK c h ↦ ?_⟩
  have hn : TruncatedClosedUnderFilteredColimits.{0} (bifibrantNerve SSet.{0}) n Cardinal.aleph0 :=
    closed_nerve enrichment_eq kan_eq n _
  have := hn.isColimitDiagram_comp_ι hK _ (hL.isColimitDiagram_comp c h) (hc _)
  exact (congrArg IsColimitDiagram (Category.assoc _ _ _)).mp this

private theorem P_inv_iff (n : ℤ) (X : SSet.{0}) [hX : X.KanComplex] :
    P n ((toLocalization simplicial).inv.obj ((weakEquivalences SSet.{0}).Q.obj X)) ↔
      IsHomotopyTruncated n X := by
  have := isClosedUnderIsomorphisms n
  let B : BifibrantObject SSet.{0} := ⟨X, isCofibrant X, (isFibrant_iff X).2 hX⟩
  let z := (simplicialNerveVertexEquiv (BifibrantObject SSet.{0})).symm B
  let e : (toLocalization simplicial).inv.obj ((weakEquivalences SSet.{0}).Q.obj X) ≅
      HomotopyCategory.mk z :=
    ((toLocalization simplicial).asEquivalence.unitIso.app (HomotopyCategory.mk z)).symm
  exact ((P n).prop_iff_of_iso e).trans (isTruncatedObject_nerve_iff enrichment_eq kan_eq n z)

/-- For every `n ≥ -2` there is a localization of the Kan–Quillen model structure whose fibrant
objects are the `n`-truncated Kan complexes. -/
example {n : ℤ} (hn : -2 ≤ n) : ∃ A' : LeftBousfieldLocalization SSet.{0},
    (letI := A'.model; IsCombinatorialModelCategory.{0} SSet.{0}) ∧
    (letI := A'.model; IsSimplicialModelCategory.{0} SSet.{0}) ∧
    (letI := A'.model; IsLeftProper SSet.{0}) ∧
    (∀ X : SSet.{0}, modelIsFibrant A'.model X ↔ X.KanComplex ∧ IsHomotopyTruncated n X) ∧
    ∀ ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y), modelWeakEquivalences A'.model f ↔
      ∀ Z : SSet.{0}, Z.KanComplex → IsHomotopyTruncated n Z →
        weakEquivalences SSet.{0} (eHomWhiskerRight SSet.{0} f Z) := by
  obtain ⟨L, hL⟩ := isReflective_nerve enrichment_eq kan_eq hn
  have := isClosedUnderIsomorphisms n
  obtain ⟨A', h₁, h₂, h₃, hfib, hweak⟩ := exists_bousfieldLocalization_of_isAccessibleLocalization
    combinatorial KanModelStructure.leftProper simplicial
    (isIndAccessible_nerve enrichment_eq kan_eq) (P n) hL (.inr ⟨_, isAccessible n hL⟩)
  refine ⟨A', h₁, h₂, h₃, fun X ↦ ?_, fun X Y f ↦ ?_⟩
  · refine (hfib X).trans ((and_congr_left' (isFibrant_iff X)).trans (and_congr_right fun hX ↦ ?_))
    have : X.KanComplex := hX
    exact P_inv_iff n X
  · have := isCofibrant X
    have := isCofibrant Y
    refine (hweak f).trans ((isIso_map_reflection_inv_iff simplicial simplicialSetTensorCotensor.{0}
      simplicialSetTensorCotensor_isModelCompatible (P n) hL _).trans ?_)
    refine (forall₂_congr fun z _ ↦ isIso_derivedMappingInto_map_iff simplicialSetTensorCotensor.{0}
      simplicialSetTensorCotensor_isModelCompatible (object z) f).trans ⟨fun h Z hZ hn ↦ ?_,
        fun h z hz ↦ h _ ((isFibrant_iff _).1 inferInstance)
          ((isTruncatedObject_nerve_iff enrichment_eq kan_eq n z).1 hz)⟩
    exact h ((simplicialNerveVertexEquiv (BifibrantObject SSet.{0})).symm
      ⟨Z, isCofibrant Z, (isFibrant_iff Z).2 hZ⟩)
      ((isTruncatedObject_nerve_iff enrichment_eq kan_eq n _).2 hn)

/-! ### Two points -/

private abbrev twoPointSet : SSet.{0} := (Functor.const _).obj Bool

private instance : twoPointSet.KanComplex := kanComplex_const Bool

/-- Two points are `0`-truncated but not `(-1)`-truncated. So the discrete set with two elements is
fibrant for the localization with `n = 0`, and not for the localization with `n = -1`. -/
example : IsHomotopyTruncated 0 twoPointSet ∧ ¬ IsHomotopyTruncated (-1) twoPointSet := by
  refine ⟨isHomotopyTruncated_zero_const Bool, fun h ↦ ?_⟩
  let c (b : Bool) : (Δ[0] : SSet.{0}) ⟶ twoPointSet :=
    { app _ := ↾fun _ ↦ b, naturality _ _ _ := rfl }
  obtain ⟨g, hg⟩ := (isHomotopyTruncated_iff_exists_simplex_extension (-1)).1 h 1 (by omega)
    (twoPointsBoundaryIso.inv ≫ coprod.desc (c true) (c false))
  have hconst (x : (Δ[1] : SSet.{0}) _⦋0⦌) : g.app _ x = g.app _ (SSet.yonedaEquiv (𝟙 _)) := by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
    have hφ : stdSimplex.objEquiv.symm φ = (Δ[1] : SSet.{0}).map φ.op (SSet.yonedaEquiv (𝟙 _)) :=
      stdSimplex.objEquiv.injective (Category.comp_id φ).symm
    exact (congrArg (g.app _) hφ).trans
      (ConcreteCategory.congr_hom (g.naturality φ.op) (SSet.yonedaEquiv (𝟙 _)))
  have key (i : (Δ[0] : SSet.{0}) ⟶ twoPoints) (b : Bool)
      (hi : i ≫ coprod.desc (c true) (c false) = c b) :
      g.app _ (SSet.yonedaEquiv (𝟙 _)) = b := by
    have h' : (i ≫ twoPointsBoundaryIso.hom ≫ (boundary 1).ι) ≫ g = c b := by
      rw [Category.assoc, Category.assoc, hg, Iso.hom_inv_id_assoc, hi]
    rw [← hconst ((i ≫ twoPointsBoundaryIso.hom ≫ (boundary 1).ι).app _ (SSet.yonedaEquiv (𝟙 _)))]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 _))
  exact Bool.noConfusion ((key coprod.inl true (coprod.inl_desc _ _)).symm.trans
    (key coprod.inr false (coprod.inr_desc _ _)))

end AccessibleBousfieldLocalizationsExamples

end
