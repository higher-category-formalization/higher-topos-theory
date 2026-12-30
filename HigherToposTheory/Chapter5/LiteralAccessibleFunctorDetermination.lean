/-
Copyright (c) 2026 The Higher Category Formalization Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigherToposTheory.Chapter5.AccessibleFunctorSmallData
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.IndCanonicalRepresentative
public import HigherToposTheory.Chapter5.IndFreeCocompletion
public import HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.PresheafRecognition
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import all HigherToposTheory.Chapter5.FreeCocompletionProperty
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import all HigherToposTheory.Chapter5.PresheafUniversalProperty

/-!
# Literal `Ind_κ` accessible functor determination (HTT Remark 5.4.2.13)

Formalization of [HTT Remark 5.4.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444)
(April 9, 2017, printed pp. 426–427) under the literal `Ind_κ` accessibility definitions of
HTT Definition 5.4.2.1 (`IsIndAccessible`, `IsIndKappaAccessible`), the literal accessible
functor definition of HTT Definition 5.4.2.5 (`AccessibleFunctorsDefinition.IsAccessibleFunctor`),
and the functor-`∞`-category equivalence of HTT Proposition 5.3.5.10
(`IndCanonicalRepresentative.categoricalEquivalences_indYonedaRestriction` /
`IndFreeCocompletion.categoricalEquivalences_kappaContinuous_restriction`).

> *Accessible `∞`-categories are usually not small. However, they are determined by a "small"
> amount of data: namely, they always have the form `Ind_κ(C)`, where `C` is a small `∞`-category.
> Similarly, an accessible functor `F : C ⟶ D` between accessible categories is determined by a
> "small" amount of data in the sense that there always exists a regular cardinal `κ` such that
> `F` is `κ`-continuous and maps `C^κ` into `D^κ`. The restriction `F|_{C^κ}` then determines
> `F` up to equivalence (Proposition 5.3.5.10).*

## Main results

All declarations are scoped inside `HigherToposTheory.LiteralAccessibleFunctorDetermination`:

* `isAccessibleFunctor_iff_isIndAccessible`: agreement between
  `AccessibleFunctorsDefinition.IsAccessibleFunctor` (HTT Definition 5.4.2.5) and literal
  `IsIndAccessible` together with `AccessibleFunctorSmallData.IsAccessibleFunctor`.
* `kappaContinuousFunctors`: the full sub-quasicategory `Fun_κ(C, D) ⊆ Fun(C, D)` spanned by
  `u`-small `κ`-continuous functors.
* `exists_categoricalEquivalence_indObjects_kappaCompact`: every literally `κ`-accessible
  quasicategory `C : SSet.{u + 1}` admits a `u`-small model `S : SSet.{u}` of `C^κ` and a
  categorical equivalence `Ind_κ(S) ⟶ C` identifying the Yoneda embedding with `S ≃ C^κ ↪ C`.
* `isFreeKappaFilteredCocompletion_kappaCompact_ι` and
  `isFreeCocompletion_smallFilteredShapes_kappaCompact_ι`: the compact inclusion
  `(kappaCompactObjects C κ).ι : C^κ ⟶ C` exhibits `C` as a free `κ`-filtered cocompletion of
  `C^κ`.
* `categoricalEquivalences_kappaContinuous_restrict_kappaCompact`: for any literally
  `κ`-accessible `C` and any `D : SSet.{u + 1}` admitting `u`-small `κ`-filtered colimits,
  restriction `Fun_κ(C, D) ⟶ Fun(C^κ, D)` is a categorical equivalence (HTT Proposition 5.3.5.10
  for `C^κ ↪ C`), with contractible Kan complex of extensions
  (`extensionSpace_kappaCompact_contractibleKan`).
* `exists_sharpThreshold_smallData_of_isIndAccessible`,
  `exists_smallDataCardinal_of_isIndAccessible`, and
  `literal_accessibleFunctor_smallData_and_determination`: the cofinal sharp-threshold,
  existential, and combined capstone statements of **HTT Remark 5.4.2.13** under literal
  `Ind_κ` accessibility (`IsIndAccessible`, `IsIndKappaAccessible`, and
  `AccessibleFunctorsDefinition.IsAccessibleFunctor`).
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.AccessibleFunctorSmallData
open HigherToposTheory.IndCanonicalRepresentative
open LeanFormalizations.Quasicategories
  (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory.LiteralAccessibleFunctorDetermination

noncomputable section

/-! ### Section 1: Agreement of accessible functor predicates and `Fun_κ(C, D)` -/

/-- For a quasicategory `C : SSet.{u + 1}`, `AccessibleFunctorsDefinition.IsAccessibleFunctor`
(HTT Definition 5.4.2.5) agrees with literal `Ind_κ` accessibility `IsIndAccessible C` together
with `AccessibleFunctorSmallData.IsAccessibleFunctor F` (`∃ τ, IsSmallKappaContinuous F τ`). -/
theorem isAccessibleFunctor_iff_isIndAccessible {C D : SSet.{u + 1}} [C.Quasicategory]
    (F : C ⟶ D) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      IsIndAccessible.{u} C ∧ AccessibleFunctorSmallData.IsAccessibleFunctor F :=
  and_congr_left fun _ ↦ AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible

/-- The full sub-quasicategory `Fun_κ(C, D) ⊆ Fun(C, D)` spanned by `u`-small `κ`-continuous
functors `C ⟶ D`. -/
@[expose] def kappaContinuousFunctors (C D : SSet.{u + 1}) (κ : Cardinal.{u}) :
    ((ihom C).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsSmallKappaContinuous.{u + 1, u, u}
      ((functionSpaceVertexEquiv C D).symm (HomotopyCategory.objEquiv x)) κ

@[simp]
theorem functionSpaceVertexEquiv_mem_kappaContinuousFunctors {C D : SSet.{u + 1}}
    {κ : Cardinal.{u}} (f : C ⟶ D) :
    functionSpaceVertexEquiv C D f ∈ (kappaContinuousFunctors C D κ).obj (op ⦋0⦌) ↔
      IsSmallKappaContinuous.{u + 1, u, u} f κ := by
  rw [kappaContinuousFunctors, mem_fullSubcategory_obj_zero]
  exact iff_of_eq (congrArg (fun g ↦ IsSmallKappaContinuous.{u + 1, u, u} g κ)
    (Equiv.symm_apply_apply _ f))

/-- When `C` admits `u`-small `κ`-filtered colimits and `D` is a quasicategory,
`kappaContinuousFunctors C D κ` coincides strictly with `functorsPreservingColimits` for
`smallKappaFilteredShapes κ`. -/
theorem kappaContinuousFunctors_eq_functorsPreservingColimits {C D : SSet.{u + 1}}
    [D.Quasicategory] {κ : Cardinal.{u}} (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    kappaContinuousFunctors C D κ =
      functorsPreservingColimits (smallKappaFilteredShapes.{u, u, u + 1} κ) C D := by
  unfold kappaContinuousFunctors functorsPreservingColimits
  congr 1
  funext x
  exact propext (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff hC _).symm

/-- When `C` admits `u`-small `κ`-filtered colimits and `D` is a quasicategory,
`kappaContinuousFunctors C D κ` also coincides strictly with `functorsPreservingColimits` for
all `u`-small `κ`-filtered simplicial sets `smallFilteredShapes κ`. -/
theorem kappaContinuousFunctors_eq_functorsPreservingColimits_smallFilteredShapes
    {C D : SSet.{u + 1}} [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ) :
    kappaContinuousFunctors C D κ =
      functorsPreservingColimits (smallFilteredShapes.{u, u + 1, u} κ) C D := by
  unfold kappaContinuousFunctors functorsPreservingColimits
  congr 1
  funext x
  exact propext (preservesColimitsIndexedBy_smallFilteredShapes_iff hC _).symm

/-! ### Section 2: Literal `Ind_κ(C^κ)` presentation and Proposition 5.3.5.10 for `C^κ ↪ C` -/

private theorem isFreeCocompletion_of_precomp_categoricalEquivalences
    {𝒦 : ObjectProperty SSet.{u + 1}} {X Y P : SSet.{u + 1}} {uXY : X ⟶ Y} {j : Y ⟶ P}
    (hu : categoricalEquivalences uXY)
    (h : IsFreeCocompletion 𝒦 (∅ : DiagramCollection X) (uXY ≫ j)) :
    IsFreeCocompletion 𝒦 (∅ : DiagramCollection Y) j := by
  rw [IsFreeCocompletion.empty_iff] at h ⊢
  refine ⟨h.1, h.2.1, fun D _ hD ↦ ?_⟩
  have hcomp := h.2.2 D hD
  have hpre : (functorsPreservingColimits 𝒦 P D).ι ≫ (pre (uXY ≫ j)).app D =
      ((functorsPreservingColimits 𝒦 P D).ι ≫ (pre j).app D) ≫ (pre uXY).app D := by
    rw [Category.assoc, pre_map]
    rfl
  rw [hpre] at hcomp
  exact categoricalEquivalences.of_postcomp _ ((pre uXY).app D)
    ((SSet.categoricalEquivalences_iff_pre uXY).1 hu D) hcomp

/-- Every literally `κ`-accessible quasicategory `C : SSet.{u + 1}` admits a `u`-small model
`S : SSet.{u}` of `C^κ` together with a categorical equivalence `e : Ind_κ(S) ⟶ C` identifying
the Yoneda embedding `S ⟶ Ind_κ(S)` with `S ≃ C^κ ↪ C` up to homotopy. -/
theorem exists_categoricalEquivalence_indObjects_kappaCompact {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : IsIndKappaAccessible.{u} C κ) :
    ∃ (S : SSet.{u}) (_ : S.Quasicategory)
      (uS : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶
        (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}))
      (e : (indObjects S κ : SSet.{u + 1}) ⟶ C),
      categoricalEquivalences uS ∧
        categoricalEquivalences e ∧
        AreHomotopic (indYonedaEmbedding S κ hC.1 ≫ e)
          (uS ≫ (kappaCompactObjects.{u + 1, u, u} C κ).ι) := by
  have hκ : κ.IsRegular := hC.1
  have hC' : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ := isIndKappaAccessible_iff.1 hC
  have hAcc : IsAccessibleQuasicategory.{u, u + 1} C := isIndAccessible_iff.1 ⟨κ, hC⟩
  obtain ⟨S, hSq, uS, huS⟩ := hAcc.exists_smallModel_kappaCompactObjects κ
  let : S.Quasicategory := hSq
  let : ((SSet.uliftFunctor.{u + 1, u}).obj S).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff S).2 hSq
  let Cκ : SSet.{u + 1} := (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1})
  let ι : Cκ ⟶ C := (kappaCompactObjects.{u + 1, u, u} C κ).ι
  let : Cκ.Quasicategory :=
    let : InnerFibration ι := innerFibration_fullSubcategory_ι _
    quasicategory_of_innerFibration ι
  let j' : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ C := uS ≫ ι
  let j := indYonedaEmbedding S κ hκ
  have hj'FF : SimplicialMap.IsFullyFaithful j' :=
    isFullyFaithful_comp
      ((SimplicialMap.isGeometricEquivalence_iff uS).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences uS huS)).1
      (isFullyFaithful_fullSubcategory_ι _)
  have hj'Comp (s : ((SSet.uliftFunctor.{u + 1, u}).obj S) _⦋0⦌) :
      IsKappaCompactObject.{u + 1, u, u} κ (j'.app (op ⦋0⦌) s) :=
    (mem_kappaCompactObjects_obj_zero _).1 (uS.app (op ⦋0⦌) s).property
  obtain ⟨e, hePres, hje⟩ :=
    (HigherToposTheory.isFreeCocompletion_indYonedaEmbedding S hκ).exists_extension
      ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hC'.1) (g := j')
      fun _ _ h ↦ (Set.notMem_empty _ h).elim
  have heCont : IsSmallKappaContinuous.{u + 1, u, u} e κ :=
    (preservesColimitsIndexedBy_smallFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects S hκ) e).1 hePres
  have hff : SimplicialMap.IsFullyFaithful e :=
    isFullyFaithful_of_compact_generation
      (isSmallFilteredColimitOf_indYonedaEmbedding hκ) heCont
      (indYonedaEmbedding_isFullyFaithful S κ hκ)
      (isFullyFaithful_of_areHomotopic hje.symm hj'FF)
      (isKappaCompactObject_indYonedaEmbedding S hκ)
      fun s ↦ by
        obtain ⟨iso⟩ := nonempty_vertex_iso hje s
        exact .of_retract (Retract.ofIso iso) (hj'Comp s)
  obtain ⟨vS, _, hvSuS⟩ := (categoricalEquivalences_iff_exists_inverse uS).1 huS
  have hvS : AreHomotopic (vS ≫ uS) (𝟙 Cκ) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hvSuS
  obtain ⟨hCol, B, _, _, f, _, hfc, hgen⟩ := hC'
  let f₀ : B ⟶ Cκ := Subcomplex.lift f (by
    apply range_le_fullSubcategory_of_vertices
    intro b
    exact hfc b)
  have hf₀ : f₀ ≫ ι = f := Subcomplex.lift_ι _ _
  refine ⟨S, hSq, uS, e, huS,
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).2
      ⟨⟨fun y ↦ ?_⟩,
        (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          e).1 hff⟩,
    hje⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨K, _, hK, d, q, hd, hq, ⟨i⟩⟩ := hgen y
  let d' : K ⟶ (SSet.uliftFunctor.{u + 1, u}).obj S := d ≫ f₀ ≫ vS
  obtain ⟨t, ht, htc⟩ := heCont.domain.exists_colimit hK (d' ≫ j)
  have hd'j' : AreHomotopic (d' ≫ j') (d ≫ f) := by
    have h1 : d' ≫ j' = (d ≫ f₀) ≫ (vS ≫ uS) ≫ ι := by
      simp only [d', j', Category.assoc]
    have h2 : (d ≫ f₀) ≫ 𝟙 Cκ ≫ ι = d ≫ f := by
      rw [Category.id_comp, Category.assoc, hf₀]
    rw [h1, ← h2]
    exact (hvS.comp_right ι).comp_left (d ≫ f₀)
  obtain ⟨i'⟩ := nonempty_iso_of_homotopic_base (heCont.preserves_colimit hK t htc) hq (by
    have h1 : simplicialRightConeDiagram.app K ≫ t ≫ e = d' ≫ j ≫ e :=
      (Category.assoc _ t e).symm.trans ((congrArg (· ≫ e) ht).trans (Category.assoc _ _ _))
    exact h1 ▸ hd ▸ (hje.comp_left d').trans hd'j')
  exact ⟨HomotopyCategory.mk (colimitConeApex t), ⟨i' ≪≫ i⟩⟩

/-- For every literally `κ`-accessible quasicategory `C : SSet.{u + 1}`, the inclusion
`C^κ ↪ C` exhibits `C` as a free `κ`-filtered cocompletion of `C^κ` (with respect to
`smallKappaFilteredShapes κ`). -/
theorem isFreeKappaFilteredCocompletion_kappaCompact_ι {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : IsIndKappaAccessible.{u} C κ) :
    IsFreeKappaFilteredCocompletion.{u, u, u + 1} κ
      (kappaCompactObjects.{u + 1, u, u} C κ).ι := by
  obtain ⟨S, hSq, uS, e, huS, he, hje⟩ :=
    exists_categoricalEquivalence_indObjects_kappaCompact hC
  let : S.Quasicategory := hSq
  exact isFreeCocompletion_of_precomp_categoricalEquivalences huS
    (((IndCanonicalRepresentative.isFreeCocompletion_indYonedaEmbedding S κ hC.1).comp_categoricalEquivalences
      he).of_areHomotopic hje)

/-- For every literally `κ`-accessible quasicategory `C : SSet.{u + 1}`, the inclusion
`C^κ ↪ C` exhibits `C` as a free `κ`-filtered cocompletion of `C^κ` with respect to all
`u`-small `κ`-filtered simplicial sets (`smallFilteredShapes κ`). -/
theorem isFreeCocompletion_smallFilteredShapes_kappaCompact_ι {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hC : IsIndKappaAccessible.{u} C κ) :
    IsFreeCocompletion (smallFilteredShapes.{u, u + 1, u} κ) ∅
      (kappaCompactObjects.{u + 1, u, u} C κ).ι := by
  obtain ⟨S, hSq, uS, e, huS, he, hje⟩ :=
    exists_categoricalEquivalence_indObjects_kappaCompact hC
  let : S.Quasicategory := hSq
  exact isFreeCocompletion_of_precomp_categoricalEquivalences huS
    (((HigherToposTheory.isFreeCocompletion_indYonedaEmbedding S hC.1).comp_categoricalEquivalences
      he).of_areHomotopic hje)

/-- **HTT Proposition 5.3.5.10 for `C^κ ↪ C`.** Let `C : SSet.{u + 1}` be literally
`κ`-accessible (`IsIndKappaAccessible C κ`), and let `D : SSet.{u + 1}` admit `u`-small
`κ`-filtered colimits. Restriction along `(kappaCompactObjects C κ).ι : C^κ ⟶ C` induces a
categorical equivalence `Fun_κ(C, D) ⟶ Fun(C^κ, D)`. -/
theorem categoricalEquivalences_kappaContinuous_restrict_kappaCompact {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ) :
    categoricalEquivalences
      ((kappaContinuousFunctors C D κ).ι ≫
        (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) := by
  have hFree := (IsFreeCocompletion.empty_iff.1
    (isFreeKappaFilteredCocompletion_kappaCompact_ι hC)).2.2 D
    ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hC.1).2 hD)
  rwa [← kappaContinuousFunctors_eq_functorsPreservingColimits (isIndKappaAccessible_iff.1 hC).1]
    at hFree

/-- For any literally `κ`-accessible `C`, any `D` admitting `u`-small `κ`-filtered colimits,
and any functor `g : C^κ ⟶ D`, the space of `κ`-continuous extensions of `g` to `C` is a
contractible Kan complex. -/
theorem extensionSpace_kappaCompact_contractibleKan {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ)
    (g : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ⟶ D) :
    (extensionSpace (smallKappaFilteredShapes.{u, u, u + 1} κ)
        (kappaCompactObjects.{u + 1, u, u} C κ).ι g).KanComplex ∧
      trivialKanFibrations
        (terminal.from (extensionSpace (smallKappaFilteredShapes.{u, u, u + 1} κ)
          (kappaCompactObjects.{u + 1, u, u} C κ).ι g)) :=
  (isFreeKappaFilteredCocompletion_kappaCompact_ι hC).extensionSpace_contractibleKan
    ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hC.1).2 hD)
    (fun _ _ h ↦ (Set.notMem_empty _ h).elim)

/-- Every functor `g : C^κ ⟶ D` from the `κ`-compact objects of a literally `κ`-accessible
`∞`-category `C` into an `∞`-category `D` admitting `u`-small `κ`-filtered colimits extends
up to homotopy to a `κ`-continuous functor `F : C ⟶ D`. -/
theorem exists_kappaContinuous_extension_from_kappaCompact {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κ)
    (hD : HasSmallKappaFilteredColimits.{u + 1, u, u} D κ)
    (g : (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ⟶ D) :
    ∃ F : C ⟶ D, IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      AreHomotopic ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ F) g := by
  obtain ⟨F, hFPres, hFg⟩ :=
    (isFreeKappaFilteredCocompletion_kappaCompact_ι hC).exists_extension
      ((admitsColimitsIndexedBy_smallKappaFilteredShapes_iff hC.1).2 hD)
      (g := g) (fun _ _ h ↦ (Set.notMem_empty _ h).elim)
  exact ⟨F, (preservesColimitsIndexedBy_smallKappaFilteredShapes_iff
    (isIndKappaAccessible_iff.1 hC).1 F).1 hFPres, hFg⟩

/-- Two `κ`-continuous functors `F, G : C ⟶ D` out of a literally `κ`-accessible quasicategory
`C` (into an arbitrary quasicategory `D`) whose restrictions to `C^κ` are homotopic are
themselves homotopic. -/
theorem areHomotopic_of_areHomotopic_restrict_kappaCompact_of_isIndKappaAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κ) {F G : C ⟶ D}
    (hF : IsSmallKappaContinuous.{u + 1, u, u} F κ)
    (hG : IsSmallKappaContinuous.{u + 1, u, u} G κ)
    (hRestr : AreHomotopic
      ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ F)
      ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ G)) :
    AreHomotopic F G :=
  areHomotopic_of_areHomotopic_restrict_kappaCompact (isIndKappaAccessible_iff.1 hC) hF hG hRestr

/-! ### Section 3: Literal HTT Remark 5.4.2.13 -/

/-- **Step 1 of HTT Remark 5.4.2.13 (literal `Ind_κ` form).** Given literally `κC`-accessible
`C`, literally `κD`-accessible `D`, and a `σ`-continuous functor `F : C ⟶ D`, there exists a
common small regular cardinal `τ` with `HasSharpCardinalBound κC τ`, `HasSharpCardinalBound κD τ`,
and `σ ≤ τ`, such that `C` and `D` are literally `τ`-accessible and `F` is `τ`-continuous. -/
theorem exists_common_isIndKappaAccessible_and_continuity {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {κC κD σ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C κC) (hD : IsIndKappaAccessible.{u} D κD)
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, u, u} F σ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κC ≤ τ ∧ κD ≤ τ ∧ σ ≤ τ ∧
      HasSharpCardinalBound κC τ ∧ HasSharpCardinalBound κD τ ∧
      IsIndKappaAccessible.{u} C τ ∧
      IsIndKappaAccessible.{u} D τ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F τ := by
  obtain ⟨τ, hτ, hκC, hκD, hσ, hSharpC, hSharpD, hCτ, hDτ, hFτ⟩ :=
    exists_common_accessibility_and_continuity
      (isIndKappaAccessible_iff.1 hC) (isIndKappaAccessible_iff.1 hD) hF
  exact ⟨τ, hτ, hκC, hκD, hσ, hSharpC, hSharpD,
    isIndKappaAccessible_iff.2 hCτ, isIndKappaAccessible_iff.2 hDτ, hFτ⟩

/-- **Step 2 of HTT Remark 5.4.2.13 (literal `Ind_κ` form).** For any functor `F : C ⟶ D`
between literally `τ`-accessible quasicategories, there exists a small regular cardinal `τ' ≥ τ`
such that `F` carries every `τ`-compact object of `C` to a `τ'`-compact object of `D`. -/
theorem exists_compact_image_bound_of_isIndKappaAccessible {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {τ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C τ) (hD : IsIndKappaAccessible.{u} D τ) (F : C ⟶ D) :
    ∃ τ' : Cardinal.{u}, τ'.IsRegular ∧ τ ≤ τ' ∧
      ∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} τ x →
          IsKappaCompactObject.{u + 1, u, u} τ' (F.app (op ⦋0⦌) x) :=
  exists_compact_image_bound (isIndKappaAccessible_iff.1 hC) (isIndKappaAccessible_iff.1 hD) F

/-- **Step 3 of HTT Remark 5.4.2.13 (literal `Ind_κ` form).** Suppose `C` and `D` are literally
`τ`-accessible, `F : C ⟶ D` is `τ`-continuous, and `F` maps `C^τ` into `D^{τ'}` for some
`τ' ≥ τ`. Then for every small regular cardinal `κ` with `HasSharpCardinalBound τ' κ`, `C` and
`D` are literally `κ`-accessible, `F` is `κ`-continuous, `F` carries `C^κ` into `D^κ`, and
restriction `Fun_κ(C, D) ⟶ Fun(C^κ, D)` is a categorical equivalence. -/
theorem maps_kappaCompact_of_isIndKappaAccessible_of_hasSharpCardinalBound {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] {τ τ' κ : Cardinal.{u}}
    (hC : IsIndKappaAccessible.{u} C τ) (hD : IsIndKappaAccessible.{u} D τ)
    {F : C ⟶ D} (hF : IsSmallKappaContinuous.{u + 1, u, u} F τ) (hττ' : τ ≤ τ')
    (hMap : ∀ x : C _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ x →
        IsKappaCompactObject.{u + 1, u, u} τ' (F.app (op ⦋0⦌) x))
    (hκ : κ.IsRegular) (hτ'κ : HasSharpCardinalBound τ' κ) :
    IsIndKappaAccessible.{u} C κ ∧
      IsIndKappaAccessible.{u} D κ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      (∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)) ∧
      categoricalEquivalences
        ((kappaContinuousFunctors C D κ).ι ≫
          (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) := by
  obtain ⟨hCκ, hDκ, hFκ, hPres⟩ :=
    maps_kappaCompact_of_hasSharpCardinalBound
      (isIndKappaAccessible_iff.1 hC) (isIndKappaAccessible_iff.1 hD) hF hττ' hMap hκ hτ'κ
  have hCInd : IsIndKappaAccessible.{u} C κ := isIndKappaAccessible_iff.2 hCκ
  have hDInd : IsIndKappaAccessible.{u} D κ := isIndKappaAccessible_iff.2 hDκ
  exact ⟨hCInd, hDInd, hFκ, hPres,
    categoricalEquivalences_kappaContinuous_restrict_kappaCompact hCInd hDκ.1⟩

/-- **Cofinal sharp-threshold form of HTT Remark 5.4.2.13 (literal `Ind_κ` form).**
For any accessible functor `F : C ⟶ D` (HTT Definition 5.4.2.5) into a literally accessible
`∞`-category `D` (HTT Definition 5.4.2.1), there exists a small regular cardinal `τ'` such that
for every small regular cardinal `κ` with `HasSharpCardinalBound τ' κ`, both `C` and `D` are
literally `κ`-accessible, `F` is `κ`-continuous, `F` maps `C^κ` into `D^κ`, and restriction
`Fun_κ(C, D) ⟶ Fun(C^κ, D)` is a categorical equivalence. -/
theorem exists_sharpThreshold_smallData_of_isIndAccessible {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] (hD : IsIndAccessible.{u} D)
    {F : C ⟶ D} (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F) :
    ∃ τ' : Cardinal.{u}, τ'.IsRegular ∧
      ∀ κ : Cardinal.{u}, κ.IsRegular → HasSharpCardinalBound τ' κ →
        IsIndKappaAccessible.{u} C κ ∧
          IsIndKappaAccessible.{u} D κ ∧
          IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
          (∀ x : C _⦋0⦌,
            IsKappaCompactObject.{u + 1, u, u} κ x →
              IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)) ∧
          categoricalEquivalences
            ((kappaContinuousFunctors C D κ).ι ≫
              (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) := by
  obtain ⟨hCInd, hFCont⟩ := (isAccessibleFunctor_iff_isIndAccessible F).1 hF
  obtain ⟨τ', hτ', hForall⟩ :=
    exists_sharpThreshold_smallData_of_accessibleFunctor
      (isIndAccessible_iff.1 hCInd) (isIndAccessible_iff.1 hD) hFCont
  refine ⟨τ', hτ', fun κ hκ hSharp ↦ ?_⟩
  obtain ⟨hCκ, hDκ, hFκ, hPres⟩ := hForall κ hκ hSharp
  have hCIndκ : IsIndKappaAccessible.{u} C κ := isIndKappaAccessible_iff.2 hCκ
  have hDIndκ : IsIndKappaAccessible.{u} D κ := isIndKappaAccessible_iff.2 hDκ
  exact ⟨hCIndκ, hDIndκ, hFκ, hPres,
    categoricalEquivalences_kappaContinuous_restrict_kappaCompact hCIndκ hDκ.1⟩

/-- **Existence form of HTT Remark 5.4.2.13 (literal `Ind_κ` form).** For any accessible functor
`F : C ⟶ D` between literally accessible `∞`-categories, there exists a small regular cardinal
`κ` such that `C` and `D` are literally `κ`-accessible, `F` is `κ`-continuous, `F` carries
`C^κ` into `D^κ`, and restriction `Fun_κ(C, D) ⟶ Fun(C^κ, D)` is a categorical equivalence. -/
theorem exists_smallDataCardinal_of_isIndAccessible {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] (hD : IsIndAccessible.{u} D)
    {F : C ⟶ D} (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F) :
    ∃ κ : Cardinal.{u},
      IsIndKappaAccessible.{u} C κ ∧
      IsIndKappaAccessible.{u} D κ ∧
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      (∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)) ∧
      categoricalEquivalences
        ((kappaContinuousFunctors C D κ).ι ≫
          (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) := by
  obtain ⟨τ', hτ'Reg, hForall⟩ := exists_sharpThreshold_smallData_of_isIndAccessible hD hF
  let κ : Cardinal.{u} := Order.succ (2 ^ τ')
  have hκReg : κ.IsRegular :=
    Cardinal.isRegular_succ (le_trans hτ'Reg.aleph0_le (Cardinal.cantor τ').le)
  have hτ'κ : HasSharpCardinalBound τ' κ :=
    hasSharpCardinalBound_succ_two_pow le_rfl hτ'Reg.aleph0_le
  exact ⟨κ, hForall κ hκReg hτ'κ⟩

/-- **HTT Remark 5.4.2.13 (full literal `Ind_κ` combined capstone).**
For any accessible functor `F : C ⟶ D` (HTT Definition 5.4.2.5) into a literally accessible
`∞`-category `D` (HTT Definition 5.4.2.1), there exists a small regular cardinal `κ` such that:
1. `C` and `D` are literally `κ`-accessible (`IsIndKappaAccessible`, hence of the form `Ind_κ(S)`);
2. `C^κ` and `D^κ` are essentially `u`-small;
3. `F` is `κ`-continuous;
4. `F` carries `C^κ` into `D^κ` (so `F` restricts to `restrictToKappaCompact F hPres : C^κ ⟶ D^κ`);
5. restriction along `C^κ ↪ C` is a categorical equivalence `Fun_κ(C, D) ⟶ Fun(C^κ, D)`
   (HTT Proposition 5.3.5.10);
6. `F` is a pointwise left Kan extension of `F|_{C^κ}`;
7. `F|_{C^κ}` determines `F` up to equivalence (`AreHomotopic`) among all `κ`-continuous
   functors `C ⟶ D`. -/
theorem literal_accessibleFunctor_smallData_and_determination {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] (hD : IsIndAccessible.{u} D)
    {F : C ⟶ D} (hF : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F) :
    ∃ κ : Cardinal.{u},
      IsIndKappaAccessible.{u} C κ ∧
      IsIndKappaAccessible.{u} D κ ∧
      IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{u + 1, u, u} C κ : SSet.{u + 1}) ∧
      IsEssentiallySmallQuasicategory.{u} (kappaCompactObjects.{u + 1, u, u} D κ : SSet.{u + 1}) ∧
      IsSmallKappaContinuous.{u + 1, u, u} F κ ∧
      (∀ x : C _⦋0⦌,
        IsKappaCompactObject.{u + 1, u, u} κ x →
          IsKappaCompactObject.{u + 1, u, u} κ (F.app (op ⦋0⦌) x)) ∧
      categoricalEquivalences
        ((kappaContinuousFunctors C D κ).ι ≫
          (pre (kappaCompactObjects.{u + 1, u, u} C κ).ι).app D) ∧
      FullInclusionKanExtension.IsPointwiseLeftKan
        (kappaCompactProperty.{u + 1, u, u} C κ) F ∧
      (∀ G : C ⟶ D, IsSmallKappaContinuous.{u + 1, u, u} G κ →
        AreHomotopic
          ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ F)
          ((kappaCompactObjects.{u + 1, u, u} C κ).ι ≫ G) →
        AreHomotopic F G) := by
  obtain ⟨κ, hCκ, hDκ, hFκ, hPres, hEq⟩ := exists_smallDataCardinal_of_isIndAccessible hD hF
  have hC' : IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ := isIndKappaAccessible_iff.1 hCκ
  have hCAcc : IsAccessibleQuasicategory.{u, u + 1} C := isIndAccessible_iff.1 ⟨κ, hCκ⟩
  have hDAcc : IsAccessibleQuasicategory.{u, u + 1} D := isIndAccessible_iff.1 ⟨κ, hDκ⟩
  exact ⟨κ, hCκ, hDκ,
    hCAcc.isEssentiallySmallQuasicategory_kappaCompactObjects κ,
    hDAcc.isEssentiallySmallQuasicategory_kappaCompactObjects κ,
    hFκ, hPres, hEq,
    isPointwiseLeftKan_of_isSmallKappaContinuous hC' hFκ,
    fun _ hGκ hRestr ↦
      areHomotopic_of_areHomotopic_restrict_kappaCompact_of_isIndKappaAccessible
        hCκ hFκ hGκ hRestr⟩

end

end HigherToposTheory.LiteralAccessibleFunctorDetermination
