module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction

import HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.AccessibleInvertedObjects
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.LeftExactLocalizations.UnitComparisonDescent
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.FiniteLimitStableSubcategories

/-!
# Preimages of reflective subcategories under accessible functors

Let `Φ j : E ⟶ C j` be a small family of accessible functors between accessible ∞-categories, and
let `Q j` be a reflective full subcategory of `C j` which is stable under small `κ`-filtered
colimits for some `κ`. We show that the objects `x` of `E` such that every `Φ j x` lies in `Q j`
form an accessible subcategory of `E`, in the sense of
[HTT Definition 5.4.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=469) (April 9, 2017).

This is a case of the stability of accessible ∞-categories under homotopy fiber products and
intersections (HTT Propositions 5.4.6.6 and 5.4.7.10), which are not used here. The unit of the
reflection is a functor `C j ⟶ Fun(Δ¹, C j)`. It commutes with `κ`-filtered colimits, and its value
at `y` is an equivalence if and only if `y` lies in `Q j`. So the claim follows from the theorem on
the objects which a small family of accessible functors inverts.

## Main results

* `exists_unitTest_of_reflective`: the functor to the ∞-category of arrows given by the unit.
* `isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_reflective`: the main result.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w x

namespace HigherToposTheory

noncomputable section

/-- The inclusion of a full subcategory which is closed under small `κ`-filtered colimits commutes
with these colimits. -/
theorem isSmallKappaContinuous_fullSubcategory_ι {C : SSet.{v}} {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{v, w, x} C κ) {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{x} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
        (∀ k : K _⦋0⦌, P (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) →
            P (HomotopyCategory.mk (colimitConeApex c))) :
    IsSmallKappaContinuous.{v, w, x} (fullSubcategory C P).ι κ := by
  have := hC.quasicategory
  have : (fullSubcategory C P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hlift {K : SSet.{v}} [FunctorToTypes.Small.{x} K] (hK : IsKappaFiltered K κ)
      (d : K ⟶ (fullSubcategory C P : SSet.{v})) (c : simplicialRightCone K ⟶ C)
      (hd : simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory C P).ι)
      (hc : IsColimitDiagram c) : ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}),
        simplicialRightConeDiagram.app K ≫ c' = d ∧ c' ≫ (fullSubcategory C P).ι = c := by
    have hb (k : K _⦋0⦌) : P (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
      rw [hd]
      exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) k).2
    refine ⟨Subcomplex.lift c (range_rightCone_le hb (hP hK c hc hb)), ?_, Subcomplex.lift_ι _ _⟩
    rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, hd]
  refine ⟨⟨inferInstance, hC.isRegular, fun {K} _ hK d ↦ ?_⟩, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
  · obtain ⟨c, hd, hc⟩ := hC.exists_colimit hK (d ≫ (fullSubcategory C P).ι)
    obtain ⟨c', hd', rfl⟩ := hlift hK d c hd hc
    exact ⟨c', hd', isColimitDiagram_of_fullSubcategory P c' hc⟩
  · obtain ⟨c₁, hd, hc₁⟩ := hC.exists_colimit hK
      ((simplicialRightConeDiagram.app K ≫ c) ≫ (fullSubcategory C P).ι)
    obtain ⟨c₂, hd₂, rfl⟩ := hlift hK _ c₁ hd hc₁
    exact (isColimitDiagram_iff_of_areHomotopic ((areHomotopic_of_isColimitDiagram_same_base
      (isColimitDiagram_of_fullSubcategory P c₂ hc₁) hc hd₂).comp_right _)).1 hc₁

/-- A functor to an ∞-category of arrows commutes with small `κ`-filtered colimits if its source and
its target do. -/
theorem isSmallKappaContinuous_of_arrowEndpoint {C D : SSet.{v}} {κ : Cardinal.{w}}
    (hD : HasSmallKappaFilteredColimits.{v, w, x} D κ)
    {M : C ⟶ (ihom (Δ[1] : SSet.{v})).obj D}
    (hM : ∀ i, IsSmallKappaContinuous.{v, w, x} (M ≫ arrowEndpoint D i) κ) :
    IsSmallKappaContinuous.{v, w, x} M κ := by
  have := hD.quasicategory
  refine ⟨(hM 0).domain, functorSimplicialSet_quasicategory _ _, fun {K} _ hK c hc ↦ ?_⟩
  refine (isColimitDiagram_functorSimplicialSet_iff (c ≫ M) fun s ↦
    hD.exists_colimit hK _).2 fun s ↦ ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  exact (hM i).preserves_colimit hK c hc

/-- The edge of a vertex of a diagram of arrows. -/
private theorem edgeOfArrowVertex_app {A C : SSet.{v}} (N : A ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (x : A _⦋0⦌) : edgeOfArrowVertex (N.app (op ⦋0⦌) x) = comparisonArrowAt N x := by
  have h : SSet.yonedaEquiv.symm (N.app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm x ≫ N :=
    SSet.yonedaEquiv_symm_comp x N |>.symm
  rw [edgeOfArrowVertex, comparisonArrowAt, h, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- **The unit of a reflection as a test.** Let `Q` be a reflective full subcategory of `C` whose
inclusion commutes with small `κ`-filtered colimits. Then there is a functor `N : C ⟶ Fun(Δ¹, C)`
which commutes with small `κ`-filtered colimits, such that `N y` is an equivalence if and only if
`y` lies in `Q`. -/
theorem exists_unitTest_of_reflective {C : SSet.{v}} [C.Quasicategory] {κ : Cardinal.{w}}
    (hC : HasSmallKappaFilteredColimits.{v, w, x} C κ) {Q : ObjectProperty C.HomotopyCategory}
    [Q.IsClosedUnderIsomorphisms] {L : C ⟶ (fullSubcategory C Q : SSet.{v})}
    (adj : IsQuasicategoryLeftAdjoint L (fullSubcategory C Q).ι)
    (hι : IsSmallKappaContinuous.{v, w, x} (fullSubcategory C Q).ι κ) :
    ∃ N : C ⟶ (ihom (Δ[1] : SSet.{v})).obj C, IsSmallKappaContinuous.{v, w, x} N κ ∧
      ∀ y : C _⦋0⦌, Q (HomotopyCategory.mk y) ↔
        IsEquivalenceEdge (edgeOfArrowVertex (N.app (op ⦋0⦌) y)) := by
  have : (fullSubcategory C Q : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj
  refine ⟨unitArrowDiagram η (𝟙 C), isSmallKappaContinuous_of_arrowEndpoint hC fun i ↦ ?_,
    fun y ↦ ?_⟩
  · fin_cases i
    · have h := unitArrowDiagram_zero η (𝟙 C)
      change IsSmallKappaContinuous.{v, w, x} (unitArrowDiagram η (𝟙 C) ≫ arrowEndpoint C 0) κ
      rw [h]
      exact AccessibleFunctorsDefinition.isSmallKappaContinuous_id hC
    · have h := unitArrowDiagram_one η (𝟙 C)
      rw [Category.id_comp] at h
      change IsSmallKappaContinuous.{v, w, x} (unitArrowDiagram η (𝟙 C) ≫ arrowEndpoint C 1) κ
      rw [h]
      exact AccessibleFunctorsDefinition.isSmallKappaContinuous_comp
        (adj.isSmallKappaContinuous hC) hι
  · have he : edgeOfArrowVertex ((unitArrowDiagram η (𝟙 C)).app (op ⦋0⦌) y) =
        SSet.yonedaEquiv.symm (η.component y).edge :=
      (edgeOfArrowVertex_app _ y).trans (comparisonArrowAt_unit η (𝟙 C) y)
    have hedge : IsEquivalenceEdge (edgeOfArrowVertex
        ((unitArrowDiagram η (𝟙 C)).app (op ⦋0⦌) y)) ↔ IsIso (homMk (η.component y)) := by
      rw [he, IsEquivalenceEdge]
      exact ⟨isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _),
        isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm⟩
    rw [hedge]
    refine ⟨fun hy ↦ ?_, fun h ↦ ?_⟩
    · exact isIso_unit_at (isFullyFaithful_fullSubcategory_ι Q) η hη
        ⟨y, (mem_fullSubcategory_obj_zero Q y).2 hy⟩
    · exact Q.prop_of_iso (asIso (homMk (η.component y))).symm
        ((mem_fullSubcategory_obj_zero Q _).1 (L.app (op ⦋0⦌) y).2)

/-- **Preimages of reflective subcategories.** Let `Φ j : E ⟶ C j` be a small family of accessible
functors between accessible ∞-categories, and let `Q j` be a reflective full subcategory of `C j`
which is closed under small `κ`-filtered colimits for some `κ`. Then the full subcategory of `E` on
the objects `x` such that every `Φ j x` lies in `Q j` is accessible, and its inclusion is an
accessible functor. Accessibility is that of HTT Definitions 5.4.2.1 and 5.4.2.5. -/
theorem isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_reflective {E : SSet.{u + 1}}
    [E.Quasicategory] (hE : IsIndAccessible.{u} E) {J : Type u} {C : J → SSet.{u + 1}}
    [∀ j, (C j).Quasicategory] (hC : ∀ j, IsIndAccessible.{u} (C j)) {Φ : ∀ j, E ⟶ C j}
    (hΦ : ∀ j, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (Φ j))
    {Q : ∀ j, ObjectProperty (C j).HomotopyCategory} [∀ j, (Q j).IsClosedUnderIsomorphisms]
    {L : ∀ j, C j ⟶ (fullSubcategory (C j) (Q j) : SSet.{u + 1})}
    (adj : ∀ j, IsQuasicategoryLeftAdjoint (L j) (fullSubcategory (C j) (Q j)).ι)
    (hQ : ∀ j, ∃ κ : Cardinal.{u}, κ.IsRegular ∧
      ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
        ∀ c : simplicialRightCone K ⟶ C j, IsColimitDiagram c →
          (∀ k : K _⦋0⦌, Q j (HomotopyCategory.mk
            ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) →
              Q j (HomotopyCategory.mk (colimitConeApex c)))
    {P : ObjectProperty E.HomotopyCategory}
    (hP : ∀ x : E _⦋0⦌, P (HomotopyCategory.mk x) ↔
      ∀ j, Q j (HomotopyCategory.mk ((Φ j).app (op ⦋0⦌) x))) :
    IsIndAccessible.{u} (fullSubcategory E P : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory E P).ι := by
  have hN (j : J) : ∃ N : C j ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (C j),
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} N κ) ∧
        ∀ y : C j _⦋0⦌, Q j (HomotopyCategory.mk y) ↔
          IsEquivalenceEdge (edgeOfArrowVertex (N.app (op ⦋0⦌) y)) := by
    obtain ⟨κ₁, h₁⟩ := (hC j).imp fun _ h ↦ h.isKappaAccessibleQuasicategory.1
    obtain ⟨κ₂, hκ₂, h₂⟩ := hQ j
    have hκ : (max κ₁ κ₂).IsRegular := by
      rcases max_choice κ₁ κ₂ with h | h <;> rw [h]
      exacts [h₁.isRegular, hκ₂]
    have hcol := h₁.of_le hκ (le_max_left _ _)
    obtain ⟨N, hN, hNQ⟩ := exists_unitTest_of_reflective hcol (adj j)
      (isSmallKappaContinuous_fullSubcategory_ι hcol fun hK ↦ h₂ (hK.of_le hκ₂ (le_max_right _ _)))
    exact ⟨N, ⟨_, hN⟩, hNQ⟩
  choose N hN hNQ using hN
  refine isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge hE hC
    (M := fun j ↦ Φ j ≫ N j) (fun j ↦ ⟨(hΦ j).1, ?_⟩) fun x ↦ ?_
  · obtain ⟨κ₁, h₁⟩ := (hΦ j).2
    obtain ⟨κ₂, h₂⟩ := hN j
    exact ⟨_, AccessibleFunctorsDefinition.isSmallKappaContinuous_comp_max h₁ h₂⟩
  · exact (hP x).trans (forall_congr' fun j ↦ hNQ j _)

end

end HigherToposTheory
