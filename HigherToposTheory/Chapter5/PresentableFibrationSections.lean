module

public import HigherToposTheory.Chapter5.AccessibleSectionsUnconditional
public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import HigherToposTheory.Chapter5.SectionPresentabilityAmbient

import HigherToposTheory.Chapter5.AccessibleCategoryLimits
import HigherToposTheory.Chapter5.LiteralAccessibleProducts

/-!
# HTT Proposition 5.5.3.17: sections of presentable fibrations

[HTT Proposition 5.5.3.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=489)
(April 9, 2017, printed p. 471). Let `p : X → S` be a presentable fibration, where `S` is a small
simplicial set. Then

1. the ∞-category `C = Map_S(S, X)` of sections of `p` is presentable;
2. the full subcategory `C⁰ ⊆ C` spanned by the Cartesian sections of `p` is an accessible
   localization of `C`.

`LiteralPresentableSections.proposition_5_5_3_17_of_sectionAccessibility_and_edgeLeftAdjoint`
proves both clauses for presentable fibrations in `SSet.{u + 1}` from two inputs, which this
module supplies:

* the accessibility of the section ∞-categories `Map_S(S, X)` and `Map_S(Δ¹, X)` over each edge,
  from HTT Corollary 5.4.7.17
  (`isIndAccessible_sectionSpace_of_isCocartesianFibration`). The fibers of a presentable
  fibration are presentable, hence accessible, and the functors associated to the edges of `S`
  by the coCartesian fibration `p` preserve all small colimits (HTT Proposition 5.2.3.5,
  `isAccessibleFunctorInAmbient_of_isAssociatedLeft`), so they are accessible;
* a left adjoint to each edge restriction `θ_e : C → Map_S(Δ¹, X)`, from HTT
  Corollary 5.5.2.9(2) (`exists_leftAdjoint_edgeRestriction`).

The printed proof applies the Cartesian case of HTT Corollary 5.4.7.17; we apply the coCartesian
case, which is also printed, because a presentable fibration is both.

## Main results

* `isIndAccessible_sectionSpace_of_isPresentableFibration`: HTT Corollary 5.4.7.17 for
  presentable fibrations.
* `exists_leftAdjoint_edgeRestriction_of_isPresentableFibration`: the edge restrictions have
  left adjoints.
* `proposition_5_5_3_17`: both printed clauses, with Clause (1) as literal `Ind_κ`-accessibility
  together with small colimits and also as `IsPresentableQuasicategory`, and Clause (2) as
  `IsAccessibleLocalization` (and strong reflectivity).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.PresentableSectionLocalization
open HigherToposTheory.LiteralPresentableSections
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableFibrationSections

noncomputable section

/-- The fibers of a presentable fibration over an edge are literally accessible. -/
theorem isIndAccessible_correspondenceFiber {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (i : Fin 2) :
    IsIndAccessible.{u} (correspondenceFiber (pullback.snd p e) i) :=
  (((isPresentableFibration_iff_isIndAccessible _).1 (hp.pullback e)).2.2 _).1

/-- The functors associated to the edges of a presentable fibration, viewed as a coCartesian
fibration, are accessible in the literal sense of HTT Definition 5.4.2.5: they preserve all small
colimits (HTT Proposition 5.2.3.5). -/
theorem isAccessibleFunctor_of_isAssociatedLeft {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ S)
    {F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1}
    (hF : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F := by
  have hpe := hp.pullback e
  let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory := hpe.fiberQuasicategory _
  let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory := hpe.fiberQuasicategory _
  have h0 := isIndAccessible_correspondenceFiber hp e 0
  refine (AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible h0).2 ?_
  refine (isAccessibleFunctor_iff_isAccessibleFunctorInAmbient_succ (hpe.fiberPresentable _).1
    F).2 ?_
  exact isAccessibleFunctorInAmbient_of_isAssociatedLeft.{u, 0} hp.isCartesian e hF

/-- **HTT Corollary 5.4.7.17 for presentable fibrations.** The ∞-category of sections of a
presentable fibration over a small simplicial set is literally accessible. -/
theorem isIndAccessible_sectionSpace_of_isPresentableFibration {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S] :
    IsIndAccessible.{u} (sectionSpace p (𝟙 S)) :=
  isIndAccessible_sectionSpace_of_isCocartesianFibration hp.isCocartesian
    (fun s ↦ (((isPresentableFibration_iff_isIndAccessible p).1 hp).2.2 s).1)
    (fun e _ hF ↦ isAccessibleFunctor_of_isAssociatedLeft hp e hF)

/-- The ∞-category of sections of a presentable fibration over an edge is literally accessible. -/
theorem isIndAccessible_sectionSpace_edge {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ S) :
    IsIndAccessible.{u} (sectionSpace (pullback.snd p e) (𝟙 Δ[1])) :=
  have : FunctorToTypes.Small.{u} (Δ[1] : SSet.{u + 1}) := small_stdSimplex_one_ambient
  isIndAccessible_sectionSpace_of_isPresentableFibration (hp.pullback e)

/-- A literally accessible section ∞-category of a presentable fibration is `κ`-accessible for
some small regular cardinal `κ`. -/
private theorem exists_isKappaAccessible_of_isIndAccessible {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    (hAcc : IsIndAccessible.{u} (sectionSpace p (𝟙 S))) :
    ∃ κ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (sectionSpace p (𝟙 S)) κ := by
  let : (sectionSpace p (𝟙 S)).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  obtain ⟨-, κ, hκ⟩ := (isPresentableQuasicategory_iff_isIndAccessible.2
    ⟨hAcc, admitsSmallColimits_sectionSpace_of_canonical hp⟩).1
  exact ⟨κ, hκ⟩

/-- **Left adjoints of the edge restrictions (HTT Corollary 5.5.2.9(2)).** For a presentable
fibration `p : X ⟶ S` over a small simplicial set and an edge `e` of `S`, the restriction
`θ_e : Map_S(S, X) ⟶ Map_S(Δ¹, X)` has a left adjoint. -/
theorem exists_leftAdjoint_edgeRestriction_of_isPresentableFibration {X S : SSet.{u + 1}}
    {p : X ⟶ S} (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S] (e : (Δ[1] : SSet.{u + 1}) ⟶ S) :
    ∃ L, IsQuasicategoryLeftAdjoint L (edgeRestriction p e) :=
  exists_leftAdjoint_edgeRestriction.{u, u + 1} (toScoped hp)
    (exists_isKappaAccessible_of_isIndAccessible hp
      (isIndAccessible_sectionSpace_of_isPresentableFibration hp)) e
    (exists_isKappaAccessible_of_isIndAccessible (hp.pullback e)
      (isIndAccessible_sectionSpace_edge hp e))

/-- **HTT Proposition 5.5.3.17** (printed p. 471). Let `p : X ⟶ S` be a presentable fibration in
`SSet.{u + 1}` over a `u`-small simplicial set `S`. Then

1. the ∞-category `Map_S(S, X) = sectionSpace p (𝟙 S)` of sections of `p` is presentable: it is
   literally `Ind_κ`-accessible and admits small colimits;
2. the full subcategory of Cartesian sections is an accessible localization of it, and hence a
   strongly reflective subcategory. -/
theorem proposition_5_5_3_17 {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S] :
    (IsIndAccessible.{u} (sectionSpace p (𝟙 S)) ∧
        AdmitsSmallColimits.{u, u + 1} (sectionSpace p (𝟙 S))) ∧
      IsAccessibleLocalization.{u} (cartesianSectionsProperty p) ∧
      IsStronglyReflectiveSubcategory.{u, u + 1} (cartesianSectionsProperty p) :=
  proposition_5_5_3_17_of_sectionAccessibility_and_edgeLeftAdjoint hp
    (isIndAccessible_sectionSpace_of_isPresentableFibration hp)
    (isIndAccessible_sectionSpace_edge hp)
    (exists_leftAdjoint_edgeRestriction_of_isPresentableFibration hp)

/-- **HTT Proposition 5.5.3.17(1)** in the form of HTT Definition 5.5.0.1: the ∞-category of
sections of a presentable fibration over a small simplicial set is presentable. -/
theorem isPresentableQuasicategory_sectionSpace {X S : SSet.{u + 1}} {p : X ⟶ S}
    (hp : PresentableFibrations.IsPresentableFibration.{u, u + 1} p)
    [FunctorToTypes.Small.{u} S] :
    letI : (sectionSpace p (𝟙 S)).Quasicategory := (toScoped hp).quasicategory_sectionSpace
    IsPresentableQuasicategory.{u, u + 1} (sectionSpace p (𝟙 S)) :=
  letI : (sectionSpace p (𝟙 S)).Quasicategory := (toScoped hp).quasicategory_sectionSpace
  isPresentableQuasicategory_iff_isIndAccessible.2 (proposition_5_5_3_17 hp).1

end

end HigherToposTheory.PresentableFibrationSections
