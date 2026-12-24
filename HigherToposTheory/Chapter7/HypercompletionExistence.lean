module

public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter6.HypercompletionLocalization
public import HigherToposTheory.Chapter7.InfinityToposHypercompleteMorphisms

import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration
import HigherToposTheory.Chapter6.LeftExactLocalizations
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposArrowTruncation
import all HigherToposTheory.Chapter6.HypercompleteMorphismDescent
import all HigherToposTheory.Chapter6.HypercompletionLocalization
import all HigherToposTheory.Chapter6.HypercompletionWhitehead
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration
import all HigherToposTheory.Chapter7.InfinityToposHypercompleteMorphisms

/-!
# The hypercompletion of an ∞-topos exists

HTT Proposition 6.5.2.8, Lemmas 6.5.2.10 and 6.5.2.12, Proposition 6.5.2.13,
[pages 686-688 of the PDF](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=686), and Remark
6.5.2.21, [page 691](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=691) (April 9, 2017,
printed pp. 668-670 and 673). Let `X` be an ∞-topos and let `X^` be the full subcategory of the
hypercomplete objects, that is, the objects local for the `∞`-connective morphisms.

`HigherToposTheory.Chapter6.HypercompletionLocalization` proves the results on `X^` for a given
accessible left exact localization functor `X ⟶ X^`. Here we show that such a functor exists, and
that every left adjoint of the inclusion `X^ ⊆ X` is one. So the results hold for every ∞-topos.

## Main results

* `IsInfinityTopos.isSmallGeneratedStronglySaturated_infinityConnectiveEdges`: the `∞`-connective
  morphisms form a strongly saturated class of small generation (Proposition 6.5.2.8). Strong
  saturation alone is `IsInfinityTopos.isStronglySaturated_infinityConnectiveEdges`.
* `IsInfinityTopos.isAccessibleLeftExactLocalization_hypercompleteObjects`: every left adjoint of
  the inclusion of `X^` is left exact and accessible. A left adjoint exists by
  `IsInfinityTopos.isReflectiveSubcategory_hypercompleteObjects`. So `X^` is an ∞-topos
  (`IsInfinityTopos.isInfinityTopos_hypercompletion`).
* `IsInfinityTopos.isFinal_of_isNConnectiveObject_top_hypercompletion`: Lemma 6.5.2.10.
* `IsInfinityTopos.hypercompletion_hypercompletion_eq_top`: `X^` is hypercomplete (Lemma 6.5.2.12).
* `IsInfinityTopos.isIso_geometricFunctorsHypercompletionInclusion`: if `Y` is a hypercomplete
  ∞-topos, then composition with the inclusion is an isomorphism `Fun_*(Y, X^) ≅ Fun_*(Y, X)`
  (Proposition 6.5.2.13).
* `IsInfinityTopos.isFactorizationSystem_infinityConnective_hypercomplete`: the `∞`-connective and
  the hypercomplete morphisms form a factorization system (Remark 6.5.2.21).

Accessibility is meant in the form `IsAccessibleQuasicategory` of HTT Proposition 5.4.2.2 (3), and a
functor is accessible if it commutes with small `κ`-filtered colimits for some `κ`.

## Proof of small generation

The source shows that the full subcategory of `Fun(Δ¹, X)` on the `∞`-connective morphisms is
accessible, as an intersection of homotopy fiber products of accessible ∞-categories, and applies
HTT Lemma 5.5.4.14. We use neither fiber products nor intersections. For every `n` there is a
functor `Tₙ` from `Fun(Δ¹, X)` to itself which commutes with small filtered colimits, such that `f`
is `n`-connective if and only if `Tₙ f` is an equivalence
(`IsInfinityTopos.exists_truncatedArrowReflector`). A strongly saturated class which is described in
this way by a small family of functors is of small generation
(`isSmallGeneratedStronglySaturated_of_mem_iff_forall_isEquivalenceEdge`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsFinal)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-! ### The class of ∞-connective morphisms -/

/-- **HTT Proposition 6.5.2.8**, the first half. The `∞`-connective morphisms of an ∞-topos form a
strongly saturated class. -/
theorem isStronglySaturated_infinityConnectiveEdges (hX : IsInfinityTopos.{u, u + 1} X) :
    IsStronglySaturated.{u + 1, u} (infinityConnectiveEdges X) := by
  have hS : IsSaturated.{u + 1, u} (infinityConnectiveEdges X) := hX.isSaturated_connectiveEdges ⊤
  have hC := hX.connectivityAmbient
  refine ⟨hS.pushout, hS.colimit, fun s ↦ ?_⟩
  obtain ⟨x, y, z, f, g, h, σ, hσ⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv s)
  obtain rfl : SSet.yonedaEquiv.symm σ.simplex = s := by rw [hσ, Equiv.symm_apply_apply]
  have hfg := HomotopyCategory.homMk_comp_homMk σ
  rw [σ.δ_two_yonedaEquiv_symm, σ.δ_zero_yonedaEquiv_symm, σ.δ_one_yonedaEquiv_symm,
    yonedaEquiv_symm_mem_infinityConnectiveEdges, yonedaEquiv_symm_mem_infinityConnectiveEdges,
    yonedaEquiv_symm_mem_infinityConnectiveEdges]
  exact ⟨fun hf ↦ (hC.isNConnective_iff_comp hfg hf).1,
    fun hf ↦ (hC.isNConnective_iff_comp hfg hf).2, hC.isNConnective_top_of_comp hfg⟩

/-- **HTT Proposition 6.5.2.8.** The `∞`-connective morphisms of an ∞-topos form a strongly
saturated class of small generation: they are the smallest strongly saturated class which contains a
certain small set of morphisms. -/
theorem isSmallGeneratedStronglySaturated_infinityConnectiveEdges
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsSmallGeneratedStronglySaturated.{u + 1, u} (infinityConnectiveEdges X) := by
  have hP := hX.isPresentableQuasicategory
  have hn (j : ULift.{u} ℕ) : (-2 : ℤ) ≤ (j.down : ℤ) - 1 := by lia
  choose L hL hLκ hLc using fun j ↦ hX.exists_truncatedArrowReflector (hn j)
  refine isSmallGeneratedStronglySaturated_of_mem_iff_forall_isEquivalenceEdge hP
    (J := ULift.{u} ℕ) (E := fun _ ↦ X) (fun _ ↦ hP.1)
    (M := fun j ↦ L j ≫ (fullSubcategory _ _).ι) Cardinal.isRegular_aleph0
    (fun j i {K} _ hK c hc ↦ ?_) (fun m ↦ ?_) hX.isStronglySaturated_infinityConnectiveEdges
  · have h := (hLκ j).preserves_colimit hK c hc
    exact (isColimitDiagram_functorSimplicialSet_iff _ fun s ↦
      hX.admitsSmallColimits (K := K) _).1 h (stdSimplex.obj₀Equiv.symm i)
  · refine (isNConnective_top_iff_forall _).trans (ULift.forall.trans
      (forall_congr' fun j ↦ ?_)).symm
    refine (hLc (ULift.up j) m).symm.trans (Eq.to_iff ?_)
    have h : connectivityDegreeOfInt ((j : ℤ) - 1 + 1) = ((j : WithTop ℕ) : WithBot (WithTop ℕ)) :=
      by simp
    exact congrArg (m ∈ connectiveEdges X ·) h

/-! ### The localization functor -/

/-- Every object `x` of an ∞-topos has an `∞`-connective morphism to a hypercomplete object. -/
theorem exists_isNConnective_top_mem_hypercompletion (hX : IsInfinityTopos.{u, u + 1} X)
    (x : X _⦋0⦌) : ∃ (y : X _⦋0⦌) (e : Edge x y),
      IsNConnective ⊤ e ∧ y ∈ (hypercompletion X).obj (op ⦋0⦌) := by
  obtain ⟨y, e, he, hy⟩ := exists_edge_mem_isLocal_of_isSmallGenerated
    hX.isPresentableQuasicategory hX.isStronglySaturated_infinityConnectiveEdges
    hX.isSmallGeneratedStronglySaturated_infinityConnectiveEdges x
  exact ⟨y, e, (yonedaEquiv_symm_mem_infinityConnectiveEdges e).1 he,
    (mem_hypercompletion_vertex_iff y).2 hy⟩

/-- The inclusion of the hypercomplete objects of an ∞-topos has a left adjoint. -/
theorem isReflectiveSubcategory_hypercompleteObjects (hX : IsInfinityTopos.{u, u + 1} X) :
    IsReflectiveSubcategory (hypercompleteObjects X) :=
  isReflectiveSubcategory_localProperty hX.isPresentableQuasicategory
    hX.isStronglySaturated_infinityConnectiveEdges
    hX.isSmallGeneratedStronglySaturated_infinityConnectiveEdges

variable {L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1})}

/-- **The hypercompletion is an accessible left exact localization.** Let `L` be any left adjoint of
the inclusion of the hypercomplete objects of an ∞-topos. Then `L` is left exact, because the
`∞`-connective morphisms are stable under base change, and `L` is accessible. -/
theorem isAccessibleLeftExactLocalization_hypercompleteObjects (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι) :
    IsAccessibleLeftExactLocalization (hypercompleteObjects X) L := by
  let : (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨hκ, hS⟩ := isKappaContinuousOfSize_and_mem_iff_of_reflector hX.isPresentableQuasicategory
    hX.isStronglySaturated_infinityConnectiveEdges
    hX.isSmallGeneratedStronglySaturated_infinityConnectiveEdges hL
  have hff := isFullyFaithful_fullSubcategory_ι (hypercompleteObjects X)
  have hS' (m) : m ∈ invertedArrows L ↔ m ∈ infinityConnectiveEdges X := by
    rw [hS]
    exact (Set.ext_iff.1 (invertedArrows_comp_of_isFullyFaithful L hff) m).symm
  have hC := hX.connectivityAmbient
  refine ⟨hL, ?_, hκ⟩
  rw [isLeftExact_iff_isPullbackStable_invertedArrows L (fun A _ p ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hX.admitsFiniteColimits_op A p)
      ⟨_, hL, hff⟩, isPullbackStable_invertedArrows_iff]
  intro σ hσ h
  rw [hS'] at h ⊢
  let F : Edge ((curry σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) _ :=
    edgeOfSimplicialMap (curry σ)
  have hF : SSet.yonedaEquiv.symm F.edge = curry σ := Equiv.symm_apply_apply _ _
  have hι (i : Fin 2) : edgeOfArrowVertex ((curry σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ :=
    edgeOfArrowVertex_curry σ _
  have key := HypercompleteDescent.mem_connectiveEdges_of_isCartesianEdge hC F
    ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (by rwa [hF, uncurry_curry]))
  rw [hι, hι] at key
  exact key h

/-- For every ∞-topos `X` there is an accessible left exact localization functor onto the
hypercomplete objects. For a hypercomplete `X` this is
`IsInfinityTopos.exists_isAccessibleLeftExactLocalization_hypercompleteObjects`. -/
theorem exists_accessibleLeftExactLocalization_hypercompletion
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ L : X ⟶ (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (hypercompleteObjects X) L :=
  let ⟨L, hL⟩ := hX.isReflectiveSubcategory_hypercompleteObjects
  ⟨L, hX.isAccessibleLeftExactLocalization_hypercompleteObjects hL⟩

/-- The hypercompletion of an ∞-topos is an ∞-topos. -/
theorem isInfinityTopos_hypercompletion (hX : IsInfinityTopos.{u, u + 1} X) :
    IsInfinityTopos.{u, u + 1} (hypercompletion X : SSet.{u + 1}) :=
  let ⟨_, hL⟩ := hX.exists_accessibleLeftExactLocalization_hypercompletion
  hL.isInfinityTopos hX

/-- The hypercompletion of an ∞-topos is a cotopological localization
([HTT Definition 6.5.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=690)). -/
theorem isCotopologicalLocalization_hypercompleteObjects (hX : IsInfinityTopos.{u, u + 1} X) :
    IsCotopologicalLocalization (hypercompleteObjects X) :=
  let ⟨_, hL⟩ := hX.exists_accessibleLeftExactLocalization_hypercompletion
  hL.isCotopologicalLocalization_hypercompleteObjects hX

/-- **HTT Lemma 6.5.2.10.** Let `L` be a left adjoint of the inclusion of the hypercomplete objects
of an ∞-topos `X`. If `L x` is an `∞`-connective object of the hypercompletion, then it is final. -/
theorem isFinal_of_isNConnectiveObject_top_hypercompletion (hX : IsInfinityTopos.{u, u + 1} X)
    (hL : IsQuasicategoryLeftAdjoint L (fullSubcategory X (hypercompleteObjects X)).ι)
    {x : X _⦋0⦌} (hx : IsNConnectiveObject ⊤ (L.app (op ⦋0⦌) x)) :
    IsFinal (fullSubcategory X (hypercompleteObjects X) : SSet.{u + 1}) (L.app (op ⦋0⦌) x) :=
  (hX.isAccessibleLeftExactLocalization_hypercompleteObjects hL).isFinal_of_isNConnectiveObject_top
    hX hx

/-- **HTT Lemma 6.5.2.12.** The hypercompletion of an ∞-topos is hypercomplete. -/
theorem hypercompletion_hypercompletion_eq_top (hX : IsInfinityTopos.{u, u + 1} X) :
    hypercompletion (hypercompletion X : SSet.{u + 1}) = ⊤ :=
  let ⟨_, hL⟩ := hX.exists_accessibleLeftExactLocalization_hypercompletion
  hL.hypercompletion_hypercompletion_eq_top hX

/-- Composition with the inclusion `X^ ⊆ X` of the hypercomplete objects of an ∞-topos `X`, as a
functor from `Fun_*(Y, X^)` to `Fun_*(Y, X)`. It is determined by
`IsInfinityTopos.geometricFunctorsHypercompletionInclusion_ι`. -/
def geometricFunctorsHypercompletionInclusion (hX : IsInfinityTopos.{u, u + 1} X)
    (Y : SSet.{u + 1}) :
    (geometricFunctors Y (hypercompletion X : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (geometricFunctors Y X : SSet.{u + 1}) :=
  geometricFunctorsHypercompletionMap
    hX.exists_accessibleLeftExactLocalization_hypercompletion.choose_spec Y

/-- The functor `Fun_*(Y, X^) ⟶ Fun_*(Y, X)` is given by composition with the inclusion. -/
@[reassoc]
theorem geometricFunctorsHypercompletionInclusion_ι (hX : IsInfinityTopos.{u, u + 1} X)
    (Y : SSet.{u + 1}) :
    hX.geometricFunctorsHypercompletionInclusion Y ≫ (geometricFunctors Y X).ι =
      (geometricFunctors Y (hypercompletion X : SSet.{u + 1})).ι ≫
        (ihom Y).map (hypercompletionInclusion X) :=
  geometricFunctorsHypercompletionMap_ι _ Y

/-- **HTT Proposition 6.5.2.13.** Let `X` and `Y` be ∞-topoi and let `Y` be hypercomplete. Then
composition with the inclusion `X^ ⊆ X` is an isomorphism of simplicial sets
`Fun_*(Y, X^) ≅ Fun_*(Y, X)`. -/
theorem isIso_geometricFunctorsHypercompletionInclusion (hX : IsInfinityTopos.{u, u + 1} X)
    {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) (hY' : hypercompletion Y = ⊤) :
    IsIso (hX.geometricFunctorsHypercompletionInclusion Y) :=
  isIso_geometricFunctorsHypercompletionMap _ hX hY hY'

/-! ### The factorization system -/

/-- **HTT Remark 6.5.2.21.** The `∞`-connective morphisms and the hypercomplete morphisms of an
∞-topos form a factorization system. The source applies
[HTT Proposition 5.5.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504). We factor
`f : x ⟶ y` through the hypercompletion of the object `f` of the slice over `y`. -/
theorem isFactorizationSystem_infinityConnective_hypercomplete
    (hX : IsInfinityTopos.{u, u + 1} X) :
    IsFactorizationSystem (connectiveEdges X ⊤) (hypercompleteEdges X) := by
  refine hX.isFactorizationSystem_infinityConnective_hypercomplete_iff.2 fun x y f ↦ ?_
  have hZ := isInfinityTopos_simplicialOvercategory hX y
  have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    hZ.quasicategory_carrier
  obtain ⟨w, e, he, hw⟩ := exists_edge_mem_isLocal_of_isSmallGenerated
    hZ.isPresentableQuasicategory hZ.isStronglySaturated_infinityConnectiveEdges
    hZ.isSmallGeneratedStronglySaturated_infinityConnectiveEdges (overcategoryVertex f)
  exact ⟨w, e, (yonedaEquiv_symm_mem_infinityConnectiveEdges e).1 he,
    isLocalizationMorphism_of_mem_of_isLocal e he hw⟩

end IsInfinityTopos

end

end HigherToposTheory
