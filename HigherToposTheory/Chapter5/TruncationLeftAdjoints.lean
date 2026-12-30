module

public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import all HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ZeroToposTheorem
import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

/-!
# Universal property of truncation on left-adjoint functor categories

[HTT Corollary 5.5.6.22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516),
April 2017, printed p. 498. Let `C` be an ∞-category such that the inclusion `τ≤k C ⟶ C` of the
full subcategory of the `k`-truncated objects has a left adjoint `L : C ⟶ τ≤k C`, and let `D` be an
∞-category in which every object is `k`-truncated. For `k ≥ -2` the condition on `D` says that `D`
is equivalent to a `(k + 1)`-category (Proposition 2.3.4.18). Then precomposition with `L` is an
equivalence `FunLeft (τ≤k C) D ⟶ FunLeft C D` between the ∞-categories of functors which have a
right adjoint.

* `truncationLeftAdjointPrecomposition_isCategoricalEquivalence` and
  `truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory`: the corollary for
  a given left adjoint `L`.
* `IsInfinityTopos.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence`: the
  corollary for an ∞-topos `C`, where `L` exists.

HTT assumes that `C` and `D` are presentable. For `D` this is not needed. For `C` it is used only
for the existence of `L`, Proposition 5.5.6.18. The case of a presentable `C` is
`IsPresentableQuasicategory.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence`
in `HigherToposTheory.Chapter5.PresentableTruncationLeftAdjoints`.

The proof identifies `truncatedObjects k C` with the `S`-local objects for the class `S` of the
edges inverted by `L` and applies HTT Proposition 5.5.4.20
(`LocalizationLeftAdjoints.precomposition_isFullyFaithful` and
`LocalizationLeftAdjoints.mem_essImage_precomposition_iff`). A right adjoint preserves `k`-truncated
objects (`isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint`), which needs no finite
limits.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.LocalizationLeftAdjoints
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Precomposition with a `k`-truncation reflection `L : C ⟶ τ≤k C` restricted to
the full subcategories of left-adjoint functors `FunLeft (τ≤k C) D ⟶ FunLeft C D`. -/
@[expose]
def truncationLeftAdjointPrecomposition
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {k : ℤ}
    {L : C ⟶ (truncatedObjects k C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects k C).ι) :
    (FunLeft (truncatedObjects k C : SSet.{u}) D : SSet.{u}) ⟶ (FunLeft C D : SSet.{u}) := by
  let : (truncatedObjects k C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let p := (FunLeft (truncatedObjects k C : SSet.{u}) D).ι ≫ (MonoidalClosed.pre L).app D
  refine Subcomplex.lift p (range_le_fullSubcategory_of_vertices _ p fun x ↦ ?_)
  obtain ⟨g, hg⟩ := leftFunctor_hasRightAdjoint x
  have hv : p.app (op ⦋0⦌) x = functionSpaceVertexEquiv C D (L ≫ leftFunctor x) := by
    change ((MonoidalClosed.pre L).app D).app (op ⦋0⦌) x.val = _
    rw [← functionSpaceVertexEquiv_pre, leftFunctor, Equiv.apply_symm_apply]
  rw [hv]
  exact (mem_fullSubcategory_obj_zero _ _).1
    (leftAdjointVertex (L ≫ leftFunctor x)
      (isQuasicategoryLeftAdjoint_comp L (leftFunctor x) (truncatedObjects k C).ι g hL hg)).property

/-- Precomposition on left-adjoint functor categories commutes with the inclusions
into the ambient functor quasicategories. -/
@[reassoc (attr := simp)]
theorem truncationLeftAdjointPrecomposition_ι
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {k : ℤ}
    {L : C ⟶ (truncatedObjects k C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects k C).ι) :
    truncationLeftAdjointPrecomposition hL ≫ (FunLeft C D).ι =
      (FunLeft (truncatedObjects k C : SSet.{u}) D).ι ≫ (MonoidalClosed.pre L).app D := by
  unfold truncationLeftAdjointPrecomposition
  exact Subcomplex.lift_ι _ _

private abbrev invertedEdges {C E : SSet.{u}} (L : C ⟶ E) :
    { e : (Δ[1] : SSet.{u}) ⟶ C //
      IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv e)).map L)) } →
    ((Δ[1] : SSet.{u}) ⟶ C) :=
  Subtype.val

private theorem isIso_preHom_of_same_edge {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (he : e.edge = e'.edge) (z : C _⦋0⦌) :
    IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e) (eVertex C z)) ↔
      IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory (eEdge e') (eVertex C z)) := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e'.tgt_eq)
  subst ha; subst hb
  rw [Edge.ext he]

private theorem isIso_homMk_of_same_edge {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} {e : Edge a b} {e' : Edge a' b'} (he : e.edge = e'.edge) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔ IsIso (SSet.HomotopyCategory.homMk e') := by
  have ha : a = a' := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e'.src_eq)
  have hb : b = b' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e'.tgt_eq)
  subst ha; subst hb
  rw [Edge.ext he]

private theorem localObjects_invertedEdges_eq_truncatedObjects
    {C : SSet.{u}} [C.Quasicategory] {k : ℤ}
    {L : C ⟶ (truncatedObjects k C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects k C).ι) :
    localObjects (invertedEdges L) = truncatedObjects k C := by
  let : (truncatedObjects k C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have hprop : (fun z : C.HomotopyCategory ↦
      IsLocal (invertedEdges L) (SSet.HomotopyCategory.objEquiv z)) =
      truncatedObjectProperty k C := by
    funext z
    induction z using SSet.HomotopyCategory.rec with
    | mk z =>
      apply propext
      have hsub : ∀ x : C _⦋0⦌, IsTruncatedObject k x → IsLocal (invertedEdges L) x := by
        intro x hx j
        let x' : (truncatedObjects k C : SSet.{u}) _⦋0⦌ :=
          ⟨x, (mem_fullSubcategory_obj_zero _ x).2 hx⟩
        exact (isIso_map_edge_iff_preHom_rightAdjoint hL _).1 j.property x'
      refine ⟨fun hz ↦ ?_, hsub z⟩
      obtain ⟨η, hη⟩ :=
        (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L (truncatedObjects k C).ι).1 hL
      have hinv : IsIso (SSet.HomotopyCategory.homMk ((η.component z).map L)) :=
        unit_inverted_by_localization η hη (isFullyFaithful_fullSubcategory_ι _) z
      let e0 : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm (η.component z).edge
      have he0_edge : (Edge.mk' (SSet.yonedaEquiv e0)).edge = (η.component z).edge :=
        Equiv.apply_symm_apply _ _
      have he0_iso :
          IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv e0)).map L)) :=
        (isIso_homMk_of_same_edge
          (show ((Edge.mk' (SSet.yonedaEquiv e0)).map L).edge = ((η.component z).map L).edge from
            congrArg (L.app (op ⦋1⦌)) he0_edge)).2 hinv
      let j : { e : (Δ[1] : SSet.{u}) ⟶ C //
          IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv e)).map L)) } :=
        ⟨e0, he0_iso⟩
      let r : C _⦋0⦌ := (L ≫ (truncatedObjects k C).ι).app (op ⦋0⦌) z
      have hr_trunc : IsTruncatedObject k r :=
        (mem_fullSubcategory_obj_zero _ r).1 (L.app (op ⦋0⦌) z).property
      have : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
          (eEdge (η.component z)) (eVertex C z)) :=
        (isIso_preHom_of_same_edge he0_edge z).1 (hz j)
      have : IsIso (eHomWhiskerRight SimplicialGeometricHomotopyCategory
          (eEdge (η.component z)) (eVertex C r)) :=
        (isIso_preHom_of_same_edge he0_edge r).1 (hsub r hr_trunc j)
      have : IsIso (SSet.HomotopyCategory.homMk (η.component z)) :=
        (isIso_eEdge_iff (η.component z)).1 (isIso_of_preHom (eEdge (η.component z)))
      exact (isTruncatedObject_iff_of_iso (asIso (SSet.HomotopyCategory.homMk (η.component z))) k).2
        hr_trunc
  exact congrArg (fullSubcategory C) hprop

private theorem precomposition_isFullyFaithful_of_eq
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {J : Type*}
    {S : J → ((Δ[1] : SSet.{u}) ⟶ C)} {T : C.Subcomplex} (hST : localObjects S = T)
    {L : C ⟶ (T : SSet.{u})} (hL : IsQuasicategoryLeftAdjoint L T.ι)
    (p : (FunLeft (T : SSet.{u}) D : SSet.{u}) ⟶ (FunLeft C D : SSet.{u}))
    (hp : p ≫ (FunLeft C D).ι = (FunLeft (T : SSet.{u}) D).ι ≫ (MonoidalClosed.pre L).app D) :
    SimplicialMap.IsFullyFaithful p := by
  subst hST
  have hp_eq : p = precomposition (D := D) hL := by
    apply (cancel_mono (FunLeft C D).ι).1
    rw [hp, precomposition_ι]
  rw [hp_eq]
  exact precomposition_isFullyFaithful (D := D) hL

private theorem precomposition_isCategoricalEquivalence_of_eq
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {J : Type*}
    {S : J → ((Δ[1] : SSet.{u}) ⟶ C)} {T : C.Subcomplex} (hST : localObjects S = T)
    {L : C ⟶ (T : SSet.{u})} (hL : IsQuasicategoryLeftAdjoint L T.ι)
    (p : (FunLeft (T : SSet.{u}) D : SSet.{u}) ⟶ (FunLeft C D : SSet.{u}))
    (hp : p ≫ (FunLeft C D).ι = (FunLeft (T : SSet.{u}) D).ι ≫ (MonoidalClosed.pre L).app D)
    (hInv : ∀ x : (FunLeft C D : SSet.{u}) _⦋0⦌, Inverts S (leftFunctor x)) :
    SimplicialMap.IsCategoricalEquivalence p := by
  subst hST
  have hp_eq : p = precomposition (D := D) hL := by
    apply (cancel_mono (FunLeft C D).ι).1
    rw [hp, precomposition_ι]
  rw [hp_eq]
  apply (SimplicialMap.isGeometricEquivalence_iff _).2
  refine ⟨precomposition_isFullyFaithful (D := D) hL, ⟨fun x ↦ ?_⟩⟩
  induction x using SSet.HomotopyCategory.rec with
  | mk x =>
    exact (mem_essImage_precomposition_iff (D := D) hL x).2 (hInv x)

/-- Precomposition with a `k`-truncation reflection is always fully faithful on the
quasicategories of left-adjoint functors. -/
theorem truncationLeftAdjointPrecomposition_isFullyFaithful
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {k : ℤ}
    {L : C ⟶ (truncatedObjects k C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects k C).ι) :
    SimplicialMap.IsFullyFaithful (truncationLeftAdjointPrecomposition (D := D) hL) :=
  precomposition_isFullyFaithful_of_eq (localObjects_invertedEdges_eq_truncatedObjects hL) hL
    (truncationLeftAdjointPrecomposition hL) (truncationLeftAdjointPrecomposition_ι hL)

/-- **HTT Corollary 5.5.6.22**, for a given truncation functor. Let `L : C ⟶ τ≤k C` be left adjoint
to the inclusion, and let every object of `D` be `k`-truncated. Then precomposition with `L` is an
equivalence `FunLeft (τ≤k C) D ⟶ FunLeft C D`. -/
theorem truncationLeftAdjointPrecomposition_isCategoricalEquivalence
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {k : ℤ}
    {L : C ⟶ (truncatedObjects k C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects k C).ι)
    (hD : ∀ d : D _⦋0⦌, IsTruncatedObject k d) :
    SimplicialMap.IsCategoricalEquivalence (truncationLeftAdjointPrecomposition (D := D) hL) := by
  refine precomposition_isCategoricalEquivalence_of_eq
    (localObjects_invertedEdges_eq_truncatedObjects hL) hL
    (truncationLeftAdjointPrecomposition hL) (truncationLeftAdjointPrecomposition_ι hL)
    fun x j ↦ ?_
  obtain ⟨g, hg⟩ := leftFunctor_hasRightAdjoint x
  refine (isIso_map_edge_iff_preHom_rightAdjoint hg _).2 fun y ↦ ?_
  have hgy : g.app (op ⦋0⦌) y ∈ (localObjects (invertedEdges L)).obj (op ⦋0⦌) := by
    rw [localObjects_invertedEdges_eq_truncatedObjects hL]
    exact (mem_fullSubcategory_obj_zero _ _).2
      (isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint hg k (hD y))
  exact (mem_fullSubcategory_obj_zero _ _).1 hgy j

/-- **HTT Corollary 5.5.6.22**, for a given truncation functor. Let `n ≥ -2`, let
`L : C ⟶ τ≤n C` be left adjoint to the inclusion, and let `D` be equivalent to an
`(n + 1)`-category. Then precomposition with `L` is an equivalence
`FunLeft (τ≤n C) D ⟶ FunLeft C D`. -/
theorem truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {n : ℤ} (hn : -2 ≤ n)
    {L : C ⟶ (truncatedObjects n C : SSet.{u})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι)
    (hD : ∃ (E : SSet.{u}) (e : E ⟶ D), IsNCategory (n + 1) E ∧
      SimplicialMap.IsCategoricalEquivalence e) :
    SimplicialMap.IsCategoricalEquivalence (truncationLeftAdjointPrecomposition (D := D) hL) := by
  have h := ((tfae_categoricalEquivalence_isNCategory (C := D) (n := n + 1)
    (by omega)).out 2 3).1 hD
  rw [add_sub_cancel_right] at h
  exact truncationLeftAdjointPrecomposition_isCategoricalEquivalence hL fun d x ↦ h x d

/-- **HTT Corollary 5.5.6.22 for ∞-topoi.** Let `C` be an ∞-topos and `n ≥ -2`. The truncation
functor `L : C ⟶ τ≤n C` exists, and precomposition with it is an equivalence
`FunLeft (τ≤n C) D ⟶ FunLeft C D` for every `D` which is equivalent to an `(n + 1)`-category. -/
theorem IsInfinityTopos.exists_truncationLeftAdjointPrecomposition_isCategoricalEquivalence
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsInfinityTopos.{u, u + 1} C) {n : ℤ}
    (hn : -2 ≤ n) :
    ∃ (L : C ⟶ (truncatedObjects n C : SSet.{u + 1}))
      (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects n C).ι),
      ∀ (D : SSet.{u + 1}) [D.Quasicategory],
        (∃ (E : SSet.{u + 1}) (e : E ⟶ D), IsNCategory (n + 1) E ∧
          SimplicialMap.IsCategoricalEquivalence e) →
        SimplicialMap.IsCategoricalEquivalence
          (truncationLeftAdjointPrecomposition (D := D) hL) := by
  obtain ⟨L, hL⟩ := hC.isReflectiveSubcategory_truncated hn
  exact ⟨L, hL, fun _ _ hD ↦
    truncationLeftAdjointPrecomposition_isCategoricalEquivalence_of_isNCategory hn hL hD⟩

end

end HigherToposTheory
