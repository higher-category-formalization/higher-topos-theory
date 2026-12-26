module

public import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import HigherToposTheory.Chapter5.PresheafRightAdjoints
import HigherToposTheory.Chapter6.ConnectivityUniverseLift
import HigherToposTheory.Chapter6.GiraudAxiomsFromDescent
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits
import HigherToposTheory.Chapter7.ProductFiniteLimits

/-!
# Connectivity in ∞-topoi in any ambient universe

The discrete quotient of an edge of presheaves lifts along with the presheaf
category. This supplies the detection of effective epimorphisms by discrete
objects in the original left exact localization.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
private theorem exists_discrete_quotient_ulift {K : SSet.{u + 1}} [K.Quasicategory]
    {V P : ((SSet.uliftFunctor.{v, u + 1}).obj ((ihom K).obj spaces.{u})) _⦋0⦌}
    (g : Edge V P) :
    let D := (SSet.uliftFunctor.{v, u + 1}).obj ((ihom K).obj spaces.{u})
    let _ : D.Quasicategory := (quasicategory_ulift_iff _).2
      (functorSimplicialSet_quasicategory _ _)
    ∃ (T t : D _⦋0⦌) (χ : Edge P T) (τ : Edge t T)
      (q : HomotopyCategory.mk V ⟶ HomotopyCategory.mk t),
      IsFinal D t ∧ IsTruncatedObject 0 T ∧ homMk g ≫ homMk χ = q ≫ homMk τ ∧
      ∀ (M : D _⦋0⦌) (m : Edge M P) (q' : Edge M t),
        IsTruncatedMorphism (-1) m → homMk m ≫ homMk χ = homMk q' ≫ homMk τ →
        ∀ p : Edge V M, homMk p ≫ homMk m = homMk g → IsEffectiveEpimorphism p := by
  let A := (ihom K).obj spaces.{u}
  let D := (SSet.uliftFunctor.{v, u + 1}).obj A
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : D.Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let down := homotopyCategoryULiftDown.{v} A
  let up := homotopyCategoryULiftUp.{v} A
  obtain ⟨T, t, χ, τ, q, ht, hT, hq, hM⟩ := exists_discrete_quotient (edgeULiftDown g)
  refine ⟨ULift.up T, ULift.up t, edgeULiftUp χ, edgeULiftUp τ, up.map q,
    isFinal_uliftFunctor ht, (isTruncatedObject_uliftFunctor_iff T).2 hT, ?_, ?_⟩
  · have he : edgeULiftUp.{v} (edgeULiftDown g) = g := Edge.ext rfl
    simpa only [up, Functor.map_comp, homotopyCategoryULiftUp_map, he] using congrArg up.map hq
  · intro M m q' hm hcomm p hp
    have hm' : IsTruncatedMorphism (-1) (edgeULiftDown m) :=
      (IndAmbient.isTruncatedMorphism_liftEdge_iff.{u+1,v} _ _).1 hm
    have hcomm' := congrArg down.map hcomm
    simp only [down, Functor.map_comp] at hcomm'
    rw [homotopyCategoryULiftDown_map A m, homotopyCategoryULiftDown_map A (edgeULiftUp χ),
      homotopyCategoryULiftDown_map A q', homotopyCategoryULiftDown_map A (edgeULiftUp τ)] at hcomm'
    have hp' : IsEffectiveEpimorphism (edgeULiftDown p) := hM _ _ _ hm' hcomm' _
      (by simpa only [down, Functor.map_comp, homotopyCategoryULiftDown_map] using congrArg down.map hp)
    exact (IndAmbient.isEffectiveEpimorphism_liftEdge_iff.{u+1,v} _).2 hp'

/-- The connectivity ambient of an ∞-topos in any ambient universe, with the
same smallness bound for its presheaf values and small colimits. -/
theorem IsInfinityTopos.connectivityAmbient_anyUniverse {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) : ConnectivityAmbient X := by
  let := hX.quasicategory
  let J := (simplexCategoryNerve.{max (u + 1) v}).op
  let : FunctorToTypes.Small.{u} J := small_simplexCategoryNerve_op
  have hU := hX.hasSmallUniversalColimits_anyUniverse J
  have hFinite := hX.admitsFiniteColimits_op
  refine ⟨inferInstance, hU.1, exists_isFinal_of_admitsFiniteColimits_op hFinite,
    (LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram X).1 hFinite,
    exists_isInfinityColimit_of_admitsSmallColimits hX.admitsSmallColimits J, hU, ?_⟩
  intro a b f hf
  obtain ⟨C, _, L, R, hAdj, hR, hL, -⟩ := hX
  let : X.Quasicategory := hL.2.1
  let P := PresheafAmbient.presheaves.{u, v} C
  let : P.Quasicategory := hL.1
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj C.op
  let : C.op.Quasicategory := quasicategory_op
  let : K.Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  exact isEffectiveEpimorphism_of_injective_of_discreteQuotient hAdj hR hL
    ((presheaves_hasSmallUniversalColimits C J).1)
    (fun _ h p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
      (PresheafAmbient.admitsFiniteColimits_op_presheaves.{u, v} C) _ p) f hf
    (exists_discrete_quotient_ulift (K := K) (f.map R))

end HigherToposTheory
