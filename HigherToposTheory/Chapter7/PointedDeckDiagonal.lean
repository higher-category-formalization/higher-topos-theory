module

public import HigherToposTheory.Chapter5.ConstantDiagramUndercategories
public import HigherToposTheory.Chapter1.WeakContractibility
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LeftFibrationTransport
import HigherToposTheory.Chapter2.OrdinaryAnodyneProducts
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres

/-!
# Pointed mapping tests for HTT Warning 7.2.2.31

For a connected pointed Kan target, the constant-map diagonal is a weak
equivalence precisely when the pointed mapping space is weakly contractible
(Miller, *The Sullivan conjecture on maps from classifying spaces*, §9,
Lemma 9.1). The pointed mapping space is the strict fiber of evaluation.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem weaklyContractible_iff_of_kanClass_iso {A B : KanHomotopyCategory.{u}}
    (f : A ⟶ B) [IsIso f] :
    HigherToposTheory.IsWeaklyContractible A.obj ↔ HigherToposTheory.IsWeaklyContractible B.obj := by
  obtain ⟨g, he⟩ := Quot.exists_rep f
  change KanHomotopyCategory.classOf (X := A) (Y := B) g = f at he
  have hg : IsIso (KanHomotopyCategory.classOf (X := A) (Y := B) g) := by
    rw [he]
    infer_instance
  exact isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hg))

/-- A Kan fibration over a preconnected base is a geometric weak equivalence
exactly when the strict fiber over a chosen vertex is weakly contractible. -/
theorem geometricWeakEquivalence_iff_weaklyContractible_pointedFiber
    {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] [B.IsPreconnected] (b : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences p ↔
      HigherToposTheory.IsWeaklyContractible (pullback p (yonedaEquiv.symm b)) := by
  let t := yonedaEquiv.symm b
  have hleft := ((fibration_iff_isLeftFibration_and_isRightFibration p).1 inferInstance).1
  constructor
  · intro hp
    have hrlp := (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration p).2 hp
    have hf := (MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_hasPullback p t) hrlp
    change simplicialGeometricWeakEquivalences (stdSimplex.isTerminalObj₀.from (pullback p t))
    rw [show stdSimplex.isTerminalObj₀.from (pullback p t) = pullback.snd p t from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    apply simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    rwa [trivialKanFibrations_eq_rlp_monomorphisms]
  · intro hb
    let F := leftFibrationTransport p hleft
    let good (x : B _⦋0⦌) := HigherToposTheory.IsWeaklyContractible ((F.obj (.mk x)).obj)
    have along {x y : B _⦋0⦌} (e : Edge x y) : good x = good y := by
      let f := F.map (SSet.HomotopyCategory.homMk e)
      have : IsIso f :=
        (fibration_iff_isIso_leftFibrationTransport_map_homMk p hleft).1 inferInstance e
      exact propext (weaklyContractible_iff_of_kanClass_iso f)
    have allGood (x : B _⦋0⦌) : good x := by
      have he := congrArg (π₀.lift good (fun _ _ e ↦ along e))
        (Subsingleton.elim (π₀.mk b) (π₀.mk x))
      simp only [π₀.lift_mk] at he
      exact he.mp (show good b from hb)
    apply simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    apply trivialKanFibrations_of_isLeftFibration_of_contractibleFibers p hleft
    intro v
    have hgood := allGood (yonedaEquiv v)
    change HigherToposTheory.IsWeaklyContractible (pullback p (yonedaEquiv.symm (yonedaEquiv v))) at hgood
    rw [Equiv.symm_apply_apply] at hgood
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (pullback p v).KanComplex := kanComplex_pullback_of_leftFibrations p
      ((isLeftFibration_iff_leftFibrations p).1 hleft) v
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((LeanFormalizations.Quasicategories.isWeaklyContractible_iff_rlp_monomorphisms _).1
        ((isWeaklyContractible_iff_shared _).1 hgood))

/-- Miller's pointed mapping criterion for the Book's actual constant-map diagonal. -/
theorem constantDiagramMap_weak_iff_weaklyContractible_pointedMaps
    {W X : SSet.{u}} [X.KanComplex] [X.IsPreconnected] (w : W _⦋0⦌) (x : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (FunctorAccessibility.constantDiagramMap W X) ↔
      HigherToposTheory.IsWeaklyContractible (pullback (evalAtVertex w X) (yonedaEquiv.symm x)) := by
  rw [← geometricWeakEquivalence_iff_weaklyContractible_pointedFiber (evalAtVertex w X) x]
  let : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hi : simplicialGeometricWeakEquivalences
      (FunctorAccessibility.constantDiagramMap W X ≫ evalAtVertex w X) := by
    rw [FunctorAccessibility.constantDiagramMap_eval]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  exact ⟨fun h ↦ simplicialGeometricWeakEquivalences.of_precomp _ _ h hi,
    fun h ↦ simplicialGeometricWeakEquivalences.of_postcomp _ _ h hi⟩

namespace WielandProfiniteSite

/-- The cyclic tests for descent of the constant presheaf in HTT 7.2.2.31
can all be made at the same specified point of the original CW target. -/
theorem cyclicDiagonals_iff_weaklyContractible_pointedMaps
    (p : ℕ) (K : TopCat.{0}) [PathConnectedSpace K] (k : K) :
    (∀ d : ℕ, 0 < d → simplicialGeometricWeakEquivalences
      (FunctorAccessibility.constantDiagramMap (nerve (SingleObj (Multiplicative (ZMod (p ^ d)))))
        (TopCat.toSSet.obj K))) ↔
    (∀ d : ℕ, 0 < d → HigherToposTheory.IsWeaklyContractible
      (pullback (evalAtVertex (nerveVertex (SingleObj.star (Multiplicative (ZMod (p ^ d)))))
        (TopCat.toSSet.obj K)) (SSet.yonedaEquiv.symm (TopCat.toSSetObj₀Equiv.symm k)))) := by
  let := singularSet_kanComplex K
  apply forall_congr'
  intro d
  exact forall_congr' fun _ ↦ constantDiagramMap_weak_iff_weaklyContractible_pointedMaps _ _

end WielandProfiniteSite

end HigherToposTheory
