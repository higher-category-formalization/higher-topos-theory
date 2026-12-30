module

public import HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import HigherToposTheory.Chapter7.RelativeBandFunctor.SphereCotensorIsomorphisms

/-! # Detecting circle markings on an effective cover

In the locality step of HTT 7.2.2.26, the relative circle apex itself
changes by pullback up to isomorphism. This detects all maps to a discrete
coefficient, before restricting to the geometric markings.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.GerbeCohomologyClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {f g : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌} (s : Edge f g)
    (hs : IsEffectiveEpimorphism (s.map (unbandedGerbesTarget X 1)))

private theorem injective_of_factorization {C : Type*} [Category* C]
    {W X Y Z T : C} {p : X ⟶ Y} (i : W ⟶ X) (j : Y ⟶ Z) [IsIso i] [IsIso j]
    (hp : Function.Injective fun k : Y ⟶ T ↦ p ≫ k) :
    Function.Injective fun k : Z ⟶ T ↦ (i ≫ p ≫ j) ≫ k := by
  intro a b h
  apply (cancel_epi j).1
  apply hp
  apply (cancel_epi i).1
  simpa only [Category.assoc] using h

include hs in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- The map of relative circle apexes over an effective cover is itself
an effective epimorphism. The two changes of cone are isomorphisms and
the remaining leg is the pullback of the given cover. -/
theorem isEffectiveEpimorphism_relativeCircleApexMap :
    IsEffectiveEpimorphism (s.map (relativeCircleApexMap hX)) := by
  let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let hS := isInfinityTopos_simplicialOvercategory hX S
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration
    (s.map (unbandedGerbesTarget X 1))
  obtain ⟨Q, hQ, hl, h₀, h₁⟩ := exists_sphereCotensorArrowCone hS 1 (gerbeEdgeSliceEdge s P)
  have hi := isIso_sphereCotensorApexEdge (isIso_gerbeEdgeSliceEdge hX s P) hQ h₀ h₁
  have hp := P.isEffectiveEpimorphism_edge hX.connectivityAmbient.hasUniversalColimitsOfShape
    hX.connectivityAmbient.exists_isInfinityColimit hs
    (limitConeApex (exists_relativeCircleLimitCone_in_slice hX g).choose)
  have h := relativeCircleApexFactorization hX s P hQ hl h₀ h₁
  apply (hX.connectivityAmbient.isEffectiveEpimorphism_iff_injective _).2
  intro T hT
  rw [h, ← Category.assoc]
  exact injective_of_factorization _ _ (hp.injective_homMk_comp hT)

include hs in
set_option backward.isDefEq.respectTransparency false in
/-- A map to a discrete object is determined by its restriction along
the actual nerve edge of the circle classifier. -/
theorem injective_relativeCircleMarkingClassifier
    {A : X _⦋0⦌} (hA : IsTruncatedObject 0 A) :
    Function.Injective (fun k : nerveEquiv ((relativeCircleMarkingClassifier hX).app (op ⦋0⦌) g) ⟶
      HomotopyCategory.mk A ↦ nerve.homEquiv (s.map (relativeCircleMarkingClassifier hX)) ≫ k) := by
  let χ := relativeCircleMarkingClassifier hX
  have he : (functorOfMapToNerve χ).map (homMk s) = nerve.homEquiv (s.map χ) :=
    SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  have h := relativeCircleMarkingClassifier_map_edge hX s
  rw [he] at h
  have hp := (isEffectiveEpimorphism_relativeCircleApexMap hX s hs).injective_homMk_comp hA
  rw [← h] at hp
  intro a b hab
  apply (cancel_epi (eqToHom (relativeCircleMarkingClassifier_obj hX g).symm)).1
  apply hp
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom (relativeCircleMarkingClassifier_obj hX f).symm ≫ ·) hab

end HigherToposTheory.RelativeBandFunctor
