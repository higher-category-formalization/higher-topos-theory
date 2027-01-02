module

public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.GeometricUniverseLift
import LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Colimit criteria for a classified left fibration

The three conditions of [HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237)
are invariant under replacing the canonical pointed-spaces pullback by a
left fibration equivalent to it over the cone. The classification input
of Definition 3.3.2.2 and Corollary 3.3.2.7 is recorded by covariant
equivalences between left fibrations. These
are exactly the maps which are geometric weak equivalences on vertex
fibres. A finite chain may use either direction for each comparison.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A finite chain of printed covariant equivalences, in either direction,
between left fibrations over one base. -/
@[expose] def LeftFibrationCovariantZigzag {S : SSet.{u}} (P Q : Over S) : Prop :=
  Relation.EqvGen (fun A B : Over S ↦ leftFibrations A.hom ∧ leftFibrations B.hom ∧
    ∃ f : A ⟶ B, covariantHEquivalences S f) P Q

/-- A map of left fibrations that is a geometric weak equivalence on each
vertex fibre is a comparison for the classification of either fibration. -/
theorem LeftFibrationCovariantZigzag.of_vertexFibres {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left) :
    LeftFibrationCovariantZigzag P Q :=
  Relation.EqvGen.rel _ _ ⟨hp, hq, f, (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).2 hf⟩

set_option backward.isDefEq.respectTransparency false in
/-- The successor-universe lift of a covariant zigzag of left fibrations
is a covariant zigzag of the actual lifted left fibrations. -/
theorem LeftFibrationCovariantZigzag.ulift {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag
      ((Over.post (SSet.uliftFunctor.{u + 1, u})).obj P)
      ((Over.post (SSet.uliftFunctor.{u + 1, u})).obj Q) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have hLift {X T : SSet.{u}} {p : X ⟶ T} (hp : leftFibrations p) :
      leftFibrations (L.map p) :=
    (leftFibrations_iff_op_rightFibrations _).2
      (rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp))
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.post L).map f)
      (hLift hp) (hLift hq) fun v ↦ ?_
    let e := uliftStdIso.{u, u + 1} ⦋0⦌
    let a : (Δ[0] : SSet.{u}) ⟶ S :=
      fullyFaithfulSSetULift.{u, u + 1}.preimage (e.hom ≫ v)
    have ha : L.map a = e.hom ≫ v := Functor.FullyFaithful.map_preimage _ _
    let : PreservesLimitsOfShape WalkingCospan L := by
      unfold L SSet.uliftFunctor
      infer_instance
    have square (R : Over S) :
        IsPullback (L.map (pullback.fst R.hom a))
          (L.map (pullback.snd R.hom a) ≫ e.hom) (L.map R.hom) v := by
      apply ((IsPullback.of_hasPullback R.hom a).map L).of_iso
        (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      · simp
      · simp
      · simp
      · simpa only [Iso.refl_hom, Category.comp_id] using ha
    let m := ((Over.pullback a).map f).left
    let n := ((Over.pullback v).map ((Over.post L).map f)).left
    have hmap : (square P).isoPullback.hom ≫ n = L.map m ≫ (square Q).isoPullback.hom := by
      apply pullback.hom_ext
      · change (square P).isoPullback.hom ≫ n ≫ pullback.fst (L.map Q.hom) v =
          (L.map m ≫ (square Q).isoPullback.hom) ≫ pullback.fst (L.map Q.hom) v
        have hn : n ≫ pullback.fst (L.map Q.hom) v =
            pullback.fst (L.map P.hom) v ≫ L.map f.left := pullback.lift_fst _ _ _
        rw [hn, IsPullback.isoPullback_hom_fst_assoc, Category.assoc, IsPullback.isoPullback_hom_fst]
        rw [← L.map_comp, ← L.map_comp]
        simp [m, Over.pullback_map_left]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    change simplicialGeometricWeakEquivalences n
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso (square P).isoPullback.hom,
      hmap, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso,
      simplicialGeometricWeakEquivalences_uliftFunctor_map_iff]
    exact (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).1 hf a

private theorem geometric_restriction_iff_of_covariantHEquivalences
    {S T : SSet.{u}} (i : T ⟶ S) {P Q : Over S} (f : P ⟶ Q)
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app P).left ↔
      simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app Q).left := by
  let ε := (Over.mapPullbackAdj i).counit
  let F := Over.pullback i
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hP : W f.left :=
    simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hq hf
  have hQ : W (F.map f).left :=
    simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences f hp hq hf i
  have h : (ε.app P).left ≫ f.left = (F.map f).left ≫ (ε.app Q).left :=
    (congrArg Over.Hom.left (ε.naturality f)).symm
  calc
    W (ε.app P).left ↔ W ((ε.app P).left ≫ f.left) := (W.postcomp_iff _ _ hP).symm
    _ ↔ W ((F.map f).left ≫ (ε.app Q).left) := by rw [h]
    _ ↔ W (ε.app Q).left := W.precomp_iff _ _ hQ

/-- Replacing a left fibration by an equivalent one over the same base
preserves the geometric condition on the map from any restriction. -/
theorem LeftFibrationCovariantZigzag.geometric_restriction_iff {S T : SSet.{u}}
    {P Q : Over S} (h : LeftFibrationCovariantZigzag P Q) (i : T ⟶ S) :
    simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app P).left ↔
      simplicialGeometricWeakEquivalences ((Over.mapPullbackAdj i).counit.app Q).left := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨hp, hq, f, hf⟩ := hfg
    exact geometric_restriction_iff_of_covariantHEquivalences i f hp hq hf
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A chain of covariant equivalences of left fibrations represents an
isomorphism of total spaces in the Kan homotopy category. -/
theorem LeftFibrationCovariantZigzag.nonempty_totalIso {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) :
    Nonempty (toKanHomotopyCategory.obj P.left ≅ toKanHomotopyCategory.obj Q.left) := by
  induction h with
  | rel _ _ hfg =>
    obtain ⟨_, hq, f, hf⟩ := hfg
    have : IsIso (toKanHomotopyCategory.map f.left) :=
      isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        (simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hq hf)
    exact ⟨asIso (toKanHomotopyCategory.map f.left)⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ih.map Iso.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁ ≪≫ e₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 3.3.4.5 for any left fibration classified by the given
small cone, with the comparison to its canonical pullback supplied by a
zigzag of covariant equivalences of left fibrations over the cone. -/
theorem classifiedLeftFibrationColimitConditions_tfae {K E : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ spaces.{u})
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    List.TFAE [
      IsColimitDiagram q,
      covariantHEquivalences (simplicialRightCone K)
        ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app (Over.mk p)),
      simplicialGeometricWeakEquivalences
        (pullback.fst p (simplicialRightConeDiagram.app K))] := by
  let i := simplicialRightConeDiagram.app K
  have h : simplicialGeometricWeakEquivalences (pullback.fst p i) ↔
      simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd pointedSpacesProjection q) i) :=
    classified.geometric_restriction_iff i
  tfae_have 1 ↔ 3 := (isColimitDiagram_iff_geometric_pointedBaseInclusion q).trans h.symm
  tfae_have 2 ↔ 3 := covariantHEquivalences_rightConeBaseInclusion_iff_geometric p hp
  tfae_finish

end HigherToposTheory
