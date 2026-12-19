module

public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations

/-!
# Covariant equivalences into left fibrations

The printed covariant equivalence test uses the actual relative left cone.
An isomorphism of the base induces an isomorphism of these cones. This
allows the contravariant recognition theorem for right fibrations to test
covariant equivalences of left fibrations after reversing simplices.
Factoring a map to a left fibration transfers the geometric conclusion to
the original map, as used in
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem relativeLeftConeBaseChange_isPushout {X S T : SSet.{u}} (p : X ⟶ S) (e : S ≅ T) :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) (p ≫ e.hom)
      (simplicialRelativeLeftConeLeg p) (e.inv ≫ simplicialRelativeLeftConeBase p) := by
  apply (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) X) p).of_iso
    (Iso.refl X) (Iso.refl _) e (Iso.refl _)
  · simp
  · simp
  · simp
  · simp

@[reassoc]
private theorem relativeLeftConeBaseChange_hom {X S T : SSet.{u}} (p : X ⟶ S) (e : S ≅ T) :
    simplicialRelativeLeftConeBase p ≫ (relativeLeftConeBaseChange_isPushout p e).isoPushout.hom =
      e.hom ≫ simplicialRelativeLeftConeBase (p ≫ e.hom) := by
  change _ = e.hom ≫ pushout.inr (simplicialJoinInr (Δ[0] : SSet.{u}) X) (p ≫ e.hom)
  rw [← (relativeLeftConeBaseChange_isPushout p e).inr_isoPushout_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- Changing the base by an isomorphism gives a natural isomorphism of
relative left cones, preserving the relative cone leg. -/
def simplicialRelativeLeftConeFunctor_baseIso {S T : SSet.{u}} (e : S ≅ T) :
    simplicialRelativeLeftConeFunctor S ≅ Over.map e.hom ⋙ simplicialRelativeLeftConeFunctor T := by
  refine NatIso.ofComponents (fun P ↦ (relativeLeftConeBaseChange_isPushout P.hom e).isoPushout) ?_
  intro P Q f
  let U := relativeLeftConeBaseChange_isPushout P.hom e
  let V := relativeLeftConeBaseChange_isPushout Q.hom e
  change simplicialRelativeLeftConeMap f.left f.w ≫ V.isoPushout.hom =
    U.isoPushout.hom ≫ simplicialRelativeLeftConeMap f.left (by rw [← Category.assoc, f.w])
  apply (IsPushout.of_hasPushout (simplicialJoinInr (Δ[0] : SSet.{u}) P.left) P.hom).hom_ext
  · change simplicialRelativeLeftConeLeg P.hom ≫ simplicialRelativeLeftConeMap f.left f.w ≫
      V.isoPushout.hom = simplicialRelativeLeftConeLeg P.hom ≫ U.isoPushout.hom ≫ _
    rw [simplicialRelativeLeftConeLeg_map_assoc, V.inl_isoPushout_hom,
      U.inl_isoPushout_hom_assoc, simplicialRelativeLeftConeLeg_map]
  · change simplicialRelativeLeftConeBase P.hom ≫ simplicialRelativeLeftConeMap f.left f.w ≫
      V.isoPushout.hom = simplicialRelativeLeftConeBase P.hom ≫ U.isoPushout.hom ≫ _
    rw [simplicialRelativeLeftConeBase_map_assoc, relativeLeftConeBaseChange_hom,
      relativeLeftConeBaseChange_hom_assoc, simplicialRelativeLeftConeBase_map]

private def relativeLeftConeDoubleOpIso (S : SSet.{u}) :
    (overOpFunctor S ⋙ overOpFunctor S.op) ⋙ simplicialRelativeLeftConeFunctor S.op.op ≅
      simplicialRelativeLeftConeFunctor S := by
  let e := SSet.opFunctorCompOpFunctorIso
  let F := Over.post (X := S) (opFunctor ⋙ opFunctor)
  let G := simplicialRelativeLeftConeFunctor S
  let H := simplicialRelativeLeftConeFunctor S.op.op
  change F ⋙ H ≅ G
  exact Functor.isoWhiskerLeft F (simplicialRelativeLeftConeFunctor_baseIso (e.app S)) ≪≫
    (Functor.associator F (Over.map (e.hom.app S)) G).symm ≪≫
    Functor.isoWhiskerRight (Over.postCongr (X := S) e) G

/-- A covariant equivalence in the printed sense becomes a contravariant
equivalence under simplicial reversal. -/
theorem contravariantHEquivalences_op_of_covariantHEquivalences {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hf : covariantHEquivalences S f) :
    contravariantHEquivalences S.op ((overOpFunctor S).map f) := by
  let e := relativeLeftConeDoubleOpIso S
  let F := (overOpFunctor S ⋙ overOpFunctor S.op) ⋙ simplicialRelativeLeftConeFunctor S.op.op
  let G := simplicialRelativeLeftConeFunctor S
  rw [contravariantHEquivalences_iff, covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map]
  change SimplicialMap.IsCategoricalEquivalence (F.map f)
  rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hf
  change SimplicialMap.IsCategoricalEquivalence (G.map f) at hf
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso (e.hom.app Q)).of_postcomp
  rw [e.hom.naturality]
  exact (SimplicialMap.IsCategoricalEquivalence.of_isIso (e.hom.app P)).comp hf

private theorem geometric_of_covariant_between_leftFibrations {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences f.left := by
  let F := overOpFunctor S
  have hp' : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hq' : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).1 hq
  have eqs := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (F.map f) hp' hq' (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  obtain ⟨r, ⟨H, _⟩, ⟨K, _⟩⟩ :=
    ((rightFibrationPointwiseEquivalence_tfae (F.map f) hp' hq').out 1 2).1 eqs
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff f.left).1
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨r.left, ⟨H⟩, ⟨K⟩⟩

/-- A printed covariant equivalence into a left fibration is a geometric weak
equivalence on total spaces. Factor it by left horns and apply recognition to
the resulting comparison between left fibrations. -/
theorem simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration
    {S : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) :
    simplicialGeometricWeakEquivalences f.left := by
  let F := factorizationData leftAnodyneExtensions leftFibrations f.left
  let M := Over.mk (F.p ≫ Q.hom)
  let i : P ⟶ M := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Q.hom = P.hom
    rw [← Category.assoc, F.fac, f.w])
  let g : M ⟶ Q := Over.homMk F.p rfl
  have fac : i ≫ g = f := Over.OverMorphism.ext F.fac
  have hi := covariantHEquivalences_of_isLeftAnodyne i
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 F.hi)
  let G := simplicialRelativeLeftConeFunctor S
  have hg : covariantHEquivalences S g := by
    rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hi hf ⊢
    change SimplicialMap.IsCategoricalEquivalence (G.map i) at hi
    change SimplicialMap.IsCategoricalEquivalence (G.map f) at hf
    change SimplicialMap.IsCategoricalEquivalence (G.map g)
    apply hi.of_precomp
    rw [← G.map_comp, fac]
    exact hf
  have hm : leftFibrations M.hom := leftFibrations.comp_mem _ _ F.hp hq
  rw [← fac, Over.comp_left]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ F.hi))
    (geometric_of_covariant_between_leftFibrations g hm hq hg)

end

end HigherToposTheory
