module

public import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence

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

private def overOpPullbackIso {S T : SSet.{u}} (t : T ⟶ S) :
    Over.pullback t ⋙ overOpFunctor T ≅
      overOpFunctor S ⋙ Over.pullback (SSet.opFunctor.map t) := by
  let O := SSet.opFunctor.{u}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  refine NatIso.ofComponents (fun P ↦ Over.isoMk (PreservesPullback.iso O P.hom t)
    (PreservesPullback.iso_hom_snd O P.hom t)) ?_
  intro P Q f
  let θ := fun R : Over S ↦ (PreservesPullback.iso O R.hom t).hom
  let a : pullback P.hom t ⟶ pullback Q.hom t := ((Over.pullback t).map f).left
  let b : pullback (O.map P.hom) (O.map t) ⟶ pullback (O.map Q.hom) (O.map t) :=
    ((Over.pullback (O.map t)).map ((overOpFunctor S).map f)).left
  have ha₁ : a ≫ pullback.fst Q.hom t = pullback.fst P.hom t ≫ f.left := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd Q.hom t = pullback.snd P.hom t := pullback.lift_snd _ _ _
  have hb₁ : b ≫ pullback.fst (O.map Q.hom) (O.map t) =
      pullback.fst (O.map P.hom) (O.map t) ≫ O.map f.left := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd (O.map Q.hom) (O.map t) =
      pullback.snd (O.map P.hom) (O.map t) := pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  change O.map a ≫ θ Q = θ P ≫ b
  apply pullback.hom_ext
  · simp only [θ, Category.assoc, hb₁, PreservesPullback.iso_hom_fst,
      PreservesPullback.iso_hom_fst_assoc, ← O.map_comp, ha₁]
  · simp only [θ, Category.assoc, hb₂, PreservesPullback.iso_hom_snd, ← O.map_comp, ha₂]

/-- Pulling back a printed covariant equivalence between left fibrations
along any simplicial base map gives a geometric weak equivalence on total
spaces. This uses the actual pullback map and commutation with reversal. -/
theorem simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences
    {S T : SSet.{u}} {P Q : Over S} (f : P ⟶ Q) (hp : leftFibrations P.hom)
    (hq : leftFibrations Q.hom) (hf : covariantHEquivalences S f) (t : T ⟶ S) :
    simplicialGeometricWeakEquivalences ((Over.pullback t).map f).left := by
  let F := overOpFunctor S
  have hp' : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hq' : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).1 hq
  have hf' := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences
    (F.map f) hp' hq' (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  have hv (v : (Δ[0] : SSet.{u}) ⟶ S.op) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map (F.map f)).left) := by
    apply isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences
    have he : ((Over.pullback v).map (F.map f)).left =
        vertexFiberMap (F.obj P).hom (F.obj Q).hom (F.map f).left (F.map f).w v := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
    rw [he]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse (hf' v)
  apply (simplicialGeometricWeakEquivalences_opFunctor_map_iff _).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (overOpPullbackIso t) (Over.forget _ ⋙ toKanHomotopyCategory)) f).2
    (kanIso_pullback_of_rightFibrations_of_vertexFibers (F.map f) hp' hq' hv (SSet.opFunctor.map t))

/-- A map in the slice whose underlying simplicial map is a trivial Kan
fibration is a printed covariant equivalence. -/
theorem covariantHEquivalences_of_rlp_monomorphisms {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hf : (monomorphisms SSet.{u}).rlp f.left) : covariantHEquivalences S f := by
  let i : (⊥_ SSet.{u}) ⟶ Q.left := initial.to _
  let sq : CommSq (initial.to P.left) i f.left (𝟙 Q.left) := ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := ((hf i inferInstance).sq_hasLift sq).exists_lift
  let r : Q ⟶ P := Over.homMk l.l (by rw [← f.w, ← Category.assoc, l.fac_right, Category.id_comp])
  have hr := covariantHEquivalences_of_isLeftAnodyne r
    ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_of_section hf l.l l.fac_right))
  have hrf : r ≫ f = 𝟙 Q := Over.OverMorphism.ext l.fac_right
  let G := simplicialRelativeLeftConeFunctor S
  rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hr ⊢
  change SimplicialMap.IsCategoricalEquivalence (G.map r) at hr
  change SimplicialMap.IsCategoricalEquivalence (G.map f)
  apply hr.of_precomp
  rw [← G.map_comp, hrf, G.map_id]
  exact SimplicialMap.IsCategoricalEquivalence.id _

/-- The printed covariant-equivalence condition for a map of left
fibrations is equivalent to a geometric weak equivalence on every actual
vertex fibre. -/
theorem covariantHEquivalences_iff_geometric_vertexFibres {S : SSet.{u}} {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) :
    covariantHEquivalences S f ↔ ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      simplicialGeometricWeakEquivalences ((Over.pullback v).map f).left := by
  refine ⟨simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences f hp hq, ?_⟩
  intro h
  have hv (v : (Δ[0] : SSet.{u}) ⟶ S) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map f).left) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (h v)
  obtain ⟨M, i, p, fac, _, hi, hp'⟩ := factors_leftFibration_comparison f hp hq hv
  have hi' := covariantHEquivalences_of_isLeftAnodyne i ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hi)
  have hpp := covariantHEquivalences_of_rlp_monomorphisms p hp'
  let G := simplicialRelativeLeftConeFunctor S
  rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hi' hpp ⊢
  change SimplicialMap.IsCategoricalEquivalence (G.map f)
  rw [← fac, G.map_comp]
  exact hi'.comp hpp

end

end HigherToposTheory
