module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter3.SharpRightAnodyne
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-!
# Restriction on the Cartesian edges of a relative cotensor

The relative cotensor keeps the base independent of the shape variable.
For a monomorphism of shapes, its restriction on Cartesian families is
itself a right fibration. In particular, prescribing the two endpoints
of an arrow family by pullback gives a right fibration.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (snd whiskerLeft_snd whiskerLeft_snd_assoc whiskerRight_snd whiskerRight_snd_assoc)
open LeanFormalizations.Quasicategories
open SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open MarkedSSet

private abbrev cotCore {E B : SSet.{u}} (p : E ⟶ B) (K : SSet.{u}) : SSet.{u} :=
  (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).toSSet

private abbrev cotCoreInclusion {E B : SSet.{u}} (p : E ⟶ B) (K : SSet.{u}) :
    cotCore p K ⟶ leftFibrationCotensor p K :=
  (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι

set_option backward.isDefEq.respectTransparency false in
private theorem hasLiftingProperty_relativeCoreRestriction {E B K L : SSet.{u}}
    {p : E ⟶ B} (hp : IsCartesianFibration p) (a : K ⟶ L) [Mono a]
    (r : cotCore p L ⟶ cotCore p K)
    (hr : r ≫ cotCoreInclusion p K = cotCoreInclusion p L ≫ leftFibrationCotensorMap p a)
    {S T : SSet.{u}} (i : S ⟶ T) (hi : rightAnodyneExtensions i) :
    HasLiftingProperty i r := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let base := g ≫ cotCoreInclusion p K ≫ leftFibrationCotensorProjection p K
  have markedDiagram {D J : SSet.{u}} (l : D ⟶ cotCore p J) :
      ∀ e : (Δ[1] : SSet.{u}) ⟶ D, ∀ k : J _⦋0⦌, IsCartesianEdge p
        (e ≫ l ≫ cotCoreInclusion p J ≫ cotensorFst p J ≫ evalAtVertex k E) := by
    intro e k
    have h := isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (e ≫ l)
    have h₁ := (isCartesianFibration_ihom_map hp J).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback ((ihom J).map p) (curry (snd J B)))
      ((e ≫ l) ≫ cotCoreInclusion p J)
    have h₂ := (isCartesianEdge_ihom_map_iff hp J _).1 (h₁.1 h) k
    simpa only [Category.assoc] using h₂
  let transpose {D J : SSet.{u}} (l : D ⟶ cotCore p J) :
      flat.obj J ⊗ sharp.obj D ⟶ natural p hp :=
    uncurryHom
      ((⟨l ≫ cotCoreInclusion p J ≫ cotensorFst p J,
        fun {e} _ k ↦ by
          change IsCartesianEdge p ((e ≫ (l ≫ cotCoreInclusion p J ≫ cotensorFst p J)) ≫
            evalAtVertex k E)
          simpa only [Category.assoc] using markedDiagram l e k⟩ :
        sharp.obj D ⟶ flatExp J (natural p hp)) ≫ (ihomFlatIso J _).inv)
  have transpose_hom {D J : SSet.{u}} (l : D ⟶ cotCore p J) :
      (transpose l).hom = uncurry (l ≫ cotCoreInclusion p J ≫ cotensorFst p J) := by
    change tensorHomUnderlying (uncurryHom _) = _
    rw [tensorHomUnderlying_uncurryHom]
    change uncurry ((_ ≫ ihomFlatInv J _) ≫ _) = _
    rw [Category.assoc, ihomFlatInv_ι, Category.comp_id]
  let P := Functor.PushoutObjObj.ofHasPushout
    (curriedTensor MarkedSSet.{u}) (flat.map a) (sharp.map i)
  have hP : markedAnodyne P.ι :=
    (markedAnodyne_pushoutProduct_iff P).1
      (markedAnodyne_pushoutProduct_comm.2
        (markedAnodyne_pushoutProduct (markedAnodyne_sharp_map_of_rightAnodyne hi)
          ((cofibrations_iff _).2 (show Mono a from inferInstance))))
  have hfg : (flat.map a ▷ sharp.obj S) ≫ transpose f =
      (flat.obj K ◁ sharp.map i) ≫ transpose g := by
    apply MarkedSSet.hom_ext
    change (a ▷ S) ≫ (transpose f).hom = (K ◁ i) ≫ (transpose g).hom
    rw [transpose_hom, transpose_hom, ← uncurry_pre_app, ← uncurry_natural_left]
    apply congrArg (MonoidalClosed.uncurry (A := K))
    change (f ≫ cotCoreInclusion p L ≫ cotensorFst p L) ≫ (pre a).app E =
      i ≫ g ≫ cotCoreInclusion p K ≫ cotensorFst p K
    rw [Category.assoc, Category.assoc, ← leftFibrationCotensorMap_fst,
      ← reassoc_of% hr, reassoc_of% sq.w]
  let upper := P.isPushout.desc (transpose f) (transpose g) hfg
  let lower : flat.obj L ⊗ sharp.obj T ⟶ sharp.obj B :=
    (sharpHomEquiv _ _).symm (snd L T ≫ base)
  have transpose_over {D J : SSet.{u}} (l : D ⟶ cotCore p J) :
      (transpose l).hom ≫ p = snd J D ≫ l ≫ cotCoreInclusion p J ≫
        leftFibrationCotensorProjection p J := by
    rw [transpose_hom, ← uncurry_natural_right, Category.assoc, Category.assoc,
      show cotensorFst p J ≫ (ihom J).map p =
        leftFibrationCotensorProjection p J ≫ curry (snd J B) from pullback.condition,
      ← Category.assoc, ← Category.assoc, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd]
    simp only [Category.assoc]
  have hu : CommSq upper P.ι (naturalHom p hp) lower := by
    constructor
    apply P.isPushout.hom_ext
    · rw [P.isPushout.inl_desc_assoc, P.inl_ι_assoc]
      apply MarkedSSet.hom_ext
      change (transpose f).hom ≫ p = (L ◁ i) ≫ snd L T ≫ base
      rw [transpose_over, whiskerLeft_snd_assoc]
      simp only [base]
      rw [← reassoc_of% sq.w, reassoc_of% hr, leftFibrationCotensorMap_projection]
    · rw [P.isPushout.inr_desc_assoc, P.inr_ι_assoc]
      apply MarkedSSet.hom_ext
      change (transpose g).hom ≫ p = (a ▷ T) ≫ snd L T ≫ base
      rw [transpose_over, whiskerRight_snd_assoc]
  obtain ⟨l⟩ := ((rlp_markedAnodyne_naturalHom hp _ hP).sq_hasLift hu).exists_lift
  let γ : L ⊗ T ⟶ E := l.l.hom
  have hl₀ : (L ◁ i) ≫ γ = (transpose f).hom := by
    have h := congrArg MarkedSSet.Hom.hom
      ((P.inl_ι_assoc l.l).symm.trans
        ((Category.assoc P.inl P.ι l.l).trans
          ((congrArg (P.inl ≫ ·) l.fac_left).trans (P.isPushout.inl_desc _ _ hfg))))
    exact h
  have hl₁ : (a ▷ T) ≫ γ = (transpose g).hom := by
    have h := congrArg MarkedSSet.Hom.hom
      ((P.inr_ι_assoc l.l).symm.trans
        ((Category.assoc P.inr P.ι l.l).trans
          ((congrArg (P.inr ≫ ·) l.fac_left).trans (P.isPushout.inr_desc _ _ hfg))))
    exact h
  have hl₂ : γ ≫ p = snd L T ≫ base :=
    congrArg MarkedSSet.Hom.hom l.fac_right
  let v : T ⟶ leftFibrationCotensor p L :=
    pullback.lift (curry γ) base (by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
        whiskerLeft_snd, hl₂])
  have v_fst : v ≫ cotensorFst p L = curry γ := pullback.lift_fst _ _ _
  have v_snd : v ≫ leftFibrationCotensorProjection p L = base := pullback.lift_snd _ _ _
  have hv : Subcomplex.range v ≤ cartesianEdgeSubcomplex (leftFibrationCotensorProjection p L) := by
    rintro n _ ⟨x, rfl⟩ e
    rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
    let edge := e ≫ SSet.yonedaEquiv.symm x
    change IsCartesianEdge (leftFibrationCotensorProjection p L) (edge ≫ v)
    apply ((isCartesianFibration_ihom_map hp L).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback ((ihom L).map p) (curry (snd L B))) _).2
    apply (isCartesianEdge_ihom_map_iff hp L _).2
    intro k
    change IsCartesianEdge p ((edge ≫ v) ≫ cotensorFst p L ≫ evalAtVertex k E)
    rw [Category.assoc, ← Category.assoc (v : T ⟶ _) (cotensorFst p L), v_fst]
    let t := curryHom l.l ≫ (ihomFlatIso L _).hom
    have ht : t.hom = curry γ := curryHom_hom_ι _
    have hk := (t.map_mem (show edge ∈ (sharp.obj T).marked from trivial)) k
    change (edge ≫ t.hom) ≫ evalAtVertex k E ∈ (natural p hp).marked at hk
    rw [ht] at hk
    exact hk
  let w := Subcomplex.lift v hv
  have hw : w ≫ cotCoreInclusion p L = v := Subcomplex.lift_ι _ _
  refine ⟨⟨⟨w, ?_, ?_⟩⟩⟩
  · apply (cancel_mono (cotCoreInclusion p L)).1
    rw [Category.assoc, hw]
    apply pullback.hom_ext
    · rw [Category.assoc, v_fst, ← curry_natural_left, hl₀, transpose_hom, curry_uncurry]
      simp only [Category.assoc]
    · rw [Category.assoc, v_snd]
      simp only [base]
      rw [← reassoc_of% sq.w, reassoc_of% hr, leftFibrationCotensorMap_projection]
      simp only [Category.assoc]
  · apply (cancel_mono (cotCoreInclusion p K)).1
    rw [Category.assoc, hr, ← Category.assoc, hw]
    apply pullback.hom_ext
    · rw [Category.assoc, leftFibrationCotensorMap_fst, ← Category.assoc, v_fst,
        curry_pre_app a, hl₁, transpose_hom, curry_uncurry]
      simp only [Category.assoc]
    · rw [Category.assoc, leftFibrationCotensorMap_projection, v_snd]
      rfl

/-- Restriction along a mono on the Cartesian families in a relative cotensor
has the right horn lifting property. The restriction is specified by its
literal underlying map of cotensors. -/
theorem rightFibrations_cartesianCotensorRestriction {E B K L : SSet.{u}}
    {p : E ⟶ B} (hp : IsCartesianFibration p) (a : K ⟶ L) [Mono a]
    (r : (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p L)).toSSet ⟶
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).toSSet)
    (hr : r ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι =
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p L)).ι ≫
        leftFibrationCotensorMap p a) : rightFibrations r := by
  rintro _ _ _ ⟨k, hk⟩
  exact hasLiftingProperty_relativeCoreRestriction hp a r hr _
    (fun _ _ q hq ↦ hq _ (rightHornInclusions.intro k hk))

end

end HigherToposTheory
