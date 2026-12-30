module

import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter2.CartesianBaseChangeEquivalence
import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import all HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalInverses

/-!
# Smallness of the total compact restriction
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private theorem categoricalEquivalences_of_covariant_leftFibrations
    {S : SSet.{v}} [S.Quasicategory] {P Q : Over S}
    (f : P ⟶ Q) (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hf : covariantHEquivalences S f) : categoricalEquivalences f.left := by
  let F := overOpFunctor S
  let g := F.map f
  have hp' : rightFibrations (F.obj P).hom := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hq' : rightFibrations (F.obj Q).hom := (leftFibrations_iff_op_rightFibrations _).1 hq
  have hpg : rightFibrations (g.left ≫ (F.obj Q).hom) := g.w.symm ▸ hp'
  let : S.op.Quasicategory := quasicategory_op
  have hCart := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hpg)
  have hCartQ := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hq')
  have hFiberKan := (isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _).1
    ((isRightFibration_iff_rightFibrations _).2 hp')
  have hFiberKanQ := (isRightFibration_iff_isCartesianFibration_and_kanComplex_fiber _).1
    ((isRightFibration_iff_rightFibrations _).2 hq')
  have hPoint := rightFibrationPointwiseEquivalence_of_contravariantHEquivalences g hp' hq'
    (contravariantHEquivalences_op_of_covariantHEquivalences f hf)
  apply (categoricalEquivalences_op_iff f.left).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers g.left (F.obj Q).hom
    hCart.1 hCartQ.1 (fun e _ ↦ hCartQ.2 (e ≫ g.left))
  intro s
  let t : (Δ[0] : SSet.{v}) ⟶ S.op := SSet.const s
  have hK := hFiberKan.2 s
  have hL := hFiberKanQ.2 s
  have hpb : IsPullback (pullback.fst (g.left ≫ (F.obj Q).hom) t)
      (pullback.snd (g.left ≫ (F.obj Q).hom) t) (F.obj P).hom t :=
    g.w ▸ IsPullback.of_hasPullback (g.left ≫ (F.obj Q).hom) t
  let e := hpb.isoPullback
  have hMap : baseChangeMap (r := g.left) (q := (F.obj Q).hom) rfl t =
      e.hom ≫ ((Over.pullback t).map g).left := by
    let lift : pullback (F.obj P).hom t ⟶ pullback (F.obj Q).hom t :=
      pullback.lift (pullback.fst _ _ ≫ g.left) (pullback.snd _ _) (by
        rw [Category.assoc, g.w, pullback.condition])
    change _ = e.hom ≫ lift
    apply pullback.hom_ext
    · rw [baseChangeMap_fst, Category.assoc]
      change _ = e.hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, hpb.isoPullback_hom_fst_assoc]
    · rw [baseChangeMap_snd, Category.assoc]
      change _ = e.hom ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
      rw [pullback.lift_snd, hpb.isoPullback_hom_snd]
  rw [hMap]
  apply (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom).comp
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  let : (pullback (F.obj Q).hom t).KanComplex := hL
  exact (categoricalEquivalences_iff_kanComplex_and_isIso _).2 ⟨hK,
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (hPoint t))⟩

private theorem essentiallySmall_leftFibrations_of_zigzag
    {S : SSet.{u+1}} [S.Quasicategory] {P Q : Over S}
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (h : LeftFibrationCovariantZigzag P Q) :
    IsEssentiallySmallQuasicategory.{u} P.left ↔ IsEssentiallySmallQuasicategory.{u} Q.left := by
  induction h with
  | rel P Q h =>
    obtain ⟨hp, hq, f, hf⟩ := h
    let : P.left.Quasicategory := leftFibrationTotal_quasicategory hp
    let : Q.left.Quasicategory := leftFibrationTotal_quasicategory hq
    have hcat := categoricalEquivalences_of_covariant_leftFibrations f hp hq hf
    obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f.left).1 hcat
    have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f.left, hgf, hfg⟩
    exact ⟨fun ⟨J, hJ, hqJ, j, hj⟩ ↦ ⟨J, hJ, hqJ, j ≫ f.left,
      categoricalEquivalences.comp_mem _ _ hj hcat⟩,
      fun ⟨J, hJ, hqJ, j, hj⟩ ↦ ⟨J, hJ, hqJ, j ≫ g,
        categoricalEquivalences.comp_mem _ _ hj hg⟩⟩
  | refl => rfl
  | symm _ _ _ ih => exact (ih hq hp).symm
  | trans P Q R hPQ hQR ihPQ ihQR =>
    have hleft (P Q : Over S) (h : LeftFibrationCovariantZigzag P Q) :
        leftFibrations P.hom ↔ leftFibrations Q.hom := by
      induction h with
      | rel P Q h => exact ⟨fun _ ↦ h.2.1, fun _ ↦ h.1⟩
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hQ := (hleft P Q hPQ).1 hp
    exact (ihPQ hp hQ).trans (ihQR hQ hq)

private theorem categoricalEquivalences_pullback_fst_leftFibration
    {X A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {p : X ⟶ A} (hp : leftFibrations p) {g : B ⟶ A}
    (hg : categoricalEquivalences g) : categoricalEquivalences (pullback.fst p g) := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : SSet.opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hf := (leftFibrations_iff_op_rightFibrations _).1 hp
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hf)).1
  have hg' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    ((categoricalEquivalences_op_iff g).2 hg)
  let pb := (IsPullback.of_hasPullback p g).map SSet.opFunctor
  apply (categoricalEquivalences_op_iff _).1
  rw [← pb.isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart hg').categoricalEquivalences

private theorem essentiallySmall_compactSlice
    {C E : SSet.{u+1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    {κ : Cardinal.{u}}
    (hSmall : IsEssentiallySmallQuasicategory.{u} (presentableCompactSubcategory C κ).toSSet) :
    IsEssentiallySmallQuasicategory.{u} (presentableCompactSlice p κ) := by
  let A := presentableCompactSubcategory C κ
  let : A.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let H := A.ι ≫ F
  let Q := pullback.snd pointedSpacesProjection H
  have hQ : leftFibrations Q :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hσ : leftFibrations (pullback.snd p A.ι) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  apply (essentiallySmall_leftFibrations_of_zigzag hσ hQ (classifiedPullback hF A.ι)).2
  obtain ⟨B, hSmallB, hB, g, hg⟩ := hSmall
  let : B.Quasicategory := hB
  let : FunctorToTypes.Small.{u} B := hSmallB
  let Z := pullback.snd pointedSpacesProjection (g ≫ H)
  have hZ : leftFibrations Z :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  let e : (Over.pullback g).obj (Over.mk Q) ≅ Over.mk Z :=
    ((Over.pullbackComp g H).app (Over.mk pointedSpacesProjection)).symm
  let T := pullback pointedSpacesProjection (g ≫ H)
  have hSmallT : FunctorToTypes.Small.{u} T := fun d ↦ by
    let := small_pointedSpacesPullback_degree (g ≫ H) d
    exact small_of_injective
      (((pullbackSymmetry pointedSpacesProjection (g ≫ H)).app d).toEquiv.injective)
  exact ⟨T, hSmallT, leftFibrationTotal_quasicategory hZ,
    e.inv.left ≫ pullback.fst Q g,
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_pullback_fst_leftFibration hQ hg)⟩

end
end HigherToposTheory.PresentableCorepresentability
