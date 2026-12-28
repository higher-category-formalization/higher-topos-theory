module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceCoefficientSection
public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeCoefficients
public import HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections
import all HigherToposTheory.Chapter3.CartesianClassifierCoefficientComparison
import all HigherToposTheory.Chapter7.ToposShape.CoefficientRightFibrations

/-!
# Sections of the variable opposite slice coefficient

An entire marked coefficient section evaluates on the product of its test
diagram with the coefficient category. The ordinary universal overcategory
then supplies a right fibration on this product. Its evaluation takes values in
the unmarked total category so that the coefficient can vary along arbitrary
arrows.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLiftToProduct {C : SSet.{v}} (k : C _⦋0⦌) (a : (Δ[1] : SSet.{v}) ⟶ C) :
    let U := SSet.uliftFunctor.{v + 1, v}
    let μ := Functor.Monoidal.μIso U C C
    lift ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ U.map a) (SSet.const (ULift.up k)) ≫ μ.hom =
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ U.map (lift a (SSet.const k)) := by
  intro U μ
  have hμ₁ : μ.hom ≫ U.map (fst C C) = fst (U.obj C) (U.obj C) :=
    Functor.Monoidal.μ_fst U C C
  have hμ₂ : μ.hom ≫ U.map (snd C C) = snd (U.obj C) (U.obj C) :=
    Functor.Monoidal.μ_snd U C C
  have hν₁ : μ.inv ≫ fst (U.obj C) (U.obj C) = U.map (fst C C) := by
    rw [← hμ₁, Iso.inv_hom_id_assoc]
  have hν₂ : μ.inv ≫ snd (U.obj C) (U.obj C) = U.map (snd C C) := by
    rw [← hμ₂, Iso.inv_hom_id_assoc]
  apply (cancel_mono μ.inv).1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, hν₁, ← Functor.map_comp]
    rw [hμ₁, lift_fst]
  · simp only [Category.assoc, lift_snd, hν₂, ← Functor.map_comp]
    rw [hμ₂, lift_snd]
    rfl

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_liftedSliceProductEdge
    {C : SSet.{v}} {X S : SSet.{v + 1}} {p : X ⟶ S}
    (f : (SSet.uliftFunctor.{v + 1, v}).obj (C ⊗ C) ⟶ X)
    (hf : ∀ (k : C _⦋0⦌) (a : (Δ[1] : SSet.{v}) ⟶ C),
      IsCartesianEdge p ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{v + 1, v}).map (lift a (SSet.const k)) ≫ f)) :
    let U := SSet.uliftFunctor.{v + 1, v}
    let D := U.obj C
    let μ := Functor.Monoidal.μIso U C C
    ∀ (a : (Δ[1] : SSet.{v + 1}) ⟶ D ⊗ D),
      (∃ k : D _⦋0⦌, SSet.const k = a ≫ snd D D) →
      IsCartesianEdge p (a ≫ μ.hom ≫ f) := by
  intro U D μ a ha
  obtain ⟨k, hk⟩ := ha
  have hA : a = lift (a ≫ fst D D) (SSet.const k) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
    · rw [lift_snd, hk]
  obtain ⟨a₀, ha₀⟩ := fullyFaithfulSSetULift.map_surjective
    ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ a ≫ fst D D)
  have ha₁ : (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ U.map a₀ = a ≫ fst D D := by
    rw [ha₀, Iso.inv_hom_id_assoc]
  have hh : a = lift ((uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ U.map a₀)
      (SSet.const (ULift.up k.down)) := hA.trans (congrArg (fun g ↦ lift g (SSet.const k)) ha₁.symm)
  have hL : a ≫ μ.hom = (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ U.map (lift a₀ (SSet.const k.down)) :=
    (congrArg (· ≫ μ.hom) hh).trans (uliftLiftToProduct k.down a₀)
  change IsCartesianEdge p (a ≫ μ.hom ≫ f)
  rw [← Category.assoc, hL, Category.assoc]
  exact hf k.down a₀

set_option backward.isDefEq.respectTransparency false in
private def oppositeClassifierForgetIso {B : SSet.{v + 1}} (χ : B ⟶ catInfinity.{v}.op) :
    (cartesianClassifierPullback χ).left.obj ≅
      pullback ambientUniversalProjection.{v}.hom (χ ≫ catInfinity.oppositeIso.hom) :=
  ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{v}.hom
    (MarkedSSet.sharp.map (χ ≫ catInfinity.oppositeIso.hom))).map MarkedSSet.forget).isoPullback

private theorem oppositeClassifierForgetIso_hom_snd {B : SSet.{v + 1}}
    (χ : B ⟶ catInfinity.{v}.op) :
    (oppositeClassifierForgetIso χ).hom ≫
      pullback.snd ambientUniversalProjection.{v}.hom (χ ≫ catInfinity.oppositeIso.hom) =
      (cartesianClassifierPullback χ).hom.hom :=
  IsPullback.isoPullback_hom_snd _

set_option backward.isDefEq.respectTransparency false in
private theorem exists_actualSliceCoefficientMarkedSection
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    let B := sliceClassifierSpaces.{u}
    let χ := actualSliceOppositeBase ψ ≫ SSet.opFunctor.map LTop.{u}.ι
    Nonempty (Over.mk (𝟙 B) ⟶
      Over.mk (MarkedSSet.coefficientProjection B (cartesianClassifierPullback χ))) := by
  intro B χ
  let C := spaces.{u}
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let q := ambientUniversalProjection.{u + 1}.hom
  let Z := cartesianClassifierPullback χ
  have hχ : χ ≫ catInfinity.oppositeIso.hom = oppositeOfClassifier (ψ ≫ LTop.{u}.ι) := by
    simp only [χ, actualSliceOppositeBase, oppositeOfClassifier, Functor.map_comp, Category.assoc]
  let e : Z.left.obj ≅ pullback q (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)) :=
    oppositeClassifierForgetIso χ ≪≫ pullback.congrHom rfl hχ
  let Q := pullback.snd q (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))
  have hsnd : (pullback.congrHom (rfl : q = q) hχ).hom ≫ Q =
      pullback.snd q (χ ≫ catInfinity.oppositeIso.hom) := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, Category.comp_id]
  have hE : e.hom ≫ Q = Z.hom.hom := by
    dsimp only [e, Iso.trans_hom]
    rw [Category.assoc, hsnd, oppositeClassifierForgetIso_hom_snd]
  have hPull : IsPullback e.hom Z.hom.hom Q (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hE]⟩
  obtain ⟨f, hf, hc⟩ := exists_classifiedActualSliceCoefficient (ψ := ψ) hψ
  let μ := CategoryTheory.Functor.Monoidal.μIso U C C
  let P := MarkedSSet.diagramParameter ((MarkedSSet.sharpOver B).obj (Over.mk (𝟙 B)))
    (MarkedSSet.flat.obj B)
  have hMark := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1
    (cartesianClassifierPullback_rlp χ)).2
  have hForall (a : (Δ[1] : SSet.{u + 2}) ⟶ P.left.obj) (ha : a ∈ P.left.marked) :
      (a ≫ μ.hom ≫ f ≫ e.inv) ∈ Z.left.marked := by
    apply (hMark _).2
    apply isCartesianEdge_of_isPullback hPull
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact isCartesianEdge_liftedSliceProductEdge f hc a ((MarkedSSet.mem_flat_marked_iff _ _).1 ha.2)
  let g : P.left ⟶ Z.left := ⟨μ.hom ≫ f ≫ e.inv, hForall _⟩
  have hOver : g ≫ Z.hom = P.hom := by
    apply MarkedSSet.hom_ext
    change (μ.hom ≫ f ≫ e.inv) ≫ Z.hom.hom = fst B B ≫ 𝟙 B
    rw [Category.assoc, Category.assoc, ← hE, Iso.inv_hom_id_assoc, hf, Category.comp_id]
    exact Functor.Monoidal.μ_fst U C C
  exact ⟨MarkedSSet.coefficientOverHomEquiv B (Over.mk (𝟙 B)) Z (Over.homMk g hOver)⟩


private theorem RightFibrationZigzag.nonempty_section_iff_local.{w} {S : SSet.{w}}
    {P Q : Over S} (h : RightFibrationZigzag P Q) :
    Nonempty (Over.mk (𝟙 S) ⟶ P) ↔ Nonempty (Over.mk (𝟙 S) ⟶ Q) := by
  unfold RightFibrationZigzag at h
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel A B h =>
    obtain ⟨hA, hB, f, hf⟩ := h
    refine ⟨fun ⟨a⟩ ↦ ⟨a ≫ f⟩, ?_⟩
    rintro ⟨b⟩
    obtain ⟨R, a, r, t, _, _, _, _, hiff⟩ := exists_rightFibration_mappingPath_factorization f hA hB
    have hTriv : trivialKanFibrations t.left := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms]
      exact hiff.1 hf
    obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations hTriv
    refine ⟨Over.homMk (b.left ≫ s ≫ r.left) ?_⟩
    rw [Category.assoc, Category.assoc, Over.w r, ← Over.w t, ← Category.assoc s,
      hs, Category.id_comp, Over.w b]




/-- The actual bivariate pullback family of spaces supplies a section of the
full coefficient right fibration in the marked opposite-fibre chart. -/
theorem exists_actualSliceOppositeCoefficientSection
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι))) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
    Nonempty (Over.mk (𝟙 B) ⟶
      (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}))) := by
  intro B b K
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hZ := rightFibrationZigzag_actualSliceOppositeSpacesCoefficients ψ (𝟙 B)
  simp only [Category.id_comp] at hZ
  exact (RightFibrationZigzag.nonempty_section_iff_local hZ).1 (exists_actualSliceCoefficientMarkedSection hψ)

/-- A marked coefficient section evaluates to a single family over the original
test diagram, with the opposite space coefficient left as a parameter. -/
def actualSliceOppositeCoefficientFamily {T : SSet.{u + 2}}
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u}) :
    let b := d ≫ actualSliceOppositeBase ψ
    let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
    let Z := lTopMarkedFibration.{u}
    (Over.mk (𝟙 T) ⟶ (Over.pullback b).obj (Over.mk (MarkedSSet.coefficientProjection K Z))) →
      (MarkedSSet.diagramParameter ((MarkedSSet.sharpOver _).obj (Over.mk b))
        (MarkedSSet.flat.obj K) ⟶ Z) := by
  intro b K Z s
  let p := MarkedSSet.coefficientProjection K Z
  let j : Over.mk b ⟶ Over.mk p :=
    Over.homMk (s.left ≫ pullback.fst p b) (by
      change (s.left ≫ pullback.fst p b) ≫ p = b
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      have hs : s.left ≫ pullback.snd p b = 𝟙 T := Over.w s
      rw [hs]
      exact Category.id_comp b)
  exact (MarkedSSet.coefficientOverHomEquiv K (Over.mk b) Z).symm j

/-- The unmarked evaluation covers the base of the slice, independently of the
coefficient parameter. -/
theorem actualSliceOppositeCoefficientFamily_comp_proj {T : SSet.{u + 2}}
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u})
    (s : Over.mk (𝟙 T) ⟶ (Over.pullback (d ≫ actualSliceOppositeBase ψ)).obj
      (Over.mk (MarkedSSet.coefficientProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op) lTopMarkedFibration.{u}))) :
    (actualSliceOppositeCoefficientFamily d s).left.hom ≫
        lTopMarkedFibration.{u}.hom.hom =
      fst T ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op) ≫
        d ≫ actualSliceOppositeBase ψ :=
  congrArg MarkedSSet.Hom.hom (Over.w (actualSliceOppositeCoefficientFamily d s))

/-- The ordinary universal overcategory gives a right fibration over the
bivariate marked opposite coefficient evaluation. -/
theorem rightFibrations_actualSliceOppositeCoefficientSections {T : SSet.{u + 2}}
    {ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})}
    (d : T ⟶ sliceClassifierSpaces.{u})
    (s : Over.mk (𝟙 T) ⟶ (Over.pullback (d ≫ actualSliceOppositeBase ψ)).obj
      (Over.mk (MarkedSSet.coefficientProjection
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op) lTopMarkedFibration.{u}))) :
    rightFibrations (pullback.snd lTopOverInitialProj.{u} (actualSliceOppositeCoefficientFamily d s).left.hom) := by
  let : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
    (X := (LTop.{u} : SSet.{u + 2}))
  let : lTopMarkedFibration.{u}.left.obj.Quasicategory :=
    quasicategory_of_innerFibration lTopMarkedFibration.{u}.hom.hom
  apply rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  exact (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)

end

end HigherToposTheory.ToposShape
