module

import HigherToposTheory.Chapter3.LeftConeStrictificationModel
import all HigherToposTheory.Chapter6.ClassifierFiberEquivalences
import all HigherToposTheory.Chapter6.CartesianCylinderPullback
import all HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter3.UnmarkedCartesianEquivalence
import all HigherToposTheory.Chapter5.PresentableFibrationClassifiers
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter7.ToposShape.CanonicalFiberTransport
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.EtaleSliceFibration
import all HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter3.BicartesianDualClassification
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.ArrowClassPullbacks
import all HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter6.MonomorphismCriteria
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

section
/-!
# Classifier fibers for the fixed geometric morphism in HTT 6.3.5.25

The two classifications of the slice fibration must be compared over the
same base. We adapt the transport calculation of `EtaleSliceFunctor` to
arbitrary Cartesian fibrations so it also applies to the relative classifier.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.GeometricLeg

open HigherToposTheory.EtaleSliceFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk


/-! ### Section 2: General classifier fiber equivalences, naturality, and comparison -/

section ClassifierFiberData

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

/-- A chosen Cartesian equivalence witnessing that `χ` classifies `L.map p`. -/
private structure ClassifierWitness {E₀ S₀ : SSet.{u + 1}} (p : E₀ ⟶ S₀)
    (χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})) where
  hp : IsCartesianFibration p
  m : pullback ambientUniversalProjection.{u + 1}.hom (oppositeOfClassifier (χ ≫ LTop.{u}.ι)) ⟶
    L.{u}.obj E₀
  over : m ≫ L.{u}.map p =
    pullback.snd ambientUniversalProjection.{u + 1}.hom (oppositeOfClassifier (χ ≫ LTop.{u}.ι))
  cart : ∀ e, IsCartesianEdge
      (pullback.snd ambientUniversalProjection.{u + 1}.hom (oppositeOfClassifier (χ ≫ LTop.{u}.ι))) e →
    IsCartesianEdge (L.{u}.map p) (e ≫ m)
  equiv : SimplicialMap.IsCategoricalEquivalence m

private theorem exists_classifierWitness {E₀ S₀ : SSet.{u + 1}} {p : E₀ ⟶ S₀}
    (hp : IsCartesianFibration p) {χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})}
    (hClass : ClassifiesLargeCartesianFibration (L.{u}.map p)
      (oppositeOfClassifier (χ ≫ LTop.{u}.ι))) :
    Nonempty (ClassifierWitness p χ) := by
  have hSym := hClass.2.symm hClass.1
    (isCartesianFibration_ambientPullback (oppositeOfClassifier (χ ≫ LTop.{u}.ι)))
  obtain ⟨m, hmOver, hmCart, hmEq⟩ := hSym
  exact ⟨⟨hp, m, hmOver, hmCart, hmEq⟩⟩

section WithWitness

variable {E₀ S₀ : SSet.{u + 1}} {p : E₀ ⟶ S₀}
  {χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})}

private abbrev sPt (s : S₀ _⦋0⦌) : (Δ[0] : SSet.{u + 2}) ⟶ L.{u}.obj S₀ :=
  SSet.const (ULift.up s)

private abbrev pAmb (χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})) :
    L.{u}.obj S₀ ⟶ ambientOppositeCatInfinity.{u + 1} :=
  oppositeOfClassifier (χ ≫ LTop.{u}.ι)

private abbrev chiObj (χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})) (s : S₀ _⦋0⦌) :
    SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv ((χ ≫ LTop.{u}.ι).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up s)))

private theorem ambVertex_eq (χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})) (s : S₀ _⦋0⦌) :
    (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (sPt s ≫ pAmb χ))).unop = chiObj χ s := by
  have h1 : sPt s ≫ pAmb χ =
      (SSet.const (opObjEquiv.symm ((χ ≫ LTop.{u}.ι).app (op ⦋0⦌)
          (opObjEquiv.symm (ULift.up s)))) :
        (Δ[0] : SSet.{u + 2}) ⟶ (largeCatInfinity.{u}).op) ≫
        catInfinity.oppositeIso.{u + 1}.hom := by
    dsimp only [pAmb, oppositeOfClassifier, sPt]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (χ ≫ LTop.{u}.ι).app (op ⦋0⦌) (SSet.opObjEquiv (SSet.yonedaEquiv
        (SSet.const (ULift.up s) ≫ (opFunctorCompOpFunctorIso.app (L.{u}.obj S₀)).inv))) = _
    exact congrArg ((χ ≫ LTop.{u}.ι).app (op ⦋0⦌))
      (by rw [SSet.const_comp, SSet.yonedaEquiv_const]; rfl)
  rw [h1, SSet.const_comp, SSet.yonedaEquiv_const]
  exact congrArg Opposite.unop
    (catInfinity.oppositeIso_vertex ((χ ≫ LTop.{u}.ι).app (op ⦋0⦌) (opObjEquiv.symm (ULift.up s))))

private def wFiberToAmb (χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})) (s : S₀ _⦋0⦌) :
    pullback (pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ)) (sPt s) ≅
      pullback ambientUniversalProjection.{u + 1}.hom (sPt s ≫ pAmb χ) :=
  ((IsPullback.of_hasPullback (pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ))
      (sPt s)).paste_horiz
    (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom (pAmb χ))).isoPullback

private theorem hPbZ_gen (p : E₀ ⟶ S₀) (s : S₀ _⦋0⦌) :
    IsPullback (L.{u}.map (pullback.fst p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)))
      (L.{u}.map (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)) ≫
        (uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom)
      (L.{u}.map p) (sPt s) :=
  ((IsPullback.of_hasPullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)).map L.{u}).of_iso
    (Iso.refl _) (Iso.refl _) (uliftStdIso.{u + 1, u + 2} ⦋0⦌) (Iso.refl _)
    (by simp) (by simp) (by simp) (by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; apply ULift.ext; rfl)

private def zFiberIso (p : E₀ ⟶ S₀) (s : S₀ _⦋0⦌) :
    L.{u}.obj (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)) ≅
      pullback (L.{u}.map p) (sPt s) :=
  (hPbZ_gen p s).isoPullback

private def fibEquivL (w : ClassifierWitness p χ) (s : S₀ _⦋0⦌) :
    L.{u}.obj (chiObj χ s).1 ⟶
      L.{u}.obj (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)) :=
  eqToHom (by rw [← ambVertex_eq χ s]; rfl) ≫
    ambientUniversalFiberComparison.{u + 1} (sPt s ≫ pAmb χ) ≫
    (wFiberToAmb χ s).inv ≫ baseChangeMap w.over (sPt s) ≫ (zFiberIso p s).inv

/-- The canonical fiber equivalence `(chiObj χ s).1 ⟶ pullback p (const s)` induced by `w`. -/
private def fibEquiv (w : ClassifierWitness p χ) (s : S₀ _⦋0⦌) :
    (chiObj χ s).1 ⟶ pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀) :=
  fullyFaithfulSSetULift.{u + 1, u + 2}.preimage (fibEquivL w s)

private theorem map_fibEquiv (w : ClassifierWitness p χ) (s : S₀ _⦋0⦌) :
    L.{u}.map (fibEquiv w s) = fibEquivL w s :=
  fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage (fibEquivL w s)

private theorem categoricalEquivalences_fibEquiv (w : ClassifierWitness p χ) (s : S₀ _⦋0⦌) :
    categoricalEquivalences (fibEquiv w s) := by
  have hpL : IsCartesianFibration (L.{u}.map p) := isCartesianFibration_ulift w.hp
  have hW : IsCartesianFibration (pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ)) :=
    isCartesianFibration_ambientPullback (pAmb χ)
  have hmFib : categoricalEquivalences (baseChangeMap w.over (sPt s)) :=
    categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hW.categoricalFibrations_of_arbitrary_base hpL.categoricalFibrations_of_arbitrary_base
      w.over w.equiv.categoricalEquivalences (sPt s)
  have hL : categoricalEquivalences (fibEquivL w s) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_ambientUniversalFiberComparison.{u + 1} (sPt s ≫ pAmb χ))
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
          (categoricalEquivalences.comp_mem _ _ hmFib (categoricalEquivalences.of_isIso _))))
  let : InnerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) w.hp).innerFibration
  have : (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀))
  have : (chiObj χ s).1.Quasicategory := (chiObj χ s).2
  exact categoricalEquivalences_of_ulift_local (fibEquiv w s) (by rw [map_fibEquiv]; exact hL)

private theorem fiberCast_fst {A B : SSet.{v}} (r : A ⟶ B) (q q' : (Δ[0] : SSet.{v}) ⟶ B) (h : q = q') :
    eqToHom (congrArg (fun b ↦ pullback r b) h) ≫ pullback.fst r q' = pullback.fst r q := by
  subst q'; simp

-- Read the two faces in the total space before lifting the cylinder.
private theorem liftAssociatedCylinder (hp : IsCartesianFibration p)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ S₀)
    {g : pullback p (edgeEndpointPoint α 1) ⟶ pullback p (edgeEndpointPoint α 0)}
    (hg : (IntervalCorrespondence.ofEdge p α).IsAssociatedRight g)
    (αL : (Δ[1] : SSet.{u + 2}) ⟶ L.{u}.obj S₀)
    (hα : αL = (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.{u}.map α)
    (j : pullback (L.{u}.map p) (edgeEndpointPoint αL 1) ⟶ L.{u}.obj (pullback p (edgeEndpointPoint α 1)))
    (k : L.{u}.obj (pullback p (edgeEndpointPoint α 0)) ⟶ pullback (L.{u}.map p) (edgeEndpointPoint αL 0))
    (hj : j ≫ L.{u}.map (pullback.fst p _) = pullback.fst (L.{u}.map p) (edgeEndpointPoint αL 1))
    (hk : k ≫ pullback.fst (L.{u}.map p) _ = L.{u}.map (pullback.fst p (edgeEndpointPoint α 0))) :
    (IntervalCorrespondence.ofEdge (L.{u}.map p) αL).IsAssociatedRight (j ≫ L.{u}.map g ≫ k) := by
  obtain ⟨K, hK⟩ := hg
  let κ : pullback p (edgeEndpointPoint α 1) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback p α := K.hom
  let H := κ ≫ pullback.fst p α
  have hκ : κ ≫ pullback.snd p α = snd _ _ := K.over
  have hH : H ≫ p = snd _ _ ≫ α := by
    dsimp only [H]; rw [Category.assoc, pullback.condition, reassoc_of% hκ]
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ H = pullback.fst p _ := by
    dsimp only [H]; rw [← Category.assoc]
    exact (congrArg (· ≫ pullback.fst p α) K.atTarget).trans (endpointInclusion_fst p α 1)
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ H = g ≫ pullback.fst p _ := by
    dsimp only [H]; rw [← Category.assoc]
    exact (congrArg (· ≫ pullback.fst p α) K.atSource).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (endpointInclusion_fst p α 0)))
  let F := (j ▷ (Δ[1] : SSet.{u + 2})) ≫ uliftCylinder H
  have hF : F ≫ L.{u}.map p = snd _ _ ≫ αL := by
    dsimp only [F, L]
    rw [Category.assoc, uliftCylinder_comp H hH, whiskerRight_snd_assoc, ← hα]
  let G := pullback.lift F (snd _ _) hF
  have face (i : Fin 2) (a : pullback (L.{u}.map p) (edgeEndpointPoint αL 1) ⟶ pullback (L.{u}.map p) (edgeEndpointPoint αL i))
      (ha : j ≫ L.{u}.map (IntervalCorrespondence.intervalFace _ i ≫ H) = a ≫ pullback.fst _ _) :
      IntervalCorrespondence.intervalFace _ i ≫ G =
        a ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (L.{u}.map p) αL i).inv ≫
          pullback.fst (pullback.snd (L.{u}.map p) αL) _ := by
    have hn : IntervalCorrespondence.intervalFace _ i ≫ (j ▷ (Δ[1] : SSet.{u + 2})) =
        j ≫ IntervalCorrespondence.intervalFace _ i := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    apply pullback.hom_ext
    · dsimp only [G, F]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hn, Category.assoc,
        intervalFace_uliftCylinder, Category.assoc, endpointInclusion_fst]
      exact ha
    · dsimp only [G]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
        pullback.condition, ← Category.assoc, ← Category.assoc, SSet.comp_const]
      exact lift_snd _ _
  refine ⟨⟨G, pullback.lift_snd _ _ _, face 0 (j ≫ L.{u}.map g ≫ k) ?_, ?_⟩, fun x ↦ ?_⟩
  · rw [h₀, L.map_comp, Category.assoc, Category.assoc, hk]
  · have h := face 1 (𝟙 _) (by rw [h₁, hj, Category.id_comp])
    rw [Category.id_comp] at h
    exact h
  · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback (L.{u}.map p) αL)
    change IsCartesianEdge (L.{u}.map p) ((IntervalCorrespondence.intervalEdge x ≫ G) ≫ pullback.fst _ _)
    have hn : IntervalCorrespondence.intervalEdge x ≫ (j ▷ (Δ[1] : SSet.{u + 2})) =
        IntervalCorrespondence.intervalEdge (j.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
    dsimp only [G, F]
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hn, intervalEdge_uliftCylinder]
    apply isCartesianEdge_uliftFunctor_map
    dsimp only [H]; rw [← Category.assoc]
    exact (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p α) _).1 (hK _)

/-- Lift an `IsAssociatedRight` witness along `SSet.uliftFunctor`. -/
private theorem isAssociatedRight_ulift_gen {E₀ S₀ : SSet.{u + 1}} {p : E₀ ⟶ S₀}
    (hp : IsCartesianFibration p) {s₀ s₁ : S₀ _⦋0⦌} (α : (Δ[1] : SSet.{u + 1}) ⟶ S₀)
    (hα0 : edgeVertex α 0 = s₀) (hα1 : edgeVertex α 1 = s₁)
    {g : pullback p (edgeEndpointPoint α 1) ⟶ pullback p (edgeEndpointPoint α 0)}
    (hg : (IntervalCorrespondence.ofEdge p α).IsAssociatedRight g) :
    let αL : (Δ[1] : SSet.{u + 2}) ⟶ L.{u}.obj S₀ :=
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.{u}.map α
    have hePt0 : edgeEndpointPoint αL 0 = sPt s₀ := by
      change SSet.const (edgeVertex αL 0) = SSet.const (ULift.up s₀)
      rw [edgeVertex_ulift_zero, hα0]
    have hePt1 : edgeEndpointPoint αL 1 = sPt s₁ := by
      change SSet.const (edgeVertex αL 1) = SSet.const (ULift.up s₁)
      rw [edgeVertex_ulift_one, hα1]
    (IntervalCorrespondence.ofEdge (L.{u}.map p) αL).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback (L.{u}.map p) q) hePt1) ≫ (zFiberIso p s₁).inv ≫
        L.{u}.map (eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα1.symm)) ≫ g ≫
          eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα0))) ≫
        (zFiberIso p s₀).hom ≫ eqToHom (congrArg (fun q ↦ pullback (L.{u}.map p) q) hePt0.symm)) := by
  intro αL hePt0 hePt1
  let pZ := L.{u}.map p
  let j1 : pullback pZ (edgeEndpointPoint αL 1) ≅ L.{u}.obj (pullback p (edgeEndpointPoint α 1)) :=
    eqToIso (congrArg (fun q ↦ pullback pZ q) hePt1) ≪≫ (zFiberIso p s₁).symm ≪≫
      L.{u}.mapIso (eqToIso (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα1.symm)))
  let j0 : L.{u}.obj (pullback p (edgeEndpointPoint α 0)) ≅ pullback pZ (edgeEndpointPoint αL 0) :=
    L.{u}.mapIso (eqToIso (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα0))) ≪≫
      zFiberIso p s₀ ≪≫ eqToIso (congrArg (fun q ↦ pullback pZ q) hePt0.symm)
  have hj : j1.hom ≫ L.{u}.map (pullback.fst p (edgeEndpointPoint α 1)) =
      pullback.fst pZ (edgeEndpointPoint αL 1) := by
    dsimp only [j1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom]
    rw [Category.assoc, Category.assoc, ← L.map_comp, fiberCast_fst p _ _ (congrArg SSet.const hα1.symm)]
    have hz : (zFiberIso p s₁).hom ≫ pullback.fst pZ (sPt s₁) =
        L.{u}.map (pullback.fst p (SSet.const s₁)) := (hPbZ_gen p s₁).isoPullback_hom_fst
    rw [← hz, Iso.inv_hom_id_assoc]
    exact fiberCast_fst pZ _ _ hePt1
  have hk : j0.hom ≫ pullback.fst pZ (edgeEndpointPoint αL 0) =
      L.{u}.map (pullback.fst p (edgeEndpointPoint α 0)) := by
    dsimp only [j0, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    rw [Category.assoc, Category.assoc, fiberCast_fst pZ _ _ hePt0.symm]
    have hz : (zFiberIso p s₀).hom ≫ pullback.fst pZ (sPt s₀) =
        L.{u}.map (pullback.fst p (SSet.const s₀)) := (hPbZ_gen p s₀).isoPullback_hom_fst
    rw [hz, ← L.map_comp, fiberCast_fst p _ _ (congrArg SSet.const hα0)]
  have h := liftAssociatedCylinder hp α hg αL rfl j1.hom j0.hom hj hk
  simpa only [j1, j0, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom,
    L.map_comp, Category.assoc] using h

private theorem classifierEdgeMap {s₀ s₁ : S₀ _⦋0⦌}
    (αL : (Δ[1] : SSet.{u + 2}) ⟶ L.{u}.obj S₀) :
    let eAmb := αL ≫ pAmb χ
    let e_χ : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opEdgeMap αL ≫ χ ≫ LTop.{u}.ι
    ∀ (hSrc : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
          (SSet.yonedaEquiv e_χ))).1 = (chiObj χ s₁).1)
      (hTgt : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
          (SSet.yonedaEquiv e_χ))).1 = (chiObj χ s₀).1)
      (hA1 : L.{u}.obj (chiObj χ s₁).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget eAmb))).obj)
      (hA0 : L.{u}.obj (chiObj χ s₀).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource eAmb))).obj),
    eqToHom hA1 ≫ L.{u}.map (ambientOppositeEdgeFunctor eAmb) ≫ eqToHom hA0.symm =
      L.{u}.map (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ) ≫
        eqToHom hTgt) := by
  intro eAmb e_χ hSrc hTgt hA1 hA0
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have heAmb_eq : eAmb = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ))) ≫
      catInfinity.oppositeIso.{u + 1}.hom := by
    have h1 : catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ)) = e_χ := by
      change ((catInfinity.edgeEquiv _ _).symm (catInfinity.edgeEquiv _ _ _)).val = e_χ
      rw [Equiv.symm_apply_apply]
      exact Equiv.symm_apply_apply SSet.yonedaEquiv e_χ
    rw [h1]
    rw [← Category.assoc]
    exact oppositeOfClassifier_edge (χ ≫ LTop.{u}.ι) αL
  obtain ⟨hSrcAmb, hTgtAmb, hAmbFun⟩ :=
    ambientOppositeEdgeFunctor_eq_of_catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ))
  have hLMapEqToHom : ∀ {Y₁ Y₂ : SSet.{u + 1}} (h : Y₁ = Y₂),
      L.map (eqToHom h) = eqToHom (congrArg L.obj h) := by rintro _ _ rfl; simp
  have hFunEq : eqToHom hA1 ≫ L.map (ambientOppositeEdgeFunctor eAmb) ≫ eqToHom hA0.symm =
      L.map (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ) ≫
        eqToHom hTgt) := by
    have key : ∀ {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
        (he : e₁ = e₂)
        (h1 : L.obj (chiObj χ s₁).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget e₁))).obj)
        (h0 : L.obj (chiObj χ s₀).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource e₁))).obj)
        (h1' : L.obj (chiObj χ s₁).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget e₂))).obj)
        (h0' : L.obj (chiObj χ s₀).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource e₂))).obj),
        eqToHom h1 ≫ L.map (ambientOppositeEdgeFunctor e₁) ≫ eqToHom h0.symm =
          eqToHom h1' ≫ L.map (ambientOppositeEdgeFunctor e₂) ≫ eqToHom h0'.symm := by
      rintro _ _ rfl _ _ _ _; rfl
    have h1' : L.obj (chiObj χ s₁).1 = (ambientMarkedValue (op (ambientOppositeEdgeTarget
        ((stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ))) ≫
          catInfinity.oppositeIso.{u + 1}.hom)))).obj := by rw [← heAmb_eq]; exact hA1
    have h0' : L.obj (chiObj χ s₀).1 = (ambientMarkedValue (op (ambientOppositeEdgeSource
        ((stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ))) ≫
          catInfinity.oppositeIso.{u + 1}.hom)))).obj := by rw [← heAmb_eq]; exact hA0
    rw [key heAmb_eq hA1 hA0 h1' h0']
    have hMap : eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ L.obj C.1) hTgtAmb.symm) ≫
        L.map (ambientOppositeEdgeFunctor _) ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ L.obj C.1) hSrcAmb) =
        L.map (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ)) := by
      rw [← hLMapEqToHom (congrArg Subtype.val hTgtAmb.symm),
        ← hLMapEqToHom (congrArg Subtype.val hSrcAmb), ← L.map_comp, ← L.map_comp, hAmbFun]
    simp only [L.map_comp]
    rw [hLMapEqToHom hSrc.symm, hLMapEqToHom hTgt, ← hMap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact hFunEq

-- Write the marked-map square on the specified fibers, eliminating the
-- endpoint casts before applying the transport theorem.
private theorem associatedSquare {A B S : SSet.{u + 2}} {a : A ⟶ S} {b : B ⟶ S}
    (ha : IsCartesianFibration a) (hb : IsCartesianFibration b)
    {m : A ⟶ B} (hm : m ≫ b = a)
    (hc : ∀ e, IsCartesianEdge a e → IsCartesianEdge b (e ≫ m))
    (he : SimplicialMap.IsCategoricalEquivalence m)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) {x y : (Δ[0] : SSet.{u + 2}) ⟶ S}
    (hx : edgeEndpointPoint e 0 = x) (hy : edgeEndpointPoint e 1 = y)
    (f : pullback a y ⟶ pullback a x) (g : pullback b y ⟶ pullback b x)
    (hf : (IntervalCorrespondence.ofEdge a e).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback a q) hy) ≫ f ≫
        eqToHom (congrArg (fun q ↦ pullback a q) hx.symm)))
    (hg : (IntervalCorrespondence.ofEdge b e).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback b q) hy) ≫ g ≫
        eqToHom (congrArg (fun q ↦ pullback b q) hx.symm))) :
    AreHomotopic (f ≫ baseChangeMap hm x) (baseChangeMap hm y ≫ g) := by
  subst x y
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg
  let M := (MarkedSSet.naturalOverHomEquiv ha hb).symm ⟨Over.homMk m hm, hc⟩
  have hcat := categoricalEquivalences_baseChangeMap_of_categoricalFibrations
    ha.categoricalFibrations_of_arbitrary_base hb.categoricalFibrations_of_arbitrary_base
    hm he.categoricalEquivalences (edgeEndpointPoint e 1)
  exact areHomotopic_markedMap_associatedRight M (MarkedSSet.rlp_markedAnodyne_naturalHom ha)
    ha hb (fun _ h ↦ h) e (baseChangeMap hm _) (baseChangeMap hm _) hcat
    (baseChangeMap_fst hm _) (baseChangeMap_fst hm _) hf hg

private def toClassifierFiber (χ : (L.{u}.obj S₀).op ⟶ (LTop.{u} : SSet.{u + 2})) (s : S₀ _⦋0⦌) :
    L.{u}.obj (chiObj χ s).1 ⟶
      pullback (pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ)) (sPt s) :=
  eqToHom (by rw [← ambVertex_eq χ s]; rfl) ≫
    ambientUniversalFiberComparison.{u + 1} (sPt s ≫ pAmb χ) ≫ (wFiberToAmb χ s).inv

private theorem classifierEndpoint (s : S₀ _⦋0⦌)
    {q : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hq : q = sPt s ≫ pAmb χ)
    (hA : L.{u}.obj (chiObj χ s).1 = (ambientMarkedValue (coherentNerveVertexEquiv
      ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv q))).obj) :
    eqToHom hA ≫ ambientUniversalFiberComparison.{u + 1} q =
      toClassifierFiber χ s ≫ (wFiberToAmb χ s).hom ≫
        eqToHom (congrArg (fun r ↦ pullback ambientUniversalProjection.{u + 1}.hom r) hq.symm) := by
  subst q
  simp only [toClassifierFiber, eqToHom_refl, Category.comp_id, Category.assoc, Iso.inv_hom_id]

private theorem classifierTransport {s₀ s₁ : S₀ _⦋0⦌}
    (αL : (Δ[1] : SSet.{u + 2}) ⟶ L.{u}.obj S₀)
    (hePt0 : edgeEndpointPoint αL 0 = sPt s₀) (hePt1 : edgeEndpointPoint αL 1 = sPt s₁) :
    let a := pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ)
    let e_χ : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opEdgeMap αL ≫ χ ≫ LTop.{u}.ι
    ∀ (hSrc : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
          (SSet.yonedaEquiv e_χ))).1 = (chiObj χ s₁).1)
      (hTgt : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
          (SSet.yonedaEquiv e_χ))).1 = (chiObj χ s₀).1),
      ∃ gW : pullback a (sPt s₁) ⟶ pullback a (sPt s₀),
        (IntervalCorrespondence.ofEdge a αL).IsAssociatedRight
          (eqToHom (congrArg (fun q ↦ pullback a q) hePt1) ≫ gW ≫
            eqToHom (congrArg (fun q ↦ pullback a q) hePt0.symm)) ∧
        AreHomotopic (toClassifierFiber χ s₁ ≫ gW)
          (L.{u}.map (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ) ≫
            eqToHom hTgt) ≫ toClassifierFiber χ s₀) := by
  intro a e_χ hSrc hTgt
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let qAmb := ambientUniversalProjection.{u + 1}.hom
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{u + 1}
  let eAmb := αL ≫ pAmb χ
  have heAmbPt0 : edgeEndpointPoint eAmb 0 = sPt s₀ ≫ pAmb χ := by
    change SSet.const (edgeVertex eAmb 0) = _
    rw [edgeVertex_zero_eq, ← hom_stdSimplex_zero_eq_const]
    dsimp only [eAmb]; rw [← Category.assoc]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ αL = edgeEndpointPoint αL 0 := by
      rw [hom_stdSimplex_zero_eq_const (stdSimplex.δ (1 : Fin 2) ≫ αL), ← edgeVertex_zero_eq]
    rw [h0, hePt0]
  have heAmbPt1 : edgeEndpointPoint eAmb 1 = sPt s₁ ≫ pAmb χ := by
    change SSet.const (edgeVertex eAmb 1) = _
    rw [edgeVertex_one_eq, ← hom_stdSimplex_zero_eq_const]
    dsimp only [eAmb]; rw [← Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ αL = edgeEndpointPoint αL 1 := by
      rw [hom_stdSimplex_zero_eq_const (stdSimplex.δ (0 : Fin 2) ≫ αL), ← edgeVertex_one_eq]
    rw [h1, hePt1]
  have : InnerFibration (pullback.snd qAmb (edgeEndpointPoint eAmb 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb).innerFibration
  have : InnerFibration (pullback.snd qAmb (edgeEndpointPoint eAmb 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb _) hqAmb).innerFibration
  have : (pullback qAmb (edgeEndpointPoint eAmb 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  have : (pullback qAmb (edgeEndpointPoint eAmb 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd qAmb _)
  have hqAmbE : IsCartesianFibration (pullback.snd qAmb eAmb) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb eAmb) hqAmb
  obtain ⟨gAmb, hgAmb⟩ := (IntervalCorrespondence.ofEdge qAmb eAmb).exists_isAssociatedRight hqAmbE
  have hAmbCan := ToposShape.ambientUniversalEdgePullback_areHomotopic_canonical.{u + 1} eAmb gAmb hgAmb
  let gW : pullback a (sPt s₁) ⟶ pullback a (sPt s₀) :=
    (wFiberToAmb χ s₁).hom ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt1.symm) ≫ gAmb ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ (wFiberToAmb χ s₀).inv
  refine ⟨gW, ?_, ?_⟩
  · dsimp only [gW]
    simp only [Category.assoc]
    exact isAssociatedRight_pullback_edge (IsPullback.of_hasPullback qAmb (pAmb χ)) hqAmb αL
      hePt0 hePt1 heAmbPt0 heAmbPt1 hgAmb
  let A1 := (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv (edgeEndpointPoint eAmb 1)))).obj
  let A0 := (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv (edgeEndpointPoint eAmb 0)))).obj
  have hA1 : L.obj (chiObj χ s₁).1 = A1 := by
    dsimp only [A1]; rw [heAmbPt1, ← ambVertex_eq χ s₁]; rfl
  have hA0 : L.obj (chiObj χ s₀).1 = A0 := by
    dsimp only [A0]; rw [heAmbPt0, ← ambVertex_eq χ s₀]; rfl
  have hFunEq := classifierEdgeMap (χ := χ) (s₀ := s₀) (s₁ := s₁) αL hSrc hTgt hA1 hA0
  rw [← hFunEq]
  have h := (hAmbCan.comp_left (eqToHom hA1)).comp_right
    (eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ (wFiberToAmb χ s₀).inv)
  have h1 := classifierEndpoint (χ := χ) s₁ heAmbPt1 hA1
  have h0 := classifierEndpoint (χ := χ) s₀ heAmbPt0 hA0
  rw [← Category.assoc (eqToHom hA1), h1] at h
  have h0' : ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb 0) ≫
      eqToHom (congrArg (fun q ↦ pullback qAmb q) heAmbPt0) ≫ (wFiberToAmb χ s₀).inv =
      eqToHom hA0.symm ≫ toClassifierFiber χ s₀ := by
    rw [← cancel_epi (eqToHom hA0), ← Category.assoc, h0]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.hom_inv_id,
      Category.comp_id]
  simp only [Category.assoc] at h
  rw [h0'] at h
  simpa only [gW, Category.assoc] using h

/-- Edge naturality for `fibEquiv w`: along any edge `α : Δ[1] ⟶ S₀`, the functor classified by
`opEdgeMap αL ≫ χ` intertwines `fibEquiv w` with any associated right functor `g`. -/
private theorem fibEquiv_naturality (w : ClassifierWitness p χ)
    {s₀ s₁ : S₀ _⦋0⦌} (α : (Δ[1] : SSet.{u + 1}) ⟶ S₀)
    (hα0 : edgeVertex α 0 = s₀) (hα1 : edgeVertex α 1 = s₁)
    {g : pullback p (edgeEndpointPoint α 1) ⟶ pullback p (edgeEndpointPoint α 0)}
    (hg : (IntervalCorrespondence.ofEdge p α).IsAssociatedRight g) :
    let αL : (Δ[1] : SSet.{u + 2}) ⟶ L.{u}.obj S₀ :=
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.{u}.map α
    let e_χ : (Δ[1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} := opEdgeMap αL ≫ χ ≫ LTop.{u}.ι
    ∀ (hSrc : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
          (SSet.yonedaEquiv e_χ))).1 = (chiObj χ s₁).1)
      (hTgt : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
          (SSet.yonedaEquiv e_χ))).1 = (chiObj χ s₀).1),
      AreHomotopic
        (eqToHom hSrc.symm ≫ catInfinityOneSimplexFunctor (SSet.yonedaEquiv e_χ) ≫
          eqToHom hTgt ≫ fibEquiv w s₀)
        (fibEquiv w s₁ ≫ eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα1.symm)) ≫ g ≫
          eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα0))) := by
  intro αL e_χ hSrc hTgt
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have hpL : IsCartesianFibration (L.map p) := isCartesianFibration_ulift w.hp
  let qAmb := ambientUniversalProjection.{u + 1}.hom
  have hW_cart : IsCartesianFibration (pullback.snd qAmb (pAmb χ)) :=
    isCartesianFibration_ambientPullback (pAmb χ)
  let : InnerFibration (pullback.snd p (SSet.const s₀ : (Δ[0] : SSet.{u + 1}) ⟶ S₀)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) w.hp).innerFibration
  have : (pullback p (SSet.const s₀ : (Δ[0] : SSet.{u + 1}) ⟶ S₀)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (SSet.const s₀ : (Δ[0] : SSet.{u + 1}) ⟶ S₀))
  apply areHomotopic_of_uliftFunctor_map
  have hePt0 : edgeEndpointPoint αL 0 = sPt s₀ := by
    change SSet.const (edgeVertex αL 0) = SSet.const (ULift.up s₀)
    rw [edgeVertex_ulift_zero, hα0]
  have hePt1 : edgeEndpointPoint αL 1 = sPt s₁ := by
    change SSet.const (edgeVertex αL 1) = SSet.const (ULift.up s₁)
    rw [edgeVertex_ulift_one, hα1]
  obtain ⟨gW, hgW, hEdge⟩ := classifierTransport (χ := χ) αL hePt0 hePt1 hSrc hTgt
  let gZ : pullback (L.map p) (sPt s₁) ⟶ pullback (L.map p) (sPt s₀) :=
    (zFiberIso p s₁).inv ≫
      L.map (eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα1.symm)) ≫ g ≫
        eqToHom (congrArg (fun q ↦ pullback p q) (congrArg SSet.const hα0))) ≫ (zFiberIso p s₀).hom
  have hm_comm : AreHomotopic (gW ≫ baseChangeMap w.over (sPt s₀))
      (baseChangeMap w.over (sPt s₁) ≫ gZ) := by
    apply associatedSquare hW_cart hpL w.over w.cart w.equiv αL hePt0 hePt1 gW gZ
    · exact hgW
    · dsimp only [gZ]
      simp only [Category.assoc]
      exact isAssociatedRight_ulift_gen w.hp α hα0 hα1 hg
  rw [L.map_comp, L.map_comp, L.map_comp, map_fibEquiv, L.map_comp (fibEquiv w s₁), map_fibEquiv]
  have h₁ := hEdge.comp_right (baseChangeMap w.over (sPt s₀) ≫ (zFiberIso p s₀).inv)
  have h₂ := (hm_comm.comp_left (toClassifierFiber χ s₁)).comp_right (zFiberIso p s₀).inv
  simp only [Category.assoc] at h₁ h₂
  have h := h₁.symm.trans h₂
  simp only [gZ, toClassifierFiber, fibEquivL, Functor.map_comp, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at h ⊢
  exact h

private theorem fiberCylinder {A B S : SSet.{v}} {pW : A ⟶ S} {q : B ⟶ S}
    (hpW : IsCartesianFibration pW) {m : A ⟶ B} {r : B ⟶ A}
    (hm : m ≫ q = pW) (hr : r ≫ pW = q) (s : (Δ[0] : SSet.{v}) ⟶ S)
    (H : A ⊗ coherentIso.{v} ⟶ A) (hHOver : H ≫ pW = fst _ _ ≫ pW)
    (hH₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = m ≫ r)
    (hH₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = 𝟙 A) :
    AreHomotopic (baseChangeMap hm s ≫ baseChangeMap hr s) (𝟙 _) := by
  let Wf := pullback pW s
  let : InnerFibration (pullback.snd pW s) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback pW s) hpW).innerFibration
  have : Wf.Quasicategory := quasicategory_of_innerFibration (pullback.snd pW s)
  let Hf : Wf ⊗ coherentIso.{v} ⟶ Wf :=
    pullback.lift ((pullback.fst pW s ▷ coherentIso.{v}) ≫ H)
      (fst Wf coherentIso.{v} ≫ pullback.snd pW s)
      (by
        rw [Category.assoc, hHOver, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hHf₀ : lift (𝟙 Wf) (SSet.const coherentIso.x₀) ≫ Hf =
      baseChangeMap hm s ≫ baseChangeMap hr s := by
    apply pullback.hom_ext
    · dsimp only [Hf]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hSwap : lift (𝟙 Wf) (SSet.const coherentIso.x₀) ≫
          (pullback.fst pW s ▷ coherentIso.{v}) =
          pullback.fst pW s ≫ lift (𝟙 _) (SSet.const coherentIso.x₀) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hSwap, Category.assoc, hH₀]
      change pullback.fst pW s ≫ m ≫ r = _
      rw [Category.assoc, baseChangeMap_fst, baseChangeMap_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hHf₁ : lift (𝟙 Wf) (SSet.const coherentIso.x₁) ≫ Hf = 𝟙 Wf := by
    apply pullback.hom_ext
    · dsimp only [Hf]
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
      have hSwap : lift (𝟙 Wf) (SSet.const coherentIso.x₁) ≫
          (pullback.fst pW s ▷ coherentIso.{v}) =
          pullback.fst pW s ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [hSwap, Category.assoc, hH₁]
      change pullback.fst pW s ≫ 𝟙 _ = _
      simp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : coherentIso.{v}.KanComplex := coherentIso_kanComplex
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
      coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2 ⟨Hf, hHf₀, hHf₁⟩

/-- Comparing two classification witnesses `w₁, w₂` for the same `(p, χ)` yields a Cartesian
autoequivalence `α : E₀ ⟶ E₀` over `S₀` intertwining `fibEquiv w₁` and `fibEquiv w₂`. -/
private theorem fibEquiv_comparison [E₀.Quasicategory] (w₁ w₂ : ClassifierWitness p χ) :
    ∃ (α : E₀ ⟶ E₀) (hα : α ≫ p = p),
      (∀ e : (Δ[1] : SSet.{u + 1}) ⟶ E₀, IsCartesianEdge p e → IsCartesianEdge p (e ≫ α)) ∧
      SimplicialMap.IsCategoricalEquivalence α ∧
      ∀ s : S₀ _⦋0⦌,
        AreHomotopic (fibEquiv w₁ s ≫ baseChangeMap hα (SSet.const s)) (fibEquiv w₂ s) := by
  have hpL : IsCartesianFibration (L.{u}.map p) := isCartesianFibration_ulift w₁.hp
  have hW_cart : IsCartesianFibration (pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ)) :=
    isCartesianFibration_ambientPullback (pAmb χ)
  have hC₁ := ((cartesianFibrationEquivalence_tfae hW_cart hpL w₁.m w₁.over w₁.cart).out 1 3).1 w₁.equiv
  obtain ⟨r₁, hL₁, hR₁⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hW_cart hpL hC₁
  have hr₁_over : r₁.left.hom ≫ pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ) = L.{u}.map p :=
    congrArg MarkedSSet.Hom.hom (Over.w r₁)
  have hr₁_cart : ∀ e, IsCartesianEdge (L.{u}.map p) e →
      IsCartesianEdge (pullback.snd ambientUniversalProjection.{u + 1}.hom (pAmb χ)) (e ≫ r₁.left.hom) :=
    (MarkedSSet.naturalOverHomEquiv hpL hW_cart r₁).property
  have hr₁_eq : SimplicialMap.IsCategoricalEquivalence r₁.left.hom := by
    have hrC := (MarkedSSet.isCartesianEquivalence_iff_exists_strongInverse hpL hW_cart r₁).2 ⟨_, hR₁, hL₁⟩
    refine ((cartesianFibrationEquivalence_tfae hpL hW_cart r₁.left.hom hr₁_over hr₁_cart).out 1 3).2 ?_
    convert hrC
    exact (MarkedSSet.naturalOverHomEquiv hpL hW_cart).symm_apply_apply r₁
  let αL : L.{u}.obj E₀ ⟶ L.{u}.obj E₀ := r₁.left.hom ≫ w₂.m
  let α : E₀ ⟶ E₀ := fullyFaithfulSSetULift.{u + 1, u + 2}.preimage αL
  have hαL : L.{u}.map α = αL := fullyFaithfulSSetULift.{u + 1, u + 2}.map_preimage αL
  have hα : α ≫ p = p := by
    apply fullyFaithfulSSetULift.{u + 1, u + 2}.map_injective
    change L.{u}.map (α ≫ p) = L.{u}.map p
    rw [L.{u}.map_comp, hαL]
    dsimp only [αL]
    rw [Category.assoc, w₂.over, hr₁_over]
  have hαCart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ E₀, IsCartesianEdge p e → IsCartesianEdge p (e ≫ α) := by
    intro e he
    have heL := isCartesianEdge_uliftFunctor_map he
    have h1 := w₂.cart _ (hr₁_cart _ heL)
    rw [Category.assoc, show r₁.left.hom ≫ w₂.m = L.{u}.map α from hαL.symm, Category.assoc, ← L.{u}.map_comp] at h1
    exact isCartesianEdge_of_uliftFunctor_map h1
  have hαEq : SimplicialMap.IsCategoricalEquivalence α := by
    have hCatL : categoricalEquivalences (L.{u}.map α) := by
      rw [hαL]
      exact categoricalEquivalences.comp_mem _ _ hr₁_eq.categoricalEquivalences w₂.equiv.categoricalEquivalences
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences α).2
      (categoricalEquivalences_of_ulift_local α hCatL)
  refine ⟨α, hα, hαCart, hαEq, fun s ↦ ?_⟩
  let : InnerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) w₁.hp).innerFibration
  have : (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀))
  apply areHomotopic_of_uliftFunctor_map
  rw [L.{u}.map_comp, map_fibEquiv, map_fibEquiv]
  obtain ⟨H, hHOver, hH₀, hH₁⟩ := MarkedSSet.exists_coherentCylinder_of_stronglyHomotopic hL₁
  have : (L.{u}.obj (pullback p (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ S₀))).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have hHomId := fiberCylinder hW_cart w₁.over hr₁_over (sPt s) H hHOver hH₀ hH₁
  -- Transport `L.map (baseChangeMap hα (const s))` through `zFiberIso p s`:
  have hZBase : (zFiberIso p s).inv ≫ L.{u}.map (baseChangeMap hα (SSet.const s)) =
      baseChangeMap hr₁_over (sPt s) ≫ baseChangeMap w₂.over (sPt s) ≫ (zFiberIso p s).inv := by
    apply (cancel_mono (zFiberIso p s).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · have hZ : (zFiberIso p s).hom ≫ pullback.fst (L.{u}.map p) (sPt s) =
          L.{u}.map (pullback.fst p (SSet.const s)) := (hPbZ_gen p s).isoPullback_hom_fst
      rw [Category.assoc, Category.assoc, hZ, ← L.{u}.map_comp, baseChangeMap_fst,
        L.{u}.map_comp, hαL, ← hZ, Category.assoc, Iso.inv_hom_id_assoc]
      erw [Category.assoc, baseChangeMap_fst, baseChangeMap_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  dsimp only [fibEquivL]
  simp only [Category.assoc]
  rw [hZBase]
  have hStep := (hHomId.comp_right (baseChangeMap w₂.over (sPt s) ≫ (zFiberIso p s).inv)).comp_left
    (eqToHom (show L.{u}.obj (chiObj χ s).1 = _ by rw [← ambVertex_eq χ s]; rfl) ≫
      ambientUniversalFiberComparison.{u + 1} (sPt s ≫ pAmb χ) ≫ (wFiberToAmb χ s).inv)
  simpa only [Category.assoc, Category.id_comp] using hStep

end WithWitness
end ClassifierFiberData

end
end HigherToposTheory.GeometricLeg

end

section
/-!
# Helpers for the fixed geometric morphism in HTT Lemma 6.3.5.25

These comparisons in `ho LTop` and the identity transport along a constant edge
are used to identify the slice leg over a terminal object with the given morphism.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.GeometricLeg

open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk


/-! ### Section 3: Helper lemmas in `ho LTop` and the fixed slice cone on `etaleSliceFunctor` -/

section LTopHelpers

private abbrev lTopBaseIso {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    Y ⟶ (catInfinity.vertexEquiv (lTopVertex (LTopStrict.of hY)).val).1 :=
  eqToHom (congrArg Subtype.val (vertexEquiv_lTopVertex (LTopStrict.of hY)).symm)

private theorem lTop_homMk_eq_of_areHomotopic {x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (a b : Edge x y)
    (h : AreHomotopic (catInfinity.edgeFunctor (a.map LTop.{u}.ι))
      (catInfinity.edgeFunctor (b.map LTop.{u}.ι))) :
    homMk a = homMk b := by
  let c := Edge.id y
  have he : homMk (a.map LTop.{u}.ι) ≫ homMk (c.map LTop.{u}.ι) = homMk (b.map LTop.{u}.ι) := by
    have hid : homMk (c.map LTop.{u}.ι) = 𝟙 _ := by
      rw [← mapHomotopyCategory_map_homMk, HomotopyCategory.homMk_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [hid, Category.comp_id]
    exact (LeftExactInfinityCategories.homMk_eq_iff_areHomotopic_edgeFunctor _ _).2 h
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he
  have hs := mem_LTop_two_of_faces s.simplex (s.d₂ ▸ a.edge.property)
    (s.d₀ ▸ c.edge.property) (s.d₁ ▸ b.edge.property)
  have t : Edge.CompStruct a c b :=
    ⟨⟨s.simplex, hs⟩, Subtype.ext s.d₂, Subtype.ext s.d₀, Subtype.ext s.d₁⟩
  simpa only [c, HomotopyCategory.homMk_id, Category.comp_id] using
    HomotopyCategory.homMk_comp_homMk t

/-- Construct an isomorphism in `ho LTop` from a categorical equivalence between the underlying
∞-topoi of two `LTop` vertices, recording its underlying `catInfinity.edgeFunctor`. -/
private theorem exists_lTopIso_of_categoricalEquivalences
    {x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (F : (catInfinity.vertexEquiv x.val).1 ⟶ (catInfinity.vertexEquiv y.val).1)
    (hF : categoricalEquivalences F) :
    ∃ (e : Edge x y), IsIso (homMk e) ∧ catInfinity.edgeFunctor (e.map LTop.{u}.ι) = F := by
  let A := lTopStrictOfVertex x
  let B := lTopStrictOfVertex y
  have hi : IsInverseImageFunctor F :=
    ((isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage A.property B.property F).1
      (isEtaleLeftGeometricMorphism_of_categoricalEquivalences A.property B.property hF)).1
  let e₀ := lTopEdge (X := A) (Y := B) hi
  let e : Edge x y := e₀.ofEq (lTopVertex_lTopStrictOfVertex x) (lTopVertex_lTopStrictOfVertex y)
  have he : catInfinity.edgeFunctor (e.map LTop.{u}.ι) = F := by
    have hm : e.map LTop.{u}.ι = (e₀.map LTop.{u}.ι).ofEq
        (congrArg Subtype.val (lTopVertex_lTopStrictOfVertex x))
        (congrArg Subtype.val (lTopVertex_lTopStrictOfVertex y)) := Edge.ext rfl
    erw [hm, catInfinity.edgeFunctor_ofEq, edgeFunctorLTop (A := A) (B := B) hi]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc,
      eqToHom_trans, Category.comp_id]
  have hiso : IsIso (homMk e) := by
    rw [EtaleSliceFunctor.isIso_homMk_LTop_iff, catInfinity.isIso_homMk_iff_categoricalEquivalences, he]
    exact hF
  exact ⟨e, hiso, he⟩

/-- In `ho LTop`, `homMk a ≫ homMk b ≫ homMk c = homMk d` whenever the corresponding composite of
`catInfinity.edgeFunctor` is homotopic to `catInfinity.edgeFunctor (d.map LTop.ι)`. -/
private theorem lTop_triple_eq_of_areHomotopic {w x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (a : Edge w x) (b : Edge x y) (c : Edge y z) (d : Edge w z)
    (h : AreHomotopic
      (catInfinity.edgeFunctor (a.map LTop.{u}.ι) ≫
        catInfinity.edgeFunctor (b.map LTop.{u}.ι) ≫
        catInfinity.edgeFunctor (c.map LTop.{u}.ι))
      (catInfinity.edgeFunctor (d.map LTop.{u}.ι))) :
    homMk a ≫ homMk b ≫ homMk c = homMk d := by
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let : (catInfinity.vertexEquiv z.val).1.Quasicategory := (catInfinity.vertexEquiv z.val).2
  obtain ⟨bc, hbc⟩ := exists_edge_of_homotopyCategory_hom (homMk b ≫ homMk c)
  obtain ⟨abc, habc⟩ := exists_edge_of_homotopyCategory_hom (homMk a ≫ homMk bc)
  have hbcL : homMk (b.map LTop.{u}.ι) ≫ homMk (c.map LTop.{u}.ι) = homMk (bc.map LTop.{u}.ι) := by
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk,
      ← mapHomotopyCategory_map_homMk, ← Functor.map_comp, hbc]
  have habcL : homMk (a.map LTop.{u}.ι) ≫ homMk (bc.map LTop.{u}.ι) = homMk (abc.map LTop.{u}.ι) := by
    rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk,
      ← mapHomotopyCategory_map_homMk, ← Functor.map_comp, habc]
  have hbcFun : AreHomotopic (catInfinity.edgeFunctor (bc.map LTop.{u}.ι))
      (catInfinity.edgeFunctor (b.map LTop.{u}.ι) ≫ catInfinity.edgeFunctor (c.map LTop.{u}.ι)) :=
    (catInfinity.homMk_comp_eq_iff_areHomotopic (b.map LTop.{u}.ι) (c.map LTop.{u}.ι)
      (bc.map LTop.{u}.ι)).1 hbcL
  have habcFun : AreHomotopic (catInfinity.edgeFunctor (abc.map LTop.{u}.ι))
      (catInfinity.edgeFunctor (a.map LTop.{u}.ι) ≫ catInfinity.edgeFunctor (bc.map LTop.{u}.ι)) :=
    (catInfinity.homMk_comp_eq_iff_areHomotopic (a.map LTop.{u}.ι) (bc.map LTop.{u}.ι)
      (abc.map LTop.{u}.ι)).1 habcL
  have hTot : AreHomotopic (catInfinity.edgeFunctor (abc.map LTop.{u}.ι))
      (catInfinity.edgeFunctor (d.map LTop.{u}.ι)) :=
    (habcFun.trans (hbcFun.comp_left _)).trans h
  rw [← hbc, ← habc]
  exact lTop_homMk_eq_of_areHomotopic abc d hTot

/-- Source evaluation on the strict fiber `fixedTargetArrowFiber (const U)`. -/
private abbrev fiberSourceProj {X : SSet.{u + 1}} (U : X _⦋0⦌) :
    fixedTargetArrowFiber (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶ X :=
  pullback.fst (targetEval X) (SSet.const U) ≫ arrowEndpoint X 0

private theorem categoricalEquivalences_fiberSourceProj_of_isFinal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {T : X _⦋0⦌} (ht : IsFinal X T) :
    categoricalEquivalences (fiberSourceProj T) := by
  have := hX.quasicategory_ambient
  have h1 : overcategoryToFixedTargetArrowFiber (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
      fiberSourceProj T = simplicialOvercategoryProjection (SSet.const T) :=
    overcategoryToFixedTargetArrowFiber_source (SSet.const T)
  have hProj : categoricalEquivalences (simplicialOvercategoryProjection
      (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rw [SSet.rlp_monomorphisms]; exact
        (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection T).1 ht)
  have hComp : categoricalEquivalences
      (overcategoryToFixedTargetArrowFiber (SSet.const T : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalences_targetEvalFiber_comparison hX T
  exact categoricalEquivalences.of_precomp _ _ hComp (h1.symm ▸ hProj)

/-- For a constant edge `SSet.const T : Δ[1] ⟶ S`, the identity on `pullback p (const T)` is
an associated right functor of `IntervalCorrespondence.ofEdge p (const T)`. -/
private theorem isAssociatedRight_const_edge {E S : SSet.{u + 1}} {p : E ⟶ S}
    (hp : IsCartesianFibration p) (T : S _⦋0⦌) :
    let e : (Δ[1] : SSet.{u + 1}) ⟶ S := SSet.const T
    have h0 : edgeEndpointPoint e 0 = SSet.const T := by
      simp [e, edgeEndpointPoint_zero, SSet.comp_const]
    have h1 : edgeEndpointPoint e 1 = SSet.const T := by
      simp [e, edgeEndpointPoint_one, SSet.comp_const]
    (IntervalCorrespondence.ofEdge p e).IsAssociatedRight
      (eqToHom (congrArg (fun q ↦ pullback p q) (h1.trans h0.symm))) := by
  intro e h0 h1
  let : InnerFibration p := hp.innerFibration
  let A := pullback p (edgeEndpointPoint e 1)
  let cyl : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ pullback p e :=
    pullback.lift (fst A Δ[1] ≫ pullback.fst p (edgeEndpointPoint e 1)) (snd A Δ[1])
      (by
        rw [Category.assoc, pullback.condition]
        rw [congrArg (pullback.snd p (edgeEndpointPoint e 1) ≫ ·) h1]
        simp only [e, SSet.comp_const])
  have hOver : cyl ≫ pullback.snd p e = snd A Δ[1] := pullback.lift_snd _ _ _
  have hSrc : IntervalCorrespondence.intervalFace A 0 ≫ cyl =
      eqToHom (congrArg (fun q ↦ pullback p q) (h1.trans h0.symm)) ≫
        (IntervalCorrespondence.ofEdge p e).sourceInclusion := by
    apply pullback.hom_ext
    · dsimp only [cyl, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion]
      have hInv := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e 0)
      rw [Iso.inv_hom_id_assoc] at hInv
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show IntervalCorrespondence.intervalFace A 0 ≫ fst A Δ[1] = 𝟙 A from lift_fst _ _,
        Category.id_comp, Category.assoc, Category.assoc, ← hInv]
      have aux : ∀ (q₁ q₀ : (Δ[0] : SSet.{u + 1}) ⟶ S) (hq : q₁ = q₀),
          pullback.fst p q₁ = eqToHom (congrArg (fun q ↦ pullback p q) hq) ≫ pullback.fst p q₀ := by
        rintro _ _ rfl; simp
      exact aux _ _ (h1.trans h0.symm)
    · dsimp only [cyl, IntervalCorrespondence.ofEdge, IntervalCorrespondence.sourceInclusion]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc,
        pullback.condition]
      simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  have hTgt : IntervalCorrespondence.intervalFace A 1 ≫ cyl =
      (IntervalCorrespondence.ofEdge p e).targetInclusion := by
    apply pullback.hom_ext
    · dsimp only [cyl, IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion]
      have hInv := congrArg ((SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv ≫ ·)
        (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst p e 1)
      rw [Iso.inv_hom_id_assoc] at hInv
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        show IntervalCorrespondence.intervalFace A 1 ≫ fst A Δ[1] = 𝟙 A from lift_fst _ _,
        Category.id_comp, Category.assoc, ← hInv]
    · dsimp only [cyl, IntervalCorrespondence.ofEdge, IntervalCorrespondence.targetInclusion]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.condition]
      simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
  refine ⟨⟨cyl, hOver, hSrc, hTgt⟩, fun x ↦ ?_⟩
  apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p e)
  rw [Category.assoc]
  dsimp only [cyl]
  rw [pullback.lift_fst, ← Category.assoc]
  have hConst : IntervalCorrespondence.intervalEdge x ≫ fst A Δ[1] = SSet.const x := lift_fst _ _
  rw [hConst, SSet.const_comp]
  exact IsCartesianFibration.isCartesianEdge_const hp ((pullback.fst p (edgeEndpointPoint e 1)).app (op ⦋0⦌) x)

end LTopHelpers

end
end HigherToposTheory.GeometricLeg

end

section
/-!
# Geometric leg compatibility for the fixed slice cone (HTT Lemma 6.3.5.25)

The fixed geometric morphism in the proof on p. 631 must be compared with its
slice using the same source identification. This section supplies the rigidity
used by `geometricLeg_of_witness` to compare the two classifier witnesses.

The key geometric input is rigidity of `targetEval X : Fun(Δ¹, X) ⟶ X`: every Cartesian
autoequivalence of `targetEval X` strictly over `X` also preserves coCartesian edges (via its
strong inverse over `X` and `isCartesianEdge_comp_of_coherentInverse`) and therefore preserves
source evaluation `arrowEndpoint X 0 : Fun(Δ¹, X) ⟶ X` up to homotopy.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.GeometricLeg


noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

/-! ### Section 1: Rigidity of `targetEval X : Fun(Δ¹, X) ⟶ X` -/

section TargetEvalRigidity

/-- Pull back a coherent cylinder to `SSet.opFunctor` using `coherentIsoToOp`. -/
private def opCoherentCylinder {E : SSet.{u}} (H : E ⊗ coherentIso.{u} ⟶ E) :
    E.op ⊗ coherentIso.{u} ⟶ E.op :=
  (𝟙 E.op ⊗ₘ BicartesianDualClassification.coherentIsoToOp.{u}) ≫
    Functor.LaxMonoidal.μ SSet.opFunctor.{u} E coherentIso.{u} ≫
    SSet.opFunctor.map H

private theorem opCoherentCylinder_over {E S : SSet.{u}} {p : E ⟶ S}
    {H : E ⊗ coherentIso.{u} ⟶ E} (hH : H ≫ p = fst E coherentIso.{u} ≫ p) :
    opCoherentCylinder H ≫ SSet.opFunctor.map p =
      fst E.op coherentIso.{u} ≫ SSet.opFunctor.map p := by
  unfold opCoherentCylinder
  rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, hH,
    CategoryTheory.Functor.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ _ _ _),
    Functor.Monoidal.μ_fst SSet.opFunctor.{u} E coherentIso.{u},
    ← Category.assoc, tensorHom_fst, Category.comp_id]

private theorem opCoherentCylinder_endpoint {E : SSet.{u}}
    {H : E ⊗ coherentIso.{u} ⟶ E} {g : E ⟶ E}
    (x : coherentIso.{u} _⦋0⦌)
    (hx : BicartesianDualClassification.coherentIsoToOp.{u}.app (op ⦋0⦌) x = opObjEquiv.symm x)
    (hEnd : lift (𝟙 E) (SSet.const x) ≫ H = g) :
    lift (𝟙 E.op) (SSet.const x) ≫ opCoherentCylinder H = SSet.opFunctor.map g := by
  have hLift : lift (𝟙 E.op) (SSet.const x) ≫
      (𝟙 E.op ⊗ₘ BicartesianDualClassification.coherentIsoToOp.{u}) ≫
      Functor.LaxMonoidal.μ SSet.opFunctor.{u} E coherentIso.{u} =
      SSet.opFunctor.map (lift (𝟙 E) (SSet.const x)) := by
    have h1 : lift (𝟙 E.op) (SSet.const x) ≫
        (𝟙 E.op ⊗ₘ BicartesianDualClassification.coherentIsoToOp.{u}) =
        lift (𝟙 E.op) (SSet.const (opObjEquiv.symm x)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        change BicartesianDualClassification.coherentIsoToOp.{u}.app d ((SSet.const x).app d a) =
          (SSet.const (opObjEquiv.symm x)).app d a
        have hNat := ConcreteCategory.congr_hom
          (BicartesianDualClassification.coherentIsoToOp.{u}.naturality
            (SimplexCategory.const d.unop ⦋0⦌ 0).op) x
        exact hNat.trans (congrArg (coherentIso.{u}.op.map _) hx)
    rw [← Category.assoc, h1]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
    apply opObjEquiv.injective
    apply Prod.ext
    · have hFst := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.opFunctor.{u} E coherentIso.{u}) d)
        ⟨a, (SSet.const (opObjEquiv.symm x)).app d a⟩
      exact congrArg opObjEquiv hFst
    · have hSnd := ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.opFunctor.{u} E coherentIso.{u}) d)
        ⟨a, (SSet.const (opObjEquiv.symm x)).app d a⟩
      exact congrArg opObjEquiv hSnd
  unfold opCoherentCylinder
  rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), hLift,
    ← CategoryTheory.Functor.map_comp, hEnd]

/-- Any Cartesian equivalence over the base of a bicartesian fibration also preserves
coCartesian edges. -/
private theorem preserves_isCocartesianEdge_of_cartesianEquiv {E S : SSet.{u}} {p : E ⟶ S}
    (hpCart : IsCartesianFibration p) (hpCocart : IsCocartesianFibration p)
    {α : E ⟶ E} (hα : α ≫ p = p)
    (hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCartesianEdge p e → IsCartesianEdge p (e ≫ α))
    (hEq : SimplicialMap.IsCategoricalEquivalence α) :
    ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCocartesianEdge p e → IsCocartesianEdge p (e ≫ α) := by
  have hC := ((cartesianFibrationEquivalence_tfae hpCart hpCart α hα hCart).out 1 3).1 hEq
  obtain ⟨r, hL, hR⟩ := MarkedSSet.exists_strongInverse_of_isCartesianEquivalence hpCart hpCart hC
  obtain ⟨HX, hHX, hX₀, hX₁⟩ := MarkedSSet.exists_coherentCylinder_of_stronglyHomotopic hL
  obtain ⟨HY, hHY, hY₀, hY₁⟩ := MarkedSSet.exists_coherentCylinder_of_stronglyHomotopic hR
  have hr : r.left.hom ≫ p = p := congrArg MarkedSSet.Hom.hom (Over.w r)
  have hX₀' : lift (𝟙 E) (SSet.const coherentIso.x₀) ≫ HX = α ≫ r.left.hom := hX₀
  have hX₁' : lift (𝟙 E) (SSet.const coherentIso.x₁) ≫ HX = 𝟙 E := hX₁
  have hY₀' : lift (𝟙 E) (SSet.const coherentIso.x₀) ≫ HY = r.left.hom ≫ α := hY₀
  have hY₁' : lift (𝟙 E) (SSet.const coherentIso.x₁) ≫ HY = 𝟙 E := hY₁
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hpCocart
  intro e he
  have hOp := isCartesianEdge_comp_of_coherentInverse hpOp hpOp
    (f := SSet.opFunctor.map α) (r := SSet.opFunctor.map r.left.hom)
    (by rw [← CategoryTheory.Functor.map_comp, hα])
    (by rw [← CategoryTheory.Functor.map_comp, hr])
    (opCoherentCylinder HX) (opCoherentCylinder HY)
    (opCoherentCylinder_over hHX) (opCoherentCylinder_over hHY)
    (by
      rw [opCoherentCylinder_endpoint coherentIso.x₀
        BicartesianDualClassification.coherentIsoToOp_x₀ hX₀', CategoryTheory.Functor.map_comp])
    (by
      rw [opCoherentCylinder_endpoint coherentIso.x₁
        BicartesianDualClassification.coherentIsoToOp_x₁ hX₁', CategoryTheory.Functor.map_id])
    (by
      rw [opCoherentCylinder_endpoint coherentIso.x₀
        BicartesianDualClassification.coherentIsoToOp_x₀ hY₀', CategoryTheory.Functor.map_comp])
    (by
      rw [opCoherentCylinder_endpoint coherentIso.x₁
        BicartesianDualClassification.coherentIsoToOp_x₁ hY₁', CategoryTheory.Functor.map_id])
    he
  change IsCartesianEdge (SSet.opFunctor.map p) (opEdgeMap (e ≫ α))
  rw [opEdgeMap_comp]
  exact hOp

/-- The constant-arrow (diagonal) functor `C ⟶ Fun(Δ¹, C)`. -/
private def constArrow (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

private theorem constArrow_arrowEndpoint (C : SSet.{u}) (i : Fin 2) :
    constArrow C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [constArrow, curry_arrowEndpoint]
  exact CartesianMonoidalCategory.lift_snd _ _

/-- Pointwise minimum map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]`. -/
private def minMap : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app d := ↾fun ⟨a, b⟩ ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv a).toOrderHom i) ((stdSimplex.objEquiv b).toOrderHom i),
        fun _ _ hij ↦ min_le_min ((stdSimplex.objEquiv a).toOrderHom.monotone hij)
          ((stdSimplex.objEquiv b).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := by
    ext ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    rfl

private theorem minMap_zero_right (A : SSet.{u}) (f : A ⟶ (Δ[1] : SSet.{u})) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change min ((stdSimplex.objEquiv (f.app d a)).toOrderHom i) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

private theorem minMap_zero_left (A : SSet.{u}) (f : A ⟶ (Δ[1] : SSet.{u})) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) f ≫ minMap =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change min (0 : Fin 2) ((stdSimplex.objEquiv (f.app d a)).toOrderHom i) = 0
  exact min_eq_left (Fin.zero_le _)

private theorem minMap_one_right (A : SSet.{u}) (f : A ⟶ (Δ[1] : SSet.{u})) :
    lift f (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ minMap = f := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  change min ((stdSimplex.objEquiv (f.app d a)).toOrderHom i) (1 : Fin 2) =
    (stdSimplex.objEquiv (f.app d a)).toOrderHom i
  exact min_eq_left (Fin.le_last _)

/-- Canonical homotopy `arrowEndpoint X 0 ≫ constArrow X ⟹ 𝟙 (Fun(Δ¹, X))` whose
components are `arrowEndpoint X 1`-coCartesian (constant on source). -/
private def sourceToIdHomotopy (X : SSet.{u}) :
    (ihom (Δ[1] : SSet.{u})).obj X ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ minMap) (snd _ _ ≫ fst _ _) ≫
    uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X)))

private theorem sourceToIdHomotopy_ι₀ (X : SSet.{u}) :
    SSet.ι₀ ≫ sourceToIdHomotopy X = arrowEndpoint X 0 ≫ constArrow X := by
  unfold sourceToIdHomotopy constArrow
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  let A := (ihom (Δ[1] : SSet.{u})).obj X
  have h1 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
      lift (lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ minMap)
        (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd (Δ[1] : SSet.{u}) A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h2 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫
          lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          lift (fst (Δ[1] : SSet.{u}) A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.ι₀, SSet.comp_const]
      rw [h2, minMap_zero_right, lift_fst]
    · simp [SSet.ι₀]
  rw [h1]
  have h3 : ((Δ[1] : SSet.{u}) ◁ arrowEndpoint X 0) ≫ snd Δ[1] X =
      snd Δ[1] A ≫ arrowEndpoint X 0 := by
    simp [A]
  rw [h3]
  unfold arrowEndpoint
  rw [← Category.assoc]
  congr 1

private theorem sourceToIdHomotopy_ι₁ (X : SSet.{u}) :
    SSet.ι₁ ≫ sourceToIdHomotopy X = 𝟙 ((ihom (Δ[1] : SSet.{u})).obj X) := by
  unfold sourceToIdHomotopy
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  let A := (ihom (Δ[1] : SSet.{u})).obj X
  have h1 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
      lift (lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ minMap)
        (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1]) = 𝟙 ((Δ[1] : SSet.{u}) ⊗ A) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h2 : ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫
          lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          lift (fst (Δ[1] : SSet.{u}) A) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.ι₁, SSet.comp_const]
      rw [h2, minMap_one_right, Category.id_comp]
    · simp [SSet.ι₁]
  rw [h1, Category.id_comp]

private theorem sourceToIdHomotopy_comp_source (X : SSet.{u}) :
    sourceToIdHomotopy X ≫ arrowEndpoint X 0 =
      fst ((ihom (Δ[1] : SSet.{u})).obj X) Δ[1] ≫ arrowEndpoint X 0 := by
  unfold sourceToIdHomotopy
  rw [curry_arrowEndpoint, ← Category.assoc]
  let A := (ihom (Δ[1] : SSet.{u})).obj X
  have h1 : leftCylinderEndpoint 0 (A ⊗ (Δ[1] : SSet.{u})) ≫
      lift (lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) ≫ minMap)
        (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ fst A Δ[1]) =
      fst A (Δ[1] : SSet.{u}) ≫ leftCylinderEndpoint 0 A := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc]
      have h2 : leftCylinderEndpoint 0 (A ⊗ (Δ[1] : SSet.{u})) ≫
          lift (fst (Δ[1] : SSet.{u}) (A ⊗ Δ[1])) (snd (Δ[1] : SSet.{u}) (A ⊗ Δ[1]) ≫ snd A Δ[1]) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (snd A (Δ[1] : SSet.{u})) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      rw [h2, minMap_zero_left]
      simp [leftCylinderEndpoint, SSet.comp_const]
    · simp [leftCylinderEndpoint]
  rw [h1, Category.assoc]
  rfl

private theorem areHomotopic_of_pointwise_equiv {A X : SSet.{u}} [X.Quasicategory]
    (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hPt : ∀ a : A _⦋0⦌, IsEquivalenceEdge (lift (SSet.const a) (𝟙 Δ[1]) ≫ H)) :
    AreHomotopic (SSet.ι₀ ≫ H) (SSet.ι₁ ≫ H) := by
  let e : (Δ[1] : SSet.{u}) ⟶ (ihom A).obj X := curry H
  have he : IsEquivalenceEdge e := by
    rw [isEquivalenceEdge_iff_pointwise]
    intro a
    rw [uncurry_curry]
    exact hPt a
  have hFace (i : Fin 2) (k : A ⟶ A ⊗ Δ[1])
      (hk : k = lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i))) :
      ((ihom A).obj X).δ (if i = 0 then 1 else 0) (SSet.yonedaEquiv e) =
        (functorSimplicialSetVertexEquiv A X).symm (k ≫ H) := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    apply (SSet.functionSpaceVertexEquiv A X).symm.injective
    rw [Equiv.symm_apply_apply]
    have hδ : stdSimplex.δ (if i = 0 then (1 : Fin 2) else 0) =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      fin_cases i
      · exact stdSimplex.δ_one_eq_const
      · exact stdSimplex.δ_zero_eq_const
    rw [← stdSimplex.yonedaEquiv_δ_comp, hδ]
    apply (SSet.functionSpaceVertexEquiv A X).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    dsimp only [e]
    rw [uncurry_natural_left, uncurry_curry]
    have hFun : SSet.yonedaEquiv.symm ((SSet.functionSpaceVertexEquiv A X) (k ≫ H)) =
        curry (fst A (Δ[0] : SSet.{u}) ≫ k ≫ H) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hFun, uncurry_curry, hk, ← Category.assoc]
    congr 1
  rw [areHomotopic_iff_exists_equivalenceEdge]
  refine ⟨SSet.yonedaEquiv e, ?_, ?_, he⟩
  · exact hFace 0 SSet.ι₀ rfl
  · exact hFace 1 SSet.ι₁ rfl

private theorem constArrow_vertex {X : SSet.{u}} (x : X _⦋0⦌) : (constArrow X).app (op ⦋0⦌) x =
      (arrowVertexEquiv X).symm (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) := by
    apply (arrowVertexEquiv X).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, MonoidalClosed.uncurry']
    have hcomp : (SSet.unitHomEquiv _).symm ((constArrow X).app (op ⦋0⦌) x) =
        (SSet.unitHomEquiv X).symm x ≫ constArrow X := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change (constArrow X).app (op ⦋0⦌) x =
        (constArrow X).app (op ⦋0⦌) ((SSet.unitHomEquiv X) ((SSet.unitHomEquiv X).symm x))
      rw [Equiv.apply_symm_apply]
    have hconst : (SSet.unitHomEquiv X).symm x = SSet.const x := by
      ext d ⟨⟩; rfl
    rw [hcomp, constArrow, ← curry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd, hconst, SSet.comp_const, SSet.comp_const]

/-- In any quasicategory `X`, `constArrow X` maps each `x : X _⦋0⦌` to a final vertex
of the strict fiber `fixedTargetArrowFiber (SSet.const x)`. -/
private theorem isFinal_constArrow_fiber {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    have hx : (arrowEndpoint X 1).app (op ⦋0⦌) ((constArrow X).app (op ⦋0⦌) x) = x := by
      rw [← NatTrans.comp_app_apply, constArrow_arrowEndpoint]; rfl
    IsFinal (fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (strictFiberVertex (arrowEndpoint X 1) ((constArrow X).app (op ⦋0⦌) x) hx) := by
  intro hx
  have hv := constArrow_vertex x
  have hconst : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x := by
    rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
  have hmem : (constArrow X).app (op ⦋0⦌) x ∈
      (truncatedArrowFullSubcategory X 0).obj (op ⦋0⦌) := by
    rw [hv, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from Nat.cast_zero.symm,
      mem_truncatedArrowFullSubcategory_coe_zero,
      isTruncatedMorphism_congr_edge _ (Edge.id x)
        (by rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, hconst, Edge.id_edge]),
      Nat.cast_zero, zero_sub, isTruncatedMorphism_neg_two_iff_isIso,
      SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact (isFiberFinal_iff (arrowEndpoint X 1) hx).1
    ((mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal _).1 hmem)

private theorem rigidity_step1 {X : SSet.{u}} [X.Quasicategory]
    {α : (ihom (Δ[1] : SSet.{u})).obj X ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hCocart : ∀ e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsCocartesianEdge (arrowEndpoint X 1) e → IsCocartesianEdge (arrowEndpoint X 1) (e ≫ α)) :
    AreHomotopic (arrowEndpoint X 0 ≫ constArrow X ≫ α ≫ arrowEndpoint X 0)
      (α ≫ arrowEndpoint X 0) := by
  let H₁ : (ihom (Δ[1] : SSet.{u})).obj X ⊗ Δ[1] ⟶ X :=
    sourceToIdHomotopy X ≫ α ≫ arrowEndpoint X 0
  have h1 := areHomotopic_of_pointwise_equiv H₁ fun v ↦ by
    have hSrc : lift (SSet.const v) (𝟙 Δ[1]) ≫ sourceToIdHomotopy X ≫ arrowEndpoint X 0 =
        SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) v) := by
      rw [sourceToIdHomotopy_comp_source, ← Category.assoc, lift_fst, SSet.const_comp]
    have hC1 : IsCocartesianEdge (arrowEndpoint X 1)
        (lift (SSet.const v) (𝟙 Δ[1]) ≫ sourceToIdHomotopy X) := by
      rw [EdgeClass.isCocartesianEdge_arrowTarget_iff, Category.assoc, hSrc]
      unfold IsEquivalenceEdge
      have hid : (Edge.mk' (SSet.yonedaEquiv
          (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) v) : (Δ[1] : SSet.{u}) ⟶ X))).edge =
          (Edge.id ((arrowEndpoint X 0).app (op ⦋0⦌) v)).edge := by
        rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
          stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      exact isIso_homMk_of_edge_eq _ _ hid.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
    have hC2 := hCocart _ hC1
    rw [EdgeClass.isCocartesianEdge_arrowTarget_iff] at hC2
    simpa only [H₁, Category.assoc] using hC2
  have hι₀ : SSet.ι₀ ≫ H₁ = arrowEndpoint X 0 ≫ constArrow X ≫ α ≫ arrowEndpoint X 0 := by
    dsimp only [H₁]
    rw [← Category.assoc, sourceToIdHomotopy_ι₀, Category.assoc]
  have hι₁ : SSet.ι₁ ≫ H₁ = α ≫ arrowEndpoint X 0 := by
    dsimp only [H₁]
    rw [← Category.assoc, sourceToIdHomotopy_ι₁, Category.id_comp]
  rwa [hι₀, hι₁] at h1

private theorem isIso_evaluatedEdge_of_iso_constArrow {X : SSet.{u}} [X.Quasicategory]
    {w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (x : X _⦋0⦌)
    (isoArr : mk₀ w ≅ mk₀ ((constArrow X).app (op ⦋0⦌) x)) :
    IsIso (homMk (ArrowHomotopyComparison.evaluatedEdge w)) := by
  have hNat := ArrowHomotopyComparison.evaluatedEdge_naturality isoArr.hom
  have hConstEdge : (ArrowHomotopyComparison.evaluatedEdge
      ((constArrow X).app (op ⦋0⦌) x)).edge = (Edge.id x).edge := by
    rw [ArrowHomotopyComparison.evaluatedEdge_edge_uncurry, Edge.id_edge]
    change SSet.yonedaEquiv (arrowVertexEquiv X ((constArrow X).app (op ⦋0⦌) x)) = _
    rw [constArrow_vertex x, Equiv.apply_symm_apply,
      ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  have hConstIso : IsIso (homMk (ArrowHomotopyComparison.evaluatedEdge
      ((constArrow X).app (op ⦋0⦌) x))) :=
    isIso_homMk_of_edge_eq _ _ hConstEdge.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have h1 : IsIso ((mapHomotopyCategory (arrowEndpoint X 0)).map isoArr.hom ≫
      homMk (ArrowHomotopyComparison.evaluatedEdge ((constArrow X).app (op ⦋0⦌) x))) :=
    inferInstance
  have hComp : IsIso (homMk (ArrowHomotopyComparison.evaluatedEdge w) ≫
      (mapHomotopyCategory (arrowEndpoint X 1)).map isoArr.hom) := (congrArg IsIso hNat).mp h1
  exact IsIso.of_isIso_comp_right (homMk (ArrowHomotopyComparison.evaluatedEdge w))
    ((mapHomotopyCategory (arrowEndpoint X 1)).map isoArr.hom)

private theorem rigidity_step2_pointwise {X : SSet.{u}} [X.Quasicategory]
    (hpCart : IsCartesianFibration (arrowEndpoint X 1))
    {α : (ihom (Δ[1] : SSet.{u})).obj X ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hα : α ≫ arrowEndpoint X 1 = arrowEndpoint X 1)
    (hEq : SimplicialMap.IsCategoricalEquivalence α) (x : X _⦋0⦌) :
    IsIso (homMk (ArrowHomotopyComparison.evaluatedEdge ((constArrow X ≫ α).app (op ⦋0⦌) x))) := by
  let p := arrowEndpoint X 1
  let point : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let F := fixedTargetArrowFiber point
  let : InnerFibration (pullback.snd p point) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p point) hpCart).innerFibration
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd p point)
  have hx : p.app (op ⦋0⦌) ((constArrow X).app (op ⦋0⦌) x) = x := by
    rw [← NatTrans.comp_app_apply, constArrow_arrowEndpoint]; rfl
  let v₀ : F _⦋0⦌ := strictFiberVertex p ((constArrow X).app (op ⦋0⦌) x) hx
  have hv₀ : IsFinal F v₀ := isFinal_constArrow_fiber x
  let αx : F ⟶ F := baseChangeMap hα point
  have hαxCat : categoricalEquivalences αx :=
    categoricalEquivalences_baseChangeMap_of_categoricalFibrations
      hpCart.categoricalFibrations_of_arbitrary_base
      hpCart.categoricalFibrations_of_arbitrary_base hα hEq.categoricalEquivalences _
  have hv₁ : IsFinal F (αx.app (op ⦋0⦌) v₀) :=
    (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hαxCat v₀).1 hv₀
  obtain ⟨isoF⟩ := ToposShape.nonempty_iso_of_isFinal hv₁ hv₀
  let w : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌ := (constArrow X ≫ α).app (op ⦋0⦌) x
  have hv₀Fst : (pullback.fst p point).app (op ⦋0⦌) v₀ =
      (constArrow X).app (op ⦋0⦌) x := by
    dsimp only [v₀, strictFiberVertex, point]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hw : (pullback.fst p point).app (op ⦋0⦌) (αx.app (op ⦋0⦌) v₀) = w := by
    rw [← NatTrans.comp_app_apply]
    change (baseChangeMap hα point ≫ pullback.fst p point).app (op ⦋0⦌) v₀ = w
    rw [baseChangeMap_fst, NatTrans.comp_app_apply, hv₀Fst]
    rfl
  let isoArr : mk₀ w ≅ mk₀ ((constArrow X).app (op ⦋0⦌) x) :=
    eqToIso (congrArg mk₀ hw.symm) ≪≫
      (mapHomotopyCategory (pullback.fst p point)).mapIso isoF ≪≫
      eqToIso (congrArg mk₀ hv₀Fst)
  exact isIso_evaluatedEdge_of_iso_constArrow x isoArr

private theorem rigidity_step2 {X : SSet.{u}} [X.Quasicategory]
    (hpCart : IsCartesianFibration (arrowEndpoint X 1))
    {α : (ihom (Δ[1] : SSet.{u})).obj X ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hα : α ≫ arrowEndpoint X 1 = arrowEndpoint X 1)
    (hEq : SimplicialMap.IsCategoricalEquivalence α) :
    AreHomotopic (constArrow X ≫ α ≫ arrowEndpoint X 0) (𝟙 X) := by
  let H₂ : X ⊗ (Δ[1] : SSet.{u}) ⟶ X :=
    (β_ X Δ[1]).hom ≫ (Δ[1] ◁ (constArrow X ≫ α)) ≫
      uncurry (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X))
  have hι (i : Fin 2) (k : X ⟶ X ⊗ Δ[1])
      (hk : k = lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i))) :
      k ≫ H₂ = constArrow X ≫ α ≫ arrowEndpoint X i := by
    dsimp only [H₂]
    rw [hk]
    have h1 : lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (β_ X Δ[1]).hom ≫
        (Δ[1] ◁ (constArrow X ≫ α)) =
        (constArrow X ≫ α) ≫ leftCylinderEndpoint i ((ihom (Δ[1] : SSet.{u})).obj X) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [leftCylinderEndpoint, SSet.comp_const]
      · simp [leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc, Category.assoc (lift _ _), h1, Category.assoc,
      Category.assoc]
    rfl
  have h1 := areHomotopic_of_pointwise_equiv H₂ fun x ↦ by
    have hWiso := rigidity_step2_pointwise hpCart hα hEq x
    unfold IsEquivalenceEdge
    have hEdge : (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H₂))).edge =
        (ArrowHomotopyComparison.evaluatedEdge ((constArrow X ≫ α).app (op ⦋0⦌) x)).edge := by
      rw [Edge.mk'_edge, ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
      congr 1
      have hY : (SSet.unitHomEquiv _).symm ((constArrow X ≫ α).app (op ⦋0⦌) x) =
          (SSet.unitHomEquiv X).symm x ≫ (constArrow X ≫ α) := by
        apply (SSet.unitHomEquiv _).injective
        rw [Equiv.apply_symm_apply]
        change (constArrow X ≫ α).app (op ⦋0⦌) x =
          (constArrow X ≫ α).app (op ⦋0⦌) ((SSet.unitHomEquiv X) ((SSet.unitHomEquiv X).symm x))
        rw [Equiv.apply_symm_apply]
      have hconst : (SSet.unitHomEquiv X).symm x = SSet.const x := by
        ext d ⟨⟩; rfl
      dsimp only [H₂, uncurry']
      rw [hY, hconst, uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      simp only [← Category.assoc]
      congr 1
    exact isIso_homMk_of_edge_eq _ _ hEdge.symm hWiso
  rw [hι 0 SSet.ι₀ rfl, hι 1 SSet.ι₁ rfl, hα, constArrow_arrowEndpoint] at h1
  exact h1

/-- **Rigidity of `targetEval X : Fun(Δ¹, X) ⟶ X`.**
Every Cartesian autoequivalence `α` of `targetEval X` strictly over `X` preserves the source
evaluation `arrowEndpoint X 0 : Fun(Δ¹, X) ⟶ X` up to homotopy. -/
private theorem rigidity_targetEval {X : SSet.{u}} [X.Quasicategory]
    (hpCart : IsCartesianFibration (arrowEndpoint X 1))
    {α : (ihom (Δ[1] : SSet.{u})).obj X ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hα : α ≫ arrowEndpoint X 1 = arrowEndpoint X 1)
    (hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsCartesianEdge (arrowEndpoint X 1) e → IsCartesianEdge (arrowEndpoint X 1) (e ≫ α))
    (hEq : SimplicialMap.IsCategoricalEquivalence α) :
    AreHomotopic (α ≫ arrowEndpoint X 0) (arrowEndpoint X 0) := by
  have hCocart := preserves_isCocartesianEdge_of_cartesianEquiv hpCart
    (isCocartesianFibration_arrowEndpoint_one X) hα hCart hEq
  have hStep1 := rigidity_step1 hCocart
  have hStep2 := rigidity_step2 hpCart hα hEq
  have hStep3 : AreHomotopic
      (arrowEndpoint X 0 ≫ constArrow X ≫ α ≫ arrowEndpoint X 0)
      (arrowEndpoint X 0) := by
    simpa only [Category.comp_id] using hStep2.comp_left (arrowEndpoint X 0)
  exact hStep1.symm.trans hStep3

end TargetEvalRigidity

end
end HigherToposTheory.GeometricLeg

end
