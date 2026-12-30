module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.AmbientPointClassifier
import all HigherToposTheory.Chapter5.PresentableAdjointFunctor.Comma
import HigherToposTheory.Chapter5.PresentableAdjointFunctor.OriginalReflection
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientValueFaithfulness
import all HigherToposTheory.Chapter5.PresentableRepresentability.Ambient
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientYoneda
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import all HigherToposTheory.Chapter5.CovariantLimitRestriction
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import HigherToposTheory.Chapter4.RepresentableRightFibrations
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresentableAdjointFunctor

open PresentableRepresentability

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_uniqueSimplexLifts {X Y T : SSet.{v}}
    [X.Quasicategory] [Y.Quasicategory] {j : X ⟶ Y} (hj : HasUniqueSimplexLiftsWithVertices j)
    {a b : T ⟶ X} (h : AreHomotopic (a ≫ j) (b ≫ j)) : AreHomotopic a b := by
  classical
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have ht (t : coherentIso.{v} _⦋0⦌) : t = coherentIso.x₀ ∨ t = coherentIso.x₁ := by
    cases ht : t.obj 0 using WalkingIso.rec
    · exact Or.inl (ComposableArrows.ext₀ ht)
    · exact Or.inr (ComposableArrows.ext₀ ht)
  let endpoints (z : (T ⊗ coherentIso.{v}) _⦋0⦌) : X _⦋0⦌ :=
    if z.2 = coherentIso.x₀ then a.app (op ⦋0⦌) z.1 else b.app (op ⦋0⦌) z.1
  have hleft (x : T _⦋0⦌) :
      H.app (op ⦋0⦌) (x, coherentIso.x₀) = j.app (op ⦋0⦌) (a.app (op ⦋0⦌) x) :=
    congrArg (fun f : T ⟶ Y ↦ f.app (op ⦋0⦌) x) h₀
  have hright (x : T _⦋0⦌) :
      H.app (op ⦋0⦌) (x, coherentIso.x₁) = j.app (op ⦋0⦌) (b.app (op ⦋0⦌) x) :=
    congrArg (fun f : T ⟶ Y ↦ f.app (op ⦋0⦌) x) h₁
  have hEndpoints (z : (T ⊗ coherentIso.{v}) _⦋0⦌) :
      j.app (op ⦋0⦌) (endpoints z) = H.app (op ⦋0⦌) z := by
    obtain ⟨x, t⟩ := z
    rcases ht t with rfl | rfl
    · simpa only [endpoints, ite_eq_left rfl] using (hleft x).symm
    · simpa only [endpoints, ite_eq_right (Ne.symm coherentIso_x₀_ne_x₁)] using (hright x).symm
  obtain ⟨L, ⟨hLcomp, hL⟩, _⟩ := existsUnique_lift_with_vertices hj H endpoints hEndpoints
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  apply functionSpaceIsoClass_eq_of_coherentCylinder L
  · apply (existsUnique_lift_with_vertices hj (a ≫ j)
      (a.app (op ⦋0⦌)) (fun _ ↦ rfl)).unique
    · constructor
      · rw [Category.assoc, hLcomp, h₀]
      · intro x
        change L.app (op ⦋0⦌) (x, coherentIso.x₀) = _
        simpa only [endpoints, ite_eq_left rfl] using hL (x, coherentIso.x₀)
    · exact ⟨rfl, fun _ ↦ rfl⟩
  · apply (existsUnique_lift_with_vertices hj (b ≫ j)
      (b.app (op ⦋0⦌)) (fun _ ↦ rfl)).unique
    · constructor
      · rw [Category.assoc, hLcomp, h₁]
      · intro x
        change L.app (op ⦋0⦌) (x, coherentIso.x₁) = _
        simpa only [endpoints, ite_eq_right (Ne.symm coherentIso_x₀_ne_x₁)] using hL (x, coherentIso.x₁)
    · exact ⟨rfl, fun _ ↦ rfl⟩

private abbrev A := PresheafAmbient.ambientLift.{u,w}
set_option linter.checkUnivs false in
private abbrev Q := SSet.uliftFunctor.{(max (u+1) w)+1,max (u+1) w}
private abbrev V := SSet.uliftFunctor.{(max (u+1) w)+1,u+2}

private theorem representedLabels_homotopic {C : SSet.{max (u+1) w}}
    {a b : C.op ⟶ A.{u,w}.obj spaces.{u}}
    (h : AreHomotopic (Q.{u,w}.map a ≫ ambientSmallSpacesInclusion.{u,w})
      (Q.{u,w}.map b ≫ ambientSmallSpacesInclusion.{u,w})) : AreHomotopic a b := by
  let : (A.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q.{u,w}.obj (A.{u,w}.obj spaces.{u})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (V.{u,w}.obj spaces.{u+1}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply areHomotopic_of_ulift.{max (u+1) w,(max (u+1) w)+1}
  apply areHomotopic_of_uniqueSimplexLifts
    (uniqueSimplexLifts_iso_comp (classifierDomainIso.{u+1,w} spaces.{u})
      (uniqueSimplexLifts_ulift uniqueSimplexLifts_spacesValueUniverseLift))
  apply areHomotopic_of_uniqueSimplexLifts ambientSpacesValueLift_uniqueSimplexLifts
  simpa only [ambientSmallSpacesInclusion, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
private noncomputable def oppositeClassifierIso {C Ω E : SSet.{v}} (π : E ⟶ Ω)
    (a : C.op ⟶ Ω) :
    (pullback π a).op ≅ pullback (opFunctor.map π) (pointRightLabel a) := by
  let O := SSet.opFunctor.{v}
  let e := SSet.opFunctorCompOpFunctorIso.app C
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have h : O.map a = e.hom ≫ pointRightLabel a := (Iso.hom_inv_id_assoc e _).symm
  let sq : IsPullback (O.map (pullback.fst π a)) (O.map (pullback.snd π a) ≫ e.hom)
      (O.map π) (pointRightLabel a) :=
    (O.map_isPullback (IsPullback.of_hasPullback π a)).of_iso (Iso.refl _)
      (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
      (by simpa only [Iso.refl_hom, Category.comp_id] using h)
  exact sq.isoPullback

private theorem final_rightClassifier_iff_of_homotopic {C Ω E : SSet.{v}}
    [C.Quasicategory] [Ω.Quasicategory] {π : E ⟶ Ω} (hπ : leftFibrations π)
    {a b : C.op ⟶ Ω} (h : AreHomotopic a b) :
    (∃ x : (pullback (opFunctor.map π) (pointRightLabel a)) _⦋0⦌, IsFinal _ x) ↔
      ∃ x : (pullback (opFunctor.map π) (pointRightLabel b)) _⦋0⦌, IsFinal _ x := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hFib (c : C.op ⟶ Ω) : leftFibrations (pullback.snd π c) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hπ
  let : ((Over.pullback a).obj (Over.mk π)).left.Quasicategory := leftFibrationTotal_quasicategory (hFib a)
  let : ((Over.pullback b).obj (Over.mk π)).left.Quasicategory := leftFibrationTotal_quasicategory (hFib b)
  obtain ⟨⟨f, hf⟩, _⟩ := covariantZigzag_exists_comparison
    (leftFibrationPullback_zigzag_of_areHomotopic (P := Over.mk π) hπ h)
  have hInitial := exists_initial_iff_of_classifyingEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f.left hf)
  have hOp (c : C.op ⟶ Ω) :
      (∃ x : (pullback π c) _⦋0⦌, IsInitial _ x) ↔
        ∃ x : (pullback (opFunctor.map π) (pointRightLabel c)) _⦋0⦌, IsFinal _ x := by
    let i := oppositeClassifierIso π c
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, ((isInitial_iff_isFinal_op x).1 hx).map_iso i⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (isInitial_iff_isFinal_op _).2 (hx.map_iso i.symm)⟩
  exact (hOp a).symm.trans (hInitial.trans (hOp b))

public section

set_option backward.isDefEq.respectTransparency false in
/-- The right-adjoint sufficiency in HTT Corollary 5.5.2.9, with the
smallness bound fixed while the original ambient universe varies. -/
theorem exists_rightAdjoint_of_preservesSmallColimits_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C) (hD : IsPresentableQuasicategory.{u, max (u+1) w} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F) :
    ∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G := by
  apply (exists_rightAdjoint_iff_pointOvercategory_final F).2
  intro y
  let π := A.{u,w}.map pointedSpacesProjection.{u}
  let : (A.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hπ : leftFibrations π := CovariantLimitRestriction.leftFibrations_lift
    leftFibrations_pointedSpacesProjection
  have hπOp : IsRightFibration (opFunctor.map π) :=
    (isLeftFibration_iff_op_isRightFibration _).1 ((isLeftFibration_iff_leftFibrations _).2 hπ)
  obtain ⟨a, ⟨m, hm⟩, ha⟩ := ambient_presentable_represented_pointOver_label hD y
  let c := opFunctor.map F ≫ a
  have hDLimit : PreservesSmallLimits.{u,max (u+1) w} a :=
    (representable_iff_preservesSmallLimits_inAmbient hD a).1 ⟨y, ha⟩
  have hCLimit : PreservesSmallLimits.{u,max (u+1) w} c :=
    PreservesSmallLimits.comp (preservesSmallLimits_op_of_preservesSmallColimits hF) hDLimit
  obtain ⟨x, hx⟩ := (representable_iff_preservesSmallLimits_inAmbient hC c).2 hCLimit
  obtain ⟨b, ⟨n, hn⟩, hb⟩ := ambient_presentable_represented_pointOver_label hC x
  have hbc : AreHomotopic b c := representedLabels_homotopic (C := C) (hb.trans hx.symm)
  let p := simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C)
  have sq : IsPullback (𝟙 _) p p (𝟙 C) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hx' := isRepresentableRightFibration_pointOvercategory x
  let hasFinal (d : C ⟶ (A.{u,w}.obj spaces.{u}).op) :=
    ∃ x : (pullback (opFunctor.map π) d) _⦋0⦌, IsFinal _ x
  have hFinal : hasFinal (pointRightLabel b) :=
    (congrArg hasFinal (Category.id_comp (pointRightLabel b))).mp
      ((exists_final_iff_of_rightFibrationPullbackClassifier sq n hx'.1 hπOp hn).1 hx'.2)
  have hComposite : hasFinal (F ≫ pointRightLabel a) :=
    (congrArg hasFinal (pointRightLabel_comp F a)).mp
      ((final_rightClassifier_iff_of_homotopic hπ hbc).1 hFinal)
  exact (exists_final_iff_of_rightFibrationPullbackClassifier (IsPullback.of_hasPullback _ F)
    m (isRightFibration_simplicialOvercategoryProjection _) hπOp hm).2 hComposite

end

end HigherToposTheory.PresentableAdjointFunctor
