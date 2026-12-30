module

import all HigherToposTheory.Chapter6.OriginalHemisphere.VaryingHemispherePrism
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne

/-! Apply the same classifier transport to the strict hemisphere
restriction on families of arbitrary simplicial dimension. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen SimplicialUnstraightening

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false

variable {D : SSet.{u}} {x y : D _⦋0⦌} {e : Edge x y} {i : ℕ}

private abbrev ProbeInterval := SSet.coherentIso.{u}

/-- A whole family over its retracted base. Precomposition operates on the
simplicial parameter, so these transports restrict literally to subprobes. -/
private def HemisphereProbeTransport.liftProbe (R : HemisphereProbeTransport e i)
    {T : SSet.{u}} (v : T ⟶ fatHemisphereSource e i) :
    Over.mk (v ≫ fatHemisphereSourceEvaluation e i ≫ R.base) ⟶ fatHemisphereSourceInSlice e i :=
  (Over.homMk v rfl : Over.mk (v ≫ fatHemisphereSourceEvaluation e i ≫ R.base) ⟶ R.sourceOverBase) ≫ R.source

/-- The terminal target of a probe prism is the literal restriction in the
slice. This identifies the target projection on the entire parameter. -/
private theorem HemisphereProbeTransport.liftProbe_target (R : HemisphereProbeTransport e i)
    {T : SSet.{u}} (v : T ⟶ fatHemisphereSource e i) :
    (R.liftProbe v ≫ fatHemisphereRestrictionInSlice e i).left ≫ pullback.fst _ _ =
      endInclusion _ SSet.coherentIso.x₁ ≫
        (v ▷ ProbeInterval) ≫ R.sourcePrism ≫ fatHemisphereRestriction e i := by
  have hr : (fatHemisphereRestrictionInSlice e i).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ fatHemisphereRestriction e i := pullback.lift_fst _ _ _
  rw [Over.comp_left, Category.assoc, hr, (reassoc_of% endInclusion_natural _ _)]
  simp only [HemisphereProbeTransport.liftProbe, Over.comp_left, Over.homMk_left, Category.assoc,
    (reassoc_of% R.source_one)]

set_option maxHeartbeats 1000000 in
/-- The actual strict lower and sphere families and their literal restriction
extend the identity-probe construction to all simplicial parameters. The
last-vertex family determines both projected bases for the entire interval. -/
theorem exists_strictHemisphereVaryingProbe
    {X Y Z T : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    {E : SSet.{u+1}} (J : nerve Z ⟶ E) (A : KanSlice Z) (i : ℕ)
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom)
    (R : HemisphereProbeTransport (chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))) i) :
    let e := strictSliceNerveEdge (boundaryChartMap p q)
    let l := liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm)
    let g := liftEnrichedFamily (equatorUniverseIso (i + 1)) (strictSphereEnriched p q A i m hm)
    let m' := m ≫ (strictBoundaryRestriction p q i).left
    let hm' : m' ≫ strictEquatorBase p q i = fst _ _ ≫ A.val.hom :=
      by rw [Category.assoc, strictBoundaryRestriction_base, hm]
    let l' := liftEnrichedFamily (equatorUniverseIso i) (strictEquatorEnriched p q A i m' hm')
    let g' := liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌) (strictUpperEnriched p q A i m' hm')
    ∃ (w : (L.obj T ◁ lowerSphere i) ≫ g = l ≫ probePostcompose
          (SSet.const (coherentNerveEdgeEquiv _ _ e)))
      (w' : (L.obj T ◁ equatorUpper i) ≫ g' = l' ≫ probePostcompose
          (SSet.const (coherentNerveEdgeEquiv _ _ e))),
      let v := coherentHemisphereSource J e i l g w
      let t := coherentHemisphereTarget J e i l' g' w'
      let a := coherentLiftClassifier J e
        (liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌) (strictLastEnriched p q A i m hm)) ≫
          fatRestrict edgeParameter (by rw [cylinderDiagram, lift_snd_assoc, Category.id_comp])
      let H := (v ▷ ProbeInterval) ≫ R.sourcePrism
      let G := H ≫ fatHemisphereRestriction (chartArrow J e) i
      v ≫ fatHemisphereRestriction (chartArrow J e) i = t ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ H = v ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ G = t ∧
      H ≫ fatHemisphereSourceEvaluation (chartArrow J e) i = (a ▷ ProbeInterval) ≫ R.basePrism ∧
      G ≫ fatHemisphereTargetEvaluation (chartArrow J e) i = (a ▷ ProbeInterval) ≫ R.basePrism ∧
      (R.liftProbe v).left ≫ pullback.fst _ _ = endInclusion _ SSet.coherentIso.x₁ ≫ H ∧
      (R.liftProbe v ≫ fatHemisphereRestrictionInSlice (chartArrow J e) i).left ≫ pullback.fst _ _ =
        endInclusion _ SSet.coherentIso.x₁ ≫ G := by
  dsimp only
  obtain ⟨w, w', hr⟩ := strictCoherentHemisphere_restriction p q J A i m hm
  refine ⟨w, w', hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(reassoc_of% endInclusion_natural _ _), R.source_zero, Category.comp_id]
  · rw [← Category.assoc, (reassoc_of% endInclusion_natural _ _), R.source_zero, Category.comp_id, hr]
  · rw [Category.assoc, R.source_base, ← comp_whiskerRight_assoc, coherentHemisphereSource_evaluation,
      strictLowerEnriched_lastVertex]
  · rw [Category.assoc, Category.assoc, fatHemisphereRestriction_evaluation,
      R.source_base, ← comp_whiskerRight_assoc, coherentHemisphereSource_evaluation,
      strictLowerEnriched_lastVertex]
  · rw [(reassoc_of% endInclusion_natural _ _), R.source_one]
    simp only [HemisphereProbeTransport.liftProbe, Over.comp_left, Over.homMk_left, Category.assoc]
  · rw [Category.assoc]
    exact R.liftProbe_target _

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

/-- Extend a classified strict point and its restriction to one represented
probe. The equality with literal restriction is over the whole representable.
In particular this applies to the two points of the checked strict identity
probe over their common thin triangle. -/
theorem exists_hemisphereRepresentableProbe [D.Quasicategory] (e : Edge x y) (i : ℕ)
    (b : (Δ[0] : SSet.{u}) ⟶ boundarySlice e)
    (s : Over.mk b ⟶ fatHemisphereSourceInSlice e i)
    (t : Over.mk b ⟶ fatHemisphereTargetInSlice e i)
    (h : s ≫ fatHemisphereRestrictionInSlice e i = t) :
    let a := SSet.yonedaEquiv b
    let j := (SSet.const (overcategoryVertex (Edge.id a)) : (Δ[0] : SSet.{u}) ⟶ _)
    ∃ (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i)
      (T : pointRepresentable a ⟶ fatHemisphereTargetInSlice e i),
      j ≫ S.left = s.left ∧ j ≫ T.left = t.left ∧ S ≫ fatHemisphereRestrictionInSlice e i = T := by
  dsimp only
  let a := SSet.yonedaEquiv b
  let A := pointRepresentable a
  let R := fatHemisphereSourceInSlice e i
  let j : (Δ[0] : SSet.{u}) ⟶ A.left := SSet.const (overcategoryVertex (Edge.id a))
  have hj : j ≫ A.hom = b := by
    change _ ≫ simplicialOvercategoryProjection (pointClass a) = b
    rw [pointProjection_edge, pointClass, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hp : rightFibrations R.hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback
      (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e))
      (fatHemisphereSourceEvaluation_rightFibrations e i)
  let sq : CommSq s.left j R.hom A.hom := ⟨(CategoryTheory.Over.w s).trans hj.symm⟩
  let : sq.HasLift := ((overcategoryVertex_id_final a).rightAnodyneExtensions_point _ hp).sq_hasLift sq
  let S : A ⟶ R := Over.homMk sq.lift sq.fac_right
  refine ⟨S, S ≫ fatHemisphereRestrictionInSlice e i, sq.fac_left, ?_, rfl⟩
  rw [Over.comp_left, ← Category.assoc, show j ≫ S.left = s.left from sq.fac_left,
    ← Over.comp_left, h]

set_option maxHeartbeats 800000 in
/-- A prescribed coherent interval on the identity probe extends to a
coherent prism on *every* probe, preserving both given maps and the entire
base. The prescribed interval itself is retained as a face. -/
theorem exists_representedPrism_of_identityInterval
    {S : SSet.{u}} [S.Quasicategory] {a : S _⦋0⦌} {R : Over S}
    (hR : rightFibrations R.hom) (f g : pointRepresentable a ⟶ R)
    (W : (Δ[0] : SSet.{u}) ⊗ ProbeInterval ⟶ R.left)
    (h₀ : endInclusion _ SSet.coherentIso.x₀ ≫ W =
      SSet.const (overcategoryVertex (Edge.id a)) ≫ f.left)
    (h₁ : endInclusion _ SSet.coherentIso.x₁ ≫ W =
      SSet.const (overcategoryVertex (Edge.id a)) ≫ g.left)
    (hb : W ≫ R.hom = fst _ _ ≫ pointClass a) :
    ∃ H : (pointRepresentable a).left ⊗ ProbeInterval ⟶ R.left,
      endInclusion _ SSet.coherentIso.x₀ ≫ H = f.left ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = g.left ∧
      (SSet.const (overcategoryVertex (Edge.id a)) ▷ ProbeInterval) ≫ H = W ∧
      H ≫ R.hom = fst _ _ ≫ (pointRepresentable a).hom := by
  let A := pointRepresentable a
  let j : (Δ[0] : SSet.{u}) ⟶ A.left := SSet.const (overcategoryVertex (Edge.id a))
  have hj : rightAnodyneExtensions j := (overcategoryVertex_id_final a).rightAnodyneExtensions_point
  have hp : j ≫ A.hom = pointClass a := pointProjection_edge (Edge.id a)
  let k := coherentEndpoints.{u}
  let : Mono k := coherentEndpoints_mono
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j k
  let v : A.left ⊗ twoPoints.{u} ⟶ R.left :=
    { app d := ↾fun uv ↦ if uv.2.down then g.left.app d uv.1 else f.left.app d uv.1
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨v⟩⟩
        cases v
        · exact ConcreteCategory.congr_hom (f.left.naturality φ) x
        · exact ConcreteCategory.congr_hom (g.left.naturality φ) x }
  have hv : (j ▷ twoPoints.{u}) ≫ v = ((Δ[0] : SSet.{u}) ◁ k) ≫ W := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨b⟩⟩
    cases b
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x).symm
  let w := P.isPushout.desc v W hv
  have hl : P.inl ≫ P.ι = A.left ◁ k := P.inl_ι
  have hr : P.inr ≫ P.ι = j ▷ ProbeInterval := P.inr_ι
  let sq : CommSq w P.ι R.hom (fst _ _ ≫ A.hom) := ⟨by
    apply P.isPushout.hom_ext
    · rw [reassoc_of% (P.isPushout.inl_desc v W hv), reassoc_of% hl, whiskerLeft_fst_assoc]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, ⟨b⟩⟩
      cases b
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Over.w f) d) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Over.w g) d) x
    · rw [reassoc_of% (P.isPushout.inr_desc v W hv), reassoc_of% hr, whiskerRight_fst_assoc, hb, hp]⟩
  let eP : Arrow.mk P.ι ≅ Arrow.mk P.flipTensor.ι :=
    Arrow.isoMk (Iso.refl _) (β_ _ _)
  have hLift : HasLiftingProperty P.ι R.hom :=
    (HasLiftingProperty.iff_of_arrow_iso_left eP _).2
      (rightAnodyneExtensions_cartesianPushoutProduct hj P.flipTensor _ hR)
  let : sq.HasLift := hLift.sq_hasLift sq
  have hEnds : (A.left ◁ k) ≫ sq.lift = v := by
    rw [← hl, Category.assoc, sq.fac_left, P.isPushout.inl_desc]
  have he (b : Bool) : endInclusion A.left (if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) ≫
      sq.lift = (if b then g.left else f.left) := by
    let l : A.left ⟶ A.left ⊗ twoPoints.{u} := lift (𝟙 A.left) { app _ := ↾fun _ ↦ ULift.up b }
    have hl' : l ≫ (A.left ◁ k) =
        endInclusion A.left (if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [l]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        cases b <;> rfl
    rw [← hl', Category.assoc, hEnds]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    cases b <;> rfl
  exact ⟨sq.lift, he false, he true, by rw [← hr, Category.assoc, sq.fac_left, P.isPushout.inr_desc],
    sq.fac_right⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
