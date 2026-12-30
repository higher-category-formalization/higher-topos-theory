module

import all HigherToposTheory.Chapter6.OriginalHemisphereRetainedCylinder
import HigherToposTheory.Chapter5.AdjunctionNaturalEquivalence

/-!
# Joint evaluation for the strict hemisphere source

HTT Remark 6.5.1.5, printed p. 660. At the strict source one must retain
both the first leg to `X` and the family on the sphere. The latter alone
only sees the projection to the relative cotensor. The two legs together
have the lifting property against every inclusion of parameters. We also
identify both legs at the start of the retained Cartesian transport and
show that they have a common moving apex throughout the transport.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section StrictJoint

open KanSliceBaseChange SplitUniverseQuillen
open CategoryTheory.MonoidalClosed

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {X Y Z T T' : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q] (i : ℕ)

omit [Fibration q] in
/-- Normalizing the point cotensors and interchanging the pullback factors
preserves the trivial fibration, not just the weak equivalence. -/
theorem strictJointComparison_trivialFibrations :
    trivialFibrations SSet.{u} (strictSourcePullbackComparison p q i).left := by
  dsimp only [strictSourcePullbackComparison, Over.homMk_left]
  exact (trivialFibrations SSet.{u}).comp_mem _ _ (trivialFibrations_sourceComparison p q i)
    ((trivialFibrations SSet.{u}).of_isIso _)

private theorem parameter_mono (B : SSet.{u}) (j : T ⟶ T') [Mono j] : Mono (B ◁ j) := by
  constructor
  intro C f g h
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, whiskerLeft_fst] using congrArg (· ≫ fst B T') h
  · apply (cancel_mono j).mp
    simpa only [Category.assoc, whiskerLeft_snd] using congrArg (· ≫ snd B T') h

variable (A : KanSlice Z)

/-- Decode a sphere family with parameters as a map into the strict
relative cotensor, with the same object over `Z` as apex. -/
private def upperApexEquiv (T : SSet.{u}) :
    (T ⊗ Sphere i ⟶ sliceEnrichedMapping A.val (midBoundaryObj q).val) ≃
      ((sliceSimplicialTensor Z T).obj A.val ⟶ (strictCotensor q (Sphere i)).val) where
  toFun y := sliceSimplicialMappingHomEquiv A.val _ T
    (curry ((β_ T (Sphere i)).inv ≫ y) ≫ (relativeCotensorMappingIso q (Sphere i) A.val).inv)
  invFun n := (β_ T (Sphere i)).hom ≫ uncurry
    ((sliceSimplicialMappingHomEquiv A.val _ T).symm n ≫ (relativeCotensorMappingIso q (Sphere i) A.val).hom)
  left_inv y := by
    dsimp only
    rw [Equiv.symm_apply_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry,
      Iso.hom_inv_id_assoc]
  right_inv n := by
    dsimp only
    rw [Iso.inv_hom_id_assoc, curry_uncurry, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Equiv.apply_symm_apply]

omit [Fibration p] in
private theorem upperApexEquiv_strictSphere (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom) :
    (upperApexEquiv q i A T (strictSphereEnriched p q A i m hm)).left =
      m ≫ (strictSourcePullbackComparison p q i).left ≫ pullback.fst (normalizedSphereEvaluation q i) p := by
  rw [strictSphereEnriched_eq_upperCotensor]
  dsimp only [upperApexEquiv, Equiv.coe_fn_mk]
  rw [Iso.inv_hom_id_assoc, curry_uncurry, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    strictSphereApexProbe, Equiv.apply_symm_apply]
  rfl

private theorem upperApexEquiv_parameter (j : T ⟶ T')
    (y : T' ⊗ Sphere i ⟶ sliceEnrichedMapping A.val (midBoundaryObj q).val) :
    (upperApexEquiv q i A T ((j ▷ Sphere i) ≫ y)).left =
      (A.val.left ◁ j) ≫ (upperApexEquiv q i A T' y).left := by
  have h : (β_ T (Sphere i)).inv ≫ (j ▷ Sphere i) =
      (Sphere i ◁ j) ≫ (β_ T' (Sphere i)).inv := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro v
    rfl
  dsimp only [upperApexEquiv, Equiv.coe_fn_mk]
  rw [reassoc_of% h, curry_natural_left, Category.assoc,
    sliceSimplicialMappingHomEquiv_comp_parameter]
  rfl

private theorem jointComparison_snd :
    (strictSourcePullbackComparison p q i).left ≫ pullback.snd (normalizedSphereEvaluation q i) p =
      (universalLast p q i).left := Over.w (strictSourcePullbackComparison p q i)

set_option maxHeartbeats 900000 in
/-- Relative joint universality for every probe over `Z`. Prescribe an
extension of each leg, compatible at the last vertex. A partial lift on
any subcomplex of parameters extends with both legs exactly as prescribed. -/
theorem exists_strictJointExtension (j : T ⟶ T') [Mono j]
    (m : A.val.left ⊗ T ⟶ liftedSphere p q i)
    (hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom)
    (x : A.val.left ⊗ T' ⟶ X) (hx : x ≫ p ≫ q = fst _ _ ≫ A.val.hom)
    (y : T' ⊗ Sphere i ⟶ sliceEnrichedMapping A.val (midBoundaryObj q).val)
    (hw : (upperApexEquiv q i A T' y).left ≫ normalizedSphereEvaluation q i = x ≫ p)
    (hjx : (A.val.left ◁ j) ≫ x = m ≫ (universalLast p q i).left)
    (hjy : (j ▷ Sphere i) ≫ y = strictSphereEnriched p q A i m hm) :
    ∃ (n : A.val.left ⊗ T' ⟶ liftedSphere p q i)
      (hn : n ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom),
      (A.val.left ◁ j) ≫ n = m ∧ n ≫ (universalLast p q i).left = x ∧
      strictSphereEnriched p q A i n hn = y := by
  let c : liftedSphere p q i ⟶ pullback (normalizedSphereEvaluation q i) p :=
    (strictSourcePullbackComparison p q i).left
  let b := pullback.lift _ _ hw
  have sq : CommSq m (A.val.left ◁ j) c b := by
    constructor
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, show b ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ hw,
        ← upperApexEquiv_parameter, hjy, upperApexEquiv_strictSphere]
    · rw [Category.assoc, Category.assoc, show b ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ hw,
        hjx, ← jointComparison_snd]
  have hc := strictJointComparison_trivialFibrations p q i
  rw [← cofibrations_rlp] at hc
  let : HasLiftingProperty (A.val.left ◁ j) c := hc _ ((cofibration_iff _).mp
    ((SSet.modelCategoryQuillen.cofibration_iff _).mpr (parameter_mono _ j)))
  have hx' : sq.lift ≫ (universalLast p q i).left = x := by
    rw [← jointComparison_snd, ← Category.assoc, sq.fac_right]
    exact pullback.lift_snd _ _ hw
  have hn : sq.lift ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom := by
    rw [← hx, ← hx', Category.assoc]
    rfl
  refine ⟨sq.lift, hn, sq.fac_left, hx', ?_⟩
  apply (upperApexEquiv q i A T').injective
  apply Over.OverMorphism.ext
  rw [upperApexEquiv_strictSphere, ← Category.assoc, sq.fac_right]
  exact pullback.lift_fst _ _ hw

/-- Decode the sphere coordinate of the identity probe and remove its
terminal parameter. -/
private def identitySphereLeg : (universalSource p q i).val.left ⟶ relativeCotensor q (Sphere i) :=
  let A := universalSource p q i
  lift (𝟙 A.val.left) (stdSimplex.isTerminalObj₀.from _) ≫
    (upperApexEquiv q i A (Δ[0] : SSet.{u})
      (strictSphereEnriched p q A i (fst _ _) rfl)).left

/-- The joint map read off from the two actual legs of the identity probe. -/
theorem strictJointIdentity :
    ∃ w : identitySphereLeg p q i ≫ normalizedSphereEvaluation q i = (universalLast p q i).left ≫ p,
      pullback.lift _ _ w = (strictSourcePullbackComparison p q i).left ∧
      trivialFibrations SSet.{u} (pullback.lift _ _ w) := by
  have hy : identitySphereLeg p q i =
      (strictSourcePullbackComparison p q i).left ≫ pullback.fst (normalizedSphereEvaluation q i) p := by
    rw [identitySphereLeg, upperApexEquiv_strictSphere, lift_fst_assoc, Category.id_comp]
  have w : identitySphereLeg p q i ≫ normalizedSphereEvaluation q i = (universalLast p q i).left ≫ p := by
    rw [hy, Category.assoc, pullback.condition, ← Category.assoc, jointComparison_snd]
  have he : pullback.lift _ _ w = (strictSourcePullbackComparison p q i).left := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ w).trans hy
    · exact (pullback.lift_snd _ _ w).trans (jointComparison_snd p q i).symm
  exact ⟨w, he, he.symm ▸ strictJointComparison_trivialFibrations p q i⟩

private theorem fatLastTriangle_apex :
    fatJoinInl _ _ ≫ fatLastTriangle.{u} = stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  dsimp only [fatLastTriangle]
  rw [fatJoinInl_comparison_assoc, simplicialJoinStdIso_inl]
  change _ = stdSimplex.map (SimplexCategory.δ _) ≫ stdSimplex.map (SimplexCategory.δ _)
  rw [← stdSimplex.map_comp]
  apply congrArg SSet.stdSimplex.map
  decide

/-- The first edge and the sphere cone share their entire apex path. -/
theorem retainedJointCylinder_apex {D : SSet.{u}}
    (U : (Δ[1] : SSet.{u}) ⊗ coherentIso ⟶ D)
    (t : (Δ[2] : SSet.{u}) ⊗ coherentIso ⟶ D)
    (G : fatJoin (Δ[0] : SSet.{u}) (Sphere i) ⊗ coherentIso ⟶ D)
    (htu : (stdSimplex.δ (2 : Fin 3) ▷ coherentIso.{u}) ≫ t = U)
    (hg : (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u}) ≫
          (fatLastTriangle ▷ coherentIso.{u}) ≫ t) :
    (fatJoinInl _ (Sphere i) ▷ coherentIso.{u}) ≫ G =
      (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u}) ≫ U := by
  have h := congrArg ((fatJoinInl _ _ ▷ coherentIso.{u}) ≫ ·) hg
  rw [← comp_whiskerRight_assoc, fatJoin.inl_map, Category.id_comp,
    ← comp_whiskerRight_assoc (fatJoinInl _ _ ) (fatJoin.map _ _), fatJoin.inl_map, Category.id_comp,
    ← comp_whiskerRight_assoc _ fatLastTriangle, fatLastTriangle_apex, comp_whiskerRight_assoc, htu] at h
  exact h

end StrictJoint

section AmbientChart

open BifibrantSliceMappingComparison MonoidalClosed SimplicialSquareGluing
open BifibrantSliceNerve KanAmbientComparison KanSliceBaseChange SplitUniverseQuillen

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

set_option maxHeartbeats 2500000 in
/-- The retained moving triangle and sphere cone start at the two legs
of the same strict trivial fibration. The conclusion keeps the entire
last-vertex triangle, not just the path of its apex. -/
theorem CommonKanTriangle.exists_originalHemisphereJointCylinder
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    let : Fibration (p ≫ q) := (fibration_iff _).2 ((fibrations SSet.{u}).comp_mem _ _
      ((fibration_iff _).1 R.pFibration) ((fibration_iff _).1 R.qFibration))
    let A := (kanPostcompose (p ≫ q)).obj (strictHemisphereSource p q i)
    let m := fst A.val.left (Δ[0] : SSet.{u})
    let hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom := rfl
    let family := strictSphereEnriched p q A i m hm
    let cone := coherentFamilyCone (A := A) (C := midBoundaryObj q) CZ
      ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i + 1)) family)
    ∃ (a₀ : (boundarySlice e₀) _⦋0⦌)
      (U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (T : (Δ[2] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (G : fatJoin (Δ[0] : SSet.{u+1}) (Sphere i) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i),
      (∃ w : identitySphereLeg p q i ≫ normalizedSphereEvaluation q i = (universalLast p q i).left ≫ p,
        pullback.lift _ _ w = (strictSourcePullbackComparison p q i).left ∧
        trivialFibrations SSet.{u} (pullback.lift _ _ w)) ∧
      transportEnd _ coherentIso.x₀ ≫ U = (strictSliceNerveEdge (universalLast p q i)).val ≫ CZ ∧
      (fatJoinInl _ (Sphere i) ▷ coherentIso.{u+1}) ≫ G =
        (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ U ∧
      strictHemisphereLastPoint p q i CZ a₀ ∧
      ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U ≫
          simplicialOvercategoryProjection (pointClass z) =
        replacementSquareOf R.jX Hc
          (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
      leftCylinderEndpoint 1 (Δ[1] : SSet.{u+1}) ≫ ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ W =
        SSet.yonedaEquiv.symm (triangleEdgeInSlice R.right).edge ∧
      transportEnd _ coherentIso.x₀ ≫ T = nativeLastTriangle e₀ a₀ ∧
      transportEnd _ coherentIso.x₁ ≫ T = nativeLastTriangle e a ∧
      (stdSimplex.δ (2 : Fin 3) ▷ coherentIso.{u+1}) ≫ T = U ∧
      (stdSimplex.δ (0 : Fin 3) ▷ coherentIso.{u+1}) ≫ T = W ∧
      (fatJoin.map (𝟙 _) (sphereLast i) ▷ coherentIso.{u+1}) ≫ G =
        (fatJoin.map (𝟙 _) (stdSimplex.δ (0 : Fin 2)) ▷ coherentIso.{u+1}) ≫
          (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T ∧
      (fatJoinInr _ (Sphere i) ▷ coherentIso.{u+1}) ≫ G =
        ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
          coherentIso.{u+1}) ≫ W ∧
      transportEnd _ coherentIso.x₀ ≫ G = cone ∧
      transportEnd _ coherentIso.x₁ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Sphere i ⟶ _) _
          (sphereCoordinate e i a s)).val ∧
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphereCoordinate e i a s ≫ sphereUp (y := overcategoryVertex g) i := by
  intro hp hq p q CZ e₀ e a hpq A m hm family cone
  obtain ⟨a₀, U, W, T, G, s, ha, hπ, hr, ht₀, ht₁, hU, hW, hg, hb, h₀, h₁, rest⟩ :=
    R.exists_originalHemisphereEvaluatedCylinder σ i F Hc hHc J' hJ'
  refine ⟨a₀, U, W, T, G, s, strictJointIdentity p q i, ?_,
    retainedJointCylinder_apex i U T G hU hg, ha, hπ, hr, ht₀, ht₁, hU, hW, hg, hb, ?_, h₁, rest⟩
  · rw [← hU, transportEnd_natural_assoc, ht₀]
    exact strictHemisphereIdentity_firstEdge p q i CZ a₀ ha
  · dsimp only [cone, family]
    rw [strictSphereEnriched_eq_upperCotensor]
    exact h₀

end AmbientChart

end

end HigherToposTheory.RelativeHomotopyBoundary
