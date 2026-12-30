module

import all HigherToposTheory.Chapter6.OriginalHemisphereBoundaryAssembly
import all HigherToposTheory.Chapter6.OriginalHemisphereMarkedEquator
import HigherToposTheory.Chapter6.OriginalHemisphereFinalEquator

/-!
# Intrinsic absolute-equator reduction and boundary comparison assembly

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). On the equator
leg of the relative boundary, the deformed absolute restriction defines an
intrinsic class independent of the extension `tAbs` of the joined evaluation
and independent of the target mark `T`. Combining `absoluteEquator_prism_iff`,
`exists_strictMarkedEquator`, and `liftedStrictMarkedEquator` with the
joint-cone finality assembly `exists_originalHemisphereIdentityComparison_of_jointFinal`
reduces the general lower marked restriction equality for arbitrary `i : ℕ`
(without terminality) to the single intrinsic chart comparison between the
lifted absolute equator class and the strict restriction-inclusion composite,
and discharges it unconditionally whenever a categorical-equivalence target
mark `T₀` carries a marked restriction edge or prism from `s` (in particular
unconditionally at `SphereTruncation.ofFinalZero`).
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section IntrinsicEquatorClass

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- The intrinsic class in `HomotopyCategory (boundarySlice e)` obtained by
deforming `s ≫ fatHemisphereRestrictionInSlice e i` onto the native joined
equator cone and evaluating at the last vertex of `υ`. -/
def liftedAbsoluteEquatorClass
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    HomotopyCategory.mk a ⟶ HomotopyCategory.mk (overcategoryVertex υ.evaluation) :=
  HomotopyCategory.homMk
    (readPoint ((exists_absoluteRestriction e i s).choose ≫
      evaluatedSphereToRepresentable e i υ))

/-- The projected intrinsic absolute-equator class of `s` along `Q`. -/
def absoluteEquatorTransportClass
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    HomotopyCategory.mk (Q.app _ a) ⟶
      HomotopyCategory.mk (Q.app _ (overcategoryVertex υ.evaluation)) :=
  projectedPointClass Q
    ((exists_absoluteRestriction e i s).choose ≫
      evaluatedSphereToRepresentable e i υ)

theorem absoluteEquatorTransportClass_eq_map
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    absoluteEquatorTransportClass e i Q υ s =
      (mapHomotopyCategory Q).map (liftedAbsoluteEquatorClass e i υ s) := by
  change HomotopyCategory.homMk ((readPoint _).map Q) =
    (mapHomotopyCategory Q).map (HomotopyCategory.homMk (readPoint _))
  rw [mapHomotopyCategory_map_homMk]

/-- Every fat target evaluation extending the joined cone evaluation reads
the intrinsic projected absolute-equator class of `s`. -/
theorem projectedPointClass_eq_absoluteEquatorTransportClass
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (tAbs : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (htAbs : nativeJoinedLeg e i ≫ tAbs = evaluatedSphereToRepresentable e i υ) :
    projectedPointClass Q ((s ≫ fatHemisphereRestrictionInSlice e i) ≫ tAbs) =
      absoluteEquatorTransportClass e i Q υ s :=
  (exists_absoluteRestriction e i s).choose_spec.2.2 Q υ tAbs htAbs

/-- Every fat target evaluation extending the joined cone evaluation reads
the intrinsic lifted absolute-equator class in `HomotopyCategory (boundarySlice e)`. -/
theorem liftedPointClass_eq_liftedAbsoluteEquatorClass
    (υ : SphereTruncation (overcategoryVertex e) i)
    {a : (boundarySlice e) _⦋0⦌}
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (tAbs : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (htAbs : nativeJoinedLeg e i ≫ tAbs = evaluatedSphereToRepresentable e i υ) :
    HomotopyCategory.homMk (readPoint ((s ≫ fatHemisphereRestrictionInSlice e i) ≫ tAbs)) =
      liftedAbsoluteEquatorClass e i υ s := by
  unfold liftedAbsoluteEquatorClass
  have h := (exists_absoluteRestriction e i s).choose_spec.2.2 (𝟙 (boundarySlice e)) υ tAbs htAbs
  let F := mapHomotopyCategory (𝟙 (boundarySlice e))
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categoricalEquivalences.id_mem _)
  apply F.map_injective
  simpa only [F, mapHomotopyCategory_map_homMk] using! h

end IntrinsicEquatorClass

section EquatorReduction

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "bσ" => strictChartVertex J' (strictHemisphereTarget p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)
local notation "dσ" => strictChartVertex J' (strictEvaluatedEquator p i)

/-- Any constant-upper target mark `T` satisfying the inclusion-evaluation
mark equation evaluates on `chartIdentity aσ ≫ M.restriction ≫ T` as the
projected strict restriction composed with the inverse constant-upper
inclusion and `u`, for arbitrary `i : ℕ` without terminality. -/
theorem markedTargetRestriction_projectedClass
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
    (tAbs : fatHemisphereTargetInSlice eσ i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hMark : projectedRepresentedClass Qσ M.inclusion ≫
      projectedRepresentedClass Qσ (T ≫ tAbs) = projectedRepresentedClass Qσ u) :
    letI := projectedInclusion_isIso σ p q i J' M
    projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) =
      projectedRepresentedClass Qσ M.restriction ≫
        inv (projectedRepresentedClass Qσ M.inclusion) ≫
          projectedRepresentedClass Qσ u := by
  have := projectedInclusion_isIso σ p q i J' M
  have hT' : projectedRepresentedClass Qσ (T ≫ tAbs) =
      inv (projectedRepresentedClass Qσ M.inclusion) ≫ projectedRepresentedClass Qσ u := by
    apply (cancel_epi (projectedRepresentedClass Qσ M.inclusion)).1
    simpa only [IsIso.hom_inv_id_assoc] using hMark
  have hr := projectedRepresentedClass_comp Qσ M.restriction (T ≫ tAbs)
  rw [hT'] at hr
  simpa only [projectedRepresentedClass, Category.assoc] using hr

/-- Lifted version of `markedTargetRestriction_projectedClass` directly in
`HomotopyCategory (boundarySlice eσ)`, using `liftedStrictMarkedEquator`. -/
theorem markedTargetRestriction_liftedClass
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
    (tAbs : fatHemisphereTargetInSlice eσ i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hMark : projectedRepresentedClass Qσ M.inclusion ≫
      projectedRepresentedClass Qσ (T ≫ tAbs) = projectedRepresentedClass Qσ u) :
    letI := representedInclusion_isIso σ p q i J' M
    letI := strictTargetInclusionEdge_isIso p q i
    HomotopyCategory.homMk (readPoint ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs)) =
      HomotopyCategory.homMk (representedEdge M.restriction) ≫
        inv (HomotopyCategory.homMk (representedEdge M.inclusion)) ≫
          HomotopyCategory.homMk (representedEdge u) ∧
    HomotopyCategory.homMk (readPoint ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs)) =
      (mapHomotopyCategory J').map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
        HomotopyCategory.homMk (representedEdge u) :=
  liftedStrictMarkedEquator σ p q i J' M υ u
    (markedTargetRestriction_projectedClass σ p q i J' M υ u T tAbs hMark)

set_option maxHeartbeats 1400000 in
/-- General characterization of the lower marked restriction equality for
arbitrary `i : ℕ` without terminality: projected equality through `tAbs` is
equivalent to a based `HemisphereChartPrism` on `fatHemisphereTargetInSlice eσ i`
and to the intrinsic lifted or projected strict boundary class equation. -/
theorem lowerMarkedRestriction_eq_iff
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
    (tAbs : fatHemisphereTargetInSlice eσ i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (htAbs : nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ)
    (hAbs : categoricalEquivalences tAbs.left)
    (hMark : projectedRepresentedClass Qσ M.inclusion ≫
      projectedRepresentedClass Qσ (T ≫ tAbs) = projectedRepresentedClass Qσ u) :
    letI := projectedInclusion_isIso σ p q i J' M
    letI := strictTargetInclusionEdge_isIso p q i
    let w := s ≫ fatHemisphereRestrictionInSlice eσ i
    let b := chartIdentity aσ ≫ M.restriction ≫ T
    let δ := HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
      inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))
    (projectedPointClass Qσ (w ≫ tAbs) = projectedPointClass Qσ (b ≫ tAbs) ↔
      Nonempty (HemisphereChartPrism w b)) ∧
    (projectedPointClass Qσ (w ≫ tAbs) = projectedPointClass Qσ (b ≫ tAbs) ↔
      liftedAbsoluteEquatorClass eσ i υ s =
        (mapHomotopyCategory J').map δ ≫ HomotopyCategory.homMk (representedEdge u)) ∧
    (projectedPointClass Qσ (w ≫ tAbs) = projectedPointClass Qσ (b ≫ tAbs) ↔
      absoluteEquatorTransportClass eσ i Qσ υ s =
        projectedRepresentedClass Qσ M.restriction ≫
          inv (projectedRepresentedClass Qσ M.inclusion) ≫
            projectedRepresentedClass Qσ u) := by
  have := projectedInclusion_isIso σ p q i J' M
  have := strictTargetInclusionEdge_isIso p q i
  let w := s ≫ fatHemisphereRestrictionInSlice eσ i
  let b := chartIdentity aσ ≫ M.restriction ≫ T
  let δ := HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
    inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))
  let v := (exists_absoluteRestriction eσ i s).choose
  obtain ⟨⟨K⟩, _, hv⟩ := (exists_absoluteRestriction eσ i s).choose_spec
  have hw_proj : projectedPointClass Qσ (w ≫ tAbs) =
      absoluteEquatorTransportClass eσ i Qσ υ s :=
    projectedPointClass_eq_absoluteEquatorTransportClass eσ i Qσ υ s tAbs htAbs
  have hb_proj : projectedPointClass Qσ (b ≫ tAbs) =
      projectedRepresentedClass Qσ M.restriction ≫
        inv (projectedRepresentedClass Qσ M.inclusion) ≫
          projectedRepresentedClass Qσ u :=
    markedTargetRestriction_projectedClass σ p q i J' M υ u T tAbs hMark
  have h1 : projectedPointClass Qσ (w ≫ tAbs) = projectedPointClass Qσ (b ≫ tAbs) ↔
      Nonempty (HemisphereChartPrism w b) := by
    rw [absoluteEquator_prism_iff σ i υ w b v K tAbs htAbs hAbs,
      ← hv Qσ υ tAbs htAbs]
  have h3 : projectedPointClass Qσ (w ≫ tAbs) = projectedPointClass Qσ (b ≫ tAbs) ↔
      absoluteEquatorTransportClass eσ i Qσ υ s =
        projectedRepresentedClass Qσ M.restriction ≫
          inv (projectedRepresentedClass Qσ M.inclusion) ≫
            projectedRepresentedClass Qσ u := by
    rw [hw_proj, hb_proj]
  refine ⟨h1, ?_, h3⟩
  have hw_lift : HomotopyCategory.homMk (readPoint (w ≫ tAbs)) =
      liftedAbsoluteEquatorClass eσ i υ s :=
    liftedPointClass_eq_liftedAbsoluteEquatorClass eσ i υ s tAbs htAbs
  have hb_lift : HomotopyCategory.homMk (readPoint (b ≫ tAbs)) =
      (mapHomotopyCategory J').map δ ≫ HomotopyCategory.homMk (representedEdge u) :=
    (markedTargetRestriction_liftedClass σ p q i J' M υ u T tAbs hMark).2
  let F := mapHomotopyCategory Qσ
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
  rw [← hw_lift, ← hb_lift]
  constructor
  · intro he
    apply F.map_injective
    simpa only [F, mapHomotopyCategory_map_homMk] using! he
  · intro he
    have he' := congrArg F.map he
    simpa only [F, mapHomotopyCategory_map_homMk] using! he'

set_option maxHeartbeats 2400000 in
/-- Unconditional boundary comparison assembly for arbitrary `i : ℕ` (without
terminality) from joint-cone finality and the intrinsic absolute-equator
class equation `liftedAbsoluteEquatorClass eσ i υ s = (mapHomotopyCategory J').map δ ≫ equator.hom`. -/
theorem exists_originalHemisphereBoundaryAssembly_of_equatorClass
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct eσ τ}
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation))
    (heqClass : letI := strictTargetInclusionEdge_isIso p q i
      liftedAbsoluteEquatorClass eσ i υ s =
        (mapHomotopyCategory J').map
          (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
            inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
          equator.hom) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorMap : pointRepresentable dσ ⟶ nativeTargetCones eσ i)
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      projectedRepresentedClass Qσ m =
        (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (M.product ≫ m ≫ nativeSourceLeg eσ i τ P) S) ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
        (chartIdentity aσ ≫ M.restriction ≫ T)) ∧
      M.inclusion ≫ T = equatorMap ≫ nativeJoinedLeg eσ i ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      categoricalEquivalences tAbs.left ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      categoricalEquivalences t.left ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) =
        projectedRepresentedClass Qσ M.product ≫
          (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ≫
          HomotopyCategory.homMk (triangleBoundaryEdge σ i τ P υ) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map Qσ) =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory F).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ F) ≫
          HomotopyCategory.homMk B.boundary ∧
      L ≫ (fatHemisphereTargetInSlice eσ i).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) ∧
      ∃ k : nativeTargetCones eσ i ⟶ nativeTargetCones eσ i,
        categoricalEquivalences k.left ∧ Nonempty (HemisphereChartPrism
          (equatorMap ≫ k ≫ evaluatedSphereToRepresentable eσ i υ ≫ W.target) M.inclusion) := by
  intro γ
  have := strictTargetInclusionEdge_isIso p q i
  obtain ⟨hγ, m, u, equatorMap, S, T, tAbs, t, hmCat, hmClass, hms, hSmark, hKSs, hT,
    huClass, hAbs, htAbs, htCat, ht, hMark, hImp⟩ :=
    exists_originalHemisphereIdentityComparison_of_jointFinal σ p q i J' M s hs υ B
      CX CY hJ' sphere equator
  obtain ⟨hiffPrism, hiffLift, _⟩ :=
    lowerMarkedRestriction_eq_iff σ p q i J' M υ s u T tAbs htAbs hAbs hMark
  have hLower : projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) := by
    apply hiffLift.2
    rw [huClass]
    exact heqClass
  have hPrism : Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
      (chartIdentity aσ ≫ M.restriction ≫ T)) :=
    hiffPrism.1 hLower
  obtain ⟨hRestr, hUnit, L, W, hL, hL₁, hL₀, hWs, hk⟩ := hImp hLower
  exact ⟨hγ, m, u, equatorMap, S, T, tAbs, t, L, W, hmCat, hmClass, hms, hSmark, hKSs,
    hPrism, hT, huClass, hAbs, htAbs, htCat, ht, hLower, hRestr, hUnit, hL, hL₁, hL₀, hWs, hk⟩

set_option maxHeartbeats 2400000 in
/-- Any categorical-equivalence target mark `T₀` admitting a prism (or marked
edge over `representedEdge M.restriction`) from `s ≫ fatHemisphereRestrictionInSlice eσ i`
automatically selects an equator evaluation isomorphism `dσ ≅ overcategoryVertex υ.evaluation`
that discharges the lower marked restriction equality and the full boundary
comparison for arbitrary `i : ℕ` without terminality. -/
theorem exists_originalHemisphereBoundaryAssembly_of_targetMark
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct eσ τ}
    [Y.KanComplex] [Z.KanComplex]
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    (υ : SphereTruncation (overcategoryVertex eσ) i)
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (T₀ : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
    (hT₀ : categoricalEquivalences T₀.left)
    (K₀ : HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
      (chartIdentity aσ ≫ M.restriction ≫ T₀)) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation))
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorMap : pointRepresentable dσ ⟶ nativeTargetCones eσ i)
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ i)
        (chartIdentity aσ ≫ M.restriction ≫ T)) ∧
      M.inclusion ≫ T = equatorMap ≫ nativeJoinedLeg eσ i ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map Qσ) =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory F).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ F) ≫
          HomotopyCategory.homMk B.boundary ∧
      L ≫ (fatHemisphereTargetInSlice eσ i).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  intro γ
  have := representedInclusion_isIso σ p q i J' M
  have := strictTargetInclusionEdge_isIso p q i
  have hιCat : categoricalEquivalences M.inclusion.left :=
    representedEdge_categorical_of_isIso M.inclusion inferInstance
  obtain ⟨tAbs₀, htAbs₀, hAbs₀⟩ := exists_fatTargetEvaluation_onJoinedCone eσ i υ
  let u₀ := M.inclusion ≫ T₀ ≫ tAbs₀
  have hu₀Cat : categoricalEquivalences u₀.left :=
    categoricalEquivalences.comp_mem _ _ hιCat
      (categoricalEquivalences.comp_mem _ _ hT₀ hAbs₀)
  let : IsIso (HomotopyCategory.homMk (representedEdge u₀)) :=
    representedEdge_isIso u₀ hu₀Cat
  let equator := asIso (HomotopyCategory.homMk (representedEdge u₀))
  have hMark₀ : projectedRepresentedClass Qσ M.inclusion ≫
      projectedRepresentedClass Qσ (T₀ ≫ tAbs₀) = projectedRepresentedClass Qσ u₀ :=
    (projectedRepresentedClass_comp Qσ M.inclusion (T₀ ≫ tAbs₀)).symm
  obtain ⟨hiffPrism, hiffLift, _⟩ :=
    lowerMarkedRestriction_eq_iff σ p q i J' M υ s u₀ T₀ tAbs₀ htAbs₀ hAbs₀ hMark₀
  have heqClass : liftedAbsoluteEquatorClass eσ i υ s =
      (mapHomotopyCategory J').map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
        equator.hom :=
    hiffLift.1 (hiffPrism.2 ⟨K₀⟩)
  obtain ⟨hγ, m, u, equatorMap, S, T, tAbs, t, L, W, hmCat, _, hms, _, hKSs, hPrism, hT,
    huClass, _, htAbs, _, ht, hLower, _, hUnit, hL, hL₁, hL₀, hWs, _⟩ :=
    exists_originalHemisphereBoundaryAssembly_of_equatorClass σ p q i J' M s hs υ B
      CX CY hJ' sphere equator heqClass
  exact ⟨hγ, equator, m, u, equatorMap, S, T, tAbs, t, L, W, hmCat, hms, hKSs, hPrism, hT,
    huClass, htAbs, ht, hLower, hUnit, hL, hL₁, hL₀, hWs⟩

end EquatorReduction

section FinalZeroAssembly

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] [Y.KanComplex] [Z.KanComplex]
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "a₀" => strictChartVertex J' (strictHemisphereSource p q 0)
local notation "b₀" => strictChartVertex J' (strictHemisphereTarget p q 0)
local notation "c₀" => strictChartVertex J' (strictSourceProduct p q 0)
local notation "d₀" => strictChartVertex J' (strictEvaluatedEquator p 0)

set_option maxHeartbeats 2400000 in
/-- At a final composing edge, `SphereTruncation.ofFinalZero` discharges both
the equator isomorphism and the intrinsic absolute-equator class equation
unconditionally, requiring no supplied equator truncation or vertex equality. -/
theorem exists_finalZero_originalHemisphereBoundaryAssembly
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct eσ τ}
    (M : OriginalStrictHemisphereDiagram σ p q 0 J')
    (s : Over.mk (pointClass a₀) ⟶ fatHemisphereSourceInSlice eσ 0)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ 0 a₀ s)))
    (he : IsFinal _ (overcategoryVertex eσ))
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P (SphereTruncation.ofFinalZero he) F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (hterm : IsTerminal (HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator p 0))))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q 0)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let υ := SphereTruncation.ofFinalZero he
    let d := overcategoryVertex (Edge.id (overcategoryVertex eσ))
    let γ := fixedSphereTransportClass σ p q 0 J' (P := P) M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (m : pointRepresentable c₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (S : pointRepresentable a₀ ⟶ fatHemisphereSourceInSlice eσ 0)
      (T : pointRepresentable b₀ ⟶ fatHemisphereTargetInSlice eσ 0)
      (tAbs t : fatHemisphereTargetInSlice eσ 0 ⟶ pointRepresentable d)
      (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ 0).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ 0 τ P υ) M.restriction),
      let η := transportMateComponent σ p q 0 B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport σ p q 0 J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity a₀ ≫ S) s) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice eσ 0)
        (chartIdentity a₀ ≫ M.restriction ≫ T)) ∧
      nativeJoinedLeg eσ 0 ≫ tAbs = evaluatedSphereToRepresentable eσ 0 υ ∧
      thinToFatTargetInSlice eσ 0 ≫ t = (targetRepresentableComparisonData eσ 0 υ).val ∧
      projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ 0) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity a₀ ≫ M.restriction ≫ T) ≫ tAbs) ∧
      projectedPointClass Qσ ((chartIdentity a₀ ≫ M.restriction ≫ T) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map Qσ) =
        projectedRepresentedClass Qσ M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source σ p q (i := 0) CX J' hJ').symm) ≫
          η.hom ≫ (mapHomotopyCategory F).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ F) ≫
          HomotopyCategory.homMk B.boundary ∧
      L ≫ (fatHemisphereTargetInSlice eσ 0).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L =
        (chartIdentity a₀ ≫ S ≫ fatHemisphereRestrictionInSlice eσ 0).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity b₀ ≫ T).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) := by
  intro υ d γ
  have := strictTargetInclusionEdge_isIso p q 0
  have hd_proj : IsFinal _ ((Qσ).app _ d) :=
    (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
      (triangleBoundaryProjection_trivialKanFibrations σ) d).1 (isFinal_overcategoryVertex_id _)
  obtain ⟨c⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hd_proj)).isTerminal_homotopyCategory
  obtain ⟨equator⟩ := originalStrictEquatorEvaluationIso σ p 0 CX J' hJ' υ (hterm.uniqueUpToIso c)
  let Fq := mapHomotopyCategory Qσ
  let : Fq.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
  have heqClass : liftedAbsoluteEquatorClass eσ 0 υ s =
      (mapHomotopyCategory J').map
        (HomotopyCategory.homMk (strictRestrictionEdge p q 0) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q 0))) ≫
        equator.hom :=
    Fq.map_injective (c.hom_ext _ _)
  obtain ⟨hγ, m, _, _, S, T, tAbs, t, L, W, hmCat, _, hms, _, hKSs, hPrism, _, _, _,
    htAbs, _, ht, hLower, _, hUnit, hL, hL₁, hL₀, hWs, _⟩ :=
    exists_originalHemisphereBoundaryAssembly_of_equatorClass σ p q 0 J' M s hs υ B
      CX CY hJ' sphere equator heqClass
  exact ⟨hγ, m, S, T, tAbs, t, L, W, hmCat, hms, hKSs, hPrism, htAbs, ht, hLower,
    hUnit, hL, hL₁, hL₀, hWs⟩

end FinalZeroAssembly

end

end HigherToposTheory.RelativeHomotopyBoundary
