module

import all HigherToposTheory.Chapter6.OriginalHemisphereLastVertexTransport
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictCotensorFinality
import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# The marked product at the source of the original hemisphere restriction

The marked source is a thin lift of the native product pair. All point
comparisons take place over the identity of the source in the original
iterated slice.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section Cotensor

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev chartPoint := (Δ[0] : SSet.{u+1})
private abbrev I := SSet.coherentIso.{u+1}
private abbrev sphereShape (n : ℕ) := SSet.uliftFunctor.{u+1,u}.obj (Equator.{u} n)

/-- Retain each endpoint cylinder and its evaluation as faces of a single
interval of whole cones. -/
structure StrictSphereConeComparison {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p]
    {D : SSet.{u+1}} (J : nerve Y ⟶ D) {b : D _⦋0⦌} {n : ℕ}
    (τ : SphereTruncation b n) where
  map : fatJoin I (sphereShape n) ⟶ D
  base : fatJoinInr I (sphereShape n) ≫ map = SSet.const b
  suppliedCylinder : fatLeftConeCylinder (sphereShape n) ≫
    fatJoin.map (SSet.const SSet.coherentIso.x₀ : chartPoint ⟶ I) (𝟙 _) ≫ map =
    ((equatorUniverseIso n).hom ▷ (Δ[1] : SSet.{u+1})) ≫ suppliedSphereCylinder τ
  strictCylinder : fatLeftConeCylinder (sphereShape n) ≫
    fatJoin.map (SSet.const SSet.coherentIso.x₁ : chartPoint ⟶ I) (𝟙 _) ≫ map =
    strictCotensorChartCylinder p (Equator.{u} n) J
  suppliedEvaluation : fatSphereFamilyAtLast n SSet.coherentIso.x₀ ≫ map =
    SSet.yonedaEquiv.symm τ.evaluation.edge
  strictEvaluation : fatSphereFamilyAtLast n SSet.coherentIso.x₁ ≫ map =
    SSet.yonedaEquiv.symm ((strictSliceEdge (strictCotensorEvaluation p
      (SSet.const (boundaryLastVertex n) : (Δ[0] : SSet.{u}) ⟶ Equator.{u} n))).map J).edge

set_option maxHeartbeats 800000 in
private theorem exists_strictSphereConeComparison
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {D : SSet.{u+1}} [D.Quasicategory]
    (J : nerve Y ⟶ D) (hJ : categoricalEquivalences J)
    {b : D _⦋0⦌} {n : ℕ} (τ : SphereTruncation b n)
    (hb : b = chartVertex J (fibrationObject p)) :
    Nonempty (StrictSphereConeComparison p J τ) := by
  obtain ⟨H, hbase, h₀, h₁⟩ := exists_suppliedSphereStrictCylinderComparison p J hJ τ hb
  refine ⟨⟨H, hbase, h₀, h₁, ?_, ?_⟩⟩
  · simp only [fatSphereFamilyAtLast, Category.assoc, h₀]
    exact suppliedSphereCylinder_liftedLastVertex τ
  · simp only [fatSphereFamilyAtLast, Category.assoc, h₁]
    exact strictCotensorChartCylinder_at p (SSet.const (boundaryLastVertex n)) J

/-- In the two ambient charts of the original triangle, read the supplied
upper sphere and the projection of the supplied equator. The lower
supplied face is the cylinder of `υ` followed by the original slice
projection, so both comparisons retain the evaluations of the original
cone choices. -/
theorem exists_originalSphereConeComparisons
    {D : SSet.{u+1}} [D.Quasicategory] {x y z : D _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h)
    {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    (CY : nerve Y ⟶ pointSlice D y) (CZ : nerve Z ⟶ pointSlice D z)
    (hY : categoricalEquivalences CY) (hZ : categoricalEquivalences CZ)
    (hy : overcategoryVertex f = chartVertex CY (fibrationObject p))
    (hz : overcategoryVertex g = chartVertex CZ (fibrationObject q))
    {i : ℕ} (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    ∃ (_upper : StrictSphereConeComparison q CZ τ)
      (equator : StrictSphereConeComparison p CY (triangleTargetSphere σ υ)),
      fatLeftConeCylinder (sphereShape i) ≫
        fatJoin.map (SSet.const SSet.coherentIso.x₀ : chartPoint ⟶ I) (𝟙 _) ≫ equator.map =
        ((equatorUniverseIso i).hom ▷ (Δ[1] : SSet.{u+1})) ≫
          suppliedSphereCylinder υ ≫ sphereSliceProjection g := by
  obtain ⟨upper⟩ := exists_strictSphereConeComparison q CZ hZ τ hz
  obtain ⟨equator⟩ := exists_strictSphereConeComparison p CY hY (triangleTargetSphere σ υ) hy
  exact ⟨upper, equator, by
    rw [equator.suppliedCylinder, suppliedSphereCylinder_triangleTargetSphere]⟩

private theorem exists_representedEquivalence_overProjectedIso
    {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (Q : D ⟶ E) (hQ : categoricalEquivalences Q) {a b : D _⦋0⦌}
    (v : HomotopyCategory.mk (Q.app _ a) ≅ HomotopyCategory.mk (Q.app _ b)) :
    ∃ m : pointRepresentable a ⟶ pointRepresentable b,
      categoricalEquivalences m.left ∧
      (mapHomotopyCategory Q).map (HomotopyCategory.homMk (representedEdge m)) = v.hom := by
  let F := mapHomotopyCategory Q
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hQ
  obtain ⟨m, hm, hclass⟩ := exists_representedEquivalence_of_iso (F.preimageIso v)
  refine ⟨m, hm, ?_⟩
  rw [hclass]
  exact F.map_preimage (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) v.hom

set_option maxHeartbeats 1000000 in
/-- Read the pullback mate at the strict upper cotensor apex, and compose
with the supplied upper evaluation comparison and native product
comparison. This is the projected product isomorphism used by the
strict provider. -/
private def strictProductProjectionIso
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}}
    (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration q] {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app _
      (strictChartVertex J' (strictSourceProduct p q i))) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation)) := by
  let A := strictEvaluatedSphere q i
  let a := sliceVertex A
  let Q := triangleBoundaryProjection σ
  have hv : (nervePullback p).app _ a = sliceVertex (strictSourceProduct p q i) := by
    apply (coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice X))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    change (kanPullback p).obj (a.obj _) = _
    rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  let η := (arrow_iso_of_areHomotopic mate (Edge.id a)).some
  have hleft : (nervePullback p ≫ CX).app _ a =
      Q.app _ (strictChartVertex J' (strictSourceProduct p q i)) := by
    change CX.app _ ((nervePullback p).app _ a) = (J' ≫ Q).app _ (sliceVertex _)
    rw [hJ', hv]
  let β : HomotopyCategory.mk (Q.app _ (strictChartVertex J' (strictSourceProduct p q i))) ≅
      HomotopyCategory.mk (F.app _ (strictChartVertex CY A)) :=
    eqToIso (congrArg HomotopyCategory.mk hleft.symm) ≪≫ Arrow.leftFunc.mapIso η
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  exact β ≪≫ (mapHomotopyCategory F).mapIso sphere ≪≫ (asIso (HomotopyCategory.homMk B.comparison)).symm

set_option maxHeartbeats 1300000 in
/-- Lift both specified evaluation isomorphisms through the projection
of the fixed source chart and retain their projected edge classes. -/
theorem exists_strictProductAndEquatorEvaluation
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}}
    (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q] {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator p i)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation))) :
    let Q := triangleBoundaryProjection σ
    let d := strictChartVertex J' (strictEvaluatedEquator p i)
    let hd : Q.app _ d = strictChartVertex CX (strictEvaluatedEquator p i) :=
      congrArg (fun J : nerve X ⟶ pointSlice spaces.{u} x ↦
        strictChartVertex J (strictEvaluatedEquator p i)) hJ'
    ∃ (productEval : pointRepresentable (strictChartVertex J' (strictSourceProduct p q i)) ⟶
          pointRepresentable (overcategoryVertex P.evaluation))
      (equatorEval : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
      categoricalEquivalences productEval.left ∧ categoricalEquivalences equatorEval.left ∧
      (mapHomotopyCategory Q).map (HomotopyCategory.homMk (representedEdge productEval)) =
        (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere).hom ∧
      (mapHomotopyCategory Q).map (HomotopyCategory.homMk (representedEdge equatorEval)) =
        (eqToIso (congrArg HomotopyCategory.mk hd) ≪≫ equator).hom := by
  dsimp only
  let Q := triangleBoundaryProjection σ
  have hQ := categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ)
  obtain ⟨productEval, hp, hpClass⟩ := exists_representedEquivalence_overProjectedIso Q hQ
    (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere)
  have hd : Q.app _ (strictChartVertex J' (strictEvaluatedEquator p i)) =
      strictChartVertex CX (strictEvaluatedEquator p i) :=
    congrArg (fun J : nerve X ⟶ pointSlice spaces.{u} x ↦
      strictChartVertex J (strictEvaluatedEquator p i)) hJ'
  obtain ⟨equatorEval, he, heClass⟩ := exists_representedEquivalence_overProjectedIso Q hQ
    (eqToIso (congrArg HomotopyCategory.mk hd) ≪≫ equator)
  exact ⟨productEval, equatorEval, hp, he, hpClass, heClass⟩

end Cotensor

section PointPrism

variable {S : SSet.{u}} [S.Quasicategory] {A B : Over S}
  {a : (Δ[0] : SSet.{u}) ⟶ S}

/-- A categorical equivalence over the base reflects coherent paths
between points over the same base vertex. -/
theorem HemisphereChartPrism.reflectAtPoint
    (hA : rightFibrations A.hom) (hB : rightFibrations B.hom)
    (m : A ⟶ B) (hm : categoricalEquivalences m.left)
    {f g : Over.mk a ⟶ A} (H : HemisphereChartPrism (f ≫ m) (g ≫ m)) :
    Nonempty (HemisphereChartPrism f g) := by
  let : InnerFibration B.hom :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hB)
  let : B.left.Quasicategory := quasicategory_of_innerFibration B.hom
  obtain ⟨r, K, _, h₀, h₁, hb⟩ := exists_coherentInverseOverRightFibration m hm
    ((isRightFibration_iff_rightFibrations _).2 hA)
  let L : HemisphereChartPrism (m ≫ r) (𝟙 A) := ⟨K, h₀, h₁, hb⟩
  have Lf : HemisphereChartPrism (f ≫ m ≫ r) f := by
    simpa only [Category.comp_id] using L.whisker f (𝟙 A)
  have Lg : HemisphereChartPrism (g ≫ m ≫ r) g := by
    simpa only [Category.comp_id] using L.whisker g (𝟙 A)
  have H' : HemisphereChartPrism (f ≫ m ≫ r) (g ≫ m ≫ r) := by
    simpa only [Category.id_comp, Category.assoc] using H.whisker (𝟙 _) r
  obtain ⟨Lf'⟩ := Lf.nonempty_symm
  obtain ⟨K'⟩ := Lf'.transAtPoint hA H'
  exact K'.transAtPoint hA Lg

/-- Choose a preimage of a point under an equivalence of right
fibrations, retaining a coherent interval in the specified fiber. -/
theorem exists_pointPreimagePrism
    (hA : rightFibrations A.hom) (hB : rightFibrations B.hom)
    (m : A ⟶ B) (hm : categoricalEquivalences m.left) (s : Over.mk a ⟶ B) :
    ∃ v : Over.mk a ⟶ A, Nonempty (HemisphereChartPrism (v ≫ m) s) := by
  let : InnerFibration B.hom :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hB)
  let : B.left.Quasicategory := quasicategory_of_innerFibration B.hom
  obtain ⟨r, K, hr, h₀, h₁, hb⟩ := exists_coherentInverseOverRightFibration m hm
    ((isRightFibration_iff_rightFibrations _).2 hA)
  refine ⟨s ≫ r, ?_⟩
  let H : HemisphereChartPrism (m ≫ r) (𝟙 A) := ⟨K, h₀, h₁, hb⟩
  have H' : HemisphereChartPrism (((s ≫ r) ≫ m) ≫ r) (s ≫ r) := by
    simpa only [Category.comp_id, Category.assoc] using H.whisker (s ≫ r) (𝟙 A)
  exact H'.reflectAtPoint hB hA r hr

end PointPrism

section Source

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

private abbrev sourcePairOver : Over (boundarySlice e) :=
  Over.mk (pullback.snd (coneEvaluation y (sphereLast i)) (edgeTargetSlice e) ≫
    (nativeBaseIso e).inv)

private def sourcePairProjection : sourceOver e i ⟶ sourcePairOver e i :=
  Over.homMk (hemisphereSourceComparison e i)
    (by
      change _ ≫ (pullback.snd _ _ ≫ (nativeBaseIso e).inv) =
        hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv
      rw [← Category.assoc, hemisphereSourceComparison_projection])

set_option maxHeartbeats 600000 in
/-- Lift the native cone pair at the specific identity probe through the
thin lower-cylinder comparison. The lift retains both coordinates of the
product, including its literal last-vertex base in the iterated slice. -/
theorem exists_thinMarkedProductSource
    {τ : SphereTruncation y (i + 1)} {P : BoundarySourceProduct e τ}
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation)) :
    ∃ v : Over.mk (pointClass a) ⟶ sourceOver e i,
      (chartIdentity a ≫ product ≫ productEval ≫
        (sourceRepresentableComparisonData e i τ P).val).left ≫ hemisphereSourceComparison e i =
        v.left ≫ hemisphereSourceComparison e i ∧
      ∃ S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i,
        chartIdentity a ≫ S = v ≫ thinToFatSourceInSlice e i ∧
        Nonempty (HemisphereChartPrism (product ≫ productEval ≫ nativeSourceLeg e i τ P) S) := by
  let q := sourcePairProjection e i
  let n := chartIdentity a ≫ product ≫ productEval ≫ (sourceRepresentableComparisonData e i τ P).val
  let l := overSection q (hemisphereSourceComparison_trivialKanFibrations e i)
  let v := (n ≫ q) ≫ l.val
  have hv : v ≫ q = n ≫ q := by
    rw [show v = (n ≫ q) ≫ l.val from rfl, Category.assoc, l.property, Category.comp_id]
  have h := congrArg Over.Hom.left hv.symm
  change n.left ≫ hemisphereSourceComparison e i = v.left ≫ hemisphereSourceComparison e i at h
  obtain ⟨S, hS, H⟩ := exists_hemisphereSourceMark_atIdentity e i product productEval v h
  exact ⟨v, h, S, hS, H⟩

omit [C.Quasicategory] in
/-- The sphere coordinate of a thin lift is literally the fat comparison
of the sphere coordinate of its thin pair. -/
theorem thinMarkedProductSource_sphere
    {a : (boundarySlice e) _⦋0⦌} (v : Over.mk (pointClass a) ⟶ sourceOver e i) :
    (v ≫ thinToFatSourceInSlice e i).left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i =
      v.left ≫ hemisphereSourceComparison e i ≫ pullback.fst _ _ ≫
        fatOvercategoryComparison (SSet.const y : Sphere i ⟶ C) := by
  change (v.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  simp only [Category.assoc, pullback.lift_fst,
    thinToFatHemisphereSource, pullback.lift_fst_assoc, hemisphereSourceComparison]

private abbrev fatSphereEvaluation :=
  fatRestrict (sphereLast.{u} i) (SSet.comp_const (sphereLast i) y)

private abbrev fatEdgeTarget :=
  fatRestrict (stdSimplex.δ (0 : Fin 2)) (edgeSimplex_target e)

private abbrev fatEvaluatedSource :=
  pullback (fatSphereEvaluation (y := y) i) (fatEdgeTarget e)

omit [C.Quasicategory] in
private theorem fatCylinderEvaluation_topAt {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    fatCylinderEvaluation e b ≫ fatEdgeTarget e =
      fatCylinderTop e K ≫ fatRestrict b (SSet.comp_const b y) := by
  simp only [fatCylinderEvaluation, fatCylinderRestrict, fatEdgeTarget,
    fatCylinderTop, fatRestrict_comp]
  apply fatRestrict_congr
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerRight_fst, edgeParameter, lift_fst_assoc, SSet.ι₁_fst,
      Category.comp_id]
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  · simp only [Category.assoc, whiskerRight_snd, edgeParameter, SSet.ι₁_snd]
    rw [lift_snd, Category.comp_id,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]

set_option maxHeartbeats 1000000 in
private def fatSourcePair : fatHemisphereSource e i ⟶ fatEvaluatedSource e i :=
  pullback.lift (pullback.fst _ _) (fatHemisphereSourceEvaluation e i) (by
    rw [fatHemisphereSourceEvaluation, Category.assoc, fatCylinderEvaluation_topAt,
      ← pullback.condition_assoc]
    change pullback.fst _ _ ≫ fatSphereEvaluation i =
      pullback.fst _ _ ≫ sphereLow i ≫ fatRestrict (lowerLast i) (SSet.comp_const _ y)
    rw [fatRestrict_comp]
    exact congrArg (pullback.fst _ _ ≫ ·) (fatRestrict_congr (lowerLast_sphere i).symm _ _))

private def pairThinToFat : hemisphereEvaluatedSource e i ⟶ fatEvaluatedSource e i :=
  pullback.lift
    (pullback.fst _ _ ≫ fatOvercategoryComparison (SSet.const y : Sphere i ⟶ C))
    (pullback.snd _ _ ≫ fatOvercategoryComparison (SSet.yonedaEquiv.symm e.edge)) (by
      simp only [Category.assoc, fatSphereEvaluation, fatEdgeTarget, ← fatComparison_restrict,
        ← pullback.condition_assoc, coneEvaluation, edgeTargetSlice])

private theorem fatSourcePair_categorical : categoricalEquivalences (fatSourcePair e i) := by
  have hc : categoricalEquivalences (pairThinToFat e i) := by
    let : Mono (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := inferInstance
    exact thinToFatClassifier_categorical (sphereLast i) (stdSimplex.δ (0 : Fin 2))
      (SSet.comp_const _ y) (edgeSimplex_target e) _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  apply categoricalEquivalences.of_precomp _ _ (thinToFatHemisphereSource_categorical e i)
  have h : thinToFatHemisphereSource e i ≫ fatSourcePair e i =
      hemisphereSourceComparison e i ≫ pairThinToFat e i := by
    apply pullback.hom_ext
    · simp only [fatSourcePair, pairThinToFat, hemisphereSourceComparison, thinToFatHemisphereSource,
        Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [fatSourcePair, pairThinToFat, Category.assoc, pullback.lift_snd,
        hemisphereSource_thinToFat_evaluation]
      rw [← Category.assoc, hemisphereSourceComparison_projection]
  rw [h]
  exact categoricalEquivalences.comp_mem _ _
    (categorical_of_trivial (hemisphereSourceComparison_trivialKanFibrations e i)) hc

private abbrev fatPairOver : Over (boundarySlice e) :=
  (Over.pullback (fatBoundaryBaseMap e)).obj
    (Over.mk (pullback.snd (fatSphereEvaluation (y := y) i) (fatEdgeTarget e)))

private def fatSourcePairInSlice : fatHemisphereSourceInSlice e i ⟶ fatPairOver e i :=
  (Over.pullback (fatBoundaryBaseMap e)).map (Over.homMk (fatSourcePair e i)
    (pullback.lift_snd _ _ _))

private theorem fatPairOver_rightFibrations : rightFibrations (fatPairOver e i).hom := by
  let : Mono (sphereLast.{u} i) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  apply rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (fatRestrict_rightFibrations (sphereLast i) (SSet.comp_const _ y))

private theorem fatSourcePairInSlice_categorical :
    categoricalEquivalences (fatSourcePairInSlice e i).left := by
  have hS : categoricalEquivalences
      (pullback.fst (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e)) :=
    categoricalEquivalences_pullback_fst _ _ (fatHemisphereSourceEvaluation_rightFibrations e i)
      (fatBoundaryBaseMap_categorical e)
  let p := pullback.snd (fatSphereEvaluation (y := y) i) (fatEdgeTarget e)
  let : Mono (sphereLast.{u} i) := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have hp : rightFibrations p :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatRestrict_rightFibrations (sphereLast i) (SSet.comp_const _ y))
  apply categoricalEquivalences.of_postcomp _ (pullback.fst p (fatBoundaryBaseMap e))
    (categoricalEquivalences_pullback_fst _ _ hp (fatBoundaryBaseMap_categorical e))
  change categoricalEquivalences (pullback.lift _ _ _ ≫ pullback.fst _ _)
  rw [pullback.lift_fst]
  exact categoricalEquivalences.comp_mem _ _ hS (fatSourcePair_categorical e i)

/-- A path of the full sphere families with their last-vertex base fixed
determines a source prism. This compares arbitrary fat probes, including
the two endpoints of the last-vertex transport and the marked thin lift. -/
theorem exists_fatSourcePrism_of_sphere
    {a : (boundarySlice e) _⦋0⦌}
    {v s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i}
    (H : HemisphereChartPrism (v ≫ fatSourcePairInSlice e i) (s ≫ fatSourcePairInSlice e i)) :
    Nonempty (HemisphereChartPrism v s) :=
  H.reflectAtPoint
    (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations e i))
    (fatPairOver_rightFibrations e i) _ (fatSourcePairInSlice_categorical e i)

set_option maxHeartbeats 900000 in
/-- Read a transported fat point back in the supplied product, on the
identity of the same source. The represented product comparison is held
fixed while choosing its evaluation map. -/
theorem exists_markedProductSource_of_fatPoint
    {τ : SphereTruncation y (i + 1)} {P : BoundarySourceProduct e τ}
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    ∃ (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (v : Over.mk (pointClass a) ⟶ sourceOver e i)
      (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i),
      (chartIdentity a ≫ product ≫ productEval ≫
        (sourceRepresentableComparisonData e i τ P).val).left ≫ hemisphereSourceComparison e i =
        v.left ≫ hemisphereSourceComparison e i ∧
      chartIdentity a ≫ S = v ≫ thinToFatSourceInSlice e i ∧
      Nonempty (HemisphereChartPrism (product ≫ productEval ≫ nativeSourceLeg e i τ P) S) ∧
      Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice e i) s) := by
  let R := pointRepresentable (overcategoryVertex P.evaluation)
  let A := pointRepresentable a
  let B := pointRepresentable c
  let j := chartIdentity a
  let F := fatHemisphereSourceInSlice e i
  let l := nativeSourceLeg e i τ P
  have hF : rightFibrations F.hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations e i)
  have hl : categoricalEquivalences l.left := categoricalEquivalences.comp_mem _ _
    (sourceRepresentableComparisonData e i τ P).property (thinToFatSourceInSlice_categorical e i)
  obtain ⟨w, ⟨Hw⟩⟩ := exists_pointPreimagePrism (representable_rightFibrations _) hF l hl s
  let sq : CommSq w.left j.left R.hom A.hom := ⟨(Over.w w).trans (Over.w j).symm⟩
  let : sq.HasLift := ((overcategoryVertex_id_final a).rightAnodyneExtensions_point _
    (representable_rightFibrations _)).sq_hasLift sq
  let W : A ⟶ R := Over.homMk sq.lift sq.fac_right
  have hW : j ≫ W = w := Over.OverMorphism.ext sq.fac_left
  let : B.left.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨r, K, _, h₀, h₁, hb⟩ := exists_coherentInverseOverRightFibration product hp
    (isRightFibration_simplicialOvercategoryProjection _)
  let m := r ≫ W
  let L : HemisphereChartPrism (product ≫ r) (𝟙 A) := ⟨K, h₀, h₁, hb⟩
  have J : HemisphereChartPrism (j ≫ product ≫ m ≫ l) (w ≫ l) := by
    rw [← hW]
    have L' := L.whisker j (W ≫ l)
    rw [Category.id_comp] at L'
    simpa only [m, Category.assoc] using L'
  obtain ⟨v, hv, S, hS, ⟨HS⟩⟩ := exists_thinMarkedProductSource e i product m
  have H₁ : HemisphereChartPrism (j ≫ product ≫ m ≫ l) (v ≫ thinToFatSourceInSlice e i) := by
    simpa only [j, l, hS, Category.comp_id, Category.assoc] using HS.whisker j (𝟙 F)
  obtain ⟨H₂⟩ := H₁.nonempty_symm
  obtain ⟨H₃⟩ := H₂.transAtPoint hF J
  exact ⟨m, v, S, hv, hS, ⟨HS⟩, H₃.transAtPoint hF Hw⟩

set_option maxHeartbeats 1200000 in
/-- Read the end of the prescribed last-vertex transport in the supplied
native product. The interval still uses the original sphere and lower
cylinder, and the thin comparison restricts over the same fixed identity. -/
theorem exists_markedProductSource_of_lastVertexTransport
    {x₀ y₀ : C _⦋0⦌} (e₀ : Edge x₀ y₀)
    (a₀ : (boundarySlice e₀) _⦋0⦌) (a c : (boundarySlice e) _⦋0⦌)
    (s₀ : pt ⟶ fatHemisphereSource e₀ i)
    (hs₀ : s₀ ≫ fatHemisphereSourceEvaluation e₀ i = pointClass a₀ ≫ fatBoundaryBaseMap e₀)
    (U W : edge ⊗ interval ⟶ C)
    (hUW : (stdSimplex.δ (0 : Fin 2) ▷ interval) ≫ U =
      (stdSimplex.δ (1 : Fin 2) ▷ interval) ≫ W)
    (hU₀ : transportEnd edge SSet.coherentIso.x₀ ≫ U =
      stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle e₀ a₀)
    (hU₁ : transportEnd edge SSet.coherentIso.x₁ ≫ U =
      stdSimplex.δ (2 : Fin 3) ≫ nativeLastTriangle e a)
    (hW₀ : transportEnd edge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (hW₁ : transportEnd edge SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e.edge)
    {τ : SphereTruncation y (i + 1)} {P : BoundarySourceProduct e τ}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (hp : categoricalEquivalences product.left) :
    ∃ (V : fatJoin pt edge ⊗ interval ⟶ C)
      (H : fatJoin pt (Lower i ⊗ edge) ⊗ interval ⟶ C)
      (G : fatJoin pt (Sphere i) ⊗ interval ⟶ C)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
      (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (v : Over.mk (pointClass a) ⟶ sourceOver e i)
      (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i),
      (fatJoinInr pt edge ▷ interval) ≫ V = W ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ V = fatLastTriangle ≫ nativeLastTriangle e₀ a₀ ∧
      transportEnd _ SSet.coherentIso.x₁ ≫ V = fatLastTriangle ≫ nativeLastTriangle e a ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ H =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) pt (s₀ ≫ fatSourceLower e₀ i)).val ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const y₀ : Sphere i ⟶ C) pt (s₀ ≫ fatSourceSphere e₀ i)).val ∧
      (fatJoin.map (𝟙 pt) (lowerLastEdge i) ▷ interval) ≫ H = V ∧
      (fatJoin.map (𝟙 pt) (lowerSphere i) ▷ interval) ≫ G =
        (fatJoin.map (𝟙 pt) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ edge) ▷ interval) ≫ H ∧
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt lower).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ H ∧
      (fatOvercategoryHomEquiv (SSet.const y : Sphere i ⟶ C) pt sphere).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ G ∧
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphere ≫ sphereUp (y := y) i ∧
      (chartIdentity a ≫ product ≫ productEval ≫
        (sourceRepresentableComparisonData e i τ P).val).left ≫ hemisphereSourceComparison e i =
        v.left ≫ hemisphereSourceComparison e i ∧
      chartIdentity a ≫ S = v ≫ thinToFatSourceInSlice e i ∧
      Nonempty (HemisphereChartPrism (product ≫ productEval ≫ nativeSourceLeg e i τ P) S) ∧
      Nonempty (HemisphereChartPrism
        (v ≫ thinToFatSourceInSlice e i ≫ fatHemisphereRestrictionInSlice e i)
        (s ≫ fatHemisphereRestrictionInSlice e i)) := by
  obtain ⟨V, hV, hV₀, hV₁⟩ := exists_fatLastVertexTransport U W hUW
    (nativeLastTriangle e₀ a₀) (nativeLastTriangle e a) hU₀ hU₁
    (hW₀.trans (fatBoundaryBaseMap_identity_triangle e₀ a₀).1.symm) (hW₁.trans (fatBoundaryBaseMap_identity_triangle e a).1.symm)
  have hv₀ : transportEnd _ SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) pt
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val := by
    rw [hV₀, hs₀, (fatBoundaryBaseMap_identity_triangle e₀ a₀).2]
  obtain ⟨H, G, s, hH, hG, hlast, hface, hl, hg, heval, hresL, hresG⟩ :=
    exists_fatHemisphereTransport_atIdentity e₀ e i s₀ a W hW₀ hW₁ V hV hv₀
      (hV₁.trans (fatBoundaryBaseMap_identity_triangle e a).2)
  obtain ⟨m, v, S, hpair, hS, HS, ⟨Hv⟩⟩ :=
    exists_markedProductSource_of_fatPoint e i (τ := τ) (P := P) product hp s
  refine ⟨V, H, G, s, m, v, S, hV, hV₀, hV₁, hH, hG, hlast, hface, hl, hg, heval,
    hresL, hresG, hpair, hS, HS, ⟨?_⟩⟩
  simpa only [Category.id_comp, Category.assoc] using
    Hv.whisker (𝟙 _) (fatHemisphereRestrictionInSlice e i)

end Source

section Restriction

variable {D : SSet.{u}} [D.Quasicategory]

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private abbrev readPoint {a b : D _⦋0⦌}
    (w : Over.mk (pointClass a) ⟶ pointRepresentable b) : Edge a b :=
  edgeOfPointSection w.left (Over.w w)

set_option maxHeartbeats 900000 in
/-- The degenerate-source composition triangle gives an interval over
the fixed source vertex in the original representable's Kan fiber. -/
theorem exists_pointRepresentablePrism_of_class {a b : D _⦋0⦌}
    (f g : Over.mk (pointClass a) ⟶ pointRepresentable b)
    (h : HomotopyCategory.homMk (readPoint f) = HomotopyCategory.homMk (readPoint g)) :
    Nonempty (HemisphereChartPrism f g) := by
  let T := pointRepresentable b
  let base := pointClass a
  let e₀ := readPoint f
  let e₁ := readPoint g
  obtain ⟨σ⟩ := (homotopic_iff_homMk_eq e₁ e₀).2 h.symm
  let t := SSet.yonedaEquiv.symm σ.simplex
  let j := HigherToposTheory.simplicialJoinStdIso.{u} 1 0
  let q := j.hom ≫ t
  have hb : simplicialJoinInr edge pt ≫ q = pointClass b := by
    have hj : simplicialJoinInr edge pt ≫ j.hom =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      rw [HigherToposTheory.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k
      rfl
    rw [show q = j.hom ≫ t from rfl, ← Category.assoc, hj, Category.assoc]
    rw [show stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm e₁.edge by
      dsimp only [t]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀],
      e₁.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let p := (simplicialOvercategoryHomEquiv (pointClass b) edge).symm ⟨q, hb⟩
  have hp : (simplicialOvercategoryHomEquiv (pointClass b) edge p).val = q := by
    dsimp only [p]
    rw [Equiv.apply_symm_apply]
  have hbase : p ≫ T.hom = SSet.const a := by
    change p ≫ simplicialOvercategoryProjection _ = _
    rw [simplicialOvercategoryProjection_homEquiv, hp]
    rw [show q = j.hom ≫ t from rfl, ← Category.assoc, triangleJoin_inl]
    simp only [t, stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₂, Edge.id_edge,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have atEnd (i : Fin 2) (w : Over.mk base ⟶ T)
      (hi : stdSimplex.δ i.castSucc ≫ t = SSet.yonedaEquiv.symm (readPoint w).edge) :
      stdSimplex.δ i ≫ p = w.left := by
    apply (simplicialOvercategoryHomEquiv (pointClass b) pt).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hp, show q = j.hom ≫ t from rfl,
      ← Category.assoc, triangleJoin_face, Category.assoc, hi]
    rw [← edgeOfPointSection_value w.left (Over.w w), ← SSet.yonedaEquiv_symm_zero,
      ← simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_overcategoryVertex]
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ p = f.left := atEnd 1 f (by
    change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₁])
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ p = g.left := atEnd 0 g (by
    change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm σ.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, σ.d₀])
  let K := pullback T.hom base
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : K.KanComplex := kanComplex_pullback_of_rightFibrations _ (representable_rightFibrations b) _
  let r : edge ⟶ K := pullback.lift p (SSet.stdSimplex.isTerminalObj₀.from edge) (by
    rw [hbase]; exact (SSet.comp_const _ _).symm)
  let k := SSet.yonedaEquiv.symm SSet.coherentIso.hom.{u}.edge
  let sq : CommSq r k (terminal.from K) (terminal.from interval) := ⟨terminal.hom_ext _ _⟩
  let : sq.HasLift := (anodyneExtensions_coherentIso_forwardEdge _ (by
    rw [← fibration_iff]; infer_instance)).sq_hasLift sq
  let H := snd pt interval ≫ sq.lift ≫ pullback.fst T.hom base
  have h₀' : pointClass SSet.coherentIso.x₀ ≫ sq.lift ≫ pullback.fst T.hom base = f.left := by
    have hk : pointClass SSet.coherentIso.x₀ = stdSimplex.δ (1 : Fin 2) ≫ k :=
      (SSet.coherentIso.hom.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).symm
    rw [hk, Category.assoc, reassoc_of% sq.fac_left, show r ≫ pullback.fst T.hom base = p from
      pullback.lift_fst _ _ _, h₀]
  have h₁' : pointClass SSet.coherentIso.x₁ ≫ sq.lift ≫ pullback.fst T.hom base = g.left := by
    have hk : pointClass SSet.coherentIso.x₁ = stdSimplex.δ (0 : Fin 2) ≫ k :=
      (SSet.coherentIso.hom.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)).symm
    rw [hk, Category.assoc, reassoc_of% sq.fac_left, show r ≫ pullback.fst T.hom base = p from
      pullback.lift_fst _ _ _, h₁]
  refine ⟨⟨H, ?_, ?_, ?_⟩⟩
  · change lift (𝟙 pt) (pointClass SSet.coherentIso.x₀) ≫ snd pt interval ≫ _ = _
    rw [lift_snd_assoc]
    exact h₀'
  · change lift (𝟙 pt) (pointClass SSet.coherentIso.x₁) ≫ snd pt interval ≫ _ = _
    rw [lift_snd_assoc]
    exact h₁'
  change snd pt interval ≫ sq.lift ≫ pullback.fst T.hom base ≫ T.hom = fst pt interval ≫ base
  have hterm : snd pt interval ≫ sq.lift ≫ pullback.snd T.hom base = fst pt interval :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [pullback.condition]
  exact (reassoc_of% hterm) _

/-- Comparing the two evaluated arrows in the original iterated slice
suffices for the source-fiber premise of the marked restriction lift. -/
theorem exists_markedProductRestrictionPrism_of_evaluatedClass
    {x y : D _⦋0⦌} (e : Edge x y) (i : ℕ)
    {a b : (boundarySlice e) _⦋0⦌}
    (v : Over.mk (pointClass a) ⟶ sourceOver e i)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i)
    (υ : SphereTruncation (overcategoryVertex e) i)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : categoricalEquivalences t.left)
    (h : HomotopyCategory.homMk (readPoint ((v ≫ thinToFatSourceInSlice e i ≫
      fatHemisphereRestrictionInSlice e i) ≫ t)) =
      HomotopyCategory.homMk (readPoint ((chartIdentity a ≫ r ≫ T) ≫ t))) :
    Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice e i ≫
      fatHemisphereRestrictionInSlice e i) (chartIdentity a ≫ r ≫ T)) := by
  obtain ⟨H⟩ := exists_pointRepresentablePrism_of_class _ _ h
  exact H.reflectAtPoint (classifierTarget_rightFibrations e i) (representable_rightFibrations _) t ht

/-- The projection of the literal triangle is fully faithful on homotopy
categories. An equality in the source chart therefore gives the prism in
the original iterated slice over the unchanged probe. -/
theorem exists_originalRestrictionPrism_of_projectedClass
    {x y z : D _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (i : ℕ)
    {a b : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (v : Over.mk (pointClass a) ⟶ sourceOver (triangleEdgeInSlice σ) i)
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice (triangleEdgeInSlice σ) i)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (t : fatHemisphereTargetInSlice (triangleEdgeInSlice σ) i ⟶
      pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : categoricalEquivalences t.left)
    (he : HomotopyCategory.homMk ((readPoint ((v ≫ thinToFatSourceInSlice (triangleEdgeInSlice σ) i ≫
      fatHemisphereRestrictionInSlice (triangleEdgeInSlice σ) i) ≫ t)).map (triangleBoundaryProjection σ)) =
      HomotopyCategory.homMk ((readPoint ((chartIdentity a ≫ r ≫ T) ≫ t)).map
        (triangleBoundaryProjection σ))) :
    Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice (triangleEdgeInSlice σ) i ≫
      fatHemisphereRestrictionInSlice (triangleEdgeInSlice σ) i) (chartIdentity a ≫ r ≫ T)) := by
  let Q := triangleBoundaryProjection σ
  let F := mapHomotopyCategory Q
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
  apply exists_markedProductRestrictionPrism_of_evaluatedClass _ i v r T υ t ht
  apply F.map_injective
  simpa only [F, mapHomotopyCategory_map_homMk, Q] using he

end Restriction

end

end HigherToposTheory.RelativeHomotopyBoundary
