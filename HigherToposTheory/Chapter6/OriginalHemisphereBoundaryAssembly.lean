module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointInvertible
import all HigherToposTheory.Chapter6.OriginalStrictHemisphereChartProvider

/-!
# Conditional assembly of the original hemisphere boundary comparison

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). Once the
transported joint cone is final, `fixedSphereTransportClass` is invertible and
the corrected mate component realises a literal fixed last-vertex sphere
interval from an equivalence representative of the native product.

Combining this checked sphere interval with the marked product-prism and
projected-evaluation machinery reduces the full chart comparison between the
strict hemisphere restriction and the original boundary `B.boundary` to two
explicit compatibility hypotheses:

1. **Coherent mate component identification** (`selectedMate_hasFixedSphereTransport_iff`):
   for an independently supplied `mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F)`,
   its component at `sliceVertex (strictEvaluatedSphere q i)` agrees with
   `transportMateComponent` for the Cartesian-source boundary record.
2. **Lower marked restriction equality through the absolute equator**
   (owned independently by the absolute-equator scope):
   `projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
     projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs)`.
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

section Assembly

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "bσ" => strictChartVertex J' (strictHemisphereTarget p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)
local notation "dσ" => strictChartVertex J' (strictEvaluatedEquator p i)

/-- Once the transported joint cone is final, an independently supplied mate
homotopy carries the fixed last-vertex sphere transport on `B` if and only if
its component at `strictEvaluatedSphere q i` equals `transportMateComponent`. -/
theorem selectedMate_hasFixedSphereTransport_iff
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    {υ : SphereTruncation (overcategoryVertex eσ) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    (∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIso σ p q B CX CY J' hJ' mate sphere).hom ∧
        HasFixedSphereTransport σ p q i J' M.product m s) ↔
      ∃ _hγ : IsIso γ,
        Arrow.leftFunc.mapIso (arrow_iso_of_areHomotopic mate
          (Edge.id (sliceVertex (strictEvaluatedSphere q i)))).some =
        transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ) := by
  intro γ
  have hγ : IsIso γ := fixedSphereTransportClass_isIso_of_jointFinal σ p q i J'
    M.product M.product_categorical s hs
  rw [exists_hasFixedSphereTransport_with_class_iff σ p q i J' M.product M.product_categorical s,
    strictProductProjectionIso_eq_of,
    fixedSphereTransportClass_eq_iff_mateComponent σ p q i B CX CY J' hJ' sphere
      M.product M.product_categorical s]
  exact ⟨fun h => ⟨hγ, h⟩, fun ⟨_, h⟩ => h⟩

set_option maxHeartbeats 2400000 in
/-- From joint cone finality of the transported source `s`, construct the
marked source and constant-upper target on the lifted chart with the corrected
mate component, reducing both the `HemisphereIdentityComparison` with the
native boundary and the projected boundary-unit class equation for `B.boundary`
to the single lower marked restriction equality through the absolute equator. -/
theorem exists_originalHemisphereIdentityComparison_of_jointFinal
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
    (equator : HomotopyCategory.mk dσ ≅ HomotopyCategory.mk (overcategoryVertex υ.evaluation)) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ (_hγ : IsIso γ)
      (m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation))
      (u : pointRepresentable dσ ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorMap : pointRepresentable dσ ⟶ nativeTargetCones eσ i)
      (S : pointRepresentable aσ ⟶ fatHemisphereSourceInSlice eσ i)
      (T : pointRepresentable bσ ⟶ fatHemisphereTargetInSlice eσ i)
      (tAbs t : fatHemisphereTargetInSlice eσ i ⟶
        pointRepresentable (overcategoryVertex υ.evaluation)),
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      categoricalEquivalences m.left ∧
      projectedRepresentedClass Qσ m =
        (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ∧
      HasFixedSphereTransport σ p q i J' M.product m s ∧
      Nonempty (HemisphereChartPrism (M.product ≫ m ≫ nativeSourceLeg eσ i τ P) S) ∧
      Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) ∧
      M.inclusion ≫ T = equatorMap ≫ nativeJoinedLeg eσ i ∧
      HomotopyCategory.homMk (representedEdge u) = equator.hom ∧
      categoricalEquivalences tAbs.left ∧
      nativeJoinedLeg eσ i ≫ tAbs = evaluatedSphereToRepresentable eσ i υ ∧
      categoricalEquivalences t.left ∧
      thinToFatTargetInSlice eσ i ≫ t = (targetRepresentableComparisonData eσ i υ).val ∧
      projectedRepresentedClass Qσ M.inclusion ≫ projectedRepresentedClass Qσ (T ≫ tAbs) =
        projectedRepresentedClass Qσ u ∧
      (projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
        projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) →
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
        ∃ (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap eσ i τ P υ) M.restriction),
          L ≫ (fatHemisphereTargetInSlice eσ i).hom =
            SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L =
            (chartIdentity aσ ≫ S ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
          stdSimplex.δ 0 ≫ L = (chartIdentity bσ ≫ T).left ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) ∧
          ∃ k : nativeTargetCones eσ i ⟶ nativeTargetCones eσ i,
            categoricalEquivalences k.left ∧ Nonempty (HemisphereChartPrism
              (equatorMap ≫ k ≫ evaluatedSphereToRepresentable eσ i υ ≫ W.target) M.inclusion)) := by
  intro γ
  obtain ⟨hγ, _, m, hmCat, hmClass, hms⟩ :=
    exists_fixedSphereTransport_of_jointFinal σ p q i J' M s hs B CX CY hJ' sphere
  obtain ⟨H, h₀, h₁, hLast⟩ := hms
  obtain ⟨v, _, hv, _, -, ⟨Kvs⟩⟩ :=
    exists_selectedProductSource_of_sphereInterval eσ i M.product m s H h₀ h₁ hLast
  obtain ⟨u, equatorCone, equatorMap, S, T, hS, hSmark, hT, heq, huClass, ⟨He⟩, hImp⟩ :=
    exists_originalStrictHemisphereChart_of_identityComparison σ p q i υ M m hmCat equator v hv
  obtain ⟨tAbs, htAbs, hAbs⟩ := exists_fatTargetEvaluation_onJoinedCone eσ i υ
  obtain ⟨t, ht, htCat⟩ := exists_nativeFatTargetComparison eσ i υ
  have hKSs : Nonempty (HemisphereChartPrism (chartIdentity aσ ≫ S) s) := ⟨by rwa [hS]⟩
  have hMark : projectedRepresentedClass Qσ M.inclusion ≫
      projectedRepresentedClass Qσ (T ≫ tAbs) = projectedRepresentedClass Qσ u := by
    rw [← projectedRepresentedClass_comp, ← Category.assoc, hT, Category.assoc, htAbs, heq]
    obtain ⟨Hr⟩ := eval_res_prism eσ i υ (chartIdentity dσ ≫ M.inclusion ≫ equatorCone)
    have h₁' := He.projectedPointClass_eq Qσ
    have h₂' := Hr.projectedPointClass_eq Qσ
    simp only [Category.assoc] at h₂'
    simpa only [projectedRepresentedClass, Category.assoc] using h₂'.trans h₁'
  refine ⟨hγ, m, u, equatorMap, S, T, tAbs, t, hmCat, hmClass, ⟨H, h₀, h₁, hLast⟩,
    hSmark, hKSs, hT, huClass, hAbs, htAbs, htCat, ht, hMark, ?_⟩
  intro hLower
  have hKvs := (Kvs.whisker (𝟙 _) (fatHemisphereRestrictionInSlice eσ i ≫ tAbs)).projectedPointClass_eq Qσ
  have hvLower : projectedPointClass Qσ
      ((v ≫ thinToFatSourceInSlice eσ i ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) := by
    refine Eq.trans ?_ hLower
    simpa only [Category.id_comp, Category.assoc] using hKvs
  have hNatEq := projectedRestrictionClass_of_absoluteEvaluation σ i v M.restriction T υ tAbs t hAbs hvLower
  have hThin := thinRestriction_projectedClass σ i υ M.product m v hv t ht
  have hRestr : projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) =
      projectedRepresentedClass Qσ M.product ≫
        (strictProductProjectionIsoOf σ p q B CX CY J' hJ'
          (transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)) sphere).hom ≫
        HomotopyCategory.homMk (triangleBoundaryEdge σ i τ P υ) := by
    rw [← hNatEq, hThin, hmClass]
  have hUnit : projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ t) ≫
      HomotopyCategory.homMk (υ.unit.map Qσ) =
      projectedRepresentedClass Qσ M.product ≫
        eqToHom (congrArg HomotopyCategory.mk
          (strictMateComponent_source σ p q (i := i) CX J' hJ').symm) ≫
        (transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)).hom ≫
        (mapHomotopyCategory F).map sphere.hom ≫
        HomotopyCategory.homMk (originalSphereUnit τ F) ≫
        HomotopyCategory.homMk B.boundary := by
    let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
    have hSq : HomotopyCategory.homMk (triangleBoundaryEdge σ i τ P υ) ≫
        HomotopyCategory.homMk (υ.unit.map Qσ) =
        HomotopyCategory.homMk B.comparison ≫
          HomotopyCategory.homMk (originalSphereUnit τ F) ≫
          HomotopyCategory.homMk B.boundary := by
      rw [HomotopyCategory.homMk_comp_homMk B.targetTriangle,
        ← HomotopyCategory.homMk_comp_homMk B.sourceTriangle,
        ← HomotopyCategory.homMk_comp_homMk B.sourceUnitTriangle, Category.assoc]
    rw [hRestr, Category.assoc, Category.assoc, hSq, strictProductProjectionIsoOf_hom]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  exact ⟨hRestr, hUnit, hImp (exists_originalRestrictionPrism_of_projectedClass σ i v
    M.restriction T υ tAbs hAbs hvLower)⟩

end Assembly

end

end HigherToposTheory.RelativeHomotopyBoundary
