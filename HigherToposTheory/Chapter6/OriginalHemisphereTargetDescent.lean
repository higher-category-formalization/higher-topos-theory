module

import all HigherToposTheory.Chapter6.OriginalHemisphereEquatorAssembly

/-!
# Target fat-cone descent and marked restriction edge assembly

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). On the target
hemisphere side, a represented target mark `T₀` is a categorical equivalence
if and only if its value at `chartIdentity b` is final in the fat target
classifier, equivalently final after deformation retraction onto the native
joined equator cone `nativeTargetCones e i`. Combining `fatRestriction_descent`
and `final_of_coneRestriction` with `exists_originalHemisphereBoundaryAssembly_of_targetMark`
yields a full arbitrary-degree (`∀ i : ℕ`, non-terminal) descent criterion
discharging both the equator evaluation isomorphism and the lower marked
restriction equality from a marked restriction edge and fixed-apex chart tests.
-/

open CategoryTheory Opposite Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section TargetFinality

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- The projection from the slice-pulled fat target classifier back to the
unbased fat target is a categorical equivalence. -/
theorem fatTargetUnbased_categorical :
    categoricalEquivalences (fatTargetUnbased e i) :=
  categoricalEquivalences_pullback_fst _ _
    (fatHemisphereTargetEvaluation_rightFibrations e i)
    (fatBoundaryBaseMap_categorical e)

/-- A represented target mark `T₀` is a categorical equivalence if and only
if its value `w_b = chartIdentity b ≫ T₀` at the source identity is final in
`(fatHemisphereTargetInSlice e i).left`, equivalently final in the unbased fat
target or in `nativeTargetCones e i` under any categorical retraction. -/
theorem targetMark_categorical_iff_isHFinal
    (υ : SphereTruncation (overcategoryVertex e) i)
    {b : (boundarySlice e) _⦋0⦌}
    (T₀ : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i)
    (w_b : Over.mk (pointClass b) ⟶ fatHemisphereTargetInSlice e i)
    (hw : chartIdentity b ≫ T₀ = w_b) :
    (categoricalEquivalences T₀.left ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv w_b.left)) ∧
    (categoricalEquivalences T₀.left ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b.left ≫ fatTargetUnbased e i))) ∧
    ∀ (r : fatHemisphereTargetInSlice e i ⟶ nativeTargetCones e i),
      categoricalEquivalences r.left →
      (categoricalEquivalences T₀.left ↔
        SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b ≫ r).left)) := by
  obtain ⟨tAbs, _, hAbs⟩ := exists_fatTargetEvaluation_onJoinedCone e i υ
  have hsec : sectionOnIdentity (T₀ ≫ tAbs) = w_b.left ≫ tAbs.left := by
    change ((chartIdentity b).left ≫ T₀.left) ≫ tAbs.left = _
    rw [← Over.comp_left, hw]
  have hmain : categoricalEquivalences T₀.left ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv w_b.left) := by
    constructor
    · intro hT₀
      have hcomp : categoricalEquivalences (T₀ ≫ tAbs).left :=
        categoricalEquivalences.comp_mem _ _ hT₀ hAbs
      have hiso : IsIso (HomotopyCategory.homMk (representedEdge (T₀ ≫ tAbs))) :=
        representedEdge_isIso (T₀ ≫ tAbs) hcomp
      have hfin : IsFinal _ (overcategoryVertex (representedEdge (T₀ ≫ tAbs))) :=
        (isTruncatedObject_neg_two_iff_isFinal _).1
          ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) _).1
            ((isTruncatedMorphism_neg_two_iff_isIso _).2 hiso))
      have hhf : SimplicialMap.IsHFinal
          (SSet.yonedaEquiv (sectionOnIdentity (T₀ ≫ tAbs))) := by
        rw [← representedEdge_value, SSet.yonedaEquiv_const]
        exact (SimplicialMap.isHFinal_iff_isFinal _).2 hfin
      rw [hsec, SSet.yonedaEquiv_comp] at hhf
      exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        (.of_categoricalEquivalences _ hAbs) _).mp hhf
    · intro hwb
      have hhf : SimplicialMap.IsHFinal
          (SSet.yonedaEquiv (sectionOnIdentity (T₀ ≫ tAbs))) := by
        rw [hsec, SSet.yonedaEquiv_comp]
        exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
          (.of_categoricalEquivalences _ hAbs) _).mpr hwb
      have hiso : IsIso (HomotopyCategory.homMk (representedEdge (T₀ ≫ tAbs))) :=
        representedEdge_isIso_of_final (T₀ ≫ tAbs) hhf
      have hcomp : categoricalEquivalences (T₀ ≫ tAbs).left :=
        representedEdge_categorical_of_isIso (T₀ ≫ tAbs) hiso
      exact categoricalEquivalences.of_postcomp T₀.left tAbs.left hAbs hcomp
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain, SSet.yonedaEquiv_comp]
    exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ (fatTargetUnbased_categorical e i)) _).symm
  · intro r hr
    rw [hmain, Over.comp_left, SSet.yonedaEquiv_comp]
    exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
      (.of_categoricalEquivalences _ hr) _).symm

/-- Global fat-cone descent for an equator cone in `nativeTargetCones e i`,
using `fatRestriction_descent` and `final_of_coneRestriction` for arbitrary
degree `i : ℕ` without terminality. -/
theorem targetEquatorCone_isHFinal_of_fatDescent
    {Cy : SSet.{u}} [Cy.Quasicategory]
    (Jy : Cy ⟶ pointSlice C y) (hJy : categoricalEquivalences Jy)
    {b : (boundarySlice e) _⦋0⦌}
    (v_b : Over.mk (pointClass b) ⟶ nativeTargetCones e i)
    (hfib :
      let d := (SSet.const (overcategoryVertex e) : Equator i ⟶ pointSlice C y)
      let p := (fatOvercategoryHomEquiv d (Δ[0] : SSet.{u})
        (v_b.left ≫ fatOvercategoryComparison d)).val
      let w := (fatOvercategoryHomEquiv d (Δ[0] : SSet.{u})
        (v_b.left ≫ fatOvercategoryComparison d)).property
      ∀ a : Cy _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (kanPullbackMapOver
          (fatOvercategoryChange (r := d) p (fatJoinInr _ _) (𝟙 _)
            (by rw [Category.comp_id]; exact w))
          (show _ ≫ fatOvercategoryProjection d = fatOvercategoryProjection p by
            rw [fatOvercategoryChange_projection, Category.comp_id])
          (SSet.const (X := (Δ[0] : SSet.{u})) (Jy.app _ a))))) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv v_b.left) := by
  let d := (SSet.const (overcategoryVertex e) : Equator i ⟶ pointSlice C y)
  let c := v_b.left ≫ fatOvercategoryComparison d
  let p := (fatOvercategoryHomEquiv d (Δ[0] : SSet.{u}) c).val
  have w : fatJoinInr _ _ ≫ p = d := (fatOvercategoryHomEquiv d (Δ[0] : SSet.{u}) c).property
  have htriv : trivialKanFibrations
      (fatOvercategoryChange (r := d) p (fatJoinInr _ _) (𝟙 _)
        (by rw [Category.comp_id]; exact w)) :=
    fatRestriction_descent Jy hJy p (fatJoinInr _ _) d w hfib
  have hfat : SimplicialMap.IsHFinal
      (SSet.yonedaEquiv ((fatOvercategoryHomEquiv d (Δ[0] : SSet.{u})).symm ⟨p, w⟩)) :=
    final_of_coneRestriction (boundaryLastVertex i) p d w htriv
  have hc : (fatOvercategoryHomEquiv d (Δ[0] : SSet.{u})).symm ⟨p, w⟩ = c :=
    (fatOvercategoryHomEquiv d (Δ[0] : SSet.{u})).symm_apply_apply c
  rw [hc] at hfat
  change SimplicialMap.IsHFinal (SSet.yonedaEquiv (v_b.left ≫ fatOvercategoryComparison d)) at hfat
  rw [SSet.yonedaEquiv_comp] at hfat
  exact (isHFinal_fatOvercategoryComparison_iff (p := d) (SSet.yonedaEquiv v_b.left)).mp hfat

/-- Extend a target point `w_b` across `chartIdentity b` and convert a marked
restriction edge `L₀` over `representedEdge r` into a based prism on
`fatHemisphereTargetInSlice e i`. -/
theorem exists_targetMark_of_markedRestrictionEdge
    {a b : (boundarySlice e) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (w_a : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (w_b : Over.mk (pointClass b) ⟶ fatHemisphereTargetInSlice e i)
    (L₀ : (Δ[1] : SSet.{u}) ⟶ (fatHemisphereTargetInSlice e i).left)
    (hL : L₀ ≫ (fatHemisphereTargetInSlice e i).hom =
      SSet.yonedaEquiv.symm (representedEdge r).edge)
    (h₀ : stdSimplex.δ 1 ≫ L₀ = w_a.left)
    (h₁ : stdSimplex.δ 0 ≫ L₀ = w_b.left) :
    ∃ T₀ : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i,
      chartIdentity b ≫ T₀ = w_b ∧
      Nonempty (HemisphereChartPrism w_a (chartIdentity a ≫ r ≫ T₀)) := by
  have hR := classifierTarget_rightFibrations e i
  let sq : CommSq w_b.left (chartIdentity b).left
      (fatHemisphereTargetInSlice e i).hom (pointRepresentable b).hom :=
    ⟨(Over.w w_b).trans (Over.w (chartIdentity b)).symm⟩
  let : sq.HasLift :=
    ((overcategoryVertex_id_final b).rightAnodyneExtensions_point _ hR).sq_hasLift sq
  let T₀ : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i :=
    Over.homMk sq.lift sq.fac_right
  have hT₀ : chartIdentity b ≫ T₀ = w_b := Over.OverMorphism.ext sq.fac_left
  refine ⟨T₀, hT₀,
    exists_restrictionPrism_of_markedEdge hR r T₀ w_a L₀ hL h₀ ?_⟩
  rw [hT₀]
  exact h₁

/-- A marked restriction edge in `fatHemisphereTargetInSlice e i` over
`representedEdge r` from an arbitrary fat target point `w_a` (not requiring a
thin source lift `S`) to `chartIdentity b ≫ T` exists if and only if `w_a` and
`chartIdentity a ≫ r ≫ T` are joined by a based `HemisphereChartPrism`. -/
theorem exists_markedTargetRestrictionEdge_iff
    {a b : (boundarySlice e) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (w_a : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i) :
    (∃ L₀ : (Δ[1] : SSet.{u}) ⟶ (fatHemisphereTargetInSlice e i).left,
      L₀ ≫ (fatHemisphereTargetInSlice e i).hom =
        SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      stdSimplex.δ 1 ≫ L₀ = w_a.left ∧
      stdSimplex.δ 0 ≫ L₀ = (chartIdentity b ≫ T).left) ↔
    Nonempty (HemisphereChartPrism w_a (chartIdentity a ≫ r ≫ T)) := by
  have hR := classifierTarget_rightFibrations e i
  constructor
  · rintro ⟨L₀, hL, h₀, h₁⟩
    exact exists_restrictionPrism_of_markedEdge hR r T w_a L₀ hL h₀ h₁
  · rintro ⟨H⟩
    let k := representedEdge r
    let w := triangleEdgeInSlice (Edge.CompStruct.compId k)
    let M := SSet.yonedaEquiv.symm w.edge ≫ T.left
    have hM : M ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm k.edge := by
      dsimp only [M]
      rw [Category.assoc, Over.w]
      exact (SSet.yonedaEquiv_symm_comp w.edge (pointRepresentable b).hom).trans
        (triangleEdgeInSlice_projection (Edge.CompStruct.compId k))
    have h₀ : stdSimplex.δ 1 ≫ M = (chartIdentity a ≫ r ≫ T).left := by
      dsimp only [M]
      rw [← Category.assoc, w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        representedEdge_value]
      rfl
    have h₁ : stdSimplex.δ 0 ≫ M = (chartIdentity b ≫ T).left := by
      dsimp only [M]
      rw [← Category.assoc, w.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
      rfl
    obtain ⟨L₀, hL, hL₀, hL₁⟩ := exists_edge_of_sourcePrism hR k M hM _ _ H h₀
    exact ⟨L₀, hL, hL₀, hL₁.trans h₁⟩

/-- Every constant-upper target mark `T` intertwined with an equivalence
`equatorMap` along `nativeJoinedLeg e i` is a categorical equivalence and its
identity value `chartIdentity b ≫ T` is final in the unbased fat target for
arbitrary degree `i : ℕ` without terminality. -/
theorem constantUpperMark_isHFinal
    (υ : SphereTruncation (overcategoryVertex e) i)
    {d b : (boundarySlice e) _⦋0⦌}
    (inclusion : pointRepresentable d ⟶ pointRepresentable b)
    (hι : categoricalEquivalences inclusion.left)
    (equatorMap : pointRepresentable d ⟶ nativeTargetCones e i)
    (heq : categoricalEquivalences equatorMap.left)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i)
    (hT : inclusion ≫ T = equatorMap ≫ nativeJoinedLeg e i) :
    categoricalEquivalences T.left ∧
    SimplicialMap.IsHFinal
      (SSet.yonedaEquiv ((chartIdentity b ≫ T).left ≫ fatTargetUnbased e i)) := by
  have hJ : categoricalEquivalences (nativeJoinedLeg e i).left :=
    categoricalEquivalences.comp_mem _ _
      (nativeTargetComparison_categoricalEquivalences e i)
      (thinToFatTargetInSlice_categorical e i)
  have hTcat : categoricalEquivalences T.left := by
    apply categoricalEquivalences.of_precomp inclusion.left T.left hι
    change categoricalEquivalences (inclusion ≫ T).left
    rw [hT]
    exact categoricalEquivalences.comp_mem _ _ heq hJ
  exact ⟨hTcat, (targetMark_categorical_iff_isHFinal e i υ T (chartIdentity b ≫ T) rfl).2.1.1 hTcat⟩

end TargetFinality

section RestrictionEdgeAssembly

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

/-- For arbitrary degree `i : ℕ` without terminality, the projected lower
marked restriction equality through `tAbs` holds if and only if there is a
single marked restriction edge `L₀` in `fatHemisphereTargetInSlice eσ i` over
`representedEdge M.restriction` from `s ≫ fatHemisphereRestrictionInSlice eσ i`
to `chartIdentity bσ ≫ T`. -/
theorem exists_markedRestrictionEdge_iff_lowerMarkedRestriction_eq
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
    (∃ L₀ : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left,
      L₀ ≫ (fatHemisphereTargetInSlice eσ i).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L₀ = (s ≫ fatHemisphereRestrictionInSlice eσ i).left ∧
      stdSimplex.δ 0 ≫ L₀ = (chartIdentity bσ ≫ T).left) ↔
    projectedPointClass Qσ ((s ≫ fatHemisphereRestrictionInSlice eσ i) ≫ tAbs) =
      projectedPointClass Qσ ((chartIdentity aσ ≫ M.restriction ≫ T) ≫ tAbs) := by
  rw [exists_markedTargetRestrictionEdge_iff eσ i M.restriction
    (s ≫ fatHemisphereRestrictionInSlice eσ i) T]
  exact (lowerMarkedRestriction_eq_iff σ p q i J' M υ s u T tAbs htAbs hAbs hMark).1.symm

set_option maxHeartbeats 2400000 in
/-- Full arbitrary-degree (`∀ i : ℕ`, non-terminal) boundary comparison from
source joint-cone finality, target cone finality at `bσ`, and a single marked
restriction edge over `representedEdge M.restriction`: constructs the equator
evaluation isomorphism `dσ ≅ overcategoryVertex υ.evaluation`, proves the
general lower marked restriction equality through `tAbs`, and assembles the
`HemisphereIdentityComparison` and projected `B.boundary` unit equation. -/
theorem exists_originalHemisphereBoundaryAssembly_of_finalRestrictionEdge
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
    (w_b : Over.mk (pointClass bσ) ⟶ fatHemisphereTargetInSlice eσ i)
    (hw_b : SimplicialMap.IsHFinal (SSet.yonedaEquiv (w_b.left ≫ fatTargetUnbased eσ i)))
    (L₀ : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice eσ i).left)
    (hL₀ : L₀ ≫ (fatHemisphereTargetInSlice eσ i).hom =
      SSet.yonedaEquiv.symm (representedEdge M.restriction).edge)
    (hδ₁ : stdSimplex.δ 1 ≫ L₀ = (s ≫ fatHemisphereRestrictionInSlice eσ i).left)
    (hδ₀ : stdSimplex.δ 0 ≫ L₀ = w_b.left) :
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
  obtain ⟨T₀, hT₀eq, ⟨K₀⟩⟩ := exists_targetMark_of_markedRestrictionEdge eσ i M.restriction
    (s ≫ fatHemisphereRestrictionInSlice eσ i) w_b L₀ hL₀ hδ₁ hδ₀
  have hT₀ : categoricalEquivalences T₀.left :=
    (targetMark_categorical_iff_isHFinal eσ i υ T₀ w_b hT₀eq).2.1.2 hw_b
  exact exists_originalHemisphereBoundaryAssembly_of_targetMark σ p q i J' M s hs υ B
    CX CY hJ' sphere T₀ hT₀ K₀

end RestrictionEdgeAssembly

end

end HigherToposTheory.RelativeHomotopyBoundary
