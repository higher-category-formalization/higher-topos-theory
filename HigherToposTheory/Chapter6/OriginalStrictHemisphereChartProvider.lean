module

import all HigherToposTheory.Chapter6.OriginalHemisphereChartIdentity
import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalHemisphereStrictSlice
import all Mathlib.AlgebraicTopology.ModelCategory.Homotopy

/-!
# The strict chart for the original hemisphere boundary

The chart maps into the iterated slice of the composing simplex of
HTT Remark 6.5.1.5 (printed p. 660, PDF p. 678).

<https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678>
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen

attribute [local instance] quasicategory_simplicialOvercategory
set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem overMaps_areHomotopic_of_rightAnodyne
    {A S : SSet.{u}} {R : Over S} [R.left.Quasicategory] (hR : rightFibrations R.hom)
    {b : A ⟶ S} (f g : Over.mk b ⟶ R) {M : SSet.{u}} (j : M ⟶ A)
    (hj : rightAnodyneExtensions j) (h : j ≫ f.left = j ≫ g.left) :
    AreHomotopic f.left g.left := by
  let I := SSet.coherentIso.{u}
  let k := coherentEndpoints.{u}
  let : Mono k := coherentEndpoints_mono
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j k
  let v : A ⊗ twoPoints.{u} ⟶ R.left :=
    { app d := ↾fun uv ↦ if uv.2.down then g.left.app d uv.1 else f.left.app d uv.1
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨a⟩⟩
        cases a
        · exact ConcreteCategory.congr_hom (f.left.naturality φ) x
        · exact ConcreteCategory.congr_hom (g.left.naturality φ) x }
  let w : M ⊗ I ⟶ R.left := fst _ _ ≫ j ≫ f.left
  have hw : (j ▷ twoPoints.{u}) ≫ v = (M ◁ k) ≫ w := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨a⟩⟩
    cases a
    · rfl
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h d) x).symm
  let l := P.isPushout.desc v w hw
  have hl : P.inl ≫ P.ι = A ◁ k := P.inl_ι
  have hr : P.inr ≫ P.ι = j ▷ I := P.inr_ι
  let sq : CommSq l P.ι R.hom (fst _ _ ≫ b) := ⟨by
    apply P.isPushout.hom_ext
    · rw [reassoc_of% (P.isPushout.inl_desc v w hw), reassoc_of% hl, whiskerLeft_fst_assoc]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, ⟨a⟩⟩
      cases a
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) d) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) d) x
    · rw [reassoc_of% (P.isPushout.inr_desc v w hw), reassoc_of% hr, whiskerRight_fst_assoc]
      simp only [w, Category.assoc, Over.w f, Over.mk_hom]
    ⟩
  let eP : Arrow.mk P.ι ≅ Arrow.mk P.flipTensor.ι :=
    Arrow.isoMk (Iso.refl _) (β_ _ _)
  have hLift : HasLiftingProperty P.ι R.hom :=
    (HasLiftingProperty.iff_of_arrow_iso_left eP _).2
      (rightAnodyneExtensions_cartesianPushoutProduct hj P.flipTensor _ hR)
  let : sq.HasLift := hLift.sq_hasLift sq
  have hEnds : (A ◁ k) ≫ sq.lift = v := by
    rw [← hl, Category.assoc, sq.fac_left, P.isPushout.inl_desc]
  have he (a : Bool) : endInclusion A (if a then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) ≫
      sq.lift = (if a then g.left else f.left) := by
    let m : A ⟶ A ⊗ twoPoints.{u} := lift (𝟙 A) { app _ := ↾fun _ ↦ ULift.up a }
    have hm : m ≫ (A ◁ k) =
        endInclusion A (if a then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [m]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        intro x
        cases a <;> rfl
    rw [← hm, Category.assoc, hEnds]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    cases a <;> rfl
  exact (areHomotopic_iff_areLeftHomotopic _ _).2
    ⟨coherentIsoCylinder A, sq.lift, he false, he true⟩

private theorem representedEdge_categorical_of_isIso
    {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    (m : pointRepresentable a ⟶ pointRepresentable b)
    (hm : IsIso (HomotopyCategory.homMk (representedEdge m))) :
    categoricalEquivalences m.left := by
  let j := (chartIdentity a).left
  have hj : rightAnodyneExtensions j := (overcategoryVertex_id_final a).rightAnodyneExtensions_point
  have hv : IsFinal (pointSlice D b) (overcategoryVertex (representedEdge m)) :=
    (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (representedEdge m)).1
        ((isTruncatedMorphism_neg_two_iff_isIso _).2 hm))
  have hval : j ≫ m.left = SSet.const (overcategoryVertex (representedEdge m)) :=
    (representedEdge_value m).symm
  have hjm : rightAnodyneExtensions (j ≫ m.left) :=
    hval.symm ▸ hv.rightAnodyneExtensions_point
  let sq : CommSq j (j ≫ m.left) (pointRepresentable a).hom (pointRepresentable b).hom :=
    ⟨by rw [Category.assoc, Over.w m]⟩
  have ha := representable_rightFibrations a
  have hb := representable_rightFibrations b
  let : sq.HasLift := (hjm _ ha).sq_hasLift sq
  let n : pointRepresentable b ⟶ pointRepresentable a := Over.homMk sq.lift sq.fac_right
  let : (pointRepresentable a).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (pointRepresentable b).left.Quasicategory := quasicategory_simplicialOvercategory _
  apply (categoricalEquivalences_iff_exists_inverse m.left).2
  refine ⟨n.left, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ?_⟩
  · exact overMaps_areHomotopic_of_rightAnodyne ha (m ≫ n) (𝟙 _) j hj (by
      change j ≫ m.left ≫ sq.lift = j ≫ 𝟙 _
      rw [← Category.assoc, sq.fac_left, Category.comp_id])
  · exact overMaps_areHomotopic_of_rightAnodyne hb (n ≫ m) (𝟙 _) _ hjm (by
      change (j ≫ m.left) ≫ sq.lift ≫ m.left = (j ≫ m.left) ≫ 𝟙 _
      rw [← Category.assoc (j ≫ m.left), sq.fac_left, Category.comp_id])

private abbrev strictChartVertex {X : SSet.{u}} {D : SSet.{u+1}}
    (J : nerve X ⟶ D) (A : KanSlice X) : D _⦋0⦌ :=
  J.app _ (sliceVertex A)

private theorem exists_representedEquivalence_of_iso
    {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    (v : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    ∃ m : pointRepresentable a ⟶ pointRepresentable b,
      categoricalEquivalences m.left ∧ HomotopyCategory.homMk (representedEdge m) = v.hom := by
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom v.hom
  obtain ⟨m, hm⟩ := exists_representedEdge_eq k
  have he := (congrArg HomotopyCategory.homMk hm).trans hk
  exact ⟨m, representedEdge_categorical_of_isIso m (he.symm ▸ inferInstance), he⟩

private theorem projectedVertexIso {D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory]
    (Q : D ⟶ E)
    (hQ : categoricalEquivalences Q) {a b : D _⦋0⦌}
    (v : HomotopyCategory.mk (Q.app _ a) ≅ HomotopyCategory.mk (Q.app _ b)) :
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  let G := mapHomotopyCategory Q
  let : G.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hQ
  exact ⟨G.preimageIso v⟩

private theorem exists_edge_of_sourcePrism
    {D : SSet.{u}} {R : Over D} (hR : rightFibrations R.hom)
    {a b : D _⦋0⦌} (k : Edge a b)
    (M : (Δ[1] : SSet.{u}) ⟶ R.left)
    (hM : M ≫ R.hom = SSet.yonedaEquiv.symm k.edge)
    (f g : Over.mk (pointClass a) ⟶ R) (h : HemisphereChartPrism f g)
    (hEnd : stdSimplex.δ 1 ≫ M = g.left) :
    ∃ L : (Δ[1] : SSet.{u}) ⟶ R.left,
      L ≫ R.hom = SSet.yonedaEquiv.symm k.edge ∧
      stdSimplex.δ 1 ≫ L = f.left ∧ stdSimplex.δ 0 ≫ L = stdSimplex.δ 0 ≫ M := by
  let I := SSet.coherentIso.{u}
  let w := SSet.yonedaEquiv.symm SSet.coherentIso.hom.{u}.edge
  let c : (Δ[1] : SSet.{u}) ⟶ Pt := stdSimplex.isTerminalObj₀.from _
  let N := lift c w ≫ h.map
  have ends (j : Fin 2) :
      stdSimplex.δ j ≫ lift c w =
        endInclusion Pt (if j = 1 then SSet.coherentIso.x₀ else SSet.coherentIso.x₁) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, lift_snd]
      fin_cases j
      · exact SSet.coherentIso.hom.{u}.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
      · exact SSet.coherentIso.hom.{u}.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hN₀ : stdSimplex.δ 1 ≫ N = f.left := by
    dsimp only [N]
    rw [← Category.assoc, ends, ite_eq_left rfl]
    exact h.zero
  have hN₁ : stdSimplex.δ 0 ≫ N = g.left := by
    dsimp only [N]
    rw [← Category.assoc, ends, ite_eq_right (by decide)]
    exact h.one
  have hN : N ≫ R.hom = SSet.yonedaEquiv.symm (Edge.id a).edge := by
    dsimp only [N]
    rw [Category.assoc, h.base]
    change lift c w ≫ fst Pt I ≫ pointClass a = _
    rw [lift_fst_assoc]
    rw [pointClass, SSet.comp_const, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let t := Edge.CompStruct.idComp k
  let B := SSet.yonedaEquiv.symm t.simplex
  obtain ⟨v, hv₂, hv₀⟩ := horn₂₁.isPushout.exists_desc N M (hN₁.trans hEnd.symm)
  let sq : CommSq v (horn 2 1).ι R.hom B := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, hv₂, hN, ← Category.assoc, horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
    · rw [← Category.assoc, hv₀, hM, ← Category.assoc, horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]⟩
  let : InnerFibration R.hom :=
    (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hR)
  have hp : HasLiftingProperty (horn 2 1).ι R.hom :=
    mem_innerFibrations R.hom _ (.intro 1 (by decide) (by decide))
  let : sq.HasLift := hp.sq_hasLift sq
  have d₂ : stdSimplex.δ (2 : Fin 3) ≫ sq.lift = N := by
    rw [← horn.ι_ι_assoc (1 : Fin 3) 2 (by decide), sq.fac_left, hv₂]
  have d₀ : stdSimplex.δ (0 : Fin 3) ≫ sq.lift = M := by
    rw [← horn.ι_ι_assoc (1 : Fin 3) 0 (by decide), sq.fac_left, hv₀]
  refine ⟨stdSimplex.δ (1 : Fin 3) ≫ sq.lift, ?_, ?_, ?_⟩
  · rw [Category.assoc, sq.fac_right]
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm t.d₁)
  · have hf : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by decide
    rw [← Category.assoc, show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) by
        simpa only [Functor.map_comp, CosimplicialObject.δ] using congrArg stdSimplex.map hf,
      Category.assoc, d₂, hN₀]
  · have hf : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by decide
    rw [← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) by
        simpa only [Functor.map_comp, CosimplicialObject.δ] using congrArg stdSimplex.map hf,
      Category.assoc, d₀]

/-- The two marked endpoint equations for a single restriction lift are
equivalent to a coherent comparison at the source identity. The base
edge is the represented edge itself in both directions. -/
theorem exists_markedHemisphereRestriction_iff
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    {a b : (boundarySlice e) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i) :
    (∃ L : (Δ[1] : SSet.{u}) ⟶ (fatHemisphereTargetInSlice e i).left,
      L ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      stdSimplex.δ 1 ≫ L = (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity b ≫ T).left) ↔
    Nonempty (HemisphereChartPrism (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i)
      (chartIdentity a ≫ r ≫ T)) := by
  have hR := classifierTarget_rightFibrations e i
  constructor
  · rintro ⟨L, hL, h₀, h₁⟩
    exact exists_restrictionPrism_of_markedEdge hR r T _ L hL h₀ h₁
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
    obtain ⟨L, hL, hL₀, hL₁⟩ := exists_edge_of_sourcePrism hR k M hM _ _ H h₀
    exact ⟨L, hL, hL₀, hL₁.trans h₁⟩

/-- If the original evaluated equator is final, a restriction lift exists
with any prescribed classifier values at both ends of the represented edge. -/
theorem exists_markedHemisphereRestriction_of_final
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) i)
    (hυ : IsFinal (boundarySlice e) (overcategoryVertex υ.evaluation))
    {a b : (boundarySlice e) _⦋0⦌}
    (r : pointRepresentable a ⟶ pointRepresentable b)
    (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i)
    (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i) :
    ∃ L : (Δ[1] : SSet.{u}) ⟶ (fatHemisphereTargetInSlice e i).left,
      L ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm (representedEdge r).edge ∧
      stdSimplex.δ 1 ≫ L = (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i).left ∧
      stdSimplex.δ 0 ≫ L = (chartIdentity b ≫ T).left := by
  let R := fatHemisphereTargetInSlice e i
  let D := boundarySlice e
  let π : R ⟶ Over.mk (𝟙 D) := Over.homMk R.hom (Category.comp_id _)
  obtain ⟨t, _, ht⟩ := exists_nativeFatTargetComparison e i υ
  have hR : trivialKanFibrations R.hom := by
    apply trivial_of_rightFibration_categorical ((isRightFibration_iff_rightFibrations _).2
      (classifierTarget_rightFibrations e i))
    rw [← Over.w t]
    exact categoricalEquivalences.comp_mem _ _ ht (categorical_of_trivial
      ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hυ))
  apply (exists_markedHemisphereRestriction_iff e i r S T).2
  apply HemisphereChartPrism.of_trivialLift π (trivialKanFibrations_eq_rlp_monomorphisms ▸ hR)
  apply Over.OverMorphism.ext
  exact (Over.w (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i)).trans
    (Over.w (chartIdentity a ≫ r ≫ T)).symm

/-- The comparison of the sphere and last-vertex projections need only
be established at the identity of the strict source. Extend the specified
thin source point, and retain it as the source classifier's identity. -/
theorem exists_hemisphereSourceMark_atIdentity
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    {τ : SphereTruncation y (i + 1)} {P : BoundarySourceProduct e τ}
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (productEval : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (v : Over.mk (pointClass a) ⟶ sourceOver e i)
    (hpair : (chartIdentity a ≫ product ≫ productEval ≫
        (sourceRepresentableComparisonData e i τ P).val).left ≫ hemisphereSourceComparison e i =
      v.left ≫ hemisphereSourceComparison e i) :
    ∃ S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i,
      chartIdentity a ≫ S = v ≫ thinToFatSourceInSlice e i ∧
      Nonempty (HemisphereChartPrism (product ≫ productEval ≫ nativeSourceLeg e i τ P) S) := by
  let ev := coneEvaluation y (sphereLast i)
  let d := edgeTargetSlice e
  let A : Over (boundarySlice e) := Over.mk (pullback.snd ev d ≫ (nativeBaseIso e).inv)
  let q : sourceOver e i ⟶ A := Over.homMk (hemisphereSourceComparison e i) (by
    change _ ≫ (pullback.snd ev d ≫ (nativeBaseIso e).inv) =
      hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv
    rw [← Category.assoc, hemisphereSourceComparison_projection])
  let s := v ≫ thinToFatSourceInSlice e i
  let R := fatHemisphereSourceInSlice e i
  have hR : rightFibrations R.hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (fatHemisphereSourceEvaluation_rightFibrations e i)
  let j := chartIdentity a
  let sq : CommSq s.left j.left R.hom (pointRepresentable a).hom :=
    ⟨(Over.w s).trans (Over.w j).symm⟩
  let : sq.HasLift := ((overcategoryVertex_id_final a).rightAnodyneExtensions_point _ hR).sq_hasLift sq
  let S : pointRepresentable a ⟶ R := Over.homMk sq.lift sq.fac_right
  have hS : j ≫ S = s := Over.OverMorphism.ext sq.fac_left
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q.left :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ hemisphereSourceComparison_trivialKanFibrations e i
  let n := product ≫ productEval ≫ (sourceRepresentableComparisonData e i τ P).val
  have h' : (j ≫ n) ≫ q = v ≫ q := Over.OverMorphism.ext hpair
  obtain ⟨H⟩ := HemisphereChartPrism.of_trivialLift q hq h'
  let H' := H.whisker (𝟙 (Over.mk (pointClass a))) (thinToFatSourceInSlice e i)
  let m := product ≫ productEval ≫ nativeSourceLeg e i τ P
  have Hp : HemisphereChartPrism (j ≫ m) (j ≫ S) := by
    simpa only [Category.id_comp, hS, s, m, n, nativeSourceLeg, Category.assoc] using H'
  obtain ⟨K, h₀, h₁, _, hb⟩ := exists_representedPrism_of_identityInterval hR m S Hp.map
    Hp.zero Hp.one Hp.base
  exact ⟨S, hS, ⟨⟨K, h₀, h₁, hb⟩⟩⟩

set_option maxHeartbeats 900000 in
/-- Read the constant-upper mark through the supplied equator cone. The
classifier is built by extending the evaluated equator across the represented
inclusion. Its evaluation at the source identity retains the specified
comparison with the last vertex of the supplied cone. -/
theorem exists_hemisphereConstantUpperMark
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) i)
    {d b : (boundarySlice e) _⦋0⦌}
    (inclusion : pointRepresentable d ⟶ pointRepresentable b)
    (hι : categoricalEquivalences inclusion.left)
    (u : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hu : categoricalEquivalences u.left) :
    let Q := Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom)
    let ev : Q ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
      Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)
    let res : Q ⟶ nativeTargetCones e i := Over.homMk (sphereConeRestriction υ) rfl
    ∃ (v : pointRepresentable b ⟶ Q) (equator : pointRepresentable d ⟶ nativeTargetCones e i)
      (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i),
      categoricalEquivalences equator.left ∧
      equator = inclusion ≫ v ≫ res ∧ inclusion ≫ T = equator ≫ nativeJoinedLeg e i ∧
      Nonempty (HemisphereChartPrism (chartIdentity d ≫ inclusion ≫ v ≫ ev)
        (chartIdentity d ≫ u)) := by
  dsimp only
  let Q := Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom)
  let ev : Q ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
    Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)
  let res : Q ⟶ nativeTargetCones e i := Over.homMk (sphereConeRestriction υ) rfl
  let : (pointRepresentable b).left.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨m, H, hm, h₀, h₁, hb⟩ := exists_coherentInverseOverRightFibration inclusion hι
    (isRightFibration_simplicialOvercategoryProjection _)
  let V := overSection ev (sphereConeToRepresentable_trivialKanFibrations υ)
  let v := m ≫ u ≫ V.val
  let E := inclusion ≫ v ≫ res
  let T := v ≫ res ≫ nativeJoinedLeg e i
  have hv : categoricalEquivalences v.left := categoricalEquivalences.comp_mem _ _ hm
    (categoricalEquivalences.comp_mem _ _ hu (overSection_categorical ev _))
  have hv' : v ≫ ev = m ≫ u := by
    change (m ≫ u ≫ V.val) ≫ ev = _
    rw [Category.assoc, Category.assoc, V.property, Category.comp_id]
  have hE : categoricalEquivalences E.left := categoricalEquivalences.comp_mem _ _ hι
    (categoricalEquivalences.comp_mem _ _ hv
      (categorical_of_trivial (sphereConeRestriction_trivialKanFibrations υ)))
  refine ⟨v, E, T, hE, rfl, by simp only [T, E, Category.assoc], ?_⟩
  let K : HemisphereChartPrism (inclusion ≫ m) (𝟙 (pointRepresentable d)) := ⟨H, h₀, h₁, hb⟩
  refine ⟨?_⟩
  change HemisphereChartPrism (chartIdentity d ≫ inclusion ≫ v ≫ ev) (chartIdentity d ≫ u)
  rw [hv']
  simpa only [Category.assoc, Category.id_comp] using K.whisker (chartIdentity d) u
private abbrev strictSmallArrow {X : SSet.{u}} {A B : KanSlice X}
    (m : A.val ⟶ B.val) : ForgetEnrichment.of SSet.{u} A ⟶ ForgetEnrichment.of SSet.{u} B :=
  (eHomEquiv SSet.{u}).symm (strictOverPoint m)

private abbrev strictOrdinaryArrow {X : SSet.{u}} {A B : KanSlice X}
    (m : A.val ⟶ B.val) := (ordinaryEquiv.{u,u+1} (KanSlice X)).functor.map (strictSmallArrow m)

private theorem strictSmallArrow_id {X : SSet.{u}} (A : KanSlice X) :
    strictSmallArrow (𝟙 A.val) = 𝟙 (ForgetEnrichment.of SSet.{u} A) := by
  apply (eHomEquiv SSet.{u}).injective
  apply (SSet.unitHomEquiv _).injective
  apply Subtype.ext
  rfl

private theorem strictSmallArrow_comp {X : SSet.{u}} {A B C : KanSlice X}
    (m : A.val ⟶ B.val) (n : B.val ⟶ C.val) :
    strictSmallArrow (m ≫ n) = strictSmallArrow m ≫ strictSmallArrow n := by
  apply (eHomEquiv SSet.{u}).injective
  apply (SSet.unitHomEquiv _).injective
  apply Subtype.ext
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  rfl

private theorem strictSliceEdge_eq_of_cylinder {X : SSet.{u}} {A B : KanSlice X} {m n : A.val ⟶ B.val}
    (H : A.val.left ⊗ SSet.coherentIso.{u} ⟶ B.val.left)
    (h₀ : endInclusion A.val.left SSet.coherentIso.x₀ ≫ H = m.left)
    (h₁ : endInclusion A.val.left SSet.coherentIso.x₁ ≫ H = n.left)
    (hb : H ≫ B.val.hom = fst _ _ ≫ A.val.hom) :
    HomotopyCategory.homMk (strictSliceEdge m) = HomotopyCategory.homMk (strictSliceEdge n) := by
  let K := SSet.coherentIso.{u}
  let E := sliceSimplicialMappingHomEquiv A.val B.val K
  let G := E.symm (Over.homMk H hb)
  have eval (x : K _⦋0⦌) (l : A.val ⟶ B.val)
      (hx : endInclusion A.val.left x ≫ H = l.left) :
      SSet.yonedaEquiv ((SSet.const x : Pt ⟶ K) ≫ G) =
        SSet.unitHomEquiv _ (strictOverPoint l) := by
    apply Subtype.ext
    rw [← sliceSimplicialMappingHomEquiv_yoneda, Equiv.symm_apply_apply,
      sliceSimplicialMappingHomEquiv_comp_parameter]
    change (A.val.left ◁ (SSet.const x : Pt ⟶ K)) ≫ (E G).left = _
    rw [Equiv.apply_symm_apply]
    change (A.val.left ◁ (SSet.const x : Pt ⟶ K)) ≫ H =
      (SSet.unitHomEquiv _ (strictOverPoint l)).val
    rw [strictOverPoint, Equiv.apply_symm_apply]
    have h : (A.val.left ◁ (SSet.const x : Pt ⟶ K)) =
        fst A.val.left Pt ≫ endInclusion A.val.left x := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
      · simp [SSet.comp_const]
    rw [h, Category.assoc, hx]
  let v := SSet.coherentIso.hom.map G
  let Y := SSet.uliftFunctor.{u+1,u}.obj (sliceEnrichedMapping A.val B.val)
  let w : Y.Edge (ULift.up (G.app _ SSet.coherentIso.x₀)) (ULift.up (G.app _ SSet.coherentIso.x₁)) :=
    ⟨ULift.up v.edge, congrArg ULift.up v.src_eq, congrArg ULift.up v.tgt_eq⟩
  have v₀ := eval _ m h₀
  have v₁ := eval _ n h₁
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at v₀ v₁
  apply BifibrantSliceNerve.ordinaryPointHom_eq_of_components (strictOrdinaryArrow m) (strictOrdinaryArrow n)
  change SSet.π₀.mk (X := Y) (ULift.up (SSet.unitHomEquiv _ (strictOverPoint m))) =
    SSet.π₀.mk (X := Y) (ULift.up (SSet.unitHomEquiv _ (strictOverPoint n)))
  let component (x : (A ⟶[SSet.{u}] B) _⦋0⦌) := SSet.π₀.mk (X := Y) (ULift.up x)
  exact (congrArg component v₀.symm).trans ((SSet.π₀.sound w).trans (congrArg component v₁))

private def overCoherentCylinder {X : SSet.{u}} (A : Over X) : Cylinder A :=
  let K := SSet.coherentIso.{u}
  let m := fst A.left K ≫ A.hom
  letI : K.KanComplex := coherentIso_kanComplex
  { I := Over.mk m
    i₀ := Over.homMk (endInclusion _ SSet.coherentIso.x₀) (lift_fst_assoc _ _ _)
    i₁ := Over.homMk (endInclusion _ SSet.coherentIso.x₁) (lift_fst_assoc _ _ _)
    π := Over.homMk (fst A.left K) rfl
    i₀_π := Over.OverMorphism.ext (lift_fst _ _)
    i₁_π := Over.OverMorphism.ext (lift_fst _ _)
    weakEquivalence_π := (weakEquivalences_over_iff _ _).2 ((weakEquivalence_iff _).2
      (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
        (trivialKanFibrations_fst_of_kanComplex_of_isWeaklyContractible A.left K
          coherentIso_isWeaklyContractible))) }

private theorem overCoherentCylinder_good {X : SSet.{u}} (A : Over X) :
    (overCoherentCylinder A).IsGood := by
  let C := overCoherentCylinder A
  refine ⟨(cofibrations_over_iff _ _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 ?_)⟩
  let k := coprodComparison (Over.forget X) A A
  have hk : k ≫ C.i.left = coprod.desc (endInclusion A.left SSet.coherentIso.x₀)
      (endInclusion A.left SSet.coherentIso.x₁) := by
    apply coprod.hom_ext
    · rw [inl_coprodComparison_assoc, coprod.inl_desc]
      exact congrArg Over.Hom.left C.inl_i
    · rw [inr_coprodComparison_assoc, coprod.inr_desc]
      exact congrArg Over.Hom.left C.inr_i
  have : Mono (k ≫ C.i.left) :=
    hk.symm ▸ mono_coprod_desc_const_endpoints _ _ coherentIso_x₀_ne_x₁
  change Mono C.i.left
  have hm : (asIso k).inv ≫ (k ≫ C.i.left) = C.i.left := Iso.inv_hom_id_assoc (asIso k) _
  exact hm ▸ (show Mono ((asIso k).inv ≫ (k ≫ C.i.left)) from inferInstance)

set_option maxHeartbeats 1300000 in
private theorem strictSliceEdge_isIso_of_weakEquivalence {X : SSet.{u}} {A B : KanSlice X}
    (m : A.val ⟶ B.val) [WeakEquivalence m.left] :
    IsIso (HomotopyCategory.homMk (strictSliceEdge m)) := by
  have cofib (D : Over X) : IsCofibrant D := by
    let j := (initial.to D).left
    have hI : IsInitial (⊥_ (Over X)).left :=
      initialIsInitial.isInitialObj (Over.forget X)
    have : Mono j := by
      rw [show j = (hI.uniqueUpToIso initialIsInitial).hom ≫ initial.to D.left from
        hI.hom_ext _ _]
      infer_instance
    exact (isCofibrant_iff _).2 ((cofibrations_over_iff _ _).2
      ((SSet.modelCategoryQuillen.cofibration_iff _).2 this))
  have := cofib A.val
  have := cofib B.val
  have : Fibration A.val.hom := A.property
  have : Fibration B.val.hom := B.property
  have := slice_isFibrant_of_fibration A.val
  have := slice_isFibrant_of_fibration B.val
  have : WeakEquivalence m := (weakEquivalences_over_iff _ _).2 inferInstance
  obtain ⟨n, h₀, h₁⟩ := RightHomotopyClass.whitehead m
  have eq {A' B' : KanSlice X} {f g : A'.val ⟶ B'.val} (h : RightHomotopyRel f g) :
      HomotopyCategory.homMk (strictSliceEdge f) = HomotopyCategory.homMk (strictSliceEdge g) := by
    have : Fibration B'.val.hom := B'.property
    have := slice_isFibrant_of_fibration B'.val
    have := overCoherentCylinder_good A'.val
    let H := h.leftHomotopy (overCoherentCylinder A'.val)
    exact strictSliceEdge_eq_of_cylinder H.h.left (congrArg Over.Hom.left H.h₀)
      (congrArg Over.Hom.left H.h₁) (Over.w H.h)
  have id (D : KanSlice X) : HomotopyCategory.homMk (strictSliceEdge (𝟙 D.val)) = 𝟙 _ := by
    change BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow (𝟙 D.val)) = _
    rw [show strictOrdinaryArrow (𝟙 D.val) = 𝟙 _ by
      dsimp only [strictOrdinaryArrow]; rw [strictSmallArrow_id]; exact (ordinaryEquiv.{u,u+1} (KanSlice X)).functor.map_id _]
    exact BifibrantSliceNerve.ordinaryPointHom_id _
  have comp {D E F : KanSlice X} (a : D.val ⟶ E.val) (b : E.val ⟶ F.val) :
      HomotopyCategory.homMk (strictSliceEdge a) ≫ HomotopyCategory.homMk (strictSliceEdge b) =
        HomotopyCategory.homMk (strictSliceEdge (a ≫ b)) := by
    change BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow a) ≫
      BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow b) =
        BifibrantSliceNerve.ordinaryPointHom (strictOrdinaryArrow (a ≫ b))
    rw [BifibrantSliceNerve.ordinaryPointHom_comp]
    congr 1
    dsimp only [strictOrdinaryArrow]
    rw [strictSmallArrow_comp, Functor.map_comp]
  exact ⟨⟨HomotopyCategory.homMk (strictSliceEdge n),
    (comp m n).trans ((eq h₀).trans (id A)), (comp n m).trans ((eq h₁).trans (id B))⟩⟩

section OriginalTriangle

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h)
  {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (i : ℕ)

local notation "e" => triangleEdgeInSlice σ
local notation "𝒬σ" => triangleBoundaryProjection σ

set_option maxHeartbeats 1000000 in
omit [Fibration p] in
/-- Identify the strict source product with the supplied product in the
same lifted chart. The mate is used on the literal evaluated upper sphere,
and the last leg is the comparison of the supplied source product. -/
theorem exists_originalStrictProductEvaluation
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct e τ} {υ : SphereTruncation (overcategoryVertex e) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (J' : nerve X ⟶ boundarySlice e) (hJ' : J' ≫ 𝒬σ = CX)
    (mate : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    ∃ productEval : pointRepresentable (strictChartVertex J' (strictSourceProduct p q i)) ⟶
        pointRepresentable (overcategoryVertex P.evaluation),
      categoricalEquivalences productEval.left := by
  let A := strictEvaluatedSphere q i
  let a := sliceVertex A
  let P' := strictChartVertex J' (strictSourceProduct p q i)
  have hv : (nervePullback p).app _ a = sliceVertex (strictSourceProduct p q i) := by
    apply (coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice X))).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
    change (kanPullback p).obj (a.obj _) = _
    rw [← coherentNerveVertexEquiv_eval, Equiv.apply_symm_apply]
  obtain ⟨η⟩ := arrow_iso_of_areHomotopic mate (Edge.id a)
  have hleft : (nervePullback p ≫ CX).app _ a = (𝒬σ).app _ P' := by
    change CX.app _ ((nervePullback p).app _ a) = (J' ≫ 𝒬σ).app _ (sliceVertex _)
    rw [hJ', hv]
  let β : HomotopyCategory.mk ((𝒬σ).app _ P') ≅
      HomotopyCategory.mk (F.app _ (strictChartVertex CY A)) :=
    eqToIso (congrArg HomotopyCategory.mk hleft.symm) ≪≫
      Arrow.leftFunc.mapIso η
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  let γ := β ≪≫ (mapHomotopyCategory F).mapIso sphere ≪≫
    (asIso (HomotopyCategory.homMk B.comparison)).symm
  obtain ⟨productIso⟩ := projectedVertexIso 𝒬σ
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ)) γ
  obtain ⟨m, hm, _⟩ := exists_representedEquivalence_of_iso productIso
  exact ⟨m, hm⟩

/-- The three represented maps of a fixed lift of the source chart, with
their edges specified in the original iterated slice itself. -/
structure OriginalStrictHemisphereDiagram (J' : nerve X ⟶ boundarySlice e) where
  product : pointRepresentable (strictChartVertex J' (strictHemisphereSource p q i)) ⟶
    pointRepresentable (strictChartVertex J' (strictSourceProduct p q i))
  restriction : pointRepresentable (strictChartVertex J' (strictHemisphereSource p q i)) ⟶
    pointRepresentable (strictChartVertex J' (strictHemisphereTarget p q i))
  inclusion : pointRepresentable (strictChartVertex J' (strictEvaluatedEquator p i)) ⟶
    pointRepresentable (strictChartVertex J' (strictHemisphereTarget p q i))
  product_edge : representedEdge product = (strictSourceProductEdge p q i).map J'
  restriction_edge : representedEdge restriction = (strictRestrictionEdge p q i).map J'
  inclusion_edge : representedEdge inclusion = (strictTargetInclusionEdge p q i).map J'

/-- Represent the strict maps on a fixed lifted chart. The projection
equations follow from a single equality of charts. -/
theorem exists_originalStrictHemisphereDiagram (CX : nerve X ⟶ pointSlice spaces.{u} x)
    (J' : nerve X ⟶ boundarySlice e) (hJ' : J' ≫ (𝒬σ) = CX) :
    ∃ M : OriginalStrictHemisphereDiagram σ p q i J',
      ((representedEdge M.product).map (𝒬σ)).edge = ((strictSourceProductEdge p q i).map CX).edge ∧
      ((representedEdge M.restriction).map (𝒬σ)).edge = ((strictRestrictionEdge p q i).map CX).edge ∧
      ((representedEdge M.inclusion).map (𝒬σ)).edge = ((strictTargetInclusionEdge p q i).map CX).edge := by
  obtain ⟨m, hm⟩ := exists_representedEdge_eq ((strictSourceProductEdge p q i).map J')
  obtain ⟨r, hr⟩ := exists_representedEdge_eq ((strictRestrictionEdge p q i).map J')
  obtain ⟨t, ht⟩ := exists_representedEdge_eq ((strictTargetInclusionEdge p q i).map J')
  exact ⟨⟨m, r, t, hm, hr, ht⟩,
    by rw [hm]; exact chartEdge_projects σ hJ' _,
    by rw [hr]; exact chartEdge_projects σ hJ' _,
    by rw [ht]; exact chartEdge_projects σ hJ' _⟩

/-- A last-vertex comparison in the source chart lifts to the literal
iterated slice of the same composing simplex. -/
theorem originalStrictEquatorEvaluationIso
    (CX : nerve X ⟶ pointSlice spaces.{u} x)
    (J' : nerve X ⟶ boundarySlice e) (hJ' : J' ≫ (𝒬σ) = CX)
    (υ : SphereTruncation (overcategoryVertex e) i)
    (v : HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator p i)) ≅
      HomotopyCategory.mk ((𝒬σ).app _ (overcategoryVertex υ.evaluation))) :
    Nonempty (HomotopyCategory.mk (strictChartVertex J' (strictEvaluatedEquator p i)) ≅
      HomotopyCategory.mk (overcategoryVertex υ.evaluation)) := by
  have hV : (𝒬σ).app _ (strictChartVertex J' (strictEvaluatedEquator p i)) =
      strictChartVertex CX (strictEvaluatedEquator p i) :=
    congrArg (fun J : nerve X ⟶ pointSlice spaces.{u} x ↦
      strictChartVertex J (strictEvaluatedEquator p i)) hJ'
  exact projectedVertexIso (𝒬σ)
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
    (eqToIso (congrArg HomotopyCategory.mk hV) ≪≫ v)

set_option maxHeartbeats 700000 in
private theorem strictSourceProductEdge_isIso :
    IsIso (HomotopyCategory.homMk (strictSourceProductEdge p q i)) := by
  have : WeakEquivalence (strictSourcePullbackComparison p q i).left :=
    strictSourcePullbackComparison_weakEquivalence p q i
  exact strictSliceEdge_isIso_of_weakEquivalence (A := strictHemisphereSource p q i)
    (B := strictSourceProduct p q i) (strictSourcePullbackComparison p q i)

set_option maxHeartbeats 700000 in
private theorem strictTargetInclusionEdge_isIso [Y.KanComplex] [Z.KanComplex] :
    IsIso (HomotopyCategory.homMk (strictTargetInclusionEdge p q i)) := by
  have : WeakEquivalence (strictTargetComparison p q i).left :=
    strictTargetComparison_weakEquivalence p q i
  exact strictSliceEdge_isIso_of_weakEquivalence (A := strictEvaluatedEquator p i)
    (B := strictHemisphereTarget p q i) (strictTargetComparison p q i)

set_option maxHeartbeats 2000000 in
/-- With the product evaluation and the identity of the strict lower and
sphere probe fixed, construct both classifier marks on the same chart.
The remaining source-fiber comparison gives a single restriction lift
with its prescribed ends and the comparison with the native boundary. -/
theorem exists_originalStrictHemisphereChart_of_identityComparison
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct e τ} (υ : SphereTruncation (overcategoryVertex e) i)
    {J' : nerve X ⟶ boundarySlice e}
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    [Y.KanComplex] [Z.KanComplex]
    (productEval : pointRepresentable (strictChartVertex J' (strictSourceProduct p q i)) ⟶
      pointRepresentable (overcategoryVertex P.evaluation))
    (hpEval : categoricalEquivalences productEval.left)
    (equatorEval : HomotopyCategory.mk (strictChartVertex J' (strictEvaluatedEquator p i)) ≅
      HomotopyCategory.mk (overcategoryVertex υ.evaluation))
    (v : Over.mk (pointClass (strictChartVertex J' (strictHemisphereSource p q i))) ⟶ sourceOver e i)
    (hpair : (chartIdentity (strictChartVertex J' (strictHemisphereSource p q i)) ≫
        M.product ≫ productEval ≫ (sourceRepresentableComparisonData e i τ P).val).left ≫
          hemisphereSourceComparison e i = v.left ≫ hemisphereSourceComparison e i) :
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    let b := strictChartVertex J' (strictHemisphereTarget p q i)
    let d := strictChartVertex J' (strictEvaluatedEquator p i)
    let Q := Over.mk (sphereConeRestriction υ ≫ (nativeTargetCones e i).hom)
    let ev : Q ⟶ pointRepresentable (overcategoryVertex υ.evaluation) :=
      Over.homMk (sphereConeToRepresentable υ) (sphereConeToRepresentable_projection υ)
    let res : Q ⟶ nativeTargetCones e i := Over.homMk (sphereConeRestriction υ) rfl
    ∃ (u : pointRepresentable d ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
      (equatorCone : pointRepresentable b ⟶ Q)
      (equator : pointRepresentable d ⟶ nativeTargetCones e i)
      (S : pointRepresentable a ⟶ fatHemisphereSourceInSlice e i)
      (T : pointRepresentable b ⟶ fatHemisphereTargetInSlice e i),
      chartIdentity a ≫ S = v ≫ thinToFatSourceInSlice e i ∧
      Nonempty (HemisphereChartPrism (M.product ≫ productEval ≫ nativeSourceLeg e i τ P) S) ∧
      M.inclusion ≫ T = equator ≫ nativeJoinedLeg e i ∧
      equator = M.inclusion ≫ equatorCone ≫ res ∧
      HomotopyCategory.homMk (representedEdge u) = equatorEval.hom ∧
      Nonempty (HemisphereChartPrism (chartIdentity d ≫ M.inclusion ≫ equatorCone ≫ ev)
        (chartIdentity d ≫ u)) ∧
      (Nonempty (HemisphereChartPrism (v ≫ thinToFatSourceInSlice e i ≫
        fatHemisphereRestrictionInSlice e i) (chartIdentity a ≫ M.restriction ≫ T)) →
        ∃ (L : (Δ[1] : SSet.{u+1}) ⟶ (fatHemisphereTargetInSlice e i).left)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e i τ P υ) M.restriction),
          L ≫ (fatHemisphereTargetInSlice e i).hom = SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L = (chartIdentity a ≫ S ≫ fatHemisphereRestrictionInSlice e i).left ∧
          stdSimplex.δ 0 ≫ L = (chartIdentity b ≫ T).left ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ productEval)) ∧
          ∃ k : nativeTargetCones e i ⟶ nativeTargetCones e i,
            categoricalEquivalences k.left ∧ Nonempty (HemisphereChartPrism
              (equator ≫ k ≫ evaluatedSphereToRepresentable e i υ ≫ W.target) M.inclusion)) := by
  dsimp only
  have := strictSourceProductEdge_isIso p q i
  have := strictTargetInclusionEdge_isIso p q i
  have hpp : categoricalEquivalences M.product.left := by
    apply representedEdge_categorical_of_isIso
    rw [M.product_edge, ← mapHomotopyCategory_map_homMk]
    infer_instance
  have hi : categoricalEquivalences M.inclusion.left := by
    apply representedEdge_categorical_of_isIso
    rw [M.inclusion_edge, ← mapHomotopyCategory_map_homMk]
    infer_instance
  obtain ⟨u, hu, huClass⟩ := exists_representedEquivalence_of_iso equatorEval
  obtain ⟨V, E, T, hE, heq, hT, hEval⟩ := exists_hemisphereConstantUpperMark e i υ M.inclusion hi u hu
  obtain ⟨S, hS, ⟨Smark⟩⟩ := exists_hemisphereSourceMark_atIdentity e i M.product productEval v hpair
  refine ⟨u, V, E, S, T, hS, ⟨Smark⟩, hT, heq, huClass, hEval, ?_⟩
  intro H
  have H' : Nonempty (HemisphereChartPrism
      (chartIdentity _ ≫ S ≫ fatHemisphereRestrictionInSlice e i) (chartIdentity _ ≫ M.restriction ≫ T)) := by
    simpa only [← Category.assoc, hS] using H
  obtain ⟨L, hL, h₀, h₁⟩ := (exists_markedHemisphereRestriction_iff e i M.restriction S T).2 H'
  obtain ⟨W, hProduct, k, hk, kmark⟩ := exists_originalHemisphereIdentityComparison
    M.product productEval M.inclusion E M.restriction S T hpp hpEval hi hE Smark hT L hL h₀ h₁
  exact ⟨L, W, hL, h₀, h₁, hProduct, k, hk, kmark⟩

end OriginalTriangle

end

end HigherToposTheory.RelativeHomotopyBoundary
