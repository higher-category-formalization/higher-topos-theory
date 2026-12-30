module

import all Examples.OriginalHemisphereBoundaryAssembly
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate

/-!
# Cartesian-source boundary comparison and mate analysis in the `B(ℤ/2) → *` model

In the moving degree-one `B(ℤ/2) → *` model (`productTranslationClass.hom ≠ 𝟙 _`),
using a single explicit Cartesian pullback cylinder `(F, Hc, hHc)` for both the
retained fat hemisphere transport and the Cartesian-source boundary record
`B.comparison = T.edge`:

1. `degreeOne_cartesianSource_retainedTransport` constructs `(F, Hc, J', s)`
   unconditionally with `categoricalEquivalences (typedSlicePullback ambientFirst F)`,
   `categoricalEquivalences (ambientBased F)`, `ambientTransportEndpoints J' s`,
   and joint-cone finality `IsHFinal (yonedaEquiv (jointEnd e 0 _ s))`.
2. `degreeOne_cartesianSource_boundaryAndMate` constructs `(T, B)` with
   `B.comparison = T.edge` for that very `(F, Hc, hHc)`, proves canonical
   uniqueness of `transportMateComponent` across all Cartesian-source records of
   `(F, Hc, hHc)`, discharges both the fixed-sphere interval and the lower
   marked restriction equality unconditionally to obtain
   `HemisphereIdentityComparison` and the projected `B.boundary` unit equation,
   exhibits a data-carrying `CoherentFunctorHomotopy` refining `ambientProductMate`,
   and proves that for `Prop`-truncated `AreHomotopic` via
   `(arrow_iso_of_areHomotopic mate _).some`, the isolated-vertex `Arrow.mk`
   isomorphism type has distinct left components and an admissible `sphere'`
   still violates `selectedMate_hasFixedSphereTransport_iff` even on
   `B.comparison = T.edge`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory
  quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

set_option maxHeartbeats 2800000 in
/-- Construct the moving degree-one `B(ℤ/2)` transported source `s` from an
explicitly retained equivalence pullback cylinder `(F, Hc, hHc)`, keeping both
chart categorical-equivalence witnesses and joint-cone finality. -/
theorem degreeOne_cartesianSource_retainedTransport :
    let e := triangleEdgeInSlice ambientTriangle
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (Hc : pullbackRightCylinder ambientFirst F)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
        (IntervalCorrespondence.intervalEdge c ≫ Hc.hom)) ∧
      categoricalEquivalences (typedSlicePullback ambientFirst F) ∧
      categoricalEquivalences (ambientBased F) ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e 0 _ s)) := by
  intro e
  refine ⟨productTranslation_changesComponent, ?_⟩
  obtain ⟨F, ⟨Hc, hHc⟩, hF_equiv⟩ :=
    exists_equivalenceBaseChange ambientFirst ambientFirst_isIso
  have hCX : categoricalEquivalences (ambientBased F) :=
    categoricalEquivalences.comp_mem _ _ (ambientSliceChart_equivalence ambientBG) hF_equiv
  obtain ⟨j, hj⟩ := exists_section_of_trivialKanFibrations
    (triangleBoundaryProjection_trivialKanFibrations ambientTriangle)
  let J' : nerve BG ⟶ boundarySlice e := ambientBased F ≫ j
  have hJ' : J' ≫ ambientProjection = ambientBased F := by
    rw [show J' = ambientBased F ≫ j from rfl, Category.assoc, ambientProjection, hj,
      Category.comp_id]
  let R := ambientCommonTriangle
  let : Fibration (modelMap R.p) := R.pFibration
  let : Fibration (modelMap R.q) := R.qFibration
  let J'R : nerve (modelObject R.X) ⟶ boundarySlice e := J'
  have hJ'R : J'R ≫ ambientProjection = ambientSliceChart R.X ≫ typedSlicePullback R.jX F := hJ'
  have same {p' : BG ⟶ BG} {q' : BG ⟶ Pt} [Fibration p'] [Fibration q']
      (hp : p' = 𝟙 BG) (hq : q' = q) :
      strictChartVertex J' (strictHemisphereSource p' q' 0) = strictChartVertex J' sourceTest := by
    subst p' q'
    rfl
  have ha : strictChartVertex J'R (strictHemisphereSource (modelMap R.p) (modelMap R.q) 0) =
      strictChartVertex J' sourceTest := same modelMap_identity modelMap_terminal
  obtain ⟨s₀, hs₀, _, hrest₀⟩ :=
    R.exists_originalHemisphereInvertibleTransport ambientTriangle 0 F Hc hHc J'R hJ'R
  have castSource {a' : (boundarySlice e) _⦋0⦌}
      (ha' : a' = strictChartVertex J' sourceTest)
      (s' : Over.mk (pointClass a') ⟶ fatHemisphereSourceInSlice e 0)
      (hs' : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e 0 a' s')))
      (hrest' :
        let lower := s'.left ≫ fatSourceUnbased e 0 ≫ fatSourceLower e 0
        lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex 0) ≫ equatorLower 0) =
          pointClass a' ≫ fatBoundaryBaseMap e ∧
        (s' ≫ fatHemisphereRestrictionInSlice e 0).left ≫ fatTargetUnbased e 0 ≫
          fatTargetEquator e 0 = lower ≫ fatCylinderRestrict e (equatorLower 0) ∧
        (s' ≫ fatHemisphereRestrictionInSlice e 0).left ≫ fatTargetUnbased e 0 ≫
          fatTargetUpper e 0 =
            sphereCoordinate e 0 a' s' ≫ sphereUp (y := overcategoryVertex ambientSecond) 0) :
      ∃ s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0,
        ambientTransportEndpoints J' s ∧
        SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e 0 _ s)) := by
    subst ha'
    exact ⟨s', hrest', hs'⟩
  obtain ⟨s, hrest, hs⟩ := castSource ha s₀ hs₀ hrest₀
  exact ⟨F, Hc, J', s, hHc, hF_equiv, hCX, hJ', hrest, hs⟩

private theorem map_witness_tail₄
    {α : Type*} {β : α → Type*} {γ : ∀ a, β a → Type*} {δ : ∀ a b, γ a b → Type*}
    {P₀ : Prop} {P₁ : ∀ a, β a → Prop} {P₂ P₃ : α → Prop}
    {P₄ : ∀ a b, γ a b → Prop} {P₅ Q R : ∀ a b c, δ a b c → Prop}
    (h : P₀ ∧ ∃ a b c d, P₁ a b ∧ P₂ a ∧ P₃ a ∧ P₄ a b c ∧ P₅ a b c d ∧ Q a b c d)
    (f : ∀ a b c d, P₁ a b → P₂ a → P₃ a → P₄ a b c → Q a b c d → R a b c d) :
    P₀ ∧ ∃ a b c d, P₁ a b ∧ P₂ a ∧ P₃ a ∧ P₄ a b c ∧ P₅ a b c d ∧ R a b c d :=
  ⟨h.1,
    let ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, hq⟩ := h.2
    ⟨a, b, c, d, h₁, h₂, h₃, h₄, h₅, f a b c d h₁ h₂ h₃ h₄ hq⟩⟩

set_option maxHeartbeats 1600000 in
private theorem degreeOne_selectedMate_obstruction_on_cartesianSource
    (F : pullbackRightFunctor ambientFirst)
    (Hc : pullbackRightCylinder ambientFirst F)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hF_equiv : categoricalEquivalences (typedSlicePullback ambientFirst F))
    (hCX : categoricalEquivalences (ambientBased F))
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (B : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) L) ≅
      HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
        (overcategoryVertex τ.evaluation))) :
    let CX := ambientBased F
    let F_pb := typedSlicePullback ambientFirst F
    let mate := ambientProductMate F ⟨Hc, hHc⟩
    Nonempty (CoherentFunctorHomotopy (nervePullback (𝟙 BG) ≫ CX) (CX ≫ F_pb)) ∧
    (∃ k₀ k₁ : Arrow.mk (HomotopyCategory.homMk
          ((Edge.id (sliceVertex L)).map (nervePullback (𝟙 BG) ≫ CX))) ≅
        Arrow.mk (HomotopyCategory.homMk ((Edge.id (sliceVertex L)).map (CX ≫ F_pb))),
      Arrow.leftFunc.mapIso k₀ ≠ Arrow.leftFunc.mapIso k₁) ∧
    (∃ sphere' : HomotopyCategory.mk (strictChartVertex CX L) ≅
        HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
          (overcategoryVertex τ.evaluation)),
      ¬ ∃ m : pointRepresentable (strictChartVertex J' P₀) ⟶
          pointRepresentable (overcategoryVertex P.evaluation),
        projectedRepresentedClass ambientProjection m =
          (strictProductProjectionIso ambientTriangle (𝟙 BG) q B CX CX J' hJ' mate sphere').hom ∧
        HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s) := by
  dsimp only
  let CX := ambientBased F
  let F_pb := typedSlicePullback ambientFirst F
  let mate := ambientProductMate F ⟨Hc, hHc⟩
  have hCoh : Nonempty (CoherentFunctorHomotopy (nervePullback (𝟙 BG) ≫ CX) (CX ≫ F_pb)) :=
    (areHomotopic_iff_nonempty_coherentFunctorHomotopy _ _).1 mate
  let E_X := mapHomotopyCategory CX
  let : E_X.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hCX
  let d_X := E_X.mapIso productTranslationClass
  have hd_X : d_X.hom ≠ 𝟙 _ := fun h =>
    productTranslation_changesComponent (E_X.map_injective (h.trans (E_X.map_id _).symm))
  have hsrc : (nervePullback (𝟙 BG) ≫ CX).app _ (sliceVertex L) =
      ambientProjection.app _ (strictChartVertex J' P₀) :=
    strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0) CX J' hJ'
  have hChart : CX.app _ (sliceVertex P₀) = ambientProjection.app _ (strictChartVertex J' P₀) :=
    (congrArg (fun J : nerve BG ⟶ pointSlice spaces.{0} (ambientVertex ambientBG) =>
      J.app _ (sliceVertex P₀)) hJ').symm
  let e_L := eqToIso (congrArg HomotopyCategory.mk (hChart.trans hsrc.symm))
  let d_src := e_L.symm ≪≫ d_X ≪≫ e_L
  have hd_src : d_src.hom ≠ 𝟙 _ := conjugate_ne_id e_L d_X hd_X
  let u := HomotopyCategory.homMk ((Edge.id (sliceVertex L)).map (nervePullback (𝟙 BG) ≫ CX))
  have hu : u = 𝟙 (HomotopyCategory.mk ((nervePullback (𝟙 BG) ≫ CX).app _ (sliceVertex L))) := by
    dsimp only [u]
    rw [← mapHomotopyCategory_map_homMk, HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id]
    rfl
  let d_arrow : Arrow.mk u ≅ Arrow.mk u :=
    Arrow.isoMk d_src d_src (by
      change d_src.hom ≫ u = u ≫ d_src.hom
      rw [hu, Category.comp_id, Category.id_comp])
  let k₀ := (arrow_iso_of_areHomotopic mate (Edge.id (sliceVertex L))).some
  let k₁ := d_arrow ≪≫ k₀
  have hk_ne : Arrow.leftFunc.mapIso k₀ ≠ Arrow.leftFunc.mapIso k₁ := by
    intro h
    have h' : (Arrow.leftFunc.mapIso k₀).hom = d_src.hom ≫ (Arrow.leftFunc.mapIso k₀).hom :=
      congrArg Iso.hom h
    apply hd_src
    exact (cancel_mono (Arrow.leftFunc.mapIso k₀).hom).1 (h'.symm.trans (Category.id_comp _).symm)
  let E_F := mapHomotopyCategory F_pb
  let : E_F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hF_equiv
  let η₀ : HomotopyCategory.mk ((nervePullback (𝟙 BG) ≫ CX).app _ (sliceVertex L)) ≅
      E_F.obj (HomotopyCategory.mk (strictChartVertex CX L)) := Arrow.leftFunc.mapIso k₀
  let d_tgt := η₀.symm ≪≫ d_src ≪≫ η₀
  have hd_tgt : d_tgt.hom ≠ 𝟙 _ := conjugate_ne_id η₀ d_src hd_src
  let d_L : HomotopyCategory.mk (strictChartVertex CX L) ≅
      HomotopyCategory.mk (strictChartVertex CX L) := E_F.preimageIso d_tgt
  have hd_FL : E_F.map d_L.hom ≠ 𝟙 _ := by
    change E_F.map (E_F.preimage d_tgt.hom) ≠ 𝟙 _
    rw [E_F.map_preimage]
    exact hd_tgt
  let sphere₁ := d_L ≪≫ sphere
  have hsphere_ne :
      (strictProductProjectionIso ambientTriangle (𝟙 BG) q B CX CX J' hJ' mate sphere₁).hom ≠
        (strictProductProjectionIso ambientTriangle (𝟙 BG) q B CX CX J' hJ' mate sphere).hom := by
    intro h
    let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
    rw [strictProductProjectionIso_eq_of, strictProductProjectionIso_eq_of,
      strictProductProjectionIsoOf_hom, strictProductProjectionIsoOf_hom] at h
    change eqToHom _ ≫ η₀.hom ≫ E_F.map (d_L.hom ≫ sphere.hom) ≫ inv (HomotopyCategory.homMk B.comparison) =
      eqToHom _ ≫ η₀.hom ≫ E_F.map sphere.hom ≫ inv (HomotopyCategory.homMk B.comparison) at h
    have h₁ := (cancel_epi (eqToHom (congrArg HomotopyCategory.mk hsrc.symm))).1 h
    have h₂ := (cancel_epi η₀.hom).1 h₁
    have h₃ := (cancel_mono (inv (HomotopyCategory.homMk B.comparison))).1 h₂
    rw [Functor.map_comp] at h₃
    let : IsIso (E_F.map sphere.hom) :=
      show IsIso (E_F.mapIso sphere).hom from inferInstance
    have h₄ := (cancel_mono (E_F.map sphere.hom)).1 (h₃.trans (Category.id_comp _).symm)
    exact hd_FL h₄
  refine ⟨hCoh, ⟨k₀, k₁, hk_ne⟩, ?_⟩
  classical
  by_cases h₀ : ∃ m : pointRepresentable (strictChartVertex J' P₀) ⟶
        pointRepresentable (overcategoryVertex P.evaluation),
      projectedRepresentedClass ambientProjection m =
        (strictProductProjectionIso ambientTriangle (𝟙 BG) q B CX CX J' hJ' mate sphere).hom ∧
      HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s
  · refine ⟨sphere₁, ?_⟩
    rw [exists_hasFixedSphereTransport_with_class_iff ambientTriangle (𝟙 BG) q 0 J'
      M.product M.product_categorical s] at h₀ ⊢
    rw [h₀]
    exact hsphere_ne.symm
  · exact ⟨sphere, h₀⟩

set_option maxHeartbeats 1800000 in
private theorem degreeOne_cartesianSource_of_final
    (F : pullbackRightFunctor ambientFirst)
    (Hc : pullbackRightCylinder ambientFirst F)
    (J' : nerve BG ⟶ boundarySlice (triangleEdgeInSlice ambientTriangle))
    (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶
      fatHemisphereSourceInSlice (triangleEdgeInSlice ambientTriangle) 0)
    (hHc : ∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (hF_equiv : categoricalEquivalences (typedSlicePullback ambientFirst F))
    (hCX : categoricalEquivalences (ambientBased F))
    (hJ' : J' ≫ ambientProjection = ambientBased F)
    (ht : SimplicialMap.IsHFinal (SSet.yonedaEquiv
      (jointEnd (triangleEdgeInSlice ambientTriangle) 0 (strictChartVertex J' sourceTest) s)))
    (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
    (P : BoundarySourceProduct (triangleEdgeInSlice ambientTriangle) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice ambientTriangle)) 0)
    (B₀ : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
    (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
    (hy : overcategoryVertex ambientFirst =
      chartVertex (ambientBased F) ambientFirstObject)
    (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) L) ≅
      HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
        (overcategoryVertex τ.evaluation)))
    (equator : HomotopyCategory.mk (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
      HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))) :
    let e := triangleEdgeInSlice ambientTriangle
    let CX := ambientBased F
    let F_pb := typedSlicePullback ambientFirst F
    let mate := ambientProductMate F ⟨Hc, hHc⟩
    let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
      M.product M.product_categorical s
    ∃ (T : OriginalCartesianSourceClass ambientFirst F Hc
        ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
        (ambientProjection.app _ (overcategoryVertex P.evaluation))
        (originalProductCartesianSquare ambientTriangle P))
      (B : OriginalTriangleBoundary ambientTriangle τ P υ F_pb)
      (_hB : B.comparison = T.edge)
      (_hγ : IsIso γ)
      (m : pointRepresentable (strictChartVertex J' P₀) ⟶
        pointRepresentable (overcategoryVertex P.evaluation))
      (S : pointRepresentable (strictChartVertex J' sourceTest) ⟶
        fatHemisphereSourceInSlice e 0)
      (T_tgt : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
        fatHemisphereTargetInSlice e 0)
      (t : fatHemisphereTargetInSlice e 0 ⟶
        pointRepresentable (overcategoryVertex υ.evaluation))
      (L_edge : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
      (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ) M.restriction),
      let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B CX CX J' hJ' sphere (asIso γ)
      (∀ (T' : OriginalCartesianSourceClass ambientFirst F Hc
          ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
          (ambientProjection.app _ (overcategoryVertex P.evaluation))
          (originalProductCartesianSquare ambientTriangle P))
        (B' : OriginalTriangleBoundary ambientTriangle τ P υ F_pb),
        B'.comparison = T'.edge →
        transportMateComponent ambientTriangle (𝟙 BG) q 0 B' CX CX J' hJ' sphere (asIso γ) = η) ∧
      categoricalEquivalences m.left ∧
      HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
      Nonempty (HemisphereChartPrism (chartIdentity (strictChartVertex J' sourceTest) ≫ S) s) ∧
      thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
      projectedPointClass ambientProjection
          ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T_tgt) ≫ t) ≫
          HomotopyCategory.homMk (υ.unit.map ambientProjection) =
        projectedRepresentedClass ambientProjection M.product ≫
          eqToHom (congrArg HomotopyCategory.mk
            (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0) CX J' hJ').symm) ≫
          η.hom ≫
          (mapHomotopyCategory F_pb).map sphere.hom ≫
          HomotopyCategory.homMk (originalSphereUnit τ F_pb) ≫
          HomotopyCategory.homMk B.boundary ∧
      L_edge ≫ (fatHemisphereTargetInSlice e 0).hom =
        SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
      stdSimplex.δ 1 ≫ L_edge =
        (chartIdentity (strictChartVertex J' sourceTest) ≫ S ≫
          fatHemisphereRestrictionInSlice e 0).left ∧
      stdSimplex.δ 0 ≫ L_edge =
        (chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T_tgt).left ∧
      Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
        (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) ∧
      Nonempty (CoherentFunctorHomotopy (nervePullback (𝟙 BG) ≫ CX) (CX ≫ F_pb)) ∧
      (∃ k₀ k₁ : Arrow.mk (HomotopyCategory.homMk
            ((Edge.id (sliceVertex L)).map (nervePullback (𝟙 BG) ≫ CX))) ≅
          Arrow.mk (HomotopyCategory.homMk ((Edge.id (sliceVertex L)).map (CX ≫ F_pb))),
        Arrow.leftFunc.mapIso k₀ ≠ Arrow.leftFunc.mapIso k₁) ∧
      (∃ sphere' : HomotopyCategory.mk (strictChartVertex CX L) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation)),
        ¬ ∃ m' : pointRepresentable (strictChartVertex J' P₀) ⟶
            pointRepresentable (overcategoryVertex P.evaluation),
          projectedRepresentedClass ambientProjection m' =
            (strictProductProjectionIso ambientTriangle (𝟙 BG) q B CX CX J' hJ' mate sphere').hom ∧
          HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m' s) := by
  obtain ⟨equatorJ'⟩ := originalStrictEquatorEvaluationIso ambientTriangle (𝟙 BG) 0
    (ambientBased F) J' hJ' υ equator
  obtain ⟨T, B, hB, hγ, m, S, T_tgt, tAbs, t, hUniq, hmCat, _, hms, hKSs,
      _, _, _, htNat, hImp⟩ :=
    exists_cartesianSource_hemisphereIdentityComparison_of_jointFinal ambientTriangle (𝟙 BG) q 0 J'
      M s ht υ F Hc hHc B₀.originalSphereUnit_isLocalization (ambientBased F) (ambientBased F)
      hJ' sphere equatorJ'
  have hLower : projectedPointClass ambientProjection
      ((s ≫ fatHemisphereRestrictionInSlice (triangleEdgeInSlice ambientTriangle) 0) ≫ tAbs) =
      projectedPointClass ambientProjection
        ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T_tgt) ≫ tAbs) :=
    (ambientEquatorTerminal F υ hy equator).hom_ext _ _
  obtain ⟨hUnit, L_edge, W, hL, hL₁, hL₀, hWs⟩ := hImp hLower
  obtain ⟨hCoh, hArrows, hSphereObst⟩ :=
    degreeOne_selectedMate_obstruction_on_cartesianSource F Hc hHc hF_equiv hCX J' hJ' s τ P υ B M
      sphere
  exact ⟨T, B, hB, hγ, m, S, T_tgt, t, L_edge, W, hUniq, hmCat, hms, hKSs, htNat, hUnit,
    hL, hL₁, hL₀, hWs, hCoh, hArrows, hSphereObst⟩

/-- In the moving degree-one `B(ℤ/2) → *` model (`productTranslationClass.hom ≠ 𝟙 _`),
a single retained equivalence pullback cylinder `(F, Hc, hHc)` builds the
transported source `s` and the Cartesian-source boundary record `B.comparison = T.edge`,
uniquely fixes `transportMateComponent` across all Cartesian-source records of `(F, Hc)`,
discharges the full `HemisphereIdentityComparison` and `B.boundary` unit equation
unconditionally, and exhibits why `Prop`-truncated `AreHomotopic` via
`(arrow_iso_of_areHomotopic mate _).some` still admits distinct isolated-vertex
arrow components and fails `selectedMate_hasFixedSphereTransport_iff` for an
untied `sphere'` even on `B.comparison = T.edge`. -/
theorem degreeOne_cartesianSource_boundaryAndMate :
    let e := triangleEdgeInSlice ambientTriangle
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ (F : pullbackRightFunctor ambientFirst)
      (Hc : pullbackRightCylinder ambientFirst F)
      (J' : nerve BG ⟶ boundarySlice e)
      (s : Over.mk (pointClass (strictChartVertex J' sourceTest)) ⟶ fatHemisphereSourceInSlice e 0),
      (∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
        (IntervalCorrespondence.intervalEdge c ≫ Hc.hom)) ∧
      categoricalEquivalences (typedSlicePullback ambientFirst F) ∧
      categoricalEquivalences (ambientBased F) ∧
      J' ≫ ambientProjection = ambientBased F ∧
      ambientTransportEndpoints J' s ∧
      ∀ (hHc : ∀ c, IsCartesianEdge (pullbackInterval ambientFirst).projection
          (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
        (hJ' : J' ≫ ambientProjection = ambientBased F)
        (τ : SphereTruncation (overcategoryVertex ambientSecond) 1)
        (P : BoundarySourceProduct e τ)
        (υ : SphereTruncation (overcategoryVertex e) 0)
        (_B₀ : OriginalTriangleBoundary ambientTriangle τ P υ (typedSlicePullback ambientFirst F))
        (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J')
        (_hy : overcategoryVertex ambientFirst =
          chartVertex (ambientBased F) ambientFirstObject)
        (sphere : HomotopyCategory.mk (strictChartVertex (ambientBased F) L) ≅
          HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
            (overcategoryVertex τ.evaluation)))
        (_equator : HomotopyCategory.mk
            (strictChartVertex (ambientBased F) ambientEquatorObject) ≅
          HomotopyCategory.mk (ambientProjection.app _ (overcategoryVertex υ.evaluation))),
        let CX := ambientBased F
        let F_pb := typedSlicePullback ambientFirst F
        let mate := ambientProductMate F ⟨Hc, hHc⟩
        let γ := fixedSphereTransportClass ambientTriangle (𝟙 BG) q 0 J' (P := P)
          M.product M.product_categorical s
        ∃ (T : OriginalCartesianSourceClass ambientFirst F Hc
            ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
            (ambientProjection.app _ (overcategoryVertex P.evaluation))
            (originalProductCartesianSquare ambientTriangle P))
          (B : OriginalTriangleBoundary ambientTriangle τ P υ F_pb)
          (_hB : B.comparison = T.edge)
          (_hγ : IsIso γ)
          (m : pointRepresentable (strictChartVertex J' P₀) ⟶
            pointRepresentable (overcategoryVertex P.evaluation))
          (S : pointRepresentable (strictChartVertex J' sourceTest) ⟶
            fatHemisphereSourceInSlice e 0)
          (T_tgt : pointRepresentable (strictChartVertex J' ambientTargetObject) ⟶
            fatHemisphereTargetInSlice e 0)
          (t : fatHemisphereTargetInSlice e 0 ⟶
            pointRepresentable (overcategoryVertex υ.evaluation))
          (L_edge : (Δ[1] : SSet.{1}) ⟶ (fatHemisphereTargetInSlice e 0).left)
          (W : HemisphereIdentityComparison (nativeBoundaryRepresentableMap e 0 τ P υ)
            M.restriction),
          let η := transportMateComponent ambientTriangle (𝟙 BG) q 0 B CX CX J' hJ' sphere (asIso γ)
          (∀ (T' : OriginalCartesianSourceClass ambientFirst F Hc
              ((sphereSliceProjection ambientSecond).app _ (overcategoryVertex τ.evaluation))
              (ambientProjection.app _ (overcategoryVertex P.evaluation))
              (originalProductCartesianSquare ambientTriangle P))
            (B' : OriginalTriangleBoundary ambientTriangle τ P υ F_pb),
            B'.comparison = T'.edge →
            transportMateComponent ambientTriangle (𝟙 BG) q 0 B' CX CX J' hJ' sphere (asIso γ) = η) ∧
          categoricalEquivalences m.left ∧
          HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m s ∧
          Nonempty (HemisphereChartPrism (chartIdentity (strictChartVertex J' sourceTest) ≫ S) s) ∧
          thinToFatTargetInSlice e 0 ≫ t = (targetRepresentableComparisonData e 0 υ).val ∧
          projectedPointClass ambientProjection
              ((chartIdentity (strictChartVertex J' sourceTest) ≫ M.restriction ≫ T_tgt) ≫ t) ≫
              HomotopyCategory.homMk (υ.unit.map ambientProjection) =
            projectedRepresentedClass ambientProjection M.product ≫
              eqToHom (congrArg HomotopyCategory.mk
                (strictMateComponent_source ambientTriangle (𝟙 BG) q (i := 0) CX J' hJ').symm) ≫
              η.hom ≫
              (mapHomotopyCategory F_pb).map sphere.hom ≫
              HomotopyCategory.homMk (originalSphereUnit τ F_pb) ≫
              HomotopyCategory.homMk B.boundary ∧
          L_edge ≫ (fatHemisphereTargetInSlice e 0).hom =
            SSet.yonedaEquiv.symm (representedEdge M.restriction).edge ∧
          stdSimplex.δ 1 ≫ L_edge =
            (chartIdentity (strictChartVertex J' sourceTest) ≫ S ≫
              fatHemisphereRestrictionInSlice e 0).left ∧
          stdSimplex.δ 0 ≫ L_edge =
            (chartIdentity (strictChartVertex J' ambientTargetObject) ≫ T_tgt).left ∧
          Nonempty (HemisphereChartPrism (chartIdentity (overcategoryVertex P.evaluation))
            (chartIdentity (overcategoryVertex P.evaluation) ≫ W.source ≫ M.product ≫ m)) ∧
          Nonempty (CoherentFunctorHomotopy (nervePullback (𝟙 BG) ≫ CX) (CX ≫ F_pb)) ∧
          (∃ k₀ k₁ : Arrow.mk (HomotopyCategory.homMk
                ((Edge.id (sliceVertex L)).map (nervePullback (𝟙 BG) ≫ CX))) ≅
              Arrow.mk (HomotopyCategory.homMk ((Edge.id (sliceVertex L)).map (CX ≫ F_pb))),
            Arrow.leftFunc.mapIso k₀ ≠ Arrow.leftFunc.mapIso k₁) ∧
          (∃ sphere' : HomotopyCategory.mk (strictChartVertex CX L) ≅
              HomotopyCategory.mk ((sphereSliceProjection ambientSecond).app _
                (overcategoryVertex τ.evaluation)),
            ¬ ∃ m' : pointRepresentable (strictChartVertex J' P₀) ⟶
                pointRepresentable (overcategoryVertex P.evaluation),
              projectedRepresentedClass ambientProjection m' =
                (strictProductProjectionIso ambientTriangle (𝟙 BG) q B CX CX J' hJ' mate sphere').hom ∧
              HasFixedSphereTransport ambientTriangle (𝟙 BG) q 0 J' M.product m' s) :=
  map_witness_tail₄ degreeOne_cartesianSource_retainedTransport
    fun F Hc J' s _ hF_equiv hCX _ ht hHc hJ' τ P υ B₀ M hy sphere equator =>
      degreeOne_cartesianSource_of_final F Hc J' s hHc hF_equiv hCX hJ' ht τ P υ B₀ M hy sphere
        equator

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
