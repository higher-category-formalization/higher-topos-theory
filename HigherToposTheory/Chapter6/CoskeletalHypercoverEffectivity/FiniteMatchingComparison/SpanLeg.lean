module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import all HigherToposTheory.Chapter4.FiniteColimits
import all HigherToposTheory.Chapter4.DiagramDecomposition
import all HigherToposTheory.Chapter4.ConcreteJoin
import all HigherToposTheory.Chapter4.DiagramDecompositionRetraction
import LeanFormalizations.Quasicategories.SimplicialJoinRecognition

/-!
# The right leg of the span decomposition

The arrow `mid → right` of the walking span gives an actual map
`L₀ ⋆ Δ¹ → K_F` of HTT §4.2.3. Its two ends are the boundary cone and the
restricted face cone, and its interval is the horn edge `0 → 2` of `Λ²₀`.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.DiagramDecomposition
open HigherToposTheory.DiagramDecompositionRetraction.Assembly (Shape)
open LeanFormalizations.Quasicategories (UniqueMixedSimplices)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

local notation "pt" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)

/-- Maps from a join into a concrete join are determined by their two restrictions. -/
private theorem concreteJoin_hom_ext {L Y Y' : SSet.{u}} (g : Y ⟶ Y')
    (f₁ f₂ : simplicialJoin L Y ⟶ concreteJoin L Y')
    (hl₁ : simplicialJoinInl L Y ≫ f₁ = concreteJoinInl)
    (hr₁ : simplicialJoinInr L Y ≫ f₁ = g ≫ concreteJoinInr)
    (hl₂ : simplicialJoinInl L Y ≫ f₂ = concreteJoinInl)
    (hr₂ : simplicialJoinInr L Y ≫ f₂ = g ≫ concreteJoinInr) : f₁ = f₂ := by
  have hU : UniqueMixedSimplices (concreteJoinInl (L := L) (Y := Y')) (g ≫ concreteJoinInr) := by
    intro p q x y
    simpa only [Category.assoc] using uniqueMixedSimplices_concreteJoin x (y ≫ g)
  exact hU.existsUnique.unique ⟨hl₁, hr₁⟩ ⟨hl₂, hr₂⟩

/-- Maps from a join into the cone decomposition are determined by their restrictions. -/
private theorem pointDiagram_hom_ext {L₀ L : SSet.{u}} (v : L₀ ⟶ L)
    (f₁ f₂ : simplicialJoin L₀ pt ⟶ decompositionSSet (pointDiagram L))
    (hl₁ : simplicialJoinInl L₀ pt ≫ f₁ = v ≫ prefixInclusion _)
    (hr₁ : simplicialJoinInr L₀ pt ≫ f₁ = conePoint L)
    (hl₂ : simplicialJoinInl L₀ pt ≫ f₂ = v ≫ prefixInclusion _)
    (hr₂ : simplicialJoinInr L₀ pt ≫ f₂ = conePoint L) : f₁ = f₂ := by
  have hU : UniqueMixedSimplices (v ≫ prefixInclusion (pointDiagram L)) (conePoint L) := by
    intro p q x y
    simpa only [Category.assoc] using uniqueMixedSimplices_pointDiagram (x ≫ v) y
  exact hU.existsUnique.unique ⟨hl₁, hr₁⟩ ⟨hl₂, hr₂⟩

variable {L₀ K' L K : SSet.{u}} {u : L₀ ⟶ L} {a : L₀ ⟶ K'} {b : L ⟶ K} {j : K' ⟶ K}

/-- The right branch of the walking span, starting from the constant arrow on its source. -/
def spanRightArrowHom (h : IsPushout u a b j) :
    DiagramHom (constArrowDiagram L₀) (spanDiagram h) where
  base := a ≫ j
  index := spanRightEmb
  lift i := match i with
    | .src => 𝟙 L₀
    | .tgt => u
  lift_hom i := by
    cases i
    · simp [constArrowDiagram, spanDiagram, spanRightEmb, Monotone.functor]
    · simp [constArrowDiagram, spanDiagram, spanRightEmb, Monotone.functor, h.w]
  lift_naturality {i₁ i₂} g := by
    cases i₁ <;> cases i₂
    all_goals
      first
      | exact absurd g.down.down arrowIdx_not_tgt_le_src
      | simp [constArrowDiagram, spanDiagram, spanRightEmb, Monotone.functor]

/-- The source of the constant arrow. -/
def pointToConstArrowSrc (L₀ : SSet.{u}) :
    DiagramHom (pointDiagram L₀) (constArrowDiagram L₀) where
  base := 𝟙 L₀
  index := Functor.fromPUnit ArrowIdx.src
  lift _ := 𝟙 L₀
  lift_hom _ := by simp [pointDiagram, constArrowDiagram]
  lift_naturality _ := by simp [pointDiagram, constArrowDiagram]

/-- The join `L₀ ⋆ Δ¹` mapped into the decomposition of the walking span,
along the right leg `mid → right`. -/
def spanRightLegShape (h : IsPushout u a b j) :
    simplicialJoin L₀ I ⟶ decompositionSSet (spanDiagram h) :=
  simplicialJoinBifunctor.map (𝟙 L₀ ×ₘ nerveArrowIso.inv) ≫
    concreteJoinComparison L₀ (nerve ArrowIdx.{u}) ≫
      (constArrowIsoConcreteJoin L₀).inv ≫ (spanRightArrowHom h).map

/-- The horn edge `0 → 2` of `Λ[2, 0]`, which is the right leg `mid → right`. -/
def spanRightHornEdge : I ⟶ (Λ[2, 0] : SSet.{u}) :=
  nerveArrowIso.inv ≫ nerveMap spanRightEmb ≫ nerveSpanIsoHorn20.hom

set_option backward.isDefEq.respectTransparency false in
private theorem shape_comp_concrete (h : IsPushout u a b j) (i : Fin 2) :
    simplicialJoinBifunctor.map (𝟙 L₀ ×ₘ coneEndpoint i) ≫ spanRightLegShape h =
      concreteJoinComparison L₀ pt ≫
        concreteJoinMapRight (coneEndpoint i ≫ nerveArrowIso.inv) ≫
          (constArrowIsoConcreteJoin L₀).inv ≫ (spanRightArrowHom h).map := by
  rw [spanRightLegShape, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
    ← Category.assoc, concreteJoinComparison_naturality, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem spanRightLegShape_zero (h : IsPushout u a b j) :
    simplicialJoinBifunctor.map (𝟙 L₀ ×ₘ coneEndpoint 0) ≫ spanRightLegShape h =
      coneMap (spanDiagram h) .mid := by
  rw [shape_comp_concrete]
  have key : concreteJoinComparison L₀ pt ≫
      concreteJoinMapRight (coneEndpoint 0 ≫ nerveArrowIso.inv) =
      ((coneComparison L₀ : simplicialJoin L₀ pt ⟶ _) ≫ (pointToConstArrowSrc L₀).map) ≫
        (constArrowIsoConcreteJoin L₀).hom := by
    refine concreteJoin_hom_ext (coneEndpoint 0 ≫ nerveArrowIso.inv) _ _ ?_ ?_ ?_ ?_
    · rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison]; rfl
    · rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison]; rfl
    · rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_coneComparison]; rfl
    · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_coneComparison]
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      refine congrArg (CutFamily.Simplex.mk (D := joinFamily L₀ (nerve ArrowIdx.{u}))
        (.rightOnly 0) (Nat.zero_add _)) ?_
      exact arrowIdx_composableArrows_ext fun i ↦ by fin_cases i; rfl
  have hpt : concreteJoinComparison L₀ pt ≫
      concreteJoinMapRight (coneEndpoint 0 ≫ nerveArrowIso.inv) ≫
        (constArrowIsoConcreteJoin L₀).inv =
      coneComparison L₀ ≫ (pointToConstArrowSrc L₀).map := by
    rw [← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (constArrowIsoConcreteJoin L₀).inv,
    hpt, Category.assoc, ← DiagramHom.map_comp]
  have hmap : ((spanRightArrowHom h).comp (pointToConstArrowSrc L₀)).map =
      (pointHom (spanDiagram h) .mid).map := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly _ => rfl
    | rightOnly _ =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h)) _ hs)
        (spanIdx_composableArrows_ext fun _ ↦ rfl)
    | mixed k l =>
      refine congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h)) (.mixed k l) hs) ?_
      have hch : d.chain ⋙ Functor.fromPUnit ArrowIdx.src.{u} ⋙ spanRightEmb.{u} =
          d.chain ⋙ Functor.fromPUnit SpanIdx.mid :=
        spanIdx_composableArrows_ext fun _ ↦ rfl
      change MixedData.mk (F := spanDiagram h)
          (d.chain ⋙ Functor.fromPUnit ArrowIdx.src ⋙ spanRightEmb) d.lift =
        MixedData.mk (F := spanDiagram h) (d.chain ⋙ Functor.fromPUnit SpanIdx.mid) d.lift
      cases hch
      rfl
  rw [hmap]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem restrictRightCone_coneComparison (v : L₀ ⟶ L) :
    restrictRightCone v ≫ coneComparison L =
      coneComparison L₀ ≫ (pointDiagramMap v).map := by
  refine pointDiagram_hom_ext v _ _ ?_ ?_ ?_ ?_
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact congrArg (v ≫ ·) (simplicialJoinInl_coneComparison L)
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
    exact simplicialJoinInr_coneComparison L
  · rw [← Category.assoc, simplicialJoinInl_coneComparison]; rfl
  · rw [← Category.assoc, simplicialJoinInr_coneComparison, SSet.const_comp]
    exact congrArg SSet.const ((pointDiagramMap v).map_vertex _)

set_option backward.isDefEq.respectTransparency false in
theorem spanRightLegShape_one (h : IsPushout u a b j) :
    simplicialJoinBifunctor.map (𝟙 L₀ ×ₘ coneEndpoint 1) ≫ spanRightLegShape h =
      restrictRightCone u ≫ coneMap (spanDiagram h) .right := by
  rw [shape_comp_concrete]
  have key : concreteJoinComparison L₀ pt ≫
      concreteJoinMapRight (coneEndpoint 1 ≫ nerveArrowIso.inv) =
      ((coneComparison L₀ : simplicialJoin L₀ pt ⟶ _) ≫ (pointToConstArrow L₀).map) ≫
        (constArrowIsoConcreteJoin L₀).hom := by
    refine concreteJoin_hom_ext (coneEndpoint 1 ≫ nerveArrowIso.inv) _ _ ?_ ?_ ?_ ?_
    · rw [← Category.assoc, simplicialJoinInl_concreteJoinComparison]; rfl
    · rw [← Category.assoc, simplicialJoinInr_concreteJoinComparison]; rfl
    · rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_coneComparison]; rfl
    · rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_coneComparison]
      apply SSet.yonedaEquiv.injective
      simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      refine congrArg (CutFamily.Simplex.mk (D := joinFamily L₀ (nerve ArrowIdx.{u}))
        (.rightOnly 0) (Nat.zero_add _)) ?_
      exact arrowIdx_composableArrows_ext fun i ↦ by fin_cases i; rfl
  have hpt : concreteJoinComparison L₀ pt ≫
      concreteJoinMapRight (coneEndpoint 1 ≫ nerveArrowIso.inv) ≫
        (constArrowIsoConcreteJoin L₀).inv =
      coneComparison L₀ ≫ (pointToConstArrow L₀).map := by
    rw [← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (constArrowIsoConcreteJoin L₀).inv,
    hpt, Category.assoc, ← DiagramHom.map_comp, coneMap, ← Category.assoc]
  have hr := restrictRightCone_coneComparison (L := ((spanDiagram h).obj .right).left) u
  rw [hr, Category.assoc, ← DiagramHom.map_comp]
  have hmap : ((spanRightArrowHom h).comp (pointToConstArrow L₀)).map =
      ((pointHom (spanDiagram h) .right).comp (pointDiagramMap u)).map := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨s, hs, d⟩
    cases s with
    | leftOnly _ =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h)) _ hs)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h.w.symm _) d)
    | rightOnly _ =>
      exact congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h)) _ hs)
        (spanIdx_composableArrows_ext fun _ ↦ rfl)
    | mixed k l =>
      refine congrArg (CutFamily.Simplex.mk (D := cutFamily (spanDiagram h)) (.mixed k l) hs) ?_
      have hch : d.chain ⋙ Functor.fromPUnit ArrowIdx.tgt.{u} ⋙ spanRightEmb.{u} =
          d.chain ⋙ Functor.fromPUnit SpanIdx.right :=
        spanIdx_composableArrows_ext fun _ ↦ rfl
      change MixedData.mk (F := spanDiagram h)
          (d.chain ⋙ Functor.fromPUnit ArrowIdx.tgt ⋙ spanRightEmb) (u.app _ d.lift) =
        MixedData.mk (F := spanDiagram h) (d.chain ⋙ Functor.fromPUnit SpanIdx.right)
          (u.app _ d.lift)
      cases hch
      rfl
  rw [hmap]

set_option backward.isDefEq.respectTransparency false in
theorem spanRightLegShape_edge (h : IsPushout u a b j) :
    simplicialJoinInr L₀ I ≫ spanRightLegShape h = spanRightHornEdge ≫ spanHornInclusion h := by
  rw [spanRightLegShape, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr L₀ _), simplicialJoinInr_concreteJoinComparison,
    spanRightHornEdge, spanHornInclusion]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

/-- The right leg is the horn edge from `0` to `2`. -/
theorem spanRightHornEdge_eq :
    spanRightHornEdge.{u} = SSet.yonedaEquiv.symm
      (SSet.horn.edge 2 0 0 2 (by decide) (by decide)) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem coneEndpoint_zero_spanRightHornEdge (h : IsPushout u a b j) :
    coneEndpoint 0 ≫ spanRightHornEdge ≫ spanHornInclusion h =
      SSet.const (vertex (spanDiagram h) .mid) := by
  rw [spanRightHornEdge, spanHornInclusion]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact congrArg ((nerveInclusion (spanDiagram h)).app _)
    (spanIdx_composableArrows_ext fun i ↦ by fin_cases i; rfl)

set_option backward.isDefEq.respectTransparency false in
theorem coneEndpoint_one_spanRightHornEdge (h : IsPushout u a b j) :
    coneEndpoint 1 ≫ spanRightHornEdge ≫ spanHornInclusion h =
      SSet.const (vertex (spanDiagram h) .right) := by
  rw [spanRightHornEdge, spanHornInclusion]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact congrArg ((nerveInclusion (spanDiagram h)).app _)
    (spanIdx_composableArrows_ext fun i ↦ by fin_cases i; rfl)

/-- The horn edge `0 → 1` of `Λ[2, 0]`, which is the left leg `mid → left`. -/
def spanLeftHornEdge : I ⟶ (Λ[2, 0] : SSet.{u}) :=
  nerveArrowIso.inv ≫ nerveMap spanLeftEmb ≫ nerveSpanIsoHorn20.hom

/-- The left leg is the horn edge from `0` to `1`. -/
theorem spanLeftHornEdge_eq :
    spanLeftHornEdge.{u} = SSet.yonedaEquiv.symm
      (SSet.horn.edge 2 0 0 1 (by decide) (by decide)) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem coneEndpoint_zero_spanLeftHornEdge (h : IsPushout u a b j) :
    coneEndpoint 0 ≫ spanLeftHornEdge ≫ spanHornInclusion h =
      SSet.const (vertex (spanDiagram h) .mid) := by
  rw [spanLeftHornEdge, spanHornInclusion]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact congrArg ((nerveInclusion (spanDiagram h)).app _)
    (spanIdx_composableArrows_ext fun i ↦ by fin_cases i; rfl)

set_option backward.isDefEq.respectTransparency false in
theorem coneEndpoint_one_spanLeftHornEdge (h : IsPushout u a b j) :
    coneEndpoint 1 ≫ spanLeftHornEdge ≫ spanHornInclusion h =
      SSet.const (vertex (spanDiagram h) .left) := by
  rw [spanLeftHornEdge, spanHornInclusion]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact congrArg ((nerveInclusion (spanDiagram h)).app _)
    (spanIdx_composableArrows_ext fun i ↦ by fin_cases i; rfl)

end
end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
