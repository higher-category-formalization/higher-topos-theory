module

public import HigherToposTheory.Chapter7.CompactCommaSiteFilteredColimits
public import HigherToposTheory.Chapter4.FiberwiseColimitExtensions

import all HigherToposTheory.Chapter4.FiberwiseColimitExtensions
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter2.InitialFinalObjects

import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.CompactCommaFiniteColimits
import HigherToposTheory.Chapter4.SmallDiagramNerveReduction
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange

/-!
# The relative colimit of compact comma site diagrams

The actual relative fat cone yields a single presheaf-valued apex. Over
each site vertex it agrees with the colimit of the original universal
evaluation on the corresponding small filtered shape.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ParametrizedFatUndercategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.ParametrizedFatUndercategory

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the actual relative extension to a vertex and then taking
its apex agrees strictly with restricting its relative apex to that vertex. -/
private theorem fatJoinInr_restrictExtension_fst {S : SSet.{u}} {K Y Z : Over S}
    (d : RelativeFatJoin.obj K Z ⟶ Y) (z : Z.left _⦋0⦌) :
    fatJoinInr _ _ ≫ restrictExtension d z ≫ pullback.fst Y.hom (baseVertexMap z) =
      SSet.const z ≫ (RelativeFatJoin.inrOver K Z ≫ d).left := by
  let F := Over.pullback (baseVertexMap z)
  let T := Over.mk (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}))
  have e : RelativeFatJoin.inr (F.obj K) T ≫
      (RelativeFatJoin.terminalIso (F.obj K) T SSet.stdSimplex.isTerminalObj₀).hom =
        fatJoinInr (F.obj K).left (Δ[0] : SSet.{u}) :=
    RelativeFatJoin.inr_terminalIso (F.obj K) T SSet.stdSimplex.isTerminalObj₀
  have ei : fatJoinInr (F.obj K).left (Δ[0] : SSet.{u}) ≫
      (RelativeFatJoin.terminalIso (F.obj K) T SSet.stdSimplex.isTerminalObj₀).inv =
      (RelativeFatJoin.inrOver (F.obj K) T).left := by
    rw [← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact (RelativeFatJoin.inrOver_left _ _).symm
  have hcon : fatJoinInr _ _ ≫ restrictExtension d z =
      (vertexLift z ≫ F.map (RelativeFatJoin.inrOver K Z ≫ d)).left := by
    unfold restrictExtension
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ei]
    change (((RelativeFatJoin.inrOver (F.obj K) T ≫
      RelativeFatJoin.mapRight (F.obj K) T (vertexLift z)) ≫
      (RelativeFatJoin.baseChangeIso K Z (baseVertexMap z)).hom) ≫ F.map d).left = _
    rw [RelativeFatJoin.inrOver_mapRight]
    simp only [Category.assoc]
    rw [RelativeFatJoin.inr_baseChangeIso_assoc, ← Functor.map_comp]
  rw [← Category.assoc, hcon]
  let a := RelativeFatJoin.inrOver K Z ≫ d
  have ha : (F.map a).left ≫ pullback.fst Y.hom (baseVertexMap z) =
      pullback.fst Z.hom (baseVertexMap z) ≫ a.left := pullback.lift_fst _ _ _
  change ((vertexLift z).left ≫ (F.map a).left) ≫ pullback.fst Y.hom (baseVertexMap z) = _
  rw [Category.assoc, ha, ← Category.assoc,
    show (vertexLift z).left ≫ pullback.fst Z.hom (baseVertexMap z) = SSet.const z from
      pullback.lift_fst _ _ _]

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The image of an ordinary strict-fiber colimit apex is equivalent to the
actual relative colimit apex at the same parameter vertex. -/
private theorem nonempty_iso_vertexColimit_apex_of_fiberwiseColimitExtension
    {S : SSet.{u}} {K Y Z : Over S} (p : K ⟶ Y)
    (d : FiberwiseColimitExtensions p Z) (z : Z.left _⦋0⦌)
    (hY : IsCartesianFibration Y.hom)
    (c : (simplicialUndercategory (vertexDiagram p (Z.hom.app (op ⦋0⦌) z))) _⦋0⦌)
    (hc : IsInfinityColimit (vertexDiagram p (Z.hom.app (op ⦋0⦌) z)) c) :
    let s := baseVertexMap z
    let m := vertexDiagram p (Z.hom.app (op ⦋0⦌) z)
    let a := ((simplicialUndercategoryProjection m ≫ pullback.fst Y.hom s).app (op ⦋0⦌)) c
    let b := (RelativeFatJoin.inrOver K Z ≫ d.val.val).left.app (op ⦋0⦌) z
    Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b) := by
  intro s m a b
  let : InnerFibration Y.hom := hY.innerFibration
  let : (((Over.pullback (SSet.const (X := Δ[0]) (Z.hom.app (op ⦋0⦌) z))).obj Y).left).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Y.hom s)
  let : (simplicialUndercategory m).Quasicategory := quasicategory_simplicialUndercategory m
  let t := (fatUndercategoryComparison m).app (op ⦋0⦌) c
  let r := restrictExtension d.val.val z
  let v := (fatUndercategorySimplexEquiv m ⦋0⦌).symm
    ⟨r, fatJoinInl_restrictExtension p _ d.val.property z⟩
  have ht : SimplicialMap.IsHInitial t :=
    (isHInitial_fatUndercategoryComparison_iff m c).2 ((SimplicialMap.isHInitial_iff_isInitial c).2 hc)
  have hv : SimplicialMap.IsHInitial v := d.property z
  obtain ⟨ht₀⟩ := ht.isInitial_homotopyCategory
  obtain ⟨hv₀⟩ := hv.isInitial_homotopyCategory
  let h := fatUndercategoryProjection m ≫ pullback.fst Y.hom s
  have hA : h.app (op ⦋0⦌) t = a := by
    change ((fatUndercategoryComparison m ≫ fatUndercategoryProjection m ≫
      pullback.fst Y.hom s).app (op ⦋0⦌)) c = _
    rw [fatUndercategoryComparison_projection_assoc]
  have hB : h.app (op ⦋0⦌) v = b := by
    rw [← SSet.yonedaEquiv_const (x := v), ← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (SSet.const v ≫ (fatUndercategoryProjection m ≫ pullback.fst Y.hom s)) = _
    rw [← Category.assoc, fatUndercategoryProjection_homEquiv,
      fatUndercategoryHomEquiv_stdSimplex, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv ((fatJoinInr _ _ ≫ r) ≫ pullback.fst Y.hom s) = b
    rw [Category.assoc, fatJoinInr_restrictExtension_fst, SSet.const_comp, SSet.yonedaEquiv_const]
  have iso := (mapHomotopyCategory h).mapIso (ht₀.uniqueUpToIso hv₀)
  change HomotopyCategory.mk (h.app (op ⦋0⦌) t) ≅ HomotopyCategory.mk (h.app (op ⦋0⦌) v) at iso
  rw [hA, hB] at iso
  exact ⟨iso⟩

end HigherToposTheory.ParametrizedFatUndercategory

namespace HigherToposTheory

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual apex of a relative colimit extension evaluates at a site
vertex as the colimit of the same diagram restricted to a small equivalent
model of the strict fiber. The comparison is on the whole diagram parameter. -/
theorem areHomotopic_relativeColimitApex_evaluate
    {S J D A : SSet.{u + 1}} [A.Quasicategory] [FunctorToTypes.Small.{u} A]
    (q : J ⟶ S) (hq : IsCocartesianFibration q)
    (b : J ⟶ functorSimplicialSet D spaces.{u}) (s : S _⦋0⦌)
    (k : A ⟶ pullback q (SSet.const (X := Δ[0]) s)) (hk : categoricalEquivalences k) :
    let W := functorSimplicialSet D spaces.{u}
    let K := Over.mk q
    let d : K ⟶ Over.mk (snd W S) := Over.homMk (lift b q) (lift_snd _ _)
    let Z := Over.mk (𝟙 S)
    ∀ c : FiberwiseColimitExtensions d Z,
      let f : D ⟶ functorSimplicialSet S spaces.{u} := curry
        ((β_ S D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S))
      let bₛ : D ⟶ functorSimplicialSet A spaces.{u} := curry
        ((β_ A D).hom ≫ uncurry ((k ≫ pullback.fst q (SSet.const s)) ≫ b))
      AreHomotopic (f ≫ evalAtVertex s spaces.{u}) (bₛ ≫ spaceColimitFunctor A) := by
  intro W K d Z c f bₛ
  let v : (Δ[0] : SSet.{u + 1}) ⟶ S := SSet.const s
  let M := pullback q v
  let t := snd W S
  let T := pullback t v
  let : W.Quasicategory := functorSimplicialSet_quasicategory D spaces.{u}
  let : InnerFibration q := (isCocartesianFibration_iff_exists_isCocartesianEdge q).1 hq |>.1
  let : M.Quasicategory := quasicategory_of_innerFibration (pullback.snd q v)
  have hProduct := product_isPullback_terminal W S
  have ht : IsCartesianFibration t :=
    isCartesianFibration_of_isPullback hProduct (MarkedSSet.isCartesianFibration_toPoint W)
  let : InnerFibration t := ht.innerFibration
  let : T.Quasicategory := quasicategory_of_innerFibration (pullback.snd t v)
  have hFiber := (IsPullback.of_hasPullback t v).paste_horiz hProduct
  rw [show v ≫ stdSimplex.isTerminalObj₀.from S = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _] at hFiber
  let : IsIso (pullback.fst t v ≫ fst W S) := hFiber.isIso_fst_of_isIso
  let e : T ≅ W := asIso (pullback.fst t v ≫ fst W S)
  let m := vertexDiagram d s
  let m₀ := pullback.fst q v ≫ b
  have hm : m ≫ e.hom = m₀ := by
    change ((Over.pullback v).map d).left ≫ pullback.fst t v ≫ fst W S = _
    rw [← Category.assoc, show ((Over.pullback v).map d).left ≫ pullback.fst t v =
      pullback.fst q v ≫ lift b q from pullback.lift_fst _ _ _, Category.assoc, lift_fst]
  have hExists (g : M ⟶ W) : ∃ c : simplicialRightCone M ⟶ W,
      simplicialRightConeDiagram.app M ≫ c = g ∧ IsColimitDiagram c := by
    obtain ⟨a, ha₀, ha₁⟩ := exists_colimitDiagram_functorSimplicialSet (k ≫ g)
      (fun x ↦ exists_colimitDiagram_spaces _)
    exact exists_colimitDiagram_of_cofinal_restriction
      (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _ hk)) g ha₀ ha₁
  obtain ⟨c₀, hc₀, hCol⟩ := exists_colimitDiagram_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.inv) hExists m
  let x := (simplicialUndercategoryVertexEquiv m).symm ⟨c₀, hc₀⟩
  have hx : IsInfinityColimit m x := (isInfinityColimit_iff_isColimitDiagram _ x).2
    (by simpa only [x, Equiv.apply_symm_apply] using hCol)
  have hxApex : (simplicialUndercategoryProjection m).app (op ⦋0⦌) x = colimitConeApex c₀ := by
    rw [undercategoryProjection_vertex_eq_colimitConeApex]
    change colimitConeApex ((simplicialUndercategoryVertexEquiv m)
      ((simplicialUndercategoryVertexEquiv m).symm ⟨c₀, hc₀⟩)).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨e₀⟩ := nonempty_iso_vertexColimit_apex_of_fiberwiseColimitExtension d c s ht x hx
  let a₀ : simplicialRightCone A ⟶ T := simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ c₀
  let a : simplicialRightCone A ⟶ W := a₀ ≫ e.hom
  have ha : IsColimitDiagram a := by
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.hom) a₀).2
      ((isColimitDiagram_restrict_iff
        (isCofinal_of_isCategoricalEquivalence (.of_categoricalEquivalences _ hk)) c₀).1 hCol)
  have hBase : simplicialJoinInl A (Δ[0] : SSet.{u + 1}) ≫ a₀ = k ≫ m := by
    dsimp only [a₀]
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact congrArg (k ≫ ·) hc₀
  have ha_b : simplicialRightConeDiagram.app A ≫ a = k ≫ m₀ := by
    change simplicialJoinInl A Δ[0] ≫ a₀ ≫ e.hom = _
    rw [← Category.assoc, hBase, Category.assoc, hm]
  have hPoint : simplicialJoinInr A (Δ[0] : SSet.{u + 1}) ≫ a =
      (simplicialJoinInr M Δ[0] ≫ c₀) ≫ e.hom := by
    dsimp only [a, a₀]
    rw [← Category.assoc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
  have ha_apex : colimitConeApex a = e.hom.app (op ⦋0⦌) (colimitConeApex c₀) := by
    change SSet.yonedaEquiv (simplicialJoinInr A (Δ[0] : SSet.{u + 1}) ≫ a) =
      e.hom.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInr M (Δ[0] : SSet.{u + 1}) ≫ c₀))
    rw [hPoint, SSet.yonedaEquiv_comp]
  let h := (mapHomotopyCategory (fst W S)).mapIso e₀
  have hA : (fst W S).app (op ⦋0⦌)
      ((simplicialUndercategoryProjection m ≫ pullback.fst t v).app (op ⦋0⦌) x) = colimitConeApex a := by
    rw [ha_apex, ← hxApex]
    rfl
  have hB : (fst W S).app (op ⦋0⦌) ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left.app (op ⦋0⦌) s) =
      (functionSpaceVertexEquiv D spaces.{u}) (f ≫ evalAtVertex s spaces.{u}) := by
    rw [show f ≫ evalAtVertex s spaces.{u} = (functionSpaceVertexEquiv D spaces.{u}).symm
      (((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S).app (op ⦋0⦌) s)
      from transposeFamily_apply _ _, Equiv.apply_symm_apply]
    rfl
  have hComp : AreHomotopic (f ≫ evalAtVertex s spaces.{u})
      ((functionSpaceVertexEquiv D spaces.{u}).symm (colimitConeApex a)) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    refine ⟨?_⟩
    change HomotopyCategory.mk ((fst W S).app (op ⦋0⦌)
      ((simplicialUndercategoryProjection m ≫ pullback.fst t v).app (op ⦋0⦌) x)) ≅
      HomotopyCategory.mk ((fst W S).app (op ⦋0⦌)
        ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left.app (op ⦋0⦌) s)) at h
    rw [hA, hB] at h
    exact h.symm
  have hApex := areHomotopic_apex_transpose (spaceColimitDiagramSection_restriction A) a
    ((isColimitDiagram_functorSpaces_iff a).1 ha)
  rw [colimitFunctorFromSection_spaceColimitDiagramSection A, ha_b, ← Category.assoc] at hApex
  exact hComp.trans hApex

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- One actual pointed relative extension of the universal space diagram
on the compact comma index has a left exact presheaf-valued apex. The
pointwise comparisons are obtained from that same relative extension. -/
theorem exists_leftExact_relativeColimit_compactArrowPointComma
    {Y S : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (i : S ⟶ Y) :
    let p₀ := pullback.snd (compactArrowPointCommaBase Y F) i
    ∃ (χ : S.op ⟶ catInfinity.{u}) (J : SSet.{u + 1}) (q : J ⟶ S.op),
      ClassifiesLargeCartesianFibration p₀ (oppositeOfClassifier χ) ∧
      ClassifiesLargeCocartesianFibration q χ ∧
      let D := functorSimplicialSet J spaces.{u}
      let W := functorSimplicialSet D spaces.{u}
      let b : J ⟶ W := curry ((β_ D J).hom ≫ uncurry (𝟙 D))
      let E := pullback pointedSpacesProjection (uncurry b)
      let g := pullback.fst pointedSpacesProjection (uncurry b)
      let p := pullback.snd pointedSpacesProjection (uncurry b)
      let K := Over.mk q
      let d : K ⟶ Over.mk (snd W S.op) := Over.homMk (lift b q) (lift_snd _ _)
      let Z := Over.mk (𝟙 S.op)
      ∃ c : FiberwiseColimitExtensions d Z,
        let c₀ := c.val.val.left ≫ fst W S.op
        let f : D ⟶ functorSimplicialSet S.op spaces.{u} := curry
          ((β_ S.op D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S.op))
        HigherToposTheory.IsLeftExact f ∧ ∃ a : E ⟶ pullback pointedSpacesProjection (uncurry c₀),
          a ≫ pullback.fst pointedSpacesProjection (uncurry c₀) = g ∧
          IsPullback a p (pullback.snd pointedSpacesProjection (uncurry c₀))
            (D ◁ (RelativeFatJoin.inlOver K Z).left) := by
  intro p₀
  obtain ⟨χ, J, q, hp, hq, hModels⟩ := exists_compactArrowPointComma_filteredOppositeSiteIndex hY F i
  refine ⟨χ, J, q, hp, hq, ?_⟩
  intro D W b E g p K d Z
  have hSmall (s : S.op _⦋0⦌) : IsEssentiallySmallQuasicategory.{u}
      (pullback q (SSet.const (X := Δ[0]) s)) := by
    obtain ⟨A, hA, k, -, hk, -, hFiltered, -, -⟩ := hModels s
    exact ⟨A, hA, hFiltered.1, k, hk⟩
  obtain ⟨c, a, ha₀, ha₁⟩ := exists_pointedTotal_fiberwiseColimitExtension_of_essentiallySmallFibers
    q hq.1 hSmall b p (IsPullback.of_hasPullback pointedSpacesProjection (uncurry b))
  refine ⟨c, ?_, a, ha₀, ha₁⟩
  let f : D ⟶ functorSimplicialSet S.op spaces.{u} := curry
    ((β_ S.op D).hom ≫ uncurry ((RelativeFatJoin.inrOver K Z ≫ c.val.val).left ≫ fst W S.op))
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  apply isLeftExact_presheaf_of_filteredSpaceColimitConeFamilies
    (FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom J spaces.{u}
      isInfinityTopos_spaces.admitsFiniteColimits_op) f
  intro s
  apply Classical.choice
  obtain ⟨A, hA, k, -, hk, -, hFiltered, P, -⟩ := hModels s
  let : A.Quasicategory := hFiltered.1
  let : FunctorToTypes.Small.{u} A := hA
  have h := areHomotopic_relativeColimitApex_evaluate q hq.1 b s k hk c
  let r := k ≫ pullback.fst q (SSet.const s)
  have hb : transposeFamily (r ≫ b) = (pre r).app spaces.{u} := by
    change transposeFamily (r ≫ transposeFamily (𝟙 D)) = _
    rw [transposeFamily_pre, transposeFamily_twice, Category.id_comp]
  change AreHomotopic (f ≫ evalAtVertex s spaces.{u}) (transposeFamily (r ≫ b) ≫ _) at h
  rw [hb] at h
  exact ⟨{ P with apex_comparison := h.trans P.apex_comparison }⟩

end HigherToposTheory
