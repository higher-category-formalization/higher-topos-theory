module

public import HigherToposTheory.Chapter4.OvercategoryFiberSections
public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.UniversalColimits
public import LeanFormalizations.Quasicategories.IteratedOvercategory

import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeRestrictions
import all HigherToposTheory.Chapter6.SpacesDescent.StrictTriangleSourceRestriction

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false

theorem targetPoint_eq_of_overEdgeVertex {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X)
    (p : (Δ[0] : SSet.{u}) ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌)
    (hc : overcategoryConeDiagram p c = (simplicialJoinStdIso 0 0).hom ≫ e) :
    p = edgeEndpointPoint e 1 := by
  have hδ : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) =
      stdSimplex.δ (0 : Fin 2) := by
    congr 1
    ext i
    fin_cases i
    rfl
  rw [← simplicialJoinInr_overcategoryConeDiagram p c, hc, ← Category.assoc, edgeEndpointPoint_one]
  exact congrArg (· ≫ e)
    ((LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr.{u} 0 0).trans hδ)

private theorem exists_overEdge_lift_fromPoint {T X : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ X) (p : (Δ[0] : SSet.{u}) ⟶ X)
    (h₁ : p = edgeEndpointPoint e 1)
    (q : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
    (hq : overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e)
    (d : T ⟶ leftJoinExtensions q) :
    ∃ k : T ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        d ≫ leftJoinExtensionsProjection q ≫ eqToHom (congrArg leftJoinExtensions h₁) ∧
      ∃ h₀ : q ≫ leftJoinExtensionsProjection p = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          d ≫ leftJoinExtensionsPostcomp q (leftJoinExtensionsProjection p) ≫
            eqToHom (congrArg leftJoinExtensions h₀) := by
  subst p
  obtain ⟨k, ht, h₀, hs⟩ := exists_overEdge_lift_both_restrictions e q hq d
  refine ⟨k, ?_, h₀, ?_⟩
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_refl] using
      congrArg (· ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom) ht
  · simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (· ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom) hs

/-- The same strict triangle gives a coherent diagram over the given edge
with the actual two comparisons as restrictions. -/
theorem strictTriangle_overEdge {D : Type u} [Category.{u} D] [SimplicialCategory D] {x y : D}
    (F : EnrichedOver.Fibers SSet.{u} x) (G : EnrichedOver.Fibers SSet.{u} y) (f : x ⟶ y)
    (e : (Δ[1] : SSet.{u}) ⟶ SimplicialNerve D)
    (h₁ : EnrichedOver.nervePoint.{u,u} y = edgeEndpointPoint e 1) :
    letI := F.enrichment
    letI := G.enrichment
    let p := EnrichedOver.nervePoint.{u,u} y
    let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
    (overcategoryConeDiagram p (SSet.yonedaEquiv q) = (simplicialJoinStdIso 0 0).hom ≫ e) →
    ∃ k : SimplicialNerve (Over x) ⟶ simplicialOvercategory e,
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        SimplicialNerve.map (strictPostcompose F G f) ≫ G.nerveComparison ≫
          eqToHom (congrArg leftJoinExtensions h₁) ∧
      ∃ h₀ : EnrichedOver.nervePoint.{u,u} x = edgeEndpointPoint e 0,
        k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
          F.nerveComparison ≫ eqToHom (congrArg leftJoinExtensions h₀) := by
  let := F.enrichment
  let := G.enrichment
  let q := EnrichedOver.nervePoint.{u,u} (Over.mk f) ≫ G.nerveComparison
  let d := strictIteratedNerveComparison F G f
  let h := G.nerveComparison_point_projection (Over.mk f)
  dsimp only
  intro hq
  obtain ⟨k, ht, hx, hs⟩ := exists_overEdge_lift_fromPoint e (EnrichedOver.nervePoint y) h₁ q hq d
  refine ⟨k, ht.trans ?_, h.symm.trans hx, hs.trans ?_⟩
  · rw [← Category.assoc d, strictIteratedNerveComparison_projection, Category.assoc]
  · have hs' := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions (h.symm.trans hx)))
      (strictIteratedNerveComparison_source F G f)
    simp only [Category.assoc, eqToHom_trans] at hs'
    exact hs'

local notation "P" => (Δ[0] : SSet.{u})

private theorem leftJoinExtensions_cast_projection {T D : SSet.{u}} {p q : T ⟶ D} (h : p = q) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection q =
      leftJoinExtensionsProjection p := by
  subst q
  simp

private theorem leftJoinExtensions_postcomp_transport {T C D E : SSet.{u}}
    (v : T ⟶ C) (f : C ⟶ D) (g : D ⟶ E) {w : T ⟶ D} {r : T ⟶ E}
    (hw : v ≫ f = w) (hr : w ≫ g = r) :
    leftJoinExtensionsPostcomp v f ≫ eqToHom (congrArg leftJoinExtensions hw) ≫
      leftJoinExtensionsPostcomp w g ≫ eqToHom (congrArg leftJoinExtensions hr) =
    leftJoinExtensionsPostcomp v (f ≫ g) ≫ eqToHom (congrArg leftJoinExtensions
      ((Category.assoc v f g).symm.trans ((congrArg (· ≫ g) hw).trans hr))) := by
  subst w
  subst r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let H := leftJoinExtensionsArrow T ⋙ Arrow.leftFunc
  let m : Under.mk v ⟶ Under.mk (v ≫ f) := Under.homMk f rfl
  let n : Under.mk (v ≫ f) ⟶ Under.mk ((v ≫ f) ≫ g) := Under.homMk g rfl
  let k : Under.mk v ⟶ Under.mk ((v ≫ f) ≫ g) := Under.homMk (f ≫ g) rfl
  change H.map m ≫ H.map n = H.map k
  rw [← H.map_comp]
  apply congrArg H.map
  apply Under.UnderMorphism.ext
  rfl

/-- A vertex of the thin right comma determines a chart over its actual edge.
Both endpoint restrictions are induced by the given projections. -/
public theorem exists_coneMap_of_thinCommaVertex {C D : SSet.{u}} (F : C ⟶ D) (p : P ⟶ D)
    (z : (pullback (leftJoinExtensionsProjection p) F) _⦋0⦌) :
    let X := pullback (leftJoinExtensionsProjection p) F
    let r := pullback.fst (leftJoinExtensionsProjection p) F
    let s := pullback.snd (leftJoinExtensionsProjection p) F
    let v : P ⟶ X := SSet.const z
    let e := (simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p (r.app (op ⦋0⦌) z)
    ∃ (k : leftJoinExtensions v ⟶ simplicialOvercategory e) (h₁ : p = edgeEndpointPoint e 1)
        (h₀ : v ≫ s ≫ F = edgeEndpointPoint e 0),
      k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        leftJoinExtensionsProjection v ≫ r ≫ eqToHom (congrArg leftJoinExtensions h₁) ∧
      k ≫ overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom =
        leftJoinExtensionsPostcomp v (s ≫ F) ≫ eqToHom (congrArg leftJoinExtensions h₀) := by
  intro X r s v e
  let w : P ⟶ leftJoinExtensions p := SSet.const (r.app (op ⦋0⦌) z)
  have hw : v ≫ r = w := SSet.const_comp z r
  let d := leftJoinExtensionsPostcomp v r ≫ eqToHom (congrArg leftJoinExtensions hw)
  have he : overcategoryConeDiagram p (SSet.yonedaEquiv w) = (simplicialJoinStdIso 0 0).hom ≫ e := by
    rw [SSet.yonedaEquiv_const]
    exact (Iso.hom_inv_id_assoc _ _).symm
  let h₁ := targetPoint_eq_of_overEdgeVertex e p _ he
  obtain ⟨k, ht, h₀, hs⟩ := exists_overEdge_lift_fromPoint e p h₁ w he d
  have hF : r ≫ leftJoinExtensionsProjection p = s ≫ F := pullback.condition
  have h₀' : v ≫ s ≫ F = edgeEndpointPoint e 0 := by
    rw [← hF, ← Category.assoc, hw]
    exact h₀
  refine ⟨k, h₁, h₀', ht.trans ?_, hs.trans ?_⟩
  · have hd : d ≫ leftJoinExtensionsProjection w = leftJoinExtensionsProjection v ≫ r := by
      dsimp only [d]
      rw [Category.assoc, leftJoinExtensions_cast_projection hw, leftJoinExtensionsPostcomp_projection]
    rw [← Category.assoc, hd, Category.assoc]
  · dsimp only [d]
    rw [Category.assoc, leftJoinExtensions_postcomp_transport v r _ hw h₀]
    have hc {f g : X ⟶ D} (h : f = g)
        (hf : v ≫ f = edgeEndpointPoint e 0) (hg : v ≫ g = edgeEndpointPoint e 0) :
        leftJoinExtensionsPostcomp v f ≫ eqToHom (congrArg leftJoinExtensions hf) =
          leftJoinExtensionsPostcomp v g ≫ eqToHom (congrArg leftJoinExtensions hg) := by
      subst g
      rfl
    exact hc hF ((Category.assoc v r (leftJoinExtensionsProjection p)).symm.trans
      ((congrArg (· ≫ leftJoinExtensionsProjection p) hw).trans h₀)) h₀'

@[reassoc]
private theorem fiberMap_fst {A B S : SSet.{u}} {a : A ⟶ S} {b : B ⟶ S}
    (m : A ⟶ B) (hm : m ≫ b = a) (x : P ⟶ S) :
    vertexFiberMap a b m hm x ≫ pullback.fst b x = pullback.fst a x ≫ m :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem sharedPullback_inv_fst {K C T : SSet.{u}} (p : K ⟶ C) (x : T ⟶ C) :
    (simplicialOvercategoryPullbackIsoShared p x).inv ≫ pullback.fst (simplicialOvercategoryProjection p) x ≫
      (simplicialOvercategoryIsoShared p).hom = pullback.fst (leftJoinExtensionsProjection p) x := by
  rw [← simplicialOvercategoryPullbackIsoShared_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem pullbackPointChange_fst {E C T : SSet.{u}} (q : E ⟶ C) {x y : T ⟶ C} (h : x = y) :
    (pullback.congrHom (rfl : q = q) h).hom ≫ pullback.fst q y = pullback.fst q x := by
  subst y
  simp

private theorem sourceRestriction_cast {D : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ D)
    {p : P ⟶ D} (h : p = edgeEndpointPoint e 0) :
    simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) ((edgeEndpointPoint_zero e).symm.trans h.symm) ≫
      (simplicialOvercategoryIsoShared p).hom =
    overEdgeToSource e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 0)).hom ≫
      eqToHom (congrArg leftJoinExtensions h.symm) := by
  subst p
  simp [overEdgeToSource]

private theorem targetRestriction_cast {D : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ D)
    {p : P ⟶ D} (h : p = edgeEndpointPoint e 1) :
    simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2)) ((edgeEndpointPoint_one e).symm.trans h.symm) ≫
      (simplicialOvercategoryIsoShared p).hom =
    overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom ≫
      eqToHom (congrArg leftJoinExtensions h.symm) := by
  subst p
  simp [overEdgeToTarget]

/-- Over a fixed source apex, the two restrictions of the same cone on the edge
factor the original ambient change through the right-fibration and finality legs. -/
public theorem exists_thinCommaEdgeApexSpan {C D : SSet.{u}}
    (F : C ⟶ D) (p : P ⟶ D) (x : C _⦋0⦌)
    (z : (pullback (leftJoinExtensionsProjection p) F) _⦋0⦌) :
    let X := pullback (leftJoinExtensionsProjection p) F
    let r := pullback.fst (leftJoinExtensionsProjection p) F
    let s := pullback.snd (leftJoinExtensionsProjection p) F
    let v : P ⟶ X := SSet.const z
    let e := (simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p (r.app (op ⦋0⦌) z)
    let a : P ⟶ C := v ≫ s
    let y : D _⦋0⦌ := F.app (op ⦋0⦌) x
    ∃ (h₁ : p = edgeEndpointPoint e 1) (h₀ : a ≫ F = edgeEndpointPoint e 0)
      (k : pullback (leftJoinExtensionsProjection v ≫ s) (SSet.const x) ⟶
        simplicialOvercategoryFiber e (SSet.const y)),
      k ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
        ((edgeEndpointPoint_zero e).symm.trans h₀.symm) (SSet.const y) =
        (rightFibrationSlicePostcompFiberMap s z x ≫
          (simplicialOvercategoryPullbackIsoShared a (SSet.const x)).inv) ≫
          overcategoryApexFiberChange a x (𝟙 P) F (Category.id_comp (a ≫ F)) ∧
      k ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
        ((edgeEndpointPoint_one e).symm.trans h₁.symm) (SSet.const y) =
        (rightFibrationSliceFiberMap s z x ≫ (pullbackLeftPullbackSndIso
          (leftJoinExtensionsProjection p) F (SSet.const x)).hom ≫
          (pullback.congrHom rfl (SSet.const_comp x F)).hom) ≫
          (simplicialOvercategoryPullbackIsoShared p (SSet.const y)).inv := by
  intro X r s v e a y
  obtain ⟨k, h₁, h₀, ht, hs⟩ := exists_coneMap_of_thinCommaVertex F p z
  have h₀' : a ≫ F = edgeEndpointPoint e 0 := h₀
  have hs' : k ≫ simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
        ((edgeEndpointPoint_zero e).symm.trans h₀'.symm) ≫ (simplicialOvercategoryIsoShared (a ≫ F)).hom =
      leftJoinExtensionsPostcomp v (s ≫ F) ≫ eqToHom (congrArg leftJoinExtensions (Category.assoc v s F).symm) := by
    rw [sourceRestriction_cast e h₀']
    have he := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions h₀'.symm)) hs
    simpa only [Category.assoc, eqToHom_trans] using he
  have ht' : k ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
        ((edgeEndpointPoint_one e).symm.trans h₁.symm) ≫ (simplicialOvercategoryIsoShared p).hom =
      leftJoinExtensionsProjection v ≫ r := by
    rw [targetRestriction_cast e h₁]
    have he := congrArg (· ≫ eqToHom (congrArg leftJoinExtensions h₁.symm)) ht
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using he
  let q := simplicialOvercategoryProjection e
  have hF : r ≫ leftJoinExtensionsProjection p = s ≫ F := pullback.condition
  have hk : k ≫ q = (leftJoinExtensionsProjection v ≫ s) ≫ F := by
    calc
      k ≫ q = (k ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom) ≫
          leftJoinExtensionsProjection (edgeEndpointPoint e 1) := by
        rw [Category.assoc, Category.assoc, simplicialOvercategoryIsoShared_projection,
          overEdgeToTarget, simplicialOvercategoryRestrict_projection]
      _ = (leftJoinExtensionsProjection v ≫ s) ≫ F := by
        rw [ht, Category.assoc, Category.assoc, leftJoinExtensions_cast_projection h₁, hF, Category.assoc]
  let B := pullback (leftJoinExtensionsProjection v ≫ s) (SSet.const x : P ⟶ C)
  let b₀ := pullback.fst (leftJoinExtensionsProjection v ≫ s) (SSet.const x : P ⟶ C)
  let b₁ := pullback.snd (leftJoinExtensionsProjection v ≫ s) (SSet.const x : P ⟶ C)
  have hb : b₀ ≫ (leftJoinExtensionsProjection v ≫ s) = b₁ ≫ SSet.const x := pullback.condition
  let k' : B ⟶ simplicialOvercategoryFiber e (SSet.const y) := pullback.lift (b₀ ≫ k) b₁ (by
    rw [Category.assoc, hk, ← Category.assoc, hb, Category.assoc, SSet.const_comp])
  refine ⟨h₁, h₀', k', ?_, ?_⟩
  · apply pullback.hom_ext
    · apply (cancel_mono (simplicialOvercategoryIsoShared (a ≫ F)).hom).1
      simp only [Category.assoc, simplicialOvercategoryFiberRestrict_fst, k', pullback.lift_fst_assoc]
      rw [hs']
      have hAmbient : overcategoryApexFiberChange a x (𝟙 P) F (Category.id_comp (a ≫ F)) ≫
          pullback.fst (simplicialOvercategoryProjection (a ≫ F)) (SSet.const y) ≫
            (simplicialOvercategoryIsoShared (a ≫ F)).hom =
          pullback.fst (simplicialOvercategoryProjection a) (SSet.const x) ≫
            (simplicialOvercategoryIsoShared a).hom ≫ leftJoinExtensionsPostcomp a F := by
        let m := overcategoryApexFiberChange a x (𝟙 P) F (Category.id_comp (a ≫ F))
        let j := (simplicialOvercategoryIsoShared (a ≫ F)).hom
        let f₀ := pullback.fst (simplicialOvercategoryProjection a) (SSet.const x : P ⟶ C)
        let f₁ := pullback.fst (simplicialOvercategoryProjection (a ≫ F)) (SSet.const y : P ⟶ D)
        have hm : m ≫ f₁ = f₀ ≫ simplicialOvercategoryPostcomp a F :=
          fibreMapOfSquare_fst (simplicialOvercategoryChange_projection a (𝟙 P) F (Category.id_comp (a ≫ F)))
            (SSet.const_comp x F)
        calc
          m ≫ f₁ ≫ j = (m ≫ f₁) ≫ j := (Category.assoc m f₁ j).symm
          _ = f₀ ≫ simplicialOvercategoryPostcomp a F ≫ j := by rw [hm, Category.assoc f₀]
          _ = _ := congrArg (f₀ ≫ ·) (simplicialOvercategoryPostcomp_isoShared a F)
      rw [hAmbient, sharedPullback_inv_fst_assoc, fiberMap_fst_assoc]
      have hcomp := leftJoinExtensions_postcomp_transport v s F (rfl : v ≫ s = a)
        (rfl : a ≫ F = a ≫ F)
      have hcast : eqToHom (congrArg leftJoinExtensions (Category.assoc v s F).symm) = 𝟙 _ :=
        eqToHom_refl _ _
      rw [hcast, Category.comp_id]
      simpa only [Category.assoc, eqToHom_refl, Category.comp_id, Category.id_comp] using
        (congrArg (b₀ ≫ ·) hcomp).symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply (cancel_mono (simplicialOvercategoryIsoShared p).hom).1
      simp only [Category.assoc, simplicialOvercategoryFiberRestrict_fst, k', pullback.lift_fst_assoc]
      rw [ht']
      rw [sharedPullback_inv_fst, pullbackPointChange_fst,
        pullbackLeftPullbackSndIso_hom_fst, fiberMap_fst_assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end
end HigherToposTheory
