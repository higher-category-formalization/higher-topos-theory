module

public import HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
public import HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct

/-!
# The raw boundary in product coordinates

Identify the map from the evaluated product into the lower hemisphere
with the inverse pullback comparison. This fixes the source isomorphism
before reflecting the boundary and its target point.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

public section

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation

private theorem collapse_join_assoc_eq :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ joinPointIso.inv) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      joinPointIso.hom =
    collapseConeMap := by
  let I : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ≅ Δ[1] := joinPointIso
  change
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ I.inv) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
      simplicialJoinBifunctor.map
        (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      I.hom =
    collapseConeMap
  apply hom_ext_stdSimplex_one
  intro w
  rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u}) Δ[1] w with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [← SSet.const_comp, Category.assoc, Category.assoc, inl_map_assoc, Category.id_comp]
    rw [inl_simplicialJoinAssocIso_inv_assoc, inl_map_assoc,
      ← Category.assoc (simplicialJoinInl _ _), stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInl _ _ ≫ _) (𝟙 _), Category.id_comp, inl_collapseConeMap]
    apply congrArg (SSet.const x ≫ ·)
    change simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = _
    rw [simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro l
    fin_cases l
    rfl
  · have hr := (Iso.comp_inv_eq (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0])).2
      (mapInr_simplicialJoinAssocIso_hom (Δ[0] : SSet.{u}) Δ[0] Δ[0]).symm
    rw [← SSet.const_comp, Category.assoc, Category.assoc, inr_map_assoc]
    rw [reassoc_of% hr, simplicialJoin_map_comp_map_assoc, Category.id_comp,
      stdSimplex.isTerminalObj₀.hom_ext (simplicialJoinInr _ _ ≫ _) (𝟙 _),
      simplicialJoin_map_id, Category.id_comp, Iso.inv_hom_id, inr_collapseConeMap]

set_option maxHeartbeats 600000 in
/-- `(edgeSliceIso e).hom` sends `overcategoryVertex (Edge.id (overcategoryVertex e))` to the
canonical constant-cone vertex `edgeConstVertex e`. -/
private theorem edgeSliceIso_hom_id {D : SSet.{u}} {u v : D _⦋0⦌} (k : Edge u v) :
    (edgeSliceIso k).hom.app (op ⦋0⦌)
      (overcategoryVertex (Edge.id (overcategoryVertex k))) =
      RelativeHomotopyDeltaComparison.edgeConstVertex k := by
  apply (simplicialOvercategoryVertexEquiv (edgeSimplex k)).injective
  apply Subtype.ext
  rw [RelativeHomotopyDeltaComparison.edgeConstVertex, coneSliceVertex, Equiv.apply_symm_apply]
  rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
  dsimp only [edgeSliceIso]
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc]
  change (simplicialOvercategoryHomEquiv (edgeSimplex k) (Δ[0] : SSet.{u})
    (_ ≫ simplicialOvercategoryRestrict joinPointIso.inv (edgeJoinRestriction k))).val = _
  erw [simplicialOvercategoryHomEquiv_restrict]
  have hCast : ∀ {q₁ : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D}
      (hq₁ : simplicialJoinInr _ _ ≫ q₁ = pointClass v)
      {w₂ : (RelativeHomotopyBoundary.pointSlice D v) _⦋0⦌}
      (hw : (simplicialOvercategoryVertexEquiv (pointClass v)).symm ⟨q₁, hq₁⟩ = w₂)
      (g : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (pointClass w₂)),
      (simplicialOvercategoryHomEquiv q₁ (Δ[0] : SSet.{u})
        (g ≫ (eqToIso (congrArg (fun w ↦ simplicialOvercategory (pointClass w)) hw.symm)).hom ≫
          (joinedConeSliceIso q₁ hq₁).hom)).val =
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
        joinExtension (pointClass v)
          ((simplicialOvercategoryHomEquiv (pointClass w₂) (Δ[0] : SSet.{u}) g).val) := by
    intro q₁ hq₁ w₂ hw g
    subst hw
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
    have hKey : ∀ {p : (Δ[0] : SSet.{u}) ⟶ D}
        (q : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ D) (hq : simplicialJoinInr _ _ ≫ q = p)
        (g' : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory
          (SSet.const ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩) : (Δ[0] : SSet.{u}) ⟶ _)),
        (simplicialOvercategoryHomEquiv q (Δ[0] : SSet.{u})
          (g' ≫ (joinedConeSliceIso q hq).hom)).val =
        (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] Δ[0]).inv ≫
          joinExtension p ((simplicialOvercategoryHomEquiv
            (SSet.const ((simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩))
            (Δ[0] : SSet.{u}) g').val) := by
      rintro _ q rfl g'
      dsimp only [joinedConeSliceIso, HigherToposTheory.iteratedOvercategoryIso]
      rw [← HigherToposTheory.iteratedOvercategoryProbe_naturality, Category.comp_id]
      simp only [HigherToposTheory.iteratedOvercategoryProbe, Equiv.trans_apply, Equiv.coe_fn_mk,
        Equiv.apply_symm_apply]
    exact hKey q₁ hq₁ g
  rw [Category.assoc, hCast (edgeJoinBoundary k) (edgeJoinVertex_eq k)]
  have hIdExt : (simplicialOvercategoryHomEquiv (pointClass (overcategoryVertex k)) (Δ[0] : SSet.{u})
      (pointClass (overcategoryVertex (Edge.id (overcategoryVertex k))))).val =
      stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ≫
        pointClass (overcategoryVertex k) := by
    change (simplicialOvercategoryHomEquiv _ _ (SSet.const _)).val = _
    rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex (Edge.id (overcategoryVertex k))), ← simplicialOvercategoryVertexEquiv_apply_val,
      simplicialOvercategoryVertexEquiv_overcategoryVertex, Edge.id_edge,
      ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, ← Category.assoc]
    exact congrArg (· ≫ pointClass (overcategoryVertex k)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  erw [hIdExt, joinExtension_restrict]
  have hExtK : joinExtension (pointClass v) (pointClass (overcategoryVertex k)) =
      joinPointIso.hom ≫ edgeSimplex k := by
    change (simplicialOvercategoryHomEquiv _ _ (SSet.const _)).val = _
    rw [← SSet.yonedaEquiv_symm_zero, ← simplicialOvercategoryVertexEquiv_apply_val]
    exact simplicialOvercategoryVertexEquiv_overcategoryVertex k
  rw [hExtK]
  dsimp only [constEdgeCone]
  rw [simplicialJoin_map_id, Category.id_comp]
  have hCol := congrArg (· ≫ edgeSimplex k) collapse_join_assoc_eq.{u}
  erw [Category.assoc, Category.assoc, Category.assoc] at hCol
  exact hCol

private theorem boundarySliceToSource_eq_iterSliceToSource {D : SSet.{u + 1}} {a b : D _⦋0⦌}
    (e : Edge a b) :
    RelativeHomotopyDeltaComparison.boundarySliceToSource e = iterSliceToSource e := by
  dsimp only [RelativeHomotopyDeltaComparison.boundarySliceToSource, iterSliceToSource,
    RelativeHomotopyBoundary.edgeSourceSlice,
    RelativeHomotopySequence.edgeSourceSlice]

private theorem boundarySliceToSource_eq_iterSliceToSource_app {D : SSet.{u + 1}} {a b : D _⦋0⦌}
    (e : Edge a b) (v : (boundarySlice e) _⦋0⦌) :
    (RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌) v =
      (iterSliceToSource e).app (op ⦋0⦌) v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (boundarySliceToSource_eq_iterSliceToSource e) (op ⦋0⦌)) v

-- Folding the two cone points gives a common lift of the cone vertex and the identity
-- on each evaluation edge. This works for both the product and sphere cones.
private def doubleConeFold (K : SSet.{u}) :
    simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin (Δ[0] : SSet.{u}) K) ⟶
      simplicialJoin (Δ[0] : SSet.{u}) K :=
  (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] K).inv ≫
    simplicialJoinBifunctor.map
      (stdSimplex.isTerminalObj₀.from (simplicialJoin (Δ[0] : SSet.{u}) Δ[0]) ×ₘ 𝟙 K)

private theorem doubleConeFold_right (K : SSet.{u}) :
    simplicialJoinInr _ _ ≫ doubleConeFold K = 𝟙 _ := by
  rw [doubleConeFold, ← Category.assoc, ← mapInr_simplicialJoinAssocIso_hom,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoin_map_comp_map,
    Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), simplicialJoin_map_id]

private theorem doubleConeFold_left (K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K) ≫
      doubleConeFold K = 𝟙 _ := by
  rw [doubleConeFold, ← Category.assoc, ← mapInl_simplicialJoinAssocIso_hom,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, simplicialJoin_map_comp_map,
    Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), simplicialJoin_map_id]

private theorem doubleConeFold_naturality {K L : SSet.{u}} (k : K ⟶ L) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)) ≫ doubleConeFold L =
    doubleConeFold K ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) := by
  rw [doubleConeFold, doubleConeFold, Category.assoc, ← Category.assoc,
    show simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)) ≫
      (simplicialJoinAssocIso (Δ[0] : SSet.{u}) Δ[0] L).inv = _ from
      (Iso.comp_inv_eq _).2 (by rw [Category.assoc, simplicialJoinAssocIso_naturality, Iso.inv_hom_id_assoc]),
    Category.assoc, simplicialJoin_map_comp_map, simplicialJoin_map_comp_map,
    simplicialJoin_map_id, Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

-- Transport arrows around a commutative square with explicit identifications at both ends.
private theorem rawSquare {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ D} {q : C ⟶ D} (w : f ≫ p = g ≫ q)
    {x y : A _⦋0⦌} {a b : B _⦋0⦌} {c d : C _⦋0⦌} {i j : D _⦋0⦌}
    (ha : a = f.app (op ⦋0⦌) x) (hb : f.app (op ⦋0⦌) y = b)
    (hc : c = g.app (op ⦋0⦌) x) (hd : g.app (op ⦋0⦌) y = d)
    (hi : i = p.app (op ⦋0⦌) a) (hj : p.app (op ⦋0⦌) b = j)
    (hi' : i = q.app (op ⦋0⦌) c) (hj' : q.app (op ⦋0⦌) d = j)
    (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    homMapEq p hi hj (homMapEq f ha hb m) = homMapEq q hi' hj' (homMapEq g hc hd m) := by
  rw [homMapEq_comp, homMapEq_comp]
  exact homMapEq_congr w _ _ _ _ _

private def rawTerminalLift {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : trivialKanFibrations f) {v : A _⦋0⦌} {w : B _⦋0⦌}
    (hv : f.app (op ⦋0⦌) v = w) (hw : IsFinal B w) :
    IsTerminal (HomotopyCategory.mk v) :=
  let h := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f
    (categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hf))
  ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence h v).1
    ((SimplicialMap.isHFinal_iff_isFinal _).2 (hv.symm ▸ hw))).isTerminal_homotopyCategory.some

private theorem doubleConeFold_eval {K : SSet.{u}} (k : (Δ[0] : SSet.{u}) ⟶ K) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ limitEvaluationEdge k) ≫ doubleConeFold K =
      collapseConeMap ≫ limitEvaluationEdge k := by
  let I : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ≅ Δ[1] := joinPointIso
  have h : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ I.inv) ≫
      doubleConeFold Δ[0] = collapseConeMap ≫ I.inv := by
    apply (Iso.eq_comp_inv I).2
    rw [Category.assoc, doubleConeFold, Category.assoc]
    exact collapse_join_assoc_eq
  let f := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k)
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (I.inv ≫ f)) ≫ doubleConeFold K =
    collapseConeMap ≫ I.inv ≫ f
  rw [← Category.id_comp (𝟙 (Δ[0] : SSet.{u})), ← simplicialJoin_map_comp_map,
    Category.assoc, doubleConeFold_naturality, ← Category.assoc, h, Category.assoc]

private def foldedConeVertex {K C : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    (simplicialOvercategory q) _⦋0⦌ :=
  coneSliceVertex (doubleConeFold K ≫ q) (by rw [← Category.assoc, doubleConeFold_right, Category.id_comp])

private theorem foldedConeVertex_restrict {K C : SSet.{u}}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} {p : K ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = p) :
    (simplicialOvercategoryRestrict _ hq).app (op ⦋0⦌) (foldedConeVertex q) = coneSliceVertex q hq := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
    simplicialOvercategoryHomEquiv_restrict, ← SSet.yonedaEquiv_symm_zero,
    ← simplicialOvercategoryVertexEquiv_apply_val, foldedConeVertex, coneSliceVertex, coneSliceVertex,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, doubleConeFold_left, Category.id_comp]

private theorem rawRestrictVertex {K L C : SSet.{u}} {p : K ⟶ C} {r : L ⟶ C}
    (f : L ⟶ K) (hf : f ≫ p = r)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} (hq : simplicialJoinInr _ _ ≫ q = p) :
    (simplicialOvercategoryVertexEquiv r ((simplicialOvercategoryRestrict _ hf).app (op ⦋0⦌)
      (coneSliceVertex q hq))).val = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) ≫ q := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
    simplicialOvercategoryHomEquiv_restrict, ← SSet.yonedaEquiv_symm_zero,
    ← simplicialOvercategoryVertexEquiv_apply_val, coneSliceVertex, Equiv.apply_symm_apply]

private theorem foldedProductFst {C : SSet.{u}} {a b : C _⦋0⦌} (P : EvaluatedProduct a b) :
    (productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) (foldedConeVertex P.cone) =
      overcategoryVertex (evaluatedProductFst P) := by
  rw [productConeToPair, Category.assoc, show (pairSlicesIso a b).hom ≫ pullback.fst _ _ =
      simplicialOvercategoryRestrict (p := pairDiagram a b) coprod.inl (coprod.inl_desc _ _) from
    (pairSlices_isPullback _ _).isoPullback_hom_fst, productConeRestriction,
    NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [foldedConeVertex_restrict P.cone_restrict]
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  refine (rawRestrictVertex (p := pairDiagram a b) (r := pointClass a) (q := P.cone) coprod.inl (coprod.inl_desc _ _) P.cone_restrict).trans ?_
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex, evaluatedProductFst_eq, limitEvaluationEdge]
  exact (Iso.hom_inv_id_assoc joinPointIso _).symm.trans
    (congrArg (joinPointIso.hom ≫ ·) (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem rawProjectionFrom {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (k : Edge a b) (t : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id b)))) :
    homMapEq (simplicialOvercategoryProjection (pointClass b)) (pointProjection_vertex k).symm
      (pointProjection_vertex (Edge.id b)) (t.from (HomotopyCategory.mk (overcategoryVertex k))) =
      homMk k := by
  rw [homMapEq, RelativeHomotopyDeltaComparison.mapHomotopyCategory_projection_from_terminal]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem foldedConeVertex_edge {K C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C} (k : (Δ[0] : SSet.{u}) ⟶ K)
    (he : limitEvaluationEdge k ≫ q = edgeSimplex e) :
    (simplicialOvercategoryRestrict _ he ≫ (edgeSliceIso e).inv).app (op ⦋0⦌) (foldedConeVertex q) =
      overcategoryVertex (Edge.id (overcategoryVertex e)) := by
  have h : (simplicialOvercategoryRestrict _ he).app (op ⦋0⦌) (foldedConeVertex q) =
      (edgeSliceIso e).hom.app (op ⦋0⦌) (overcategoryVertex (Edge.id (overcategoryVertex e))) := by
    rw [edgeSliceIso_hom_id]
    apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [RelativeHomotopyDeltaComparison.edgeConstVertex, coneSliceVertex, Equiv.apply_symm_apply,
      simplicialOvercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp,
      simplicialOvercategoryHomEquiv_restrict, ← SSet.yonedaEquiv_symm_zero,
      ← simplicialOvercategoryVertexEquiv_apply_val, foldedConeVertex, coneSliceVertex,
      Equiv.apply_symm_apply, ← Category.assoc, doubleConeFold_eval, Category.assoc, he]
    dsimp only [constEdgeCone]
    rw [simplicialJoin_map_id, Category.id_comp]
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (edgeSliceIso e).hom_inv_id (op ⦋0⦌)) _

-- Compare a lift of the identity with the folded product cone. The projected arrow
-- between them is the identity, so the remaining leg is the first product projection.
private theorem rawProductFrom {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (P : EvaluatedProduct a b) (x : (simplicialOvercategory P.cone) _⦋0⦌)
    (hx : (productConeToRepresentable P).app (op ⦋0⦌) x =
      overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)))
    (t : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id a))))
    (h : P.apex = (simplicialOvercategoryProjection (pointClass a)).app (op ⦋0⦌)
      ((productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) x)) :
    homMapEq (simplicialOvercategoryProjection (pointClass a)) h (pointProjection_vertex (Edge.id a))
      (t.from (HomotopyCategory.mk ((productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) x))) =
      homMk (evaluatedProductFst P) := by
  let z := foldedConeVertex P.cone
  let r := productConeToRepresentable P
  let s := productConeToPair P ≫ pullback.fst _ _
  let π := simplicialOvercategoryProjection (pointClass (overcategoryVertex P.evaluation))
  let p := simplicialOvercategoryProjection (pointClass a)
  let q := simplicialOvercategoryProjection (pointClass b)
  have hr : r.app (op ⦋0⦌) z = overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)) :=
    foldedConeVertex_edge P.evaluation coprod.inr P.evaluation_eq.symm
  have hw : s ≫ p = r ≫ π ≫ q := by
    rw [← Category.assoc r, productConeToRepresentable_projection, Category.assoc, Category.assoc,
      pullback.condition]
  let m := (rawTerminalLift (productConeToRepresentable_trivialKanFibrations P) hr
    (overcategoryVertex_id_final _)).from (HomotopyCategory.mk x)
  let β := homMapEq s (a₁ := x) rfl (foldedProductFst P) m
  have hβ : homMapEq p h (pointProjection_vertex (evaluatedProductFst P)) β =
      𝟙 (HomotopyCategory.mk P.apex) := by
    have hi : (π ≫ q).app (op ⦋0⦌) (overcategoryVertex (Edge.id (overcategoryVertex P.evaluation))) =
        P.apex := (congrArg (q.app (op ⦋0⦌)) (pointProjection_vertex (Edge.id _))).trans
          (pointProjection_vertex P.evaluation)
    have hm : homMapEq r hx.symm hr m = 𝟙 _ :=
      (RelativeHomotopyDeltaComparison.isTerminal_overcategoryVertex_id _).some.hom_ext _ _
    exact (rawSquare hw rfl (foldedProductFst P) hx.symm hr h
      (pointProjection_vertex (evaluatedProductFst P)) hi.symm hi m).trans
      (by rw [hm, homMapEq_id])
  have ht : t.from (HomotopyCategory.mk (s.app (op ⦋0⦌) x)) =
      β ≫ t.from (HomotopyCategory.mk (overcategoryVertex (evaluatedProductFst P))) := t.hom_ext _ _
  rw [ht, ← homMapEq_comp_hom p h (pointProjection_vertex (evaluatedProductFst P))
    (pointProjection_vertex (Edge.id a)), hβ, Category.id_comp]
  exact rawProjectionFrom _ _

-- Keep the equations for chosen sections separate from their implementations.
private theorem rawSectionLeft {S : SSet.{u}} {A B : Over S} (f : A ⟶ B)
    (h : trivialKanFibrations f.left) :
    (overSection f h).val.left ≫ f.left = 𝟙 B.left :=
  congrArg Over.Hom.left (overSection f h).property

private abbrev rawFst {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    hemisphereSource e 0 ⟶ simplicialOvercategory (SSet.const b : Sphere.{u} 0 ⟶ D) :=
  pullback.fst (simplicialOvercategoryRestrict (lowerSphere 0) (SSet.comp_const _ b)) (cylinderTop e (Lower 0))

private theorem rawSectionApp {S : SSet.{u}} {A B : Over S} (f : A ⟶ B)
    (h : trivialKanFibrations f.left) (v : B.left _⦋0⦌) :
    f.left.app (op ⦋0⦌) ((overSection f h).val.left.app (op ⦋0⦌) v) = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rawSectionLeft f h) (op ⦋0⦌)) v

private theorem rawHemiProjection {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    (sourceOver e 0).hom ≫ simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) =
      rawFst e ≫ coneEvaluation b (sphereLast 0) := by
  change (hemisphereSourceEvaluation e 0 ≫ (nativeBaseIso e).inv) ≫ _ = _
  rw [Category.assoc, ← nativeBaseIso_projection e, ← Category.assoc (nativeBaseIso e).inv,
    (nativeBaseIso e).inv_hom_id, Category.id_comp, ← hemisphereSourceComparison_projection e 0,
    Category.assoc, ← pullback.condition]
  dsimp only [hemisphereSourceComparison]
  rw [pullback.lift_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem rawRestrictions {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :
    let eSrc := RelativeHomotopyDeltaComparison.hemiSrcOverIso e 0
    let R_sp := simplicialOvercategoryRestrict (pullToHemiSrc 0)
      (edgeDiagram_precomp e _ (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _))
    let resInl := simplicialOvercategoryRestrict (pullPointInl (boundaryLastVertex.{u + 1} 1))
      (pullPointInl_comp_edgeDiagram e (boundaryLastVertex 1))
    let resInr := simplicialOvercategoryRestrict
      (arrowShapeInr (SSet.const (boundaryLastVertex.{u + 1} 1) : (Δ[0] : SSet.{u + 1}) ⟶ Sphere 0))
      (pullPointInr_comp_edgeDiagram e (boundaryLastVertex 1))
    R_sp ≫ resInl = eSrc.hom ≫ hemisphereSourceEvaluation e 0 ∧
    R_sp ≫ resInr = eSrc.hom ≫ rawFst e := by
  intro eSrc R_sp resInl resInr
  have hInlSp : pullPointInl (boundaryLastVertex.{u + 1} 1) ≫ pullToHemiSrc 0 =
      lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        (lowerPoint.{u + 1} 0 ▷ (Δ[1] : SSet.{u + 1})) ≫ arrowShapeInl (lowerSphere.{u + 1} 0) := by
    dsimp only [pullPointInl, pullToHemiSrc, arrowShapeMap, ptProdIso]
    rw [Category.assoc, pushout.inl_desc]
  have hResInl : R_sp ≫ resInl = eSrc.hom ≫ hemisphereSourceEvaluation e 0 := by
    dsimp only [R_sp, resInl, eSrc, RelativeHomotopyDeltaComparison.hemiSrcOverIso,
      RelativeHomotopyDeltaComparison.arrowShapeOverIso, hemisphereSourceEvaluation,
      cylinderEvaluation, cylinderRestrict]
    rw [(RelativeHomotopyDeltaComparison.arrowShapeOver_isPullback e (lowerSphere 0)).isoPullback_hom_snd_assoc]
    rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq,
      simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr hInlSp _ _
  have hInrSp : arrowShapeInr (SSet.const (boundaryLastVertex.{u + 1} 1) :
        (Δ[0] : SSet.{u + 1}) ⟶ Sphere 0) ≫ pullToHemiSrc 0 =
      arrowShapeInr (lowerSphere.{u + 1} 0) := by
    dsimp only [pullToHemiSrc, arrowShapeMap]
    rw [pushout.inr_desc, Category.id_comp]
  have hResInr : R_sp ≫ resInr = eSrc.hom ≫ pullback.fst _ _ := by
    dsimp only [R_sp, resInr, eSrc, RelativeHomotopyDeltaComparison.hemiSrcOverIso,
      RelativeHomotopyDeltaComparison.arrowShapeOverIso]
    rw [(RelativeHomotopyDeltaComparison.arrowShapeOver_isPullback e (lowerSphere 0)).isoPullback_hom_fst]
    rw [simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr hInrSp _ _
  exact ⟨hResInl, hResInr⟩

set_option backward.isDefEq.respectTransparency false in
private theorem rawTerminalSquare {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ D} {q : C ⟶ D} (w : f ≫ p = g ≫ q)
    {x y : A _⦋0⦌} {a b : B _⦋0⦌} {c d : C _⦋0⦌} {i j k : D _⦋0⦌}
    (ha : a = f.app (op ⦋0⦌) x) (hb : f.app (op ⦋0⦌) y = b)
    (hc : g.app (op ⦋0⦌) x = c) (hd : g.app (op ⦋0⦌) y = d)
    (hi : i = p.app (op ⦋0⦌) a) (hj : p.app (op ⦋0⦌) b = j)
    (hk : q.app (op ⦋0⦌) d = k) (hkj : k = j)
    (t : IsTerminal (HomotopyCategory.mk b)) (t' : IsTerminal (HomotopyCategory.mk d))
    (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ hi' : i = q.app (op ⦋0⦌) c,
      homMapEq p hi hj (t.from (HomotopyCategory.mk a)) =
      homMapEq q hi' hk (t'.from (HomotopyCategory.mk c)) ≫ eqToHom (congrArg HomotopyCategory.mk hkj) := by
  have hi' : i = q.app (op ⦋0⦌) c := (hi.trans (congrArg (p.app (op ⦋0⦌)) ha)).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x).trans (congrArg (q.app (op ⦋0⦌)) hc))
  refine ⟨hi', ?_⟩
  have h₁ : t.from (HomotopyCategory.mk a) = homMapEq f ha hb m := t.hom_ext _ _
  have h₂ : homMapEq g hc.symm hd m = t'.from (HomotopyCategory.mk c) := t'.hom_ext _ _
  rw [h₁, rawSquare w ha hb hc.symm hd hi hj hi' (hk.trans hkj), h₂]
  simp only [homMapEq, Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem rawSphereFrom {D : SSet.{u}} [D.Quasicategory] {b : D _⦋0⦌}
    (τ : SphereTruncation b 1) (z : (simplicialOvercategory τ.cone) _⦋0⦌)
    (v : (simplicialOvercategory (SSet.const b : Sphere.{u} 0 ⟶ D)) _⦋0⦌)
    (w : (pointRepresentable (overcategoryVertex τ.evaluation)).left _⦋0⦌)
    (hv : v = (sphereConeRestriction τ).app (op ⦋0⦌) z)
    (hw : (sphereConeToRepresentable τ).app (op ⦋0⦌) z = w)
    (t : IsTerminal (HomotopyCategory.mk (coneSliceVertex τ.cone τ.cone_restrict)))
    (t' : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id (overcategoryVertex τ.evaluation)))))
    (i : (RelativeHomotopyBoundary.pointSlice D b) _⦋0⦌)
    (hi : i = (coneEvaluation b (sphereLast 0)).app (op ⦋0⦌) v) :
    ∃ hi' : i = (simplicialOvercategoryProjection (pointClass (overcategoryVertex τ.evaluation))).app
        (op ⦋0⦌) w,
      homMapEq (coneEvaluation b (sphereLast 0)) hi
        (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex 1))
        (t.from (HomotopyCategory.mk v)) =
      homMapEq (simplicialOvercategoryProjection (pointClass (overcategoryVertex τ.evaluation)))
        hi' (pointProjection_vertex (Edge.id _)) (t'.from (HomotopyCategory.mk w)) ≫
      eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)) := by
  let y := foldedConeVertex τ.cone
  have hy : (sphereConeRestriction τ).app (op ⦋0⦌) y = coneSliceVertex τ.cone τ.cone_restrict :=
    foldedConeVertex_restrict τ.cone_restrict
  have hy' : (sphereConeToRepresentable τ).app (op ⦋0⦌) y =
      overcategoryVertex (Edge.id (overcategoryVertex τ.evaluation)) :=
    foldedConeVertex_edge τ.evaluation (sphereLast 0) τ.evaluation_eq.symm
  exact rawTerminalSquare (sphereConeToRepresentable_projection τ).symm hv hy hw hy' hi
    (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex 1))
    (pointProjection_vertex (Edge.id _)) (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    t t' ((rawTerminalLift (sphereConeToRepresentable_trivialKanFibrations τ) hy'
      (overcategoryVertex_id_final _)).from (HomotopyCategory.mk z))

private theorem rawTerminalNaturality {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ D} {q : C ⟶ D} (w : f ≫ p = g ≫ q)
    {x y : A _⦋0⦌} {a b : B _⦋0⦌} {c d z : C _⦋0⦌} {i j k : D _⦋0⦌}
    (ha : a = f.app (op ⦋0⦌) x) (hb : f.app (op ⦋0⦌) y = b)
    (hc : c = g.app (op ⦋0⦌) x) (hd : g.app (op ⦋0⦌) y = d)
    (hi : i = p.app (op ⦋0⦌) a) (hj : p.app (op ⦋0⦌) b = j)
    (hi' : i = q.app (op ⦋0⦌) c) (hj' : q.app (op ⦋0⦌) d = j)
    (hk : q.app (op ⦋0⦌) z = k) (t : IsTerminal (HomotopyCategory.mk z))
    (m : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    homMapEq p hi hj (homMapEq f ha hb m) ≫
        homMapEq q hj'.symm hk (t.from (HomotopyCategory.mk d)) =
      homMapEq q hi' hk (t.from (HomotopyCategory.mk c)) := by
  rw [rawSquare w ha hb hc hd hi hj hi' hj', homMapEq_comp_hom]
  exact congrArg (homMapEq q hi' hk) (t.hom_ext _ _)

private theorem rawSectionComp {S X Y Z : SSet.{u}} {A B : Over S} (f : A ⟶ B)
    (h : trivialKanFibrations f.left) (r : X ⟶ Y) (s : Y ⟶ Z) (v : Z ⟶ B.left) :
    (r ≫ s ≫ v ≫ (overSection f h).val.left) ≫ f.left = r ≫ s ≫ v := by
  rw [Category.assoc, Category.assoc, Category.assoc, rawSectionLeft, Category.comp_id]

private theorem rawSectionFst {A B C D E F : SSet.{u}}
    {s : A ⟶ B} {t : B ⟶ C} {r : A ⟶ D} {p : D ⟶ E} {v : E ⟶ C} {l : B ⟶ F}
    {k : C ⟶ F} {m : E ⟶ F} (hs : s ≫ t = r ≫ p ≫ v) (hl : l = t ≫ k)
    (hm : v ≫ k = m) : s ≫ l = r ≫ p ≫ m := by
  rw [hl, ← Category.assoc, hs, Category.assoc, Category.assoc, hm]

private theorem rawPairFst {S X Y Z : SSet.{u}} (p : X ⟶ S) (v : Y ⟶ S) (ev : Z ⟶ S)
    {A : Over S} (m : A ⟶ Over.mk ev) (k : pullback ev p ⟶ pullback ev v)
    (hk : k ≫ pullback.fst _ _ = pullback.fst _ _) :
    (((Over.pullback p).map m).left ≫ k) ≫ pullback.fst ev v =
      pullback.fst A.hom p ≫ m.left := by
  rw [Category.assoc, hk]
  exact pullback.lift_fst _ _ _

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawSourceLifts {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (τ : SphereTruncation b 1) (P : BoundarySourceProduct e τ) :
    let idP := overcategoryVertex (Edge.id (overcategoryVertex P.evaluation))
    let sComp := (sourceRepresentableComparisonData e 0 τ P).val
    let v₀ := sComp.left.app (op ⦋0⦌) idP
    ∃ (x : (simplicialOvercategory P.cone) _⦋0⦌) (z : (simplicialOvercategory τ.cone) _⦋0⦌),
      (productConeToRepresentable P).app (op ⦋0⦌) x = idP ∧
      (sphereConeToRepresentable τ).app (op ⦋0⦌) z =
        (productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) x ∧
      (rawFst e).app (op ⦋0⦌) v₀ = (sphereConeRestriction τ).app (op ⦋0⦌) z := by
  intro idP sComp v₀
  let ev := coneEvaluation b (sphereLast 0)
  let v := edgeTargetSlice e
  let Q := Over.mk (productConeToPair P ≫ pullback.snd _ _)
  let rP : Q ⟶ pointRepresentable (overcategoryVertex P.evaluation) :=
    Over.homMk _ (productConeToRepresentable_projection P)
  let rSec := (overSection rP (productConeToRepresentable_trivialKanFibrations P)).val
  let O := Over.mk (sphereConeRestriction τ ≫ ev)
  let rτ : O ⟶ pointRepresentable (overcategoryVertex τ.evaluation) :=
    Over.homMk (sphereConeToRepresentable τ) (sphereConeToRepresentable_projection τ)
  let rτSec := (overSection rτ (sphereConeToRepresentable_trivialKanFibrations τ)).val
  let x₀ : (simplicialOvercategory P.cone) _⦋0⦌ := rSec.left.app (op ⦋0⦌) idP
  let w₀ : (pointRepresentable (overcategoryVertex τ.evaluation)).left _⦋0⦌ :=
    (productConeToPair P ≫ pullback.fst _ _).app (op ⦋0⦌) x₀
  let z₀ : (simplicialOvercategory τ.cone) _⦋0⦌ := rτSec.left.app (op ⦋0⦌) w₀
  refine ⟨x₀, z₀, ?_, ?_, ?_⟩
  · exact rawSectionApp rP (productConeToRepresentable_trivialKanFibrations P) idP
  · exact rawSectionApp rτ (sphereConeToRepresentable_trivialKanFibrations τ) w₀
  let t : sourceOver e 0 ⟶ Over.mk (pullback.snd ev v ≫ (nativeBaseIso e).inv) :=
    Over.homMk (hemisphereSourceComparison e 0) (by
      change _ ≫ (pullback.snd ev v ≫ (nativeBaseIso e).inv) =
        hemisphereSourceEvaluation e 0 ≫ (nativeBaseIso e).inv
      rw [← Category.assoc, hemisphereSourceComparison_projection])
  have hT : sComp.left ≫ hemisphereSourceComparison e 0 =
      rSec.left ≫ productConeToPair P ≫ (sourcePairComparisonData e 0 τ).val.left := by
    exact rawSectionComp t (hemisphereSourceComparison_trivialKanFibrations e 0) rSec.left
      (productConeToPair P) (sourcePairComparisonData e 0 τ).val.left
  have hCompFst : sComp.left ≫ rawFst e =
      rSec.left ≫ productConeToPair P ≫ pullback.fst _ _ ≫ rτSec.left ≫ sphereConeRestriction τ := by
    have h1 : pullback.fst (simplicialOvercategoryRestrict (lowerSphere 0) (SSet.comp_const _ b))
          (cylinderTop e (Lower 0)) =
        hemisphereSourceComparison e 0 ≫ pullback.fst ev v := by
      dsimp only [hemisphereSourceComparison]; rw [pullback.lift_fst]
    refine rawSectionFst hT h1 ?_
    let s : O ⟶ Over.mk ev := Over.homMk (sphereConeRestriction τ) rfl
    let p := simplicialOvercategoryProjection (pointClass (overcategoryVertex e))
    let k : pullback ev p ⟶ pullback ev v :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (nativeBaseIso e).hom) (by
        rw [Category.assoc, nativeBaseIso_projection, pullback.condition])
    exact rawPairFst p v ev (rτSec ≫ s) k (pullback.lift_fst _ _ _)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hCompFst (op ⦋0⦌)) idP

private theorem rawSourceEvaluation {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (τ : SphereTruncation b 1) (P : BoundarySourceProduct e τ)
    (t : IsTerminal (HomotopyCategory.mk (coneSliceVertex τ.cone τ.cone_restrict))) :
    let idP := overcategoryVertex (Edge.id (overcategoryVertex P.evaluation))
    let v₀ := (sourceRepresentableComparisonData e 0 τ P).val.left.app (op ⦋0⦌) idP
    let Q := evaluatedProductToCotensorSliceProdCone τ P
    ∀ (h : P.apex = (coneEvaluation b (sphereLast 0)).app (op ⦋0⦌) ((rawFst e).app (op ⦋0⦌) v₀))
      (ha : P.apex = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q.cone)),
      homMapEq (coneEvaluation b (sphereLast 0)) h
        (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex 1))
        (t.from (HomotopyCategory.mk ((rawFst e).app (op ⦋0⦌) v₀))) =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk Q.ev₂ := by
  intro idP v₀ Q h ha
  obtain ⟨x, z, hx, hw, hv⟩ := rawSourceLifts e τ P
  let t' := (RelativeHomotopyDeltaComparison.isTerminal_overcategoryVertex_id
    (overcategoryVertex τ.evaluation)).some
  obtain ⟨hi, he⟩ := rawSphereFrom τ z _ _ hv hw t t' P.apex h
  refine he.trans ?_
  rw [rawProductFrom P x hx t' hi]
  have hh := RelativeHomotopyDeltaComparison.homMk_eq_of_edge_eq' ha
    (overcategoryVertex_sphereTruncation_eq_cotensorEvaluation τ)
    (evaluatedProductFst P) Q.ev₂ (evaluatedProductToCotensorSliceProdCone_ev₂_edge τ P).symm
  rw [hh, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

-- The two restrictions of the pull shape are compatible with hemisphere evaluation.
private abbrev rawPullLeft {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :=
  simplicialOvercategoryRestrict (pullPointInl (boundaryLastVertex.{u + 1} 1))
    (pullPointInl_comp_edgeDiagram e (boundaryLastVertex 1)) ≫ (nativeBaseIso e).inv

private abbrev rawPullRight {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :=
  simplicialOvercategoryRestrict
    (arrowShapeInr (SSet.const (boundaryLastVertex.{u + 1} 1) : (Δ[0] : SSet.{u + 1}) ⟶ Sphere 0))
    (pullPointInr_comp_edgeDiagram e (boundaryLastVertex 1))

private abbrev rawPullRestrict {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :=
  simplicialOvercategoryRestrict (pullToHemiSrc 0)
    (edgeDiagram_precomp e _ (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem rawPullProjection {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) :
    rawPullLeft e ≫ simplicialOvercategoryProjection (pointClass (overcategoryVertex e)) =
      rawPullRight e ≫ coneEvaluation b (sphereLast 0) := by
  rw [rawPullLeft, Category.assoc, ← nativeBaseIso_projection e, ← Category.assoc (nativeBaseIso e).inv,
    (nativeBaseIso e).inv_hom_id, Category.id_comp]
  dsimp only [rawPullRight, edgeTargetSlice, coneEvaluation]
  rw [simplicialOvercategoryRestrict_comp_eq, simplicialOvercategoryRestrict_comp_eq]
  exact simplicialOvercategoryRestrict_congr (δ_zero_comp_pullPointInl (boundaryLastVertex 1)) _ _

private abbrev rawHemiVertex {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :=
  (RelativeHomotopyDeltaComparison.hemiSrcOverIso e 0).hom.app (op ⦋0⦌)
    (coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq)

private theorem rawLeftVertex {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :
    (sourceOver e 0).hom.app (op ⦋0⦌) (rawHemiVertex e B) =
      (rawPullLeft e).app (op ⦋0⦌) ((rawPullRestrict e).app (op ⦋0⦌)
        (coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq)) := by
  exact congrArg ((nativeBaseIso e).inv.app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (rawRestrictions e).1.symm (op ⦋0⦌))
      (coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq))

section RawComparison
variable {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
  (e : Edge a b) (B : ArrowConeBundle e) (τ : SphereTruncation b 1) (P : BoundarySourceProduct e τ)

private abbrev rawPullTarget :=
  overVertexEdgeStruct (overcategoryVertex e) (pullShapeSliceVert e (boundaryLastVertex 1) (B.pull 1))

private abbrev rawPullMap :=
  (isTerminal_coneSliceVertex (B.pull 1).base_eq (B.pull 1).isLimit).some.from
    (HomotopyCategory.mk ((rawPullRestrict e).app (op ⦋0⦌)
      (coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq)))

private def rawSliceMap :
    HomotopyCategory.mk ((sourceOver e 0).hom.app (op ⦋0⦌) (rawHemiVertex e B)) ⟶
      HomotopyCategory.mk (overcategoryVertex (rawPullTarget e B)) :=
  homMapEq (rawPullLeft e) (rawLeftVertex e B)
    (overcategoryVertex_overVertexEdgeStruct _ _).symm (rawPullMap e B)

private abbrev rawEvalAt (v : (sourceOver e 0).left _⦋0⦌) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (rawHemiProjection e) (op ⦋0⦌)) v

private abbrev rawSphereTerminal :=
  ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_coneSliceVertex τ.isLimit τ.cone_restrict)).isTerminal_homotopyCategory.some

private theorem rawPullEvaluation :
    homMapEq (simplicialOvercategoryProjection (pointClass (overcategoryVertex e))) rfl
      (pointProjection_vertex (rawPullTarget e B)) (rawSliceMap e B) ≫
      pullShapeEvalToCotensor e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit (B.pull 1) =
    homMapEq (coneEvaluation b (sphereLast 0)) (rawEvalAt e (rawHemiVertex e B))
      (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex 1))
      ((rawSphereTerminal τ).from (HomotopyCategory.mk ((rawFst e).app (op ⦋0⦌) (rawHemiVertex e B)))) := by
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (rawRestrictions e).2 (op ⦋0⦌))
    (coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq)
  exact rawTerminalNaturality (rawPullProjection e) (rawLeftVertex e B)
    (overcategoryVertex_overVertexEdgeStruct _ _).symm hr.symm rfl rfl
    (pointProjection_vertex (rawPullTarget e B)) (rawEvalAt e (rawHemiVertex e B))
    (projection_pullShapeSliceVert e (boundaryLastVertex 1) (B.pull 1)).symm
    (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex 1))
    (rawSphereTerminal τ) (rawPullMap e B)

private abbrev rawStart :=
  (sourceRepresentableComparisonData e 0 τ P).val.left.app (op ⦋0⦌)
    (overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)))

private theorem rawStartVertex :
    overcategoryVertex P.evaluation = (sourceOver e 0).hom.app (op ⦋0⦌) (rawStart e τ P) :=
  (pointProjection_vertex (Edge.id _)).symm.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sourceRepresentableComparisonData e 0 τ P).val.w (op ⦋0⦌))
        (overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)))).symm

private theorem rawApex :
    P.apex = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (evaluatedProductToCotensorSliceProdCone τ P).cone) :=
  (pointProjection_vertex P.evaluation).symm.trans
    ((congrArg ((simplicialOvercategoryProjection (pointClass (overcategoryVertex e))).app (op ⦋0⦌))
      (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm).trans
      (pointProjection_vertex _))

private theorem rawMapCast {X Y : SSet.{u}} (F : X ⟶ Y)
    {x y : X _⦋0⦌} {a b : Y _⦋0⦌} (h : x = y)
    (ha : a = F.app (op ⦋0⦌) x) (hb : F.app (op ⦋0⦌) y = b) (hab : a = b) :
    homMapEq F ha hb (eqToHom (congrArg HomotopyCategory.mk h)) =
      eqToHom (congrArg HomotopyCategory.mk hab) := by
  subst h ha hb
  exact homMapEq_id F rfl

set_option backward.isDefEq.respectTransparency false in
private theorem rawSliceUnique {C : SSet.{u}} [C.Quasicategory] {x y z a b c : C _⦋0⦌}
    {f : Edge x y} {g : Edge z y} {k : Edge a y} {l : Edge a b}
    {v : (RelativeHomotopyBoundary.pointSlice C y) _⦋0⦌}
    (s : HomotopyCategory.mk (overcategoryVertex f) ⟶ HomotopyCategory.mk v)
    (m : HomotopyCategory.mk v ⟶ HomotopyCategory.mk (overcategoryVertex g))
    (r : HomotopyCategory.mk (overcategoryVertex g) ⟶ HomotopyCategory.mk (overcategoryVertex k))
    (h : overcategoryVertex f = overcategoryVertex k) (ha : x = a)
    (u : HomotopyCategory.mk z ⟶ HomotopyCategory.mk b)
    (w : HomotopyCategory.mk c ⟶ HomotopyCategory.mk b)
    (hv : (simplicialOvercategoryProjection (pointClass y)).app (op ⦋0⦌) v = c)
    (hr : sliceSourceHom r ≫ homMk l = u)
    (hm : homMapEq (simplicialOvercategoryProjection (pointClass y)) hv.symm
      (pointProjection_vertex g) m ≫ u = w)
    (hs : homMapEq (simplicialOvercategoryProjection (pointClass y)) (pointProjection_vertex f).symm
      hv s ≫ w = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk l) :
    sliceSourceHom (s ≫ m ≫ r) ≫ homMk l =
      sliceSourceHom (eqToHom (congrArg HomotopyCategory.mk h)) ≫ homMk l := by
  have hc : sliceSourceHom (eqToHom (congrArg HomotopyCategory.mk h)) =
      eqToHom (congrArg HomotopyCategory.mk ha) :=
    by
      rw [sliceSourceHom_eq_homMapEq]
      exact rawMapCast (simplicialOvercategoryProjection (pointClass y)) h (pointProjection_vertex f).symm (pointProjection_vertex k) ha
  rw [← Category.assoc, sliceSourceHom_comp, Category.assoc, hr, hc,
    sliceSourceHom_eq_homMapEq, ← homMapEq_comp_hom (simplicialOvercategoryProjection (pointClass y))
      (pointProjection_vertex f).symm hv (pointProjection_vertex g) s m, Category.assoc, hm, hs]

-- The second leg determines the map to the slice product. Projecting its equality
-- to the source slice will identify the exact comparison used by the group law.
private abbrev rawChart :=
  (exists_pullShapeToSliceProdIso e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit
    (evaluatedProductToCotensorSliceProdCone τ P) (B.pull 1)).choose

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawSliceComparison
    (α : HomotopyCategory.mk (rawStart e τ P) ⟶ HomotopyCategory.mk (rawHemiVertex e B)) :
    homMapEq (sourceOver e 0).hom (rawStartVertex e τ P) rfl α ≫ rawSliceMap e B ≫
        (rawChart e B τ P).hom =
      eqToHom (congrArg HomotopyCategory.mk
        (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm) := by
  let Q := evaluatedProductToCotensorSliceProdCone τ P
  let π := simplicialOvercategoryProjection (pointClass (overcategoryVertex e))
  let s := homMapEq (sourceOver e 0).hom (rawStartVertex e τ P) rfl α
  have he : sliceSourceHom (rawChart e B τ P).hom ≫ homMk Q.ev₂ =
      pullShapeEvalToCotensor e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit (B.pull 1) :=
    (exists_pullShapeToSliceProdIso e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit Q (B.pull 1)).choose_spec
  have hi := (pointProjection_vertex P.evaluation).symm.trans
    ((congrArg (π.app (op ⦋0⦌)) (rawStartVertex e τ P)).trans (rawEvalAt e (rawStart e τ P)))
  have hb := rawTerminalNaturality (rawHemiProjection e) (rawStartVertex e τ P) rfl rfl rfl
    (pointProjection_vertex P.evaluation).symm rfl hi (rawEvalAt e (rawHemiVertex e B)).symm
    (restrict_eq_cotensorEvaluation τ.cone_restrict (boundaryLastVertex 1)) (rawSphereTerminal τ) α
  apply Q.isLimit.eq_of_sliceSourceHom_comp_eq Q.base_eq Q.hev₁ Q.hev₂
  exact rawSliceUnique s (rawSliceMap e B) (rawChart e B τ P).hom
    (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm
    (rawApex e τ P) _ _ rfl he (rawPullEvaluation e B τ)
    (hb.trans (rawSourceEvaluation e τ P (rawSphereTerminal τ) hi (rawApex e τ P)))

omit [D.Quasicategory] in
private theorem rawTargetVertex :
    (iterSliceToSource e).app (op ⦋0⦌) (overcategoryVertex (rawPullTarget e B)) = B.pullVertex 1 := by
  rw [rawPullTarget, overcategoryVertex_overVertexEdgeStruct]
  exact iterSliceToSource_pullShapeSliceVert e (boundaryLastVertex 1) (B.pull 1)

set_option backward.isDefEq.respectTransparency false in
private theorem rawMapRestriction
    (h : (iterSliceToSource e).app (op ⦋0⦌)
      ((sourceOver e 0).hom.app (op ⦋0⦌) (rawHemiVertex e B)) = B.hemiSrcVertex 0) :
    homMapEq (iterSliceToSource e) h.symm (rawTargetVertex e B) (rawSliceMap e B) =
      (B.hemiSrcToPullIso 0).hom := by
  have hComp : rawPullLeft e ≫ iterSliceToSource e =
      simplicialOvercategoryRestrict (SSet.const (pullBase 1))
        (const_edgeDiagram_eq e (pullBase 1) (pullBase_proj 1)) := by
    dsimp only [iterSliceToSource, RelativeHomotopySequence.edgeSourceSlice, rawPullLeft]
    rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, (nativeBaseIso e).inv_hom_id,
      Category.id_comp, simplicialOvercategoryRestrict_comp_eq]
    exact simplicialOvercategoryRestrict_congr (δ_one_comp_pullPointInl (boundaryLastVertex 1)) _ _
  have hBase := (edgeConeEval_restrict e (pullToHemiSrc 0)
    (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq (pullBase 1) (pullBase_proj 1)
    (hemiSrcBase 0) (hemiSrcBase_proj 0) (pullToHemiSrc_base 0)).symm
  exact (homMapEq_comp (rawPullLeft e) (iterSliceToSource e)
    (rawLeftVertex e B) (overcategoryVertex_overVertexEdgeStruct _ _).symm h.symm
    (rawTargetVertex e B) (rawPullMap e B)).trans
    ((homMapEq_congr hComp _ _ hBase rfl (rawPullMap e B)).trans
      (homMapEq_eq_edgeConeResMap e (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq
        (B.pull 1).cone (B.pull 1).base_eq (B.pull 1).isLimit (pullToHemiSrc 0)
        (by unfold pullToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase 0) (hemiSrcBase_proj 0) (pullBase 1) (pullBase_proj 1)
        (pullToHemiSrc_base 0) hBase (rawPullMap e B)))

set_option backward.isDefEq.respectTransparency false in
private theorem rawChartComparison
    (α : HomotopyCategory.mk (rawStart e τ P) ⟶ HomotopyCategory.mk (rawHemiVertex e B))
    (h : (RelativeHomotopyDeltaComparison.boundarySliceToSource e).app (op ⦋0⦌)
      ((sourceOver e 0).hom.app (op ⦋0⦌) (rawHemiVertex e B)) = B.hemiSrcVertex 0) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let s := homMapEq (sourceOver e 0).hom (rawStartVertex e τ P) rfl α
    let Q := evaluatedProductToCotensorSliceProdCone τ P
    homMapEq proj rfl h s ≫ (B.hemiSrcToPullIso 0).hom =
      eqToHom (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≫
      (pullShapeIsoSliceProd e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit Q (B.pull 1)).inv := by
  intro proj s Q
  let F := iterSliceToSource e
  have h' := (boundarySliceToSource_eq_iterSliceToSource_app e _).symm.trans h
  have hi := boundarySliceToSource_eq_iterSliceToSource_app e (overcategoryVertex P.evaluation)
  have hs : homMapEq proj rfl h s = homMapEq F hi h' s :=
    homMapEq_congr (boundarySliceToSource_eq_iterSliceToSource e) rfl h hi h' s
  have hc : homMapEq F (rawTargetVertex e B).symm rfl (rawChart e B τ P).hom =
      (pullShapeIsoSliceProd e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit Q (B.pull 1)).hom := rfl
  apply (Iso.eq_comp_inv _).2
  rw [hs, ← rawMapRestriction e B h', ← hc, Category.assoc, homMapEq_comp_hom,
    homMapEq_comp_hom, rawSliceComparison]
  exact rawMapCast F (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm
    hi rfl ((congrArg (proj.app (op ⦋0⦌))
      (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm).trans
      (boundarySliceToSource_eq_iterSliceToSource_app e _))

end RawComparison

-- The middle arrow of the represented native boundary is hemisphere restriction.
private abbrev rawRestriction {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) :
    sourceOver e 0 ⟶ targetOver e 0 := Over.homMk (hemisphereRestriction e 0) (by
  change _ ≫ (hemisphereTargetEvaluation e 0 ≫ (nativeBaseIso e).inv) =
    hemisphereSourceEvaluation e 0 ≫ (nativeBaseIso e).inv
  rw [← Category.assoc, hemisphereRestriction_evaluation])

private abbrev rawTargetHemiVertex {D : SSet.{u}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :=
  (RelativeHomotopyDeltaComparison.hemiTgtOverIso e 0).hom.app (op ⦋0⦌)
    (coneSliceVertex (B.hemiTgt 0).cone (B.hemiTgt 0).base_eq)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawMiddle {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e)
    (t₂ : IsTerminal (HomotopyCategory.mk (rawTargetHemiVertex e B))) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let v₁ : (sourceOver e 0).left _⦋0⦌ := rawHemiVertex e B
    let v₂ : (targetOver e 0).left _⦋0⦌ := rawTargetHemiVertex e B
    let r := rawRestriction e
    ∀ (hw : (sourceOver e 0).hom.app (op ⦋0⦌) v₁ =
        (targetOver e 0).hom.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) v₁))
      (hSrcVertex : proj.app (op ⦋0⦌) ((sourceOver e 0).hom.app (op ⦋0⦌) v₁) = B.hemiSrcVertex 0)
      (hTgtVertex : proj.app (op ⦋0⦌) ((targetOver e 0).hom.app (op ⦋0⦌) v₂) = B.hemiTgtVertex 0),
      homMapEq proj hSrcVertex.symm hTgtVertex
        (homMapEq (targetOver e 0).hom
          hw rfl
          (t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁)))) =
      (B.hemiSrc 0).res (B.hemiTgt 0) (hemiTgtToHemiSrc 0)
        (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase 0) (hemiSrcBase_proj 0) (hemiTgtBase 0) (hemiTgtBase_proj 0)
        (hemiTgtToHemiSrc_base 0) := by
  intro proj v₁ v₂ r hw hSrcVertex hTgtVertex
  let eTgt := RelativeHomotopyDeltaComparison.hemiTgtOverIso e 0
  let cSrc := coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq
  let cTgt := coneSliceVertex (B.hemiTgt 0).cone (B.hemiTgt 0).base_eq
  have hTgtEval : eTgt.hom ≫ (targetOver e 0).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiTgtBase 0))
        (const_edgeDiagram_eq e (hemiTgtBase 0) (hemiTgtBase_proj 0)) := by
    have hBase : (targetOver e 0).hom ≫ proj =
        hemisphereTargetEvaluation e 0 ≫ RelativeHomotopyBoundary.edgeSourceSlice e := by
      change (hemisphereTargetEvaluation e 0 ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact RelativeHomotopyDeltaComparison.hemiTgtOverIso_comp_targetEval e 0
  let R_hemi := simplicialOvercategoryRestrict (hemiTgtToHemiSrc 0)
    (edgeDiagram_precomp e _ (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _))
  let tC := (isTerminal_coneSliceVertex (B.hemiTgt 0).base_eq (B.hemiTgt 0).isLimit).some
  have hObjR : r.left.app (op ⦋0⦌) v₁ = eTgt.hom.app (op ⦋0⦌) (R_hemi.app (op ⦋0⦌) cSrc) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (RelativeHomotopyDeltaComparison.hemiSrcOverIso_comp_hemisphereRestriction e 0) (op ⦋0⦌)) cSrc
  let m := tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))
  have hm : t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁)) =
      homMapEq eTgt.hom hObjR rfl m := t₂.hom_ext _ _
  have hBase := (edgeConeEval_restrict e (hemiTgtToHemiSrc 0)
    (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq
    (hemiTgtBase 0) (hemiTgtBase_proj 0) (hemiSrcBase 0) (hemiSrcBase_proj 0)
    (hemiTgtToHemiSrc_base 0)).symm
  rw [hm]
  rw [homMapEq_comp, homMapEq_comp, homMapEq_congr hTgtEval _ _ hBase rfl]
  exact homMapEq_eq_edgeConeResMap e (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq
    (B.hemiTgt 0).cone (B.hemiTgt 0).base_eq (B.hemiTgt 0).isLimit (hemiTgtToHemiSrc 0)
    (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
    (hemiSrcBase 0) (hemiSrcBase_proj 0) (hemiTgtBase 0) (hemiTgtBase_proj 0)
    (hemiTgtToHemiSrc_base 0) hBase m

set_option backward.isDefEq.respectTransparency false in
private theorem rawFactor {S T : SSet.{u}} [S.Quasicategory]
    {u v : S _⦋0⦌} {X Y : Over S} [X.left.Quasicategory] [Y.left.Quasicategory]
    (l : pointRepresentable u ⟶ X) (r : X ⟶ Y) (k : Y ⟶ pointRepresentable v)
    {x : X.left _⦋0⦌} {y : Y.left _⦋0⦌}
    (tx : IsTerminal (HomotopyCategory.mk x))
    (tl : IsTerminal (HomotopyCategory.mk (l.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u)))))
    (ty : IsTerminal (HomotopyCategory.mk y))
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v))))
    (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
    (F : S ⟶ T) {a b : T _⦋0⦌}
    (hx : F.app (op ⦋0⦌) (X.hom.app (op ⦋0⦌) x) = a)
    (hy : F.app (op ⦋0⦌) (Y.hom.app (op ⦋0⦌) y) = b)
    (hl : u = X.hom.app (op ⦋0⦌) (l.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u))))
    (hr : X.hom.app (op ⦋0⦌) x = Y.hom.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) x))
    (hk : Y.hom.app (op ⦋0⦌) y = (pointRepresentable v).hom.app (op ⦋0⦌) (k.left.app (op ⦋0⦌) y)) :
    homMk ((representedEdge (l ≫ r ≫ k)).map F) =
      homMapEq F rfl hx (homMapEq X.hom hl rfl (tl.uniqueUpToIso tx).hom) ≫
      homMapEq F hx.symm hy (homMapEq Y.hom hr rfl
        (ty.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) x)))) ≫
      homMapEq F hy.symm rfl (homMapEq (pointRepresentable v).hom hk
        (pointProjection_vertex (Edge.id v)) (tk.uniqueUpToIso tv).hom) := by
  have hf := RelativeHomotopyDeltaComparison.homMk_representedEdge_factor_three l r k tx tl ty tv tk
  change (mapHomotopyCategory F).map (homMk (representedEdge (l ≫ r ≫ k))) = _
  rw [hf]
  simp only [homMapEq, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc,
    CategoryTheory.Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem rawEndpoints {D : SSet.{u + 1}} {a b : D _⦋0⦌} (e : Edge a b) (B : ArrowConeBundle e) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    proj.app (op ⦋0⦌) ((sourceOver e 0).hom.app (op ⦋0⦌) (rawHemiVertex e B)) = B.hemiSrcVertex 0 ∧
    proj.app (op ⦋0⦌) ((targetOver e 0).hom.app (op ⦋0⦌) (rawTargetHemiVertex e B)) = B.hemiTgtVertex 0 := by
  intro proj
  let eSrc := RelativeHomotopyDeltaComparison.hemiSrcOverIso e 0
  let eTgt := RelativeHomotopyDeltaComparison.hemiTgtOverIso e 0
  let cSrc := coneSliceVertex (B.hemiSrc 0).cone (B.hemiSrc 0).base_eq
  let cTgt := coneSliceVertex (B.hemiTgt 0).cone (B.hemiTgt 0).base_eq
  have hSrcEval : eSrc.hom ≫ (sourceOver e 0).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiSrcBase 0))
        (const_edgeDiagram_eq e (hemiSrcBase 0) (hemiSrcBase_proj 0)) := by
    have hBase : (sourceOver e 0).hom ≫ proj =
        hemisphereSourceEvaluation e 0 ≫ RelativeHomotopyBoundary.edgeSourceSlice e := by
      change (hemisphereSourceEvaluation e 0 ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact RelativeHomotopyDeltaComparison.hemiSrcOverIso_comp_sourceEval e 0
  have hTgtEval : eTgt.hom ≫ (targetOver e 0).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiTgtBase 0))
        (const_edgeDiagram_eq e (hemiTgtBase 0) (hemiTgtBase_proj 0)) := by
    have hBase : (targetOver e 0).hom ≫ proj =
        hemisphereTargetEvaluation e 0 ≫ RelativeHomotopyBoundary.edgeSourceSlice e := by
      change (hemisphereTargetEvaluation e 0 ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ RelativeHomotopyBoundary.edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact RelativeHomotopyDeltaComparison.hemiTgtOverIso_comp_targetEval e 0
  constructor
  · change (eSrc.hom ≫ (sourceOver e 0).hom ≫ proj).app (op ⦋0⦌) cSrc = _
    rw [hSrcEval]; rfl
  · change (eTgt.hom ≫ (targetOver e 0).hom ≫ proj).app (op ⦋0⦌) cTgt = _
    rw [hTgtEval]; rfl

private theorem rawBasePoint {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e) :
    (B.hemiTgt 0).basePointHom (hemiTgtBase 0) (hemiTgtBase_proj 0) ≫
      (B.fibArrowToHemiTgtIso 0).inv ≫ (B.fibJoinToArrowIso 0).inv =
      (B.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) := by
  have h1 : (B.hemiTgt 0).basePointHom (hemiTgtBase 0) (hemiTgtBase_proj 0) ≫
      (B.fibArrowToHemiTgtIso 0).inv =
      (B.fibArrow 0).basePointHom (fibArrowBase 0) (fibArrowBase_proj 0) := by
    rw [Iso.comp_inv_eq]
    dsimp only [ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res,
      EdgeLimitCone.basePointHom]
    symm
    apply edgeConeBasePoint_comp_resMap
    · unfold hemiTgtToFibArrow
      exact arrowShapeMap_proj _ _ _
    · exact hemiTgtToFibArrow_base 0
  have h2 : (B.fibArrow 0).basePointHom (fibArrowBase 0) (fibArrowBase_proj 0) ≫
      (B.fibJoinToArrowIso 0).inv =
      (B.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) := by
    rw [Iso.comp_inv_eq]
    dsimp only [ArrowConeBundle.fibJoinToArrowIso, asIso_hom, EdgeLimitCone.res,
      EdgeLimitCone.basePointHom]
    symm
    apply edgeConeBasePoint_comp_resMap
    · exact fibArrowToJoin_proj 0
    · exact fibArrowToJoin_base 0
  rw [← Category.assoc, h1, h2]

private theorem rawFinish {C : Type*} [Category C]
    {U V S T A B J W Z : C} (f : U ⟶ V) (s : U ⟶ S) (r : S ⟶ T) (t : T ≅ V)
    (l : S ≅ A) (m : B ≅ T) (n : J ≅ B) (g : U ⟶ A)
    (i : W ⟶ Z) (p : Z ⟶ V) (q : W ⟶ T) (z : W ⟶ J)
    (hf : f = s ≫ r ≫ t.hom) (hs : s ≫ l.hom = g)
    (hp : i ≫ p ≫ t.inv = q) (hz : q ≫ m.inv ≫ n.inv = z) :
    f ≫ (t.symm ≪≫ m.symm ≪≫ n.symm).hom =
      g ≫ l.inv ≫ r ≫ m.inv ≫ n.inv ∧
    i ≫ p ≫ (t.symm ≪≫ m.symm ≪≫ n.symm).hom = z := by
  rw [hf, ← hs, ← hz, ← hp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc, and_self]

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawTargetPoint {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e) {w : (boundarySlice e) _⦋0⦌}
    (k : targetOver e 0 ⟶ pointRepresentable w)
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id w))))
    (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) (rawTargetHemiVertex e B)))) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let y : (targetOver e 0).left _⦋0⦌ := rawTargetHemiVertex e B
    ∀ (hy : proj.app (op ⦋0⦌) ((targetOver e 0).hom.app (op ⦋0⦌) y) = B.hemiTgtVertex 0)
      (hk : (targetOver e 0).hom.app (op ⦋0⦌) y =
        (pointRepresentable w).hom.app (op ⦋0⦌) (k.left.app (op ⦋0⦌) y)),
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
      (tHemi : HomotopyCategory.mk (B.hemiTgtVertex 0) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) w)),
      homMapEq proj hy.symm rfl (homMapEq (pointRepresentable w).hom hk
        (pointProjection_vertex (Edge.id w)) (tk.uniqueUpToIso tv).hom) = tHemi.hom ∧
      eId.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e 0 ≫ k)).map proj) ≫ tHemi.inv =
        (B.hemiTgt 0).basePointHom (hemiTgtBase 0) (hemiTgtBase_proj 0) := by
  intro proj a₀ y hy hk
  obtain ⟨eId, h⟩ := RelativeHomotopyDeltaComparison.targetPoint_compare_hemi e B 0 k tv tk
  refine ⟨eId, _, ?_, h⟩
  rw [homMapEq_rfl_right]
  rfl

-- Compose the three factors before specializing the chosen sections.
private theorem rawRewrite {C : Type*} [Category C] {U V A B : C}
    {f : U ⟶ V} {s : U ⟶ A} {r r' : A ⟶ B} {t t' : B ⟶ V}
    (hf : f = s ≫ r ≫ t) (hr : r = r') (ht : t = t') : f = s ≫ r' ≫ t' := by
  rw [hf, hr, ht]

private theorem rawComm {S : SSet.{u}} {A B : Over S} (r : A ⟶ B) (x : A.left _⦋0⦌) :
    A.hom.app (op ⦋0⦌) x = B.hom.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app r.w (op ⦋0⦌)) x).symm

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawWithChart {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e) {u v : (boundarySlice e) _⦋0⦌}
    (l : pointRepresentable u ⟶ sourceOver e 0) (k : targetOver e 0 ⟶ pointRepresentable v)
    (hl : categoricalEquivalences l.left) (hk : categoricalEquivalences k.left) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let x : (sourceOver e 0).left _⦋0⦌ := rawHemiVertex e B
    let z := l.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u))
    ∀ (g : HomotopyCategory.mk (proj.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk (B.pullVertex 1))
      (hz : u = (sourceOver e 0).hom.app (op ⦋0⦌) z),
      (∀ (α : HomotopyCategory.mk z ⟶ HomotopyCategory.mk x)
        (hx : proj.app (op ⦋0⦌) ((sourceOver e 0).hom.app (op ⦋0⦌) x) = B.hemiSrcVertex 0),
        homMapEq proj rfl hx (homMapEq (sourceOver e 0).hom hz rfl α) ≫
          (B.hemiSrcToPullIso 0).hom = g) →
      ∃ (i : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
          HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
        (t : HomotopyCategory.mk (proj.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk (B.fibJoinVertex 0)),
        homMk ((representedEdge (l ≫ rawRestriction e ≫ k)).map proj) ≫ t.hom = g ≫ B.rawδ 0 ∧
        i.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e 0 ≫ k)).map proj) ≫ t.hom =
          (B.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) := by
  intro proj a₀ x z g hz hg
  let : (hemisphereSource e 0).Quasicategory := RelativeHomotopyDeltaComparison.sourceOver_quasicategory e 0
  let : (hemisphereTarget e 0).Quasicategory := targetOver_quasicategory e 0
  let : (pointRepresentable u).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (pointRepresentable v).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (sourceOver e 0).left.Quasicategory :=
    RelativeHomotopyDeltaComparison.sourceOver_quasicategory e 0
  let : (targetOver e 0).left.Quasicategory := targetOver_quasicategory e 0
  let y : (targetOver e 0).left _⦋0⦌ := rawTargetHemiVertex e B
  let r := rawRestriction e
  have fx : IsFinal (sourceOver e 0).left x :=
    RelativeHomotopyDeltaComparison.isFinal_map_iso (RelativeHomotopyDeltaComparison.hemiSrcOverIso e 0)
      (RelativeHomotopyDeltaComparison.isFinal_coneSliceVertex' (B.hemiSrc 0).base_eq (B.hemiSrc 0).isLimit)
  have fy : IsFinal (targetOver e 0).left y :=
    RelativeHomotopyDeltaComparison.isFinal_map_iso (RelativeHomotopyDeltaComparison.hemiTgtOverIso e 0)
      (RelativeHomotopyDeltaComparison.isFinal_coneSliceVertex' (B.hemiTgt 0).base_eq (B.hemiTgt 0).isLimit)
  let tx := ((SimplicialMap.isHFinal_iff_isFinal _).2 fx).isTerminal_homotopyCategory.some
  let ty := ((SimplicialMap.isHFinal_iff_isFinal _).2 fy).isTerminal_homotopyCategory.some
  let tl := (RelativeHomotopyDeltaComparison.isTerminal_of_categoricalEquivalence hl
    (overcategoryVertex_id_final u)).some
  let tv := (RelativeHomotopyDeltaComparison.isTerminal_overcategoryVertex_id v).some
  let tk := (RelativeHomotopyDeltaComparison.isTerminal_of_categoricalEquivalence hk fy).some
  obtain ⟨hx, hy⟩ := rawEndpoints e B
  have hr := rawComm r x
  have hw := rawComm k y
  obtain ⟨i, t, ht, hp⟩ := rawTargetPoint e B k tv tk hy hw
  have hf := rawFactor l r k tx tl ty tv tk proj hx hy hz hr hw
  have hf' := rawRewrite hf (rawMiddle e B ty hr hx hy) ht
  refine ⟨i, t.symm ≪≫ (B.fibArrowToHemiTgtIso 0).symm ≪≫ (B.fibJoinToArrowIso 0).symm, ?_⟩
  exact rawFinish _ _ _ t (B.hemiSrcToPullIso 0) (B.fibArrowToHemiTgtIso 0) (B.fibJoinToArrowIso 0)
    g i.hom _ _ _ hf' (hg (tl.uniqueUpToIso tx).hom hx) hp (rawBasePoint e B)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Pre-truncation geometric comparison with exact `pullShapeIsoSliceProd.inv` source iso:**
refines `RelativeHomotopyDeltaComparison.nativeBoundaryEdge_compare_rawδ` at `i = 0` by recording
that the source comparison isomorphism `sIso` is literally `(pullShapeIsoSliceProd ...).inv`. -/
private theorem nativeBoundaryEdge_compare_rawδ_pullShape
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e)
    (τ : SphereTruncation b 1) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) 0) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone τ P
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex 1) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex 1) τ.cone_restrict τ.isLimit P_cone (B.pull 1)).symm
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
      (tIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (B.fibJoinVertex 0)),
      homMk ((nativeBoundaryEdge e 0 τ P υ).map proj) ≫ tIso.hom = sIso.hom ≫ B.rawδ 0 ∧
      eId.hom ≫ homMk ((nativeBoundaryTargetPoint e 0 υ a₀).map proj) ≫ tIso.hom =
        (B.fibJoin 0).basePointHom (fibJoinBase 0) (fibJoinBase_proj 0) := by
  intro proj P_cone a₀ sIso
  unfold nativeBoundaryEdge nativeBoundaryRepresentableMap nativeBoundaryTargetPoint
  let l := sourceRepresentableComparisonData e 0 τ P
  let k := targetRepresentableComparisonData e 0 υ
  have hc := rawWithChart e B (u := overcategoryVertex P.evaluation) (v := overcategoryVertex υ.evaluation)
    l.val k.val l.property k.property sIso.hom (rawStartVertex e τ P)
  refine hc ?_
  intro α hx
  exact rawChartComparison e B τ P α hx

end RelativeHomotopyActionReconciliation

end

end

end HigherToposTheory
