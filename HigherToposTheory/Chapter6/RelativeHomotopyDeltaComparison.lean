module

public import HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
public import HigherToposTheory.Chapter6.RelativeHomotopyTriangleMaps
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.InfinityToposGiraudAxioms
import HigherToposTheory.Chapter6.RelativeHomotopyInfinityToposExactness
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Original-space geometric boundary comparison for the transported hemisphere `δ` (HTT Remark 6.5.1.5)

Given a composable pair of morphisms `x --f--> y --g--> z` with composite `h : Edge x z`
(`σ : Edge.CompStruct f g h`) in an ∞-topos `X`, we have two geometric constructions of the
connecting homomorphism `δ_{i+1} : f^* π_{i+1}(g) ⟶ π_i(f)` of
[HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) (printed p. 660):

1. The transported hemisphere-pushout boundary `L.δMap i` of a `RelativeHomotopyTriangleSequence σ`
   (constructed via `ArrowShapeLimits` and `RelativeHomotopySequenceConstruction` in `X_{/z}` and
   transported to `pointSlice X x` along `triangleSliceEquiv h`).
2. The original-space geometric boundary `B.boundary` (and `B.discEdge` in `Disc(X_{/x})`) of an
   `OriginalTriangleBoundary σ τ P υ F` (constructed via `hemisphereRestriction`,
   `nativeBoundaryRepresentableMap`, `triangleBoundaryEdge`, and reflection through the supplied
   `0`-truncation units in `pointSlice X x`).

The comparison identifies the two boundary arrows.

1. **Strict isomorphism of overcategories (`hemiSrcOverIso`, `hemiTgtOverIso`):**
   for any edge `e : Edge a b` in any quasicategory `D`, the arrow-shape overcategories of
   `hemiSrcShape i` and `hemiTgtShape i` are strictly isomorphic to `hemisphereSource e i` and
   `hemisphereTarget e i`, intertwining `simplicialOvercategoryRestrict (hemiTgtToHemiSrc i)` with
   `hemisphereRestriction e i` and intertwining last-vertex evaluation with
   `hemisphereSourceEvaluation` / `hemisphereTargetEvaluation` followed by `edgeSourceSlice e`.
2. **Pre-truncation comparison (`nativeBoundaryEdge_compare_rawδ`,
   `triangleBoundaryEdge_compare_triangleRawδ`):**
   for any `ArrowConeBundle e` (respectively `RelativeHomotopySeq (triangleEdgeInSlice σ)`),
   `nativeBoundaryEdge e i τ P υ` (respectively `triangleBoundaryEdge σ i τ P υ`) agrees in
   `ho(pointSlice D a)` (respectively `ho(pointSlice X x)`) with `B.rawδ i` (respectively
   `triangleRawδ σ seq i`) up to explicit comparison isomorphisms preserving the target constant
   hemisphere basepoint.
3. **Reflected and discrete-topos comparisons (`OriginalTriangleBoundary.exists_compare_δMap`,
   `OriginalTriangleBoundary.exists_compare_δMap_disc`):**
   for every `B : OriginalTriangleBoundary σ τ P υ F` and every
   `L : RelativeHomotopyTriangleSequence σ`, the comparison in `ho(pointSlice X x)` commutes
   with both supplied `0`-truncation units and preserves the target basepoint. The reflected
   boundary square also holds in `Disc(X_{/x}) = discreteObjectsCategory (pointSlice X x)`.
4. **Unconditional ∞-topos existence and comparison
   (`IsInfinityTopos.exists_originalTriangleBoundary_of_isAssociatedRight`,
   `IsInfinityTopos.exists_originalTriangleBoundary_compare_δMap`):**
   in every ∞-topos `X`, the original-space boundary `OriginalTriangleBoundary` exists for every
   composable triangle `σ`, degree `i`, and associated slice pullback `F` along `f`, and agrees
   with `L.δMap i` in both `ho(pointSlice X x)` and `Disc(X_{/x})`.

The same finite hemisphere comparisons give the restrictions for the maps adjacent to the
boundary. Their reflected squares in the discrete slice are in `RelativeHomotopyBoundaryIncidence`.
A common represented constant lower lift maps to the point of `L.pullObj (i + 1)` along the very
source isomorphism used by those comparisons. `RelativeHomotopyPointedBoundary` identifies
the reflected lower mark with the pulled-back constant sphere for the Cartesian choice.
The degree-one multiplication and the action at the pointed-set end require separate compatibility.

Note: `import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary` is used (as in
`RelativeHomotopyBoundaryComparison`) solely to access the private factorization
`sourceRepresentableComparisonData` / `targetRepresentableComparisonData` / `sourceOver` of
`nativeBoundaryRepresentableMap`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

public section

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

/-! ### Section 1: Strict comparison between arrow-shape overcategories and hemisphere overcategories -/

namespace RelativeHomotopyDeltaComparison

section OvercategoryComparison

variable {D : SSet.{u}} {a b : D _⦋0⦌}

private theorem restrict_comp' {A B K C : SSet.{u}} {p : K ⟶ C} {q : B ⟶ C} {r : A ⟶ C}
    (j : A ⟶ B) (k : B ⟶ K) (hk : k ≫ p = q) (hj : j ≫ q = r) :
    simplicialOvercategoryRestrict k hk ≫ simplicialOvercategoryRestrict j hj =
      simplicialOvercategoryRestrict (j ≫ k) ((Category.assoc _ _ _).trans (by rw [hk, hj])) := by
  apply (simplicialOvercategoryHomEquiv r (simplicialOvercategory p)).injective
  apply Subtype.ext
  have h : (simplicialOvercategoryHomEquiv q (simplicialOvercategory p)
      (simplicialOvercategoryRestrict k hk)).val =
        simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ k) ≫
          (simplicialOvercategoryHomEquiv p (simplicialOvercategory p) (𝟙 _)).val := by
    simpa only [Category.id_comp] using simplicialOvercategoryHomEquiv_restrict k hk (𝟙 _)
  rw [simplicialOvercategoryHomEquiv_restrict j hj, h, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp]
  simpa only [Category.id_comp] using (simplicialOvercategoryHomEquiv_restrict
    (j ≫ k) (show (j ≫ k) ≫ p = r by rw [Category.assoc, hk, hj]) (𝟙 _)).symm

private theorem restrict_congr' {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    {i j : A ⟶ B} (e : i = j) (hi : i ≫ p = r) (hj : j ≫ p = r) :
    simplicialOvercategoryRestrict i hi = simplicialOvercategoryRestrict j hj := by
  subst j; rfl

private theorem arrowShapeInl_edgeDiagram (e : Edge a b) {A B : SSet.{u}} (j : A ⟶ B) :
    arrowShapeInl j ≫ edgeDiagram e (arrowShapeProj j) = cylinderDiagram e A := by
  rw [edgeDiagram, ← Category.assoc, arrowShapeInl_proj]; rfl

private theorem arrowShapeInr_edgeDiagram (e : Edge a b) {A B : SSet.{u}} (j : A ⟶ B) :
    arrowShapeInr j ≫ edgeDiagram e (arrowShapeProj j) = SSet.const b := by
  rw [edgeDiagram, ← Category.assoc, arrowShapeInr_proj, const_one_comp_edge]

private theorem arrowShapeOver_isPullback (e : Edge a b) {A B : SSet.{u}} (j : A ⟶ B) :
    IsPullback
      (simplicialOvercategoryRestrict (arrowShapeInr j) (arrowShapeInr_edgeDiagram e j))
      (simplicialOvercategoryRestrict (arrowShapeInl j) (arrowShapeInl_edgeDiagram e j))
      (simplicialOvercategoryRestrict j (SSet.comp_const j b))
      (cylinderTop e A) :=
  isPullback_simplicialOvercategoryRestrict_of_isPushout
    (IsPushout.of_hasPushout (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) j).flip
    (arrowShapeInr_edgeDiagram e j) (arrowShapeInl_edgeDiagram e j)
    (SSet.comp_const j b) (cylinderDiagram_top e A)

/-- Strict isomorphism between the overcategory of `arrowShape j` (with diagram
`edgeDiagram e (arrowShapeProj j)`) and the pullback of constant cones over `B` against cylinder
cones over `A`. -/
def arrowShapeOverIso (e : Edge a b) {A B : SSet.{u}} (j : A ⟶ B) :
    simplicialOvercategory (edgeDiagram e (arrowShapeProj j)) ≅
      pullback (simplicialOvercategoryRestrict j (SSet.comp_const j b)) (cylinderTop e A) :=
  (arrowShapeOver_isPullback e j).isoPullback

/-- Strict isomorphism identifying the arrow-shape overcategory of `hemiSrcShape i` with
`hemisphereSource e i`. -/
def hemiSrcOverIso (e : Edge a b) (i : ℕ) :
    simplicialOvercategory (edgeDiagram e (arrowShapeProj (lowerSphere.{u} i))) ≅
      hemisphereSource e i :=
  arrowShapeOverIso e (lowerSphere i)

/-- Strict isomorphism identifying the arrow-shape overcategory of `hemiTgtShape i` with
`hemisphereTarget e i`. -/
def hemiTgtOverIso (e : Edge a b) (i : ℕ) :
    simplicialOvercategory (edgeDiagram e (arrowShapeProj (equatorUpper.{u} i))) ≅
      hemisphereTarget e i :=
  arrowShapeOverIso e (equatorUpper i)

/-- Under `hemiSrcOverIso` and `hemiTgtOverIso`, `hemisphereRestriction e i` agrees strictly with
restriction along `hemiTgtToHemiSrc i`. -/
theorem hemiSrcOverIso_comp_hemisphereRestriction (e : Edge a b) (i : ℕ) :
    (hemiSrcOverIso e i).hom ≫ hemisphereRestriction e i =
      simplicialOvercategoryRestrict (hemiTgtToHemiSrc i)
        (edgeDiagram_precomp e _ (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)) ≫
      (hemiTgtOverIso e i).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hemisphereRestriction, pullback.lift_fst,
      hemiSrcOverIso, hemiTgtOverIso, arrowShapeOverIso, arrowShapeOverIso,
      (arrowShapeOver_isPullback e (lowerSphere i)).isoPullback_hom_fst_assoc,
      (arrowShapeOver_isPullback e (equatorUpper i)).isoPullback_hom_fst,
      restrict_comp', restrict_comp']
    exact restrict_congr' (arrowShapeInr_map (equatorLower i) (upperSphere i)
      (isPushout_hemispheres i).w).symm _ _
  · rw [Category.assoc, Category.assoc, hemisphereRestriction, pullback.lift_snd,
      hemiSrcOverIso, hemiTgtOverIso, arrowShapeOverIso, arrowShapeOverIso,
      (arrowShapeOver_isPullback e (lowerSphere i)).isoPullback_hom_snd_assoc,
      (arrowShapeOver_isPullback e (equatorUpper i)).isoPullback_hom_snd,
      cylinderRestrict, restrict_comp', restrict_comp']
    exact restrict_congr' (arrowShapeInl_map (equatorLower i) (upperSphere i)
      (isPushout_hemispheres i).w).symm _ _

/-- The base projection `boundarySlice e ⟶ pointSlice D a` factoring `triangleBoundaryProjection`. -/
def boundarySliceToSource (e : Edge a b) : boundarySlice e ⟶ pointSlice D a :=
  (nativeBaseIso e).hom ≫ edgeSourceSlice e

theorem arrowShapeOverIso_comp_eval (e : Edge a b) {A B : SSet.{u}} (j : A ⟶ B)
    (v : A _⦋0⦌) :
    (arrowShapeOverIso e j).hom ≫ pullback.snd _ _ ≫
        cylinderEvaluation e (SSet.const v) ≫ edgeSourceSlice e =
      simplicialOvercategoryRestrict (SSet.const ((arrowShapeZero j).app (op ⦋0⦌) v))
        (const_edgeDiagram_eq e _ (arrowShapeProj_zero_app j v)) := by
  rw [arrowShapeOverIso, (arrowShapeOver_isPullback e j).isoPullback_hom_snd_assoc]
  unfold cylinderEvaluation cylinderRestrict edgeSourceSlice
  rw [← Category.assoc, restrict_comp', restrict_comp', restrict_comp']
  apply restrict_congr'
  have hStep :
      stdSimplex.δ (1 : Fin 2) ≫
        lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u})) ≫
        ((SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ▷ (Δ[1] : SSet.{u})) =
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ A) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, SSet.ι₀_fst, Category.comp_id, SSet.comp_const]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd, Category.comp_id, SSet.ι₀_snd,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [← Category.assoc _ _ (arrowShapeInl j), hStep, Category.assoc]
  exact SSet.const_comp v (arrowShapeZero j)

/-- Under `hemiSrcOverIso`, `hemisphereSourceEvaluation e i ≫ edgeSourceSlice e` is evaluation at
`hemiSrcBase i`. -/
theorem hemiSrcOverIso_comp_sourceEval (e : Edge a b) (i : ℕ) :
    (hemiSrcOverIso e i).hom ≫ hemisphereSourceEvaluation e i ≫ edgeSourceSlice e =
      simplicialOvercategoryRestrict (SSet.const (hemiSrcBase i))
        (const_edgeDiagram_eq e (hemiSrcBase i) (hemiSrcBase_proj i)) := by
  rw [hemisphereSourceEvaluation, Category.assoc,
    show (SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ≫ equatorLower i =
      SSet.const ((equatorLower i).app (op ⦋0⦌) (boundaryLastVertex i)) from SSet.const_comp _ _]
  exact arrowShapeOverIso_comp_eval e (lowerSphere i) _

/-- Under `hemiTgtOverIso`, `hemisphereTargetEvaluation e i ≫ edgeSourceSlice e` is evaluation at
`hemiTgtBase i`. -/
theorem hemiTgtOverIso_comp_targetEval (e : Edge a b) (i : ℕ) :
    (hemiTgtOverIso e i).hom ≫ hemisphereTargetEvaluation e i ≫ edgeSourceSlice e =
      simplicialOvercategoryRestrict (SSet.const (hemiTgtBase i))
        (const_edgeDiagram_eq e (hemiTgtBase i) (hemiTgtBase_proj i)) := by
  rw [hemisphereTargetEvaluation, Category.assoc]
  exact arrowShapeOverIso_comp_eval e (equatorUpper i) (boundaryLastVertex i)

/-- The canonical constant-cone vertex `t_e` of `simplicialOvercategory (edgeSimplex e)`. -/
private abbrev edgeConstVertex (e : Edge a b) :
    (simplicialOvercategory (edgeSimplex e)) _⦋0⦌ :=
  coneSliceVertex (constEdgeCone e (𝟙 (Δ[1] : SSet.{u})))
    (by
      have h := inr_constEdgeCone e (𝟙 (Δ[1] : SSet.{u}))
      rwa [edgeDiagram, Category.id_comp] at h)

private theorem edgeSourceSlice_edgeConstVertex (e : Edge a b) :
    (edgeSourceSlice e).app (op ⦋0⦌) (edgeConstVertex e) = overcategoryVertex (Edge.id a) := by
  have hEq : edgeSourceSlice e =
      simplicialOvercategoryRestrict (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          (Δ[0] : SSet.{u}) ⟶ Δ[1])
        (const_edgeDiagram_eq e (π := 𝟙 (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0) rfl) := by
    unfold edgeSourceSlice
    exact restrict_congr' stdSimplex.δ_one_eq_const _ _
  have hApp : (edgeSourceSlice e).app (op ⦋0⦌) (edgeConstVertex e) =
      edgeConeEval e (constEdgeCone e (𝟙 (Δ[1] : SSet.{u})))
        (inr_constEdgeCone e (𝟙 (Δ[1] : SSet.{u}))) (stdSimplex.obj₀Equiv.symm 0) rfl := by
    rw [hEq, edgeConeEval]
  exact hApp.trans (edgeConeEval_constEdgeCone e (π := 𝟙 (Δ[1] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 0) rfl)

private def arrowShapeConstantPoint (e : Edge a b) {A B : SSet.{u}} (j : A ⟶ B) :
    simplicialOvercategory (edgeSimplex e) ⟶
      pullback (simplicialOvercategoryRestrict j (SSet.comp_const j b)) (cylinderTop e A) :=
  pullback.lift (edgeTargetSlice e ≫ coneConstant b B) (cylinderConstant e A) (by
    rw [Category.assoc, coneConstant_restrict, cylinderConstant_top])

set_option backward.isDefEq.respectTransparency false in
private theorem arrowShapeConstantPoint_edgeConstVertex (e : Edge a b)
    {A B : SSet.{u}} (j : A ⟶ B) :
    (arrowShapeConstantPoint e j).app (op ⦋0⦌) (edgeConstVertex e) =
      (arrowShapeOverIso e j).hom.app (op ⦋0⦌)
        (coneSliceVertex (constEdgeCone e (arrowShapeProj j))
          (inr_constEdgeCone e (arrowShapeProj j))) := by
  have hLift :
      (SSet.const (edgeConstVertex e) : (Δ[0] : SSet.{u}) ⟶ _) ≫ (arrowShapeConstantPoint e j) =
      (SSet.const (coneSliceVertex (constEdgeCone e (arrowShapeProj j))
        (inr_constEdgeCone e (arrowShapeProj j))) : (Δ[0] : SSet.{u}) ⟶ _) ≫
        (arrowShapeOverIso e j).hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, arrowShapeConstantPoint, pullback.lift_fst,
        arrowShapeOverIso,
        (arrowShapeOver_isPullback e j).isoPullback_hom_fst]
      apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
      unfold coneConstant edgeTargetSlice
      rw [← Category.assoc, simplicialOvercategoryHomEquiv_restrict,
        simplicialOvercategoryHomEquiv_restrict,
        simplicialOvercategoryHomEquiv_restrict,
        ← SSet.yonedaEquiv_symm_zero (edgeConstVertex e),
        ← SSet.yonedaEquiv_symm_zero (coneSliceVertex (constEdgeCone e (arrowShapeProj j)) _),
        ← simplicialOvercategoryVertexEquiv_apply_val,
        ← simplicialOvercategoryVertexEquiv_apply_val,
        edgeConstVertex, coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
            stdSimplex.isTerminalObj₀.from B) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
            constEdgeCone e (𝟙 (Δ[1] : SSet.{u})) =
          constEdgeCone e (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.id_comp,
          stdSimplex.δ_zero_eq_const, SSet.comp_const]
        exact precomp_constEdgeCone e _ (Category.comp_id _)
      have h2 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ arrowShapeInr j) ≫
          constEdgeCone e (arrowShapeProj j) =
          constEdgeCone e (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
        precomp_constEdgeCone e (arrowShapeInr j) (arrowShapeInr_proj _)
      exact h1.trans h2.symm
    · rw [Category.assoc, Category.assoc, arrowShapeConstantPoint, pullback.lift_snd,
        arrowShapeOverIso,
        (arrowShapeOver_isPullback e j).isoPullback_hom_snd]
      apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
      unfold cylinderConstant
      rw [simplicialOvercategoryHomEquiv_restrict,
        simplicialOvercategoryHomEquiv_restrict,
        ← SSet.yonedaEquiv_symm_zero (edgeConstVertex e),
        ← SSet.yonedaEquiv_symm_zero (coneSliceVertex (constEdgeCone e (arrowShapeProj j)) _),
        ← simplicialOvercategoryVertexEquiv_apply_val,
        ← simplicialOvercategoryVertexEquiv_apply_val,
        edgeConstVertex, coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      have h1 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ snd A (Δ[1] : SSet.{u})) ≫
          constEdgeCone e (𝟙 (Δ[1] : SSet.{u})) =
          constEdgeCone e (snd A (Δ[1] : SSet.{u})) :=
        precomp_constEdgeCone e _ (Category.comp_id _)
      have h2 : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ arrowShapeInl j) ≫
          constEdgeCone e (arrowShapeProj j) =
          constEdgeCone e (snd A (Δ[1] : SSet.{u})) :=
        precomp_constEdgeCone e (arrowShapeInl j) (arrowShapeInl_proj _)
      exact h1.trans h2.symm
  have hApp := congrArg SSet.yonedaEquiv hLift
  rwa [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hApp

set_option backward.isDefEq.respectTransparency false in
private theorem hemisphereTargetPoint_edgeConstVertex (e : Edge a b) (i : ℕ) :
    (hemisphereTargetPoint e i).app (op ⦋0⦌) (edgeConstVertex e) =
      (hemiTgtOverIso e i).hom.app (op ⦋0⦌)
        (coneSliceVertex (constEdgeCone e (arrowShapeProj (equatorUpper i)))
          (inr_constEdgeCone e (arrowShapeProj (equatorUpper i)))) :=
  arrowShapeConstantPoint_edgeConstVertex e (equatorUpper i)

set_option backward.isDefEq.respectTransparency false in
private theorem hemisphereSourcePoint_edgeConstVertex (e : Edge a b) (i : ℕ) :
    (hemisphereSourcePoint e i).app (op ⦋0⦌) (edgeConstVertex e) =
      (hemiSrcOverIso e i).hom.app (op ⦋0⦌)
        (coneSliceVertex (constEdgeCone e (arrowShapeProj (lowerSphere i)))
          (inr_constEdgeCone e (arrowShapeProj (lowerSphere i)))) :=
  arrowShapeConstantPoint_edgeConstVertex e (lowerSphere i)

end OvercategoryComparison

/-! ### Section 2: Terminal-object evaluation of `representedEdge` and three-step factorization -/

section RepresentedEdgeTerminal

private theorem mapHomotopyCategory_comp_apply {A B C : SSet.{u}} (F : A ⟶ B) (G : B ⟶ C)
    {x y : A _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory (F ≫ G)).map φ =
      (mapHomotopyCategory G).map ((mapHomotopyCategory F).map φ) := by
  let e : mapHomotopyCategory (F ≫ G) ≅ mapHomotopyCategory F ⋙ mapHomotopyCategory G :=
    Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _)
      fun _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
  exact (Category.comp_id _).symm.trans ((e.hom.naturality φ).trans (Category.id_comp _))

private theorem mapHomotopyCategory_congr_eq {A B : SSet.{u}} {F G : A ⟶ B} (hFG : F = G)
    {x y : A _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory F).map φ =
      eqToHom (congrArg (fun K : A ⟶ B ↦ HomotopyCategory.mk (K.app (op ⦋0⦌) x)) hFG) ≫
      (mapHomotopyCategory G).map φ ≫
      eqToHom (congrArg (fun K : A ⟶ B ↦ HomotopyCategory.mk (K.app (op ⦋0⦌) y)) hFG.symm) := by
  subst hFG; exact ((Category.id_comp _).trans (Category.comp_id _)).symm

private theorem homMk_eq_of_edge_eq' {A : SSet.{u}} {a b a' b' : A _⦋0⦌}
    (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b') (he : e₁.edge = e₂.edge) :
    homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
      eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg homMk (Edge.ext he)

private theorem isTerminal_overcategoryVertex_id {S : SSet.{u}} [S.Quasicategory] (v : S _⦋0⦌) :
    Nonempty (IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v)))) :=
  ((SimplicialMap.isHFinal_iff_isFinal _).2 (overcategoryVertex_id_final v)).isTerminal_homotopyCategory

private theorem isTerminal_of_categoricalEquivalence {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {F : A ⟶ B} (hF : categoricalEquivalences F)
    {v : A _⦋0⦌} (hv : IsFinal A v) :
    Nonempty (IsTerminal (HomotopyCategory.mk (F.app (op ⦋0⦌) v))) := by
  have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences F hF
  exact ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq v).2
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hv)).isTerminal_homotopyCategory

/-- Reading the unique morphism to the terminal object `id_v` in `pointSlice S v` along the
projection `pointSlice S v ⟶ S` recovers `homMk k` for any edge `k : Edge u v`. -/
private theorem mapHomotopyCategory_projection_from_terminal {S : SSet.{u}} [S.Quasicategory]
    {u v : S _⦋0⦌} (k : Edge u v)
    (t_v : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v)))) :
    (mapHomotopyCategory (simplicialOvercategoryProjection (pointClass v))).map
        (t_v.from (HomotopyCategory.mk (overcategoryVertex k))) =
      eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex k)) ≫
        homMk k ≫
      eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex (Edge.id v)).symm) := by
  let w : Edge (overcategoryVertex k) (overcategoryVertex (Edge.id v)) :=
    triangleEdgeInSlice (Edge.CompStruct.compId k)
  have hw : t_v.from (HomotopyCategory.mk (overcategoryVertex k)) = homMk w := t_v.hom_ext _ _
  rw [hw, mapHomotopyCategory_map_homMk]
  have hEdge : (w.map (simplicialOvercategoryProjection (pointClass v))).edge = k.edge :=
    SSet.yonedaEquiv.symm.injective (triangleEdgeInSlice_projection (Edge.CompStruct.compId k))
  exact homMk_eq_of_edge_eq' (pointProjection_vertex k) (pointProjection_vertex (Edge.id v))
    (w.map (simplicialOvercategoryProjection (pointClass v))) k hEdge

private theorem representedEdge_app_id {S : SSet.{u}} {u v : S _⦋0⦌}
    (F : pointRepresentable u ⟶ pointRepresentable v) :
    F.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u)) =
      overcategoryVertex (representedEdge F) := by
  have h := congrArg SSet.yonedaEquiv (representedEdge_value F)
  rw [sectionOnIdentity, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- For any morphism `F : pointRepresentable u ⟶ pointRepresentable v` in `Over S`, `homMk (representedEdge F)`
equals the projection of the unique morphism `F.left(id_u) ⟶ id_v` in `ho(pointSlice S v)`. -/
private theorem homMk_representedEdge_eq_map_terminal {S : SSet.{u}} [S.Quasicategory]
    {u v : S _⦋0⦌} (F : pointRepresentable u ⟶ pointRepresentable v)
    (t_v : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v)))) :
    homMk (representedEdge F) =
      eqToHom (congrArg HomotopyCategory.mk (by
        have hF := ConcreteCategory.congr_hom (NatTrans.congr_app F.w (op ⦋0⦌))
          (overcategoryVertex (Edge.id u))
        exact (pointProjection_vertex (Edge.id u)).symm.trans hF.symm)) ≫
      (mapHomotopyCategory (pointRepresentable v).hom).map
        (t_v.from (HomotopyCategory.mk (F.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u))))) ≫
      eqToHom (congrArg HomotopyCategory.mk (pointProjection_vertex (Edge.id v))) := by
  have hApp : F.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u)) =
      overcategoryVertex (representedEdge F) := representedEdge_app_id F
  have hFrom : t_v.from (HomotopyCategory.mk (F.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u)))) =
      eqToHom (congrArg HomotopyCategory.mk hApp) ≫
        t_v.from (HomotopyCategory.mk (overcategoryVertex (representedEdge F))) :=
    t_v.hom_ext _ _
  rw [hFrom, (mapHomotopyCategory (pointRepresentable v).hom).map_comp, eqToHom_map]
  change _ = eqToHom _ ≫ (eqToHom _ ≫
    (mapHomotopyCategory (simplicialOvercategoryProjection (pointClass v))).map
      (t_v.from (HomotopyCategory.mk (overcategoryVertex (representedEdge F))))) ≫ eqToHom _
  rw [mapHomotopyCategory_projection_from_terminal (representedEdge F) t_v]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- **Three-step terminal-object factorization of `representedEdge`:**
if `F = sComp ≫ r ≫ tComp : pointRepresentable u ⟶ pointRepresentable v` in `Over S`, where
`sComp.left` and `tComp.left` are categorical equivalences and `X₁.left`, `X₂.left` have final
objects `v₁`, `v₂`, then `homMk (representedEdge F)` factors through the projection of the unique
morphism `r.left(v₁) ⟶ v₂` via explicit isomorphisms in `ho(S)`. -/
private theorem homMk_representedEdge_factor_three {S : SSet.{u}} [S.Quasicategory]
    {u v : S _⦋0⦌} {X₁ X₂ : Over S} [X₁.left.Quasicategory] [X₂.left.Quasicategory]
    (sComp : pointRepresentable u ⟶ X₁) (r : X₁ ⟶ X₂) (tComp : X₂ ⟶ pointRepresentable v)
    {v₁ : X₁.left _⦋0⦌} {v₂ : X₂.left _⦋0⦌}
    (t₁ : IsTerminal (HomotopyCategory.mk v₁))
    (t₁s : IsTerminal (HomotopyCategory.mk (sComp.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u)))))
    (t₂ : IsTerminal (HomotopyCategory.mk v₂))
    (t_v : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v))))
    (t₃t : IsTerminal (HomotopyCategory.mk (tComp.left.app (op ⦋0⦌) v₂))) :
    let α₁ : HomotopyCategory.mk (sComp.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u))) ≅
        HomotopyCategory.mk v₁ := t₁s.uniqueUpToIso t₁
    let α₃ : HomotopyCategory.mk (tComp.left.app (op ⦋0⦌) v₂) ≅
        HomotopyCategory.mk (overcategoryVertex (Edge.id v)) := t₃t.uniqueUpToIso t_v
    let sIso : HomotopyCategory.mk u ≅ HomotopyCategory.mk (X₁.hom.app (op ⦋0⦌) v₁) :=
      eqToIso (congrArg HomotopyCategory.mk (by
        have hsW := ConcreteCategory.congr_hom (NatTrans.congr_app sComp.w (op ⦋0⦌))
          (overcategoryVertex (Edge.id u))
        exact (pointProjection_vertex (Edge.id u)).symm.trans hsW.symm)) ≪≫
        (mapHomotopyCategory X₁.hom).mapIso α₁
    let tIso : HomotopyCategory.mk (X₂.hom.app (op ⦋0⦌) v₂) ≅ HomotopyCategory.mk v :=
      eqToIso (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app tComp.w (op ⦋0⦌)) v₂).symm) ≪≫
        (mapHomotopyCategory (pointRepresentable v).hom).mapIso α₃ ≪≫
        eqToIso (congrArg HomotopyCategory.mk (pointProjection_vertex (Edge.id v)))
    homMk (representedEdge (sComp ≫ r ≫ tComp)) =
      sIso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app r.w (op ⦋0⦌)) v₁).symm) ≫
        (mapHomotopyCategory X₂.hom).map (t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁))) ≫
      tIso.hom := by
  intro α₁ α₃ sIso tIso
  rw [homMk_representedEdge_eq_map_terminal (sComp ≫ r ≫ tComp) t_v]
  let ρ := t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁))
  have hFrom :
      t_v.from (HomotopyCategory.mk ((sComp ≫ r ≫ tComp).left.app (op ⦋0⦌)
        (overcategoryVertex (Edge.id u)))) =
      (mapHomotopyCategory tComp.left).map ((mapHomotopyCategory r.left).map α₁.hom ≫ ρ) ≫ α₃.hom :=
    t_v.hom_ext _ _
  rw [hFrom, (mapHomotopyCategory (pointRepresentable v).hom).map_comp,
    (mapHomotopyCategory tComp.left).map_comp,
    (mapHomotopyCategory (pointRepresentable v).hom).map_comp]
  have hMid :
      (mapHomotopyCategory (pointRepresentable v).hom).map ((mapHomotopyCategory tComp.left).map ρ) =
        eqToHom (congrArg (fun K : X₂.left ⟶ S ↦
            HomotopyCategory.mk (K.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) v₁))) tComp.w) ≫
        (mapHomotopyCategory X₂.hom).map ρ ≫
        eqToHom (congrArg (fun K : X₂.left ⟶ S ↦ HomotopyCategory.mk (K.app (op ⦋0⦌) v₂))
          tComp.w.symm) := by
    rw [← mapHomotopyCategory_comp_apply tComp.left (pointRepresentable v).hom ρ]
    exact mapHomotopyCategory_congr_eq tComp.w ρ
  have hRT : r.left ≫ tComp.left ≫ (pointRepresentable v).hom = X₁.hom := by
    rw [tComp.w, r.w]
  have hLeft :
      (mapHomotopyCategory (pointRepresentable v).hom).map
          ((mapHomotopyCategory tComp.left).map ((mapHomotopyCategory r.left).map α₁.hom)) =
        eqToHom (congrArg (fun K : X₁.left ⟶ S ↦
            HomotopyCategory.mk (K.app (op ⦋0⦌) (sComp.left.app (op ⦋0⦌)
              (overcategoryVertex (Edge.id u))))) hRT) ≫
        (mapHomotopyCategory X₁.hom).map α₁.hom ≫
        eqToHom (congrArg (fun K : X₁.left ⟶ S ↦ HomotopyCategory.mk (K.app (op ⦋0⦌) v₁))
          hRT.symm) := by
    rw [← mapHomotopyCategory_comp_apply tComp.left (pointRepresentable v).hom,
      ← mapHomotopyCategory_comp_apply r.left (tComp.left ≫ (pointRepresentable v).hom)]
    exact mapHomotopyCategory_congr_eq hRT α₁.hom
  rw [hMid, hLeft]
  dsimp only [sIso, tIso, ρ, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem homMk_representedEdge_comp_sourceIso {S : SSet.{u}} [S.Quasicategory]
    {u v : S _⦋0⦌} {O : Over S} [O.left.Quasicategory]
    (m : pointRepresentable u ⟶ pointRepresentable v) (c : pointRepresentable v ⟶ O)
    {t : O.left _⦋0⦌} (T : IsTerminal (HomotopyCategory.mk t))
    (Tc : IsTerminal (HomotopyCategory.mk
      (c.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id v))))) :
    let α := Tc.uniqueUpToIso T
    let ω (a : (pointRepresentable v).left _⦋0⦌) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app c.w (op ⦋0⦌)) a
    let sIso : HomotopyCategory.mk v ≅ HomotopyCategory.mk (O.hom.app (op ⦋0⦌) t) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((pointProjection_vertex (Edge.id v)).symm.trans (ω _).symm)) ≪≫
        (mapHomotopyCategory O.hom).mapIso α
    homMk (representedEdge m) ≫ sIso.hom =
      eqToHom (congrArg HomotopyCategory.mk (by
        have hm := ConcreteCategory.congr_hom (NatTrans.congr_app (m ≫ c).w (op ⦋0⦌))
          (overcategoryVertex (Edge.id u))
        exact (pointProjection_vertex (Edge.id u)).symm.trans hm.symm)) ≫
      (mapHomotopyCategory O.hom).map
        (T.from (HomotopyCategory.mk ((m ≫ c).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u))))) := by
  intro α ω sIso
  let Tv := (isTerminal_overcategoryVertex_id v).some
  let j := overcategoryVertex (Edge.id u)
  let R := mapHomotopyCategory O.hom
  let β := Tv.from (HomotopyCategory.mk (m.left.app (op ⦋0⦌) j))
  have hβ : T.from (HomotopyCategory.mk ((m ≫ c).left.app (op ⦋0⦌) j)) =
      (mapHomotopyCategory c.left).map β ≫ α.hom :=
    T.hom_ext _ _
  have hRep := homMk_representedEdge_eq_map_terminal m Tv
  change _ = _ ≫ (mapHomotopyCategory (pointRepresentable v).hom).map β ≫ _ at hRep
  have hC := mapHomotopyCategory_congr_eq c.w β
  rw [mapHomotopyCategory_comp_apply] at hC
  rw [hβ, R.map_comp, hC, hRep]
  dsimp only [sIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rfl

end RepresentedEdgeTerminal

/-! ### Section 3: Pre-truncation comparison between `nativeBoundaryEdge` and `ArrowConeBundle.rawδ` -/

section PreTruncationComparison

variable {D : SSet.{u}} [D.Quasicategory] {a b : D _⦋0⦌}

omit [D.Quasicategory] in
private theorem isFinal_coneSliceVertex' {K : SSet.{u}} {p : K ⟶ D}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ D}
    (hq : simplicialJoinInr _ _ ≫ q = p) (hlim : IsLimitDiagram q) :
    IsFinal (simplicialOvercategory p) (coneSliceVertex q hq) := by
  subst hq; exact hlim

private theorem isFinal_map_iso {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (e : A ≅ B) {v : A _⦋0⦌} (hv : IsFinal A v) :
    IsFinal B (e.hom.app (op ⦋0⦌) v) := by
  have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e.hom
    (categoricalEquivalences.of_isIso e.hom)
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq v).2
      ((SimplicialMap.isHFinal_iff_isFinal _).2 hv))

private theorem eqToHom_match1 {𝒞 : Type*} [Category 𝒞]
    {x a b y : 𝒞} (u u' : a ⟶ b) (hu : u = u')
    (p0 : x = a) (p1 : b = y) (q0 : x = a) (q1 : b = y) :
    eqToHom p0 ≫ u ≫ eqToHom p1 = eqToHom q0 ≫ u' ≫ eqToHom q1 := by
  subst p0 p1 hu; rfl

private theorem eqToHom_match3 {𝒞 : Type*} [Category 𝒞]
    {x a b c d e f' y₁ z₁ z₂ w : 𝒞}
    (u₁ : a ⟶ b) (u₂ u₂' : c ⟶ d) (u₃ : e ⟶ f') (hu₂ : u₂ = u₂')
    (p0 : x = a) (p1 : b = c) (p2 : d = e) (p3 : f' = w)
    (q0 : x = a) (q1 : b = y₁) (q2 : y₁ = c) (q3 : d = z₁) (q4 : z₁ = z₂) (q5 : z₂ = e) (q6 : f' = w) :
    eqToHom p0 ≫ u₁ ≫ eqToHom p1 ≫ u₂ ≫ eqToHom p2 ≫ u₃ ≫ eqToHom p3 =
      (eqToHom q0 ≫ u₁ ≫ eqToHom q1) ≫ (eqToHom q2 ≫ u₂') ≫
        (eqToHom q3 ≫ eqToHom q4 ≫ eqToHom q5 ≫ u₃ ≫ eqToHom q6) := by
  subst p0 p1 p2 p3 q1 q4 q5 hu₂; simp

private theorem mapHomotopyCategory_comp2_congr {A B E : SSet.{u}}
    (F : A ⟶ B) (H : B ⟶ E) (K : A ⟶ E) (h : F ≫ H = K)
    {x y : A _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory H).map ((mapHomotopyCategory F).map φ) =
      eqToHom (congrArg (fun M : A ⟶ E ↦ HomotopyCategory.mk (M.app (op ⦋0⦌) x)) h) ≫
      (mapHomotopyCategory K).map φ ≫
      eqToHom (congrArg (fun M : A ⟶ E ↦ HomotopyCategory.mk (M.app (op ⦋0⦌) y)) h.symm) := by
  rw [← mapHomotopyCategory_comp_apply F H]
  exact mapHomotopyCategory_congr_eq h φ

set_option backward.isDefEq.respectTransparency false in
private theorem mapHomotopyCategory_comp3_congr {A B C E : SSet.{u}}
    (F : A ⟶ B) (G : B ⟶ C) (H : C ⟶ E) (K : A ⟶ E) (h : F ≫ G ≫ H = K)
    {x y : A _⦋0⦌} (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    (mapHomotopyCategory H).map ((mapHomotopyCategory G).map ((mapHomotopyCategory F).map φ)) =
      eqToHom (congrArg (fun M : A ⟶ E ↦ HomotopyCategory.mk (M.app (op ⦋0⦌) x)) h) ≫
      (mapHomotopyCategory K).map φ ≫
      eqToHom (congrArg (fun M : A ⟶ E ↦ HomotopyCategory.mk (M.app (op ⦋0⦌) y)) h.symm) := by
  rw [← mapHomotopyCategory_comp_apply G H, ← mapHomotopyCategory_comp_apply F (G ≫ H)]
  exact mapHomotopyCategory_congr_eq h φ

private theorem sourceOver_quasicategory (e : Edge a b) (i : ℕ) :
    (hemisphereSource e i).Quasicategory := by
  let : InnerFibration (pullback.snd (simplicialOvercategoryRestrict (lowerSphere i)
      (SSet.comp_const (lowerSphere i) b)) (cylinderTop e (Lower i))) := by
    let : Mono (lowerSphere.{u} i) := lowerSphere_mono i
    exact (innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
      (rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryRestrict _ _))))
  exact quasicategory_of_innerFibration (pullback.snd _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Isolated target-basepoint comparison parameterized by an abstract `tComp`, avoiding any
unfolding of `targetRepresentableComparisonData` during `isDefEq`. -/
private theorem targetPoint_compare_hemi (e : Edge a b) (B : ArrowConeBundle e) (i : ℕ)
    {w : (boundarySlice e) _⦋0⦌}
    (tComp : targetOver e i ⟶ pointRepresentable w)
    (t_w : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id w))))
    (t₃t : IsTerminal (HomotopyCategory.mk (tComp.left.app (op ⦋0⦌)
      ((hemiTgtOverIso e i).hom.app (op ⦋0⦌)
        (coneSliceVertex (B.hemiTgt i).cone (B.hemiTgt i).base_eq))))) :
    let proj := boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let cTgt := coneSliceVertex (B.hemiTgt i).cone (B.hemiTgt i).base_eq
    let v₂ : (targetOver e i).left _⦋0⦌ := (hemiTgtOverIso e i).hom.app (op ⦋0⦌) cTgt
    let α₃ := t₃t.uniqueUpToIso t_w
    let tIsoS : HomotopyCategory.mk ((targetOver e i).hom.app (op ⦋0⦌) v₂) ≅
        HomotopyCategory.mk w :=
      eqToIso (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app tComp.w (op ⦋0⦌)) v₂).symm) ≪≫
        (mapHomotopyCategory (pointRepresentable w).hom).mapIso α₃ ≪≫
        eqToIso (congrArg HomotopyCategory.mk (pointProjection_vertex (Edge.id w)))
    let hTgtVertex : proj.app (op ⦋0⦌) ((targetOver e i).hom.app (op ⦋0⦌) v₂) = B.hemiTgtVertex i := by
      have hBase : (targetOver e i).hom ≫ proj = hemisphereTargetEvaluation e i ≫ edgeSourceSlice e := by
        change (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) ≫
          ((nativeBaseIso e).hom ≫ edgeSourceSlice e) = _
        rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
      change ((hemiTgtOverIso e i).hom ≫ (targetOver e i).hom ≫ proj).app (op ⦋0⦌) cTgt = _
      rw [hBase, hemiTgtOverIso_comp_targetEval e i]; rfl
    let tHemi : HomotopyCategory.mk (B.hemiTgtVertex i) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) w) :=
      eqToIso (congrArg HomotopyCategory.mk hTgtVertex.symm) ≪≫
        (mapHomotopyCategory proj).mapIso tIsoS
    ∃ eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀),
      eId.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e i ≫ tComp)).map proj) ≫
          tHemi.inv =
        (B.hemiTgt i).basePointHom (hemiTgtBase i) (hemiTgtBase_proj i) := by
  intro proj a₀ cTgt v₂ α₃ tIsoS hTgtVertex tHemi
  let eTgt := hemiTgtOverIso e i
  let : (hemisphereTarget e i).Quasicategory := targetOver_quasicategory e i
  let : (targetOver e i).left.Quasicategory := targetOver_quasicategory e i
  let : (pointRepresentable w).left.Quasicategory := quasicategory_simplicialOvercategory _
  let Mproj := mapHomotopyCategory proj
  let E_tgt := simplicialOvercategoryRestrict (SSet.const (hemiTgtBase i))
    (const_edgeDiagram_eq e (hemiTgtBase i) (hemiTgtBase_proj i))
  let Q : hemisphereTarget e i ⟶ pointSlice D a := (targetOver e i).hom ≫ proj
  have hTgtEval : eTgt.hom ≫ Q = E_tgt := by
    have hBase : (targetOver e i).hom ≫ proj = hemisphereTargetEvaluation e i ≫ edgeSourceSlice e := by
      change (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    change eTgt.hom ≫ (targetOver e i).hom ≫ proj = E_tgt
    rw [hBase]
    exact hemiTgtOverIso_comp_targetEval e i
  let tE_src := (isTerminal_of_categoricalEquivalence
    (categoricalEquivalences.of_isIso (nativeBaseIso e).hom)
    (overcategoryVertex_id_final (overcategoryVertex e))).some
  have hEdgeConstFinal : IsFinal (simplicialOvercategory (edgeSimplex e)) (edgeConstVertex e) := by
    have hCat := categoricalEquivalences_of_trivialKanFibrations (edgeSourceSlice_trivialKanFibrations e)
    have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat
    refine (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq _).1 ?_)
    rw [edgeSourceSlice_edgeConstVertex]
    exact (SimplicialMap.isHFinal_iff_isFinal _).2 (overcategoryVertex_id_final a)
  let tE_const := ((SimplicialMap.isHFinal_iff_isFinal _).2 hEdgeConstFinal).isTerminal_homotopyCategory.some
  let γ : HomotopyCategory.mk ((nativeBaseIso e).hom.app (op ⦋0⦌) a₀) ≅
      HomotopyCategory.mk (edgeConstVertex e) := tE_src.uniqueUpToIso tE_const
  let eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
      HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀) :=
    eqToIso (congrArg HomotopyCategory.mk (edgeSourceSlice_edgeConstVertex e).symm) ≪≫
      ((mapHomotopyCategory (edgeSourceSlice e)).mapIso γ).symm
  refine ⟨eId, ?_⟩
  have hPtEq :
      homMk ((representedEdge (targetPointFamily (a := a₀) e i ≫ tComp)).map proj) =
        eId.inv ≫ (B.hemiTgt i).basePointHom (hemiTgtBase i) (hemiTgtBase_proj i) ≫ tHemi.hom := by
    have hRep := homMk_representedEdge_eq_map_terminal
      (targetPointFamily (a := a₀) e i ≫ tComp) t_w
    let cConst := coneSliceVertex (constEdgeCone e (arrowShapeProj (equatorUpper i)))
      (inr_constEdgeCone e (arrowShapeProj (equatorUpper i)))
    let tC := (isTerminal_coneSliceVertex (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit).some
    have hObj0 : (targetPointFamily (a := a₀) e i).left.app (op ⦋0⦌)
        (overcategoryVertex (Edge.id a₀)) =
        (hemisphereTargetPoint e i).app (op ⦋0⦌) ((nativeBaseIso e).hom.app (op ⦋0⦌) a₀) :=
      congrArg (fun z ↦ (hemisphereTargetPoint e i).app (op ⦋0⦌)
        ((nativeBaseIso e).hom.app (op ⦋0⦌) z)) (pointProjection_vertex (Edge.id a₀))
    let β : HomotopyCategory.mk ((targetPointFamily (a := a₀) e i).left.app (op ⦋0⦌)
          (overcategoryVertex (Edge.id a₀))) ⟶ HomotopyCategory.mk v₂ :=
      eqToHom (congrArg HomotopyCategory.mk hObj0) ≫
        (mapHomotopyCategory (hemisphereTargetPoint e i)).map γ.hom ≫
        eqToHom (congrArg HomotopyCategory.mk (hemisphereTargetPoint_edgeConstVertex e i)) ≫
        (mapHomotopyCategory eTgt.hom).map (tC.from (HomotopyCategory.mk cConst))
    have hFromPt :
        t_w.from (HomotopyCategory.mk ((targetPointFamily (a := a₀) e i ≫ tComp).left.app (op ⦋0⦌)
          (overcategoryVertex (Edge.id a₀)))) =
        (mapHomotopyCategory tComp.left).map β ≫ α₃.hom :=
      t_w.hom_ext _ _
    rw [hFromPt, (mapHomotopyCategory (pointRepresentable w).hom).map_comp] at hRep
    have hMapPt := congrArg Mproj.map hRep
    have hTQ : tComp.left ≫ (pointRepresentable w).hom ≫ proj = Q := by
      rw [← Category.assoc tComp.left, tComp.w]
    have hβProj := mapHomotopyCategory_comp3_congr tComp.left (pointRepresentable w).hom proj Q hTQ β
    have hQ1 : hemisphereTargetPoint e i ≫ Q = edgeSourceSlice e := by
      change hemisphereTargetPoint e i ≫
        (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) ≫
          (nativeBaseIso e).hom ≫ edgeSourceSlice e = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (hemisphereTargetPoint e i), hemisphereTargetPoint_evaluation,
        Category.id_comp]
    have hQΓ := mapHomotopyCategory_comp2_congr (hemisphereTargetPoint e i) Q (edgeSourceSlice e) hQ1 γ.hom
    have hQC := mapHomotopyCategory_comp2_congr eTgt.hom Q E_tgt hTgtEval
      (tC.from (HomotopyCategory.mk cConst))
    have hQβ :
        (mapHomotopyCategory Q).map β =
        eqToHom (congrArg HomotopyCategory.mk ((congrArg (Q.app (op ⦋0⦌)) hObj0).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app hQ1 (op ⦋0⦌)) _))) ≫
        (mapHomotopyCategory (edgeSourceSlice e)).map γ.hom ≫
        eqToHom (congrArg HomotopyCategory.mk ((ConcreteCategory.congr_hom (NatTrans.congr_app hQ1.symm (op ⦋0⦌)) _).trans
          ((congrArg (Q.app (op ⦋0⦌)) (hemisphereTargetPoint_edgeConstVertex e i)).trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hTgtEval (op ⦋0⦌)) _)))) ≫
        (mapHomotopyCategory E_tgt).map (tC.from (HomotopyCategory.mk cConst)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (NatTrans.congr_app hTgtEval.symm (op ⦋0⦌)) _)) := by
      dsimp only [β]
      rw [(mapHomotopyCategory Q).map_comp, (mapHomotopyCategory Q).map_comp,
        (mapHomotopyCategory Q).map_comp, eqToHom_map, eqToHom_map, hQΓ, hQC]
      simp only [Category.assoc, eqToHom_trans_assoc]
    rw [← mapHomotopyCategory_map_homMk proj (representedEdge (targetPointFamily (a := a₀) e i ≫ tComp)),
      hMapPt, Mproj.map_comp, Mproj.map_comp, Mproj.map_comp, eqToHom_map, eqToHom_map, hβProj, hQβ]
    simp only [Category.assoc, eqToHom_trans_assoc]
    dsimp only [eId, tHemi, tIsoS, EdgeLimitCone.basePointHom, edgeConeBasePoint, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      eqToIso.hom, eqToIso.inv]
    simp only [(mapHomotopyCategory proj).map_comp, eqToHom_map, Category.assoc]
    have hFromEq : tC.from (HomotopyCategory.mk cConst) =
        (isTerminal_coneSliceVertex (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit).some.from
          (HomotopyCategory.mk cConst) := tC.hom_ext _ _
    have hM3 := eqToHom_match3
      ((mapHomotopyCategory (edgeSourceSlice e)).map γ.hom)
      ((mapHomotopyCategory E_tgt).map (tC.from (HomotopyCategory.mk cConst)))
      ((mapHomotopyCategory E_tgt).map
        ((isTerminal_coneSliceVertex (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit).some.from
          (HomotopyCategory.mk cConst)))
      ((mapHomotopyCategory proj).map ((mapHomotopyCategory (pointRepresentable w).hom).map α₃.hom))
      (congrArg (mapHomotopyCategory E_tgt).map hFromEq)
      rfl
      (by
        change HomotopyCategory.mk ((edgeSourceSlice e).app (op ⦋0⦌) (edgeConstVertex e)) =
          HomotopyCategory.mk (E_tgt.app (op ⦋0⦌) cConst)
        exact congrArg HomotopyCategory.mk ((edgeSourceSlice_edgeConstVertex e).trans
          (edgeConeEval_constEdgeCone e (hemiTgtBase i) (hemiTgtBase_proj i)).symm))
      (congrArg HomotopyCategory.mk (hTgtVertex.symm.trans (congrArg (proj.app (op ⦋0⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app tComp.w (op ⦋0⦌)) v₂).symm)))
      (congrArg HomotopyCategory.mk (congrArg (proj.app (op ⦋0⦌)) (pointProjection_vertex (Edge.id w))))
      rfl
      (congrArg HomotopyCategory.mk (edgeSourceSlice_edgeConstVertex e))
      (congrArg HomotopyCategory.mk (edgeConeEval_constEdgeCone e (hemiTgtBase i) (hemiTgtBase_proj i)).symm)
      (congrArg HomotopyCategory.mk hTgtVertex.symm)
      (congrArg HomotopyCategory.mk (congrArg (proj.app (op ⦋0⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app tComp.w (op ⦋0⦌)) v₂).symm))
      rfl
      (congrArg HomotopyCategory.mk (congrArg (proj.app (op ⦋0⦌)) (pointProjection_vertex (Edge.id w))))
    simpa only [eqToHom_refl, Category.id_comp, Category.assoc] using hM3
  rw [hPtEq, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- Restriction of the upper-hemisphere cone to the composite sphere cone. -/
private noncomputable abbrev hemiToDomI (e : Edge a b) (B : ArrowConeBundle e) (i : ℕ) :=
  (B.hemiTgt i).res (B.dom i) (domToHemiTgt i)
    (by unfold domToHemiTgt; exact arrowShapeMap_proj _ _ _)
    (hemiTgtBase i) (hemiTgtBase_proj i) (domBase i) (domBase_proj i) (domToHemiTgt_base i)

/-- Restriction of the source sphere cone along the finite hemisphere diagram. -/
private noncomputable abbrev domToHemiJ (e : Edge a b) (B : ArrowConeBundle e) (i : ℕ) :=
  (B.dom (i + 1)).res (B.hemiSrc i) (hemiSrcToDom i)
    (by unfold hemiSrcToDom; exact arrowShapeMap_proj _ _ _)
    (domBase (i + 1)) (domBase_proj (i + 1)) (hemiSrcBase i) (hemiSrcBase_proj i)
    (hemiSrcToDom_base i)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Pre-truncation geometric comparison in `pointSlice D a`:**
for any edge `e : Edge a b` in a quasicategory `D`, any `ArrowConeBundle e`, any degree `i : ℕ`,
and any `τ`, `P`, `υ`, projecting `nativeBoundaryEdge e i τ P υ` along `boundarySliceToSource e`
agrees in `ho(pointSlice D a)` with `B.rawδ i` via explicit comparison isomorphisms `sIso` and
`tIso`, where `tIso` also intertwines the constant upper-hemisphere point
`nativeBoundaryTargetPoint` with `(B.fibJoin i).basePointHom`. -/
private theorem nativeBoundaryEdge_compare_rawδ_with_incident (e : Edge a b) (B : ArrowConeBundle e) (i : ℕ)
    (τ : SphereTruncation b (i + 1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    let proj := boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
      (sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (i + 1)))
      (tIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (B.fibJoinVertex i))
      (sHemi : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.hemiSrcVertex i))
      (tHemi : HomotopyCategory.mk (B.hemiTgtVertex i) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation))),
      homMk ((nativeBoundaryEdge e i τ P υ).map proj) ≫ tIso.hom = sIso.hom ≫ B.rawδ i ∧
      eId.hom ≫ homMk ((nativeBoundaryTargetPoint e i υ a₀).map proj) ≫ tIso.hom =
        (B.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i) ∧
      tHemi.inv ≫ hemiToDomI e B i = tIso.hom ≫ B.rawI i ∧
      domToHemiJ e B i ≫ sHemi.inv ≫ sIso.hom = B.rawJ (i + 1) ∧
      (∀ m : pointRepresentable a₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        (m ≫ nativeBoundarySourceComparison e i τ P).left =
          (pointRepresentable a₀).hom ≫ (nativeBaseIso e).hom ≫ hemisphereSourcePoint e i →
        eId.hom ≫ homMk ((representedEdge m).map proj) ≫ sIso.hom =
          (B.pull (i + 1)).basePointHom (pullBase (i + 1)) (pullBase_proj (i + 1))) := by
  intro proj a₀
  -- Step 1: Identify `sourceOver e i` and `targetOver e i` as quasicategories with final vertices
  -- transported from `(B.hemiSrc i).cone` and `(B.hemiTgt i).cone`.
  let eSrc := hemiSrcOverIso e i
  let eTgt := hemiTgtOverIso e i
  let : (hemisphereSource e i).Quasicategory := sourceOver_quasicategory e i
  let : (hemisphereTarget e i).Quasicategory := targetOver_quasicategory e i
  let : (sourceOver e i).left.Quasicategory := sourceOver_quasicategory e i
  let : (targetOver e i).left.Quasicategory := targetOver_quasicategory e i
  let : (pointRepresentable (overcategoryVertex P.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (pointRepresentable (overcategoryVertex υ.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  let cSrc := coneSliceVertex (B.hemiSrc i).cone (B.hemiSrc i).base_eq
  let cTgt := coneSliceVertex (B.hemiTgt i).cone (B.hemiTgt i).base_eq
  let v₁ : (sourceOver e i).left _⦋0⦌ := eSrc.hom.app (op ⦋0⦌) cSrc
  let v₂ : (targetOver e i).left _⦋0⦌ := eTgt.hom.app (op ⦋0⦌) cTgt
  have hv₁ : IsFinal (sourceOver e i).left v₁ :=
    isFinal_map_iso eSrc (isFinal_coneSliceVertex' (B.hemiSrc i).base_eq (B.hemiSrc i).isLimit)
  have hv₂ : IsFinal (targetOver e i).left v₂ :=
    isFinal_map_iso eTgt (isFinal_coneSliceVertex' (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit)
  let t₂ : IsTerminal (HomotopyCategory.mk v₂) :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 hv₂).isTerminal_homotopyCategory.some
  let r : sourceOver e i ⟶ targetOver e i := Over.homMk (hemisphereRestriction e i) (by
    change _ ≫ (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) =
      hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv
    rw [← Category.assoc, hemisphereRestriction_evaluation])
  let sComp := (sourceRepresentableComparisonData e i τ P).val
  let tComp := (targetRepresentableComparisonData e i υ).val
  -- Step 2: Apply the three-step terminal factorization to `nativeBoundaryRepresentableMap`.
  let t₁ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hv₁).isTerminal_homotopyCategory.some
  let t₁s := (isTerminal_of_categoricalEquivalence
    (sourceRepresentableComparisonData e i τ P).property
    (overcategoryVertex_id_final (overcategoryVertex P.evaluation))).some
  let t_υ := (isTerminal_overcategoryVertex_id (overcategoryVertex υ.evaluation)).some
  let t₃t := (isTerminal_of_categoricalEquivalence
    (targetRepresentableComparisonData e i υ).property hv₂).some
  have hFac := homMk_representedEdge_factor_three sComp r tComp t₁ t₁s t₂ t_υ t₃t
  let α₁ := t₁s.uniqueUpToIso t₁
  let α₃ := t₃t.uniqueUpToIso t_υ
  let sIsoS : HomotopyCategory.mk (overcategoryVertex P.evaluation) ≅
      HomotopyCategory.mk ((sourceOver e i).hom.app (op ⦋0⦌) v₁) :=
    eqToIso (congrArg HomotopyCategory.mk (by
      have hsW := ConcreteCategory.congr_hom (NatTrans.congr_app sComp.w (op ⦋0⦌))
        (overcategoryVertex (Edge.id (overcategoryVertex P.evaluation)))
      exact (pointProjection_vertex (Edge.id _)).symm.trans hsW.symm)) ≪≫
      (mapHomotopyCategory (sourceOver e i).hom).mapIso α₁
  let tIsoS : HomotopyCategory.mk ((targetOver e i).hom.app (op ⦋0⦌) v₂) ≅
      HomotopyCategory.mk (overcategoryVertex υ.evaluation) :=
    eqToIso (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app tComp.w (op ⦋0⦌)) v₂).symm) ≪≫
      (mapHomotopyCategory (pointRepresentable (overcategoryVertex υ.evaluation)).hom).mapIso α₃ ≪≫
      eqToIso (congrArg HomotopyCategory.mk (pointProjection_vertex (Edge.id _)))
  -- Step 3: Project along `proj = boundarySliceToSource e` and match the middle term with `hemiSrc.res hemiTgt`.
  have hSrcEval : eSrc.hom ≫ (sourceOver e i).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiSrcBase i))
        (const_edgeDiagram_eq e (hemiSrcBase i) (hemiSrcBase_proj i)) := by
    have hBase : (sourceOver e i).hom ≫ proj = hemisphereSourceEvaluation e i ≫ edgeSourceSlice e := by
      change (hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact hemiSrcOverIso_comp_sourceEval e i
  have hTgtEval : eTgt.hom ≫ (targetOver e i).hom ≫ proj =
      simplicialOvercategoryRestrict (SSet.const (hemiTgtBase i))
        (const_edgeDiagram_eq e (hemiTgtBase i) (hemiTgtBase_proj i)) := by
    have hBase : (targetOver e i).hom ≫ proj = hemisphereTargetEvaluation e i ≫ edgeSourceSlice e := by
      change (hemisphereTargetEvaluation e i ≫ (nativeBaseIso e).inv) ≫
        ((nativeBaseIso e).hom ≫ edgeSourceSlice e) = _
      rw [Category.assoc, ← Category.assoc (nativeBaseIso e).inv, Iso.inv_hom_id, Category.id_comp]
    rw [hBase]
    exact hemiTgtOverIso_comp_targetEval e i
  have hSrcVertex : proj.app (op ⦋0⦌) ((sourceOver e i).hom.app (op ⦋0⦌) v₁) = B.hemiSrcVertex i := by
    change (eSrc.hom ≫ (sourceOver e i).hom ≫ proj).app (op ⦋0⦌) cSrc = _
    rw [hSrcEval]; rfl
  have hTgtVertex : proj.app (op ⦋0⦌) ((targetOver e i).hom.app (op ⦋0⦌) v₂) = B.hemiTgtVertex i := by
    change (eTgt.hom ≫ (targetOver e i).hom ≫ proj).app (op ⦋0⦌) cTgt = _
    rw [hTgtEval]; rfl
  let Mproj := mapHomotopyCategory proj
  let sHemi : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk (B.hemiSrcVertex i) :=
    Mproj.mapIso sIsoS ≪≫ eqToIso (congrArg HomotopyCategory.mk hSrcVertex)
  let tHemi : HomotopyCategory.mk (B.hemiTgtVertex i) ≅
      HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) :=
    eqToIso (congrArg HomotopyCategory.mk hTgtVertex.symm) ≪≫ Mproj.mapIso tIsoS
  let R_hemi := simplicialOvercategoryRestrict (hemiTgtToHemiSrc i)
    (edgeDiagram_precomp e _ (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _))
  let E_tgt := simplicialOvercategoryRestrict (SSet.const (hemiTgtBase i))
    (const_edgeDiagram_eq e (hemiTgtBase i) (hemiTgtBase_proj i))
  have hMiddle :
      eqToHom (congrArg HomotopyCategory.mk hSrcVertex.symm) ≫
        Mproj.map (eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app r.w (op ⦋0⦌)) v₁).symm) ≫
          (mapHomotopyCategory (targetOver e i).hom).map
            (t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hTgtVertex) =
      (B.hemiSrc i).res (B.hemiTgt i) (hemiTgtToHemiSrc i)
        (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
        (hemiSrcBase i) (hemiSrcBase_proj i) (hemiTgtBase i) (hemiTgtBase_proj i)
        (hemiTgtToHemiSrc_base i) := by
    let tC := (isTerminal_coneSliceVertex (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit).some
    have hObjR : r.left.app (op ⦋0⦌) v₁ = eTgt.hom.app (op ⦋0⦌) (R_hemi.app (op ⦋0⦌) cSrc) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (hemiSrcOverIso_comp_hemisphereRestriction e i) (op ⦋0⦌)) cSrc
    have hFromR :
        t₂.from (HomotopyCategory.mk (r.left.app (op ⦋0⦌) v₁)) =
        eqToHom (congrArg HomotopyCategory.mk hObjR) ≫
          (mapHomotopyCategory eTgt.hom).map (tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))) :=
      t₂.hom_ext _ _
    rw [Mproj.map_comp, eqToHom_map, hFromR, (mapHomotopyCategory (targetOver e i).hom).map_comp,
      eqToHom_map, Mproj.map_comp, eqToHom_map]
    have hComp :
        Mproj.map ((mapHomotopyCategory (targetOver e i).hom).map
            ((mapHomotopyCategory eTgt.hom).map
              (tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))))) =
          eqToHom (congrArg (fun K : simplicialOvercategory (edgeDiagram e
                (arrowShapeProj (equatorUpper i))) ⟶ pointSlice D a ↦
              HomotopyCategory.mk (K.app (op ⦋0⦌) (R_hemi.app (op ⦋0⦌) cSrc)))
            hTgtEval) ≫
          (mapHomotopyCategory E_tgt).map
            (tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))) ≫
          eqToHom (congrArg (fun K : simplicialOvercategory (edgeDiagram e
                (arrowShapeProj (equatorUpper i))) ⟶ pointSlice D a ↦
              HomotopyCategory.mk (K.app (op ⦋0⦌) cTgt))
            hTgtEval.symm) := by
      rw [← mapHomotopyCategory_comp_apply (targetOver e i).hom proj,
        ← mapHomotopyCategory_comp_apply eTgt.hom ((targetOver e i).hom ≫ proj)]
      exact mapHomotopyCategory_congr_eq hTgtEval _
    rw [hComp]
    dsimp only [EdgeLimitCone.res, edgeConeResMap]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
    have hFromEq : tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc)) =
        (isTerminal_coneSliceVertex (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit).some.from
          (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc)) := tC.hom_ext _ _
    have h1 := eqToHom_match1
      ((mapHomotopyCategory E_tgt).map (tC.from (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))))
      ((mapHomotopyCategory E_tgt).map
        ((isTerminal_coneSliceVertex (B.hemiTgt i).base_eq (B.hemiTgt i).isLimit).some.from
          (HomotopyCategory.mk (R_hemi.app (op ⦋0⦌) cSrc))))
      (congrArg (mapHomotopyCategory E_tgt).map hFromEq)
      (by
        change HomotopyCategory.mk (B.hemiSrcVertex i) =
          HomotopyCategory.mk (E_tgt.app (op ⦋0⦌) (R_hemi.app (op ⦋0⦌) cSrc))
        exact congrArg HomotopyCategory.mk
          (edgeConeEval_restrict e (hemiTgtToHemiSrc i)
            (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (B.hemiSrc i).cone (B.hemiSrc i).base_eq
            (hemiTgtBase i) (hemiTgtBase_proj i) (hemiSrcBase i) (hemiSrcBase_proj i)
            (hemiTgtToHemiSrc_base i)).symm)
      rfl
      (by
        change HomotopyCategory.mk (B.hemiSrcVertex i) =
          HomotopyCategory.mk (E_tgt.app (op ⦋0⦌) (R_hemi.app (op ⦋0⦌) cSrc))
        exact congrArg HomotopyCategory.mk
          (edgeConeEval_restrict e (hemiTgtToHemiSrc i)
            (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (B.hemiSrc i).cone (B.hemiSrc i).base_eq
            (hemiTgtBase i) (hemiTgtBase_proj i) (hemiSrcBase i) (hemiSrcBase_proj i)
            (hemiTgtToHemiSrc_base i)).symm)
      rfl
    simpa only [eqToHom_refl, Category.comp_id] using h1
  have hNativeEq :
      homMk ((nativeBoundaryEdge e i τ P υ).map proj) =
        sHemi.hom ≫
          (B.hemiSrc i).res (B.hemiTgt i) (hemiTgtToHemiSrc i)
            (by unfold hemiTgtToHemiSrc; exact arrowShapeMap_proj _ _ _)
            (hemiSrcBase i) (hemiSrcBase_proj i) (hemiTgtBase i) (hemiTgtBase_proj i)
            (hemiTgtToHemiSrc_base i) ≫
        tHemi.hom := by
    have hMap := congrArg Mproj.map hFac
    rw [Mproj.map_comp, Mproj.map_comp, Mproj.map_comp] at hMap
    change Mproj.map (homMk (representedEdge (sComp ≫ r ≫ tComp))) = _
    rw [hMap, ← hMiddle]
    dsimp only [sHemi, tHemi, sIsoS, tIsoS, α₁, α₃, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Category.assoc, Mproj.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- Step 4: Combine with `hemiSrcToPullIso`, `fibArrowToHemiTgtIso`, `fibJoinToArrowIso`.
  let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk (B.pullVertex (i + 1)) :=
    sHemi ≪≫ B.hemiSrcToPullIso i
  let tIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) ≅
      HomotopyCategory.mk (B.fibJoinVertex i) :=
    tHemi.symm ≪≫ (B.fibArrowToHemiTgtIso i).symm ≪≫ (B.fibJoinToArrowIso i).symm
  have hMain : homMk ((nativeBoundaryEdge e i τ P υ).map proj) ≫ tIso.hom = sIso.hom ≫ B.rawδ i := by
    rw [hNativeEq]
    dsimp only [sIso, tIso, ArrowConeBundle.rawδ, Iso.trans_hom, Iso.symm_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  -- Step 5: Prove target basepoint compatibility for `tIso` via `targetPoint_compare_hemi`.
  obtain ⟨eId, hPtHemi⟩ := targetPoint_compare_hemi e B i tComp t_υ t₃t
  have hPt :
      eId.hom ≫ homMk ((nativeBoundaryTargetPoint e i υ a₀).map proj) ≫ tIso.hom =
        (B.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i) := by
    dsimp only [tIso, Iso.trans_hom, Iso.symm_hom]
    rw [← Category.assoc (homMk ((nativeBoundaryTargetPoint e i υ a₀).map proj)),
      ← Category.assoc eId.hom, ← Category.assoc eId.hom, Category.assoc eId.hom]
    change (eId.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e i ≫ tComp)).map proj) ≫
      tHemi.inv) ≫ (B.fibArrowToHemiTgtIso i).inv ≫ (B.fibJoinToArrowIso i).inv = _
    rw [hPtHemi]
    have h1 : (B.hemiTgt i).basePointHom (hemiTgtBase i) (hemiTgtBase_proj i) ≫
        (B.fibArrowToHemiTgtIso i).inv =
        (B.fibArrow i).basePointHom (fibArrowBase i) (fibArrowBase_proj i) := by
      rw [Iso.comp_inv_eq]
      dsimp only [ArrowConeBundle.fibArrowToHemiTgtIso, asIso_hom, EdgeLimitCone.res,
        EdgeLimitCone.basePointHom]
      exact (edgeConeBasePoint_comp_resMap e _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    have h2 : (B.fibArrow i).basePointHom (fibArrowBase i) (fibArrowBase_proj i) ≫
        (B.fibJoinToArrowIso i).inv =
        (B.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i) := by
      rw [Iso.comp_inv_eq]
      dsimp only [ArrowConeBundle.fibJoinToArrowIso, asIso_hom, EdgeLimitCone.res,
        EdgeLimitCone.basePointHom]
      exact (edgeConeBasePoint_comp_resMap e _ _ _ _ _ _ _ _ _ _ _ _ _).symm
    rw [← Category.assoc, h1, h2]
  refine ⟨eId, sIso, tIso, sHemi, tHemi, hMain, hPt, ?_, ?_, ?_⟩
  · dsimp only [tIso, ArrowConeBundle.rawI, Iso.trans_hom, Iso.symm_hom, hemiToDomI]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · have hJ : B.rawJ (i + 1) ≫ (B.hemiSrcToPullIso i).inv = domToHemiJ e B i := by
      rw [Iso.comp_inv_eq]
      dsimp only [ArrowConeBundle.rawJ, ArrowConeBundle.hemiSrcToPullIso, asIso_hom,
        EdgeLimitCone.res, domToHemiJ]
      rw [edgeConeResMap_comp]
      exact (edgeConeResMap_congr e _ _ _ _ _ (pullToHemiSrc_comp_hemiSrcToDom i)
        _ _ _ _ _ _ _ _).symm
    dsimp only [sIso, Iso.trans_hom]
    rw [Iso.inv_hom_id_assoc, ← hJ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro m hm
    let j := overcategoryVertex (Edge.id a₀)
    let Q : hemisphereSource e i ⟶ pointSlice D a := (sourceOver e i).hom ≫ proj
    let E := simplicialOvercategoryRestrict (SSet.const (hemiSrcBase i))
      (const_edgeDiagram_eq e (hemiSrcBase i) (hemiSrcBase_proj i))
    let cConst := coneSliceVertex (constEdgeCone e (arrowShapeProj (lowerSphere i)))
      (inr_constEdgeCone e (arrowShapeProj (lowerSphere i)))
    let tC := (isTerminal_coneSliceVertex (B.hemiSrc i).base_eq (B.hemiSrc i).isLimit).some
    let aE := (nativeBaseIso e).hom.app (op ⦋0⦌) a₀
    have hEdgeConstFinal : IsFinal (simplicialOvercategory (edgeSimplex e)) (edgeConstVertex e) := by
      have hCat := categoricalEquivalences_of_trivialKanFibrations (edgeSourceSlice_trivialKanFibrations e)
      have hEq := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hCat
      refine (SimplicialMap.isHFinal_iff_isFinal _).1
        ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hEq _).1 ?_)
      rw [edgeSourceSlice_edgeConstVertex]
      exact (SimplicialMap.isHFinal_iff_isFinal _).2 (overcategoryVertex_id_final a)
    let tE := ((SimplicialMap.isHFinal_iff_isFinal _).2 hEdgeConstFinal).isTerminal_homotopyCategory.some
    let γ := tE.from (HomotopyCategory.mk aE)
    have hStart : eId.hom ≫ (mapHomotopyCategory (edgeSourceSlice e)).map γ =
        eqToHom (congrArg HomotopyCategory.mk (edgeSourceSlice_edgeConstVertex e).symm) := by
      apply (cancel_mono (eqToHom
        (congrArg HomotopyCategory.mk (edgeSourceSlice_edgeConstVertex e)))).mp
      exact (isTerminal_overcategoryVertex_id a).some.hom_ext _ _
    have hObj : (m ≫ sComp).left.app (op ⦋0⦌) j =
        (hemisphereSourcePoint e i).app (op ⦋0⦌) aE := by
      change (m ≫ nativeBoundarySourceComparison e i τ P).left.app (op ⦋0⦌) j = _
      rw [hm]
      exact congrArg (fun z ↦ (hemisphereSourcePoint e i).app (op ⦋0⦌)
        ((nativeBaseIso e).hom.app (op ⦋0⦌) z)) (pointProjection_vertex (Edge.id a₀))
    have hT : t₁.from (HomotopyCategory.mk ((m ≫ sComp).left.app (op ⦋0⦌) j)) =
        eqToHom (congrArg HomotopyCategory.mk hObj) ≫
          (mapHomotopyCategory (hemisphereSourcePoint e i)).map γ ≫
          eqToHom (congrArg HomotopyCategory.mk (hemisphereSourcePoint_edgeConstVertex e i)) ≫
          (mapHomotopyCategory eSrc.hom).map (tC.from (HomotopyCategory.mk cConst)) :=
      t₁.hom_ext _ _
    have hQ : hemisphereSourcePoint e i ≫ Q = edgeSourceSlice e := by
      change hemisphereSourcePoint e i ≫
        (hemisphereSourceEvaluation e i ≫ (nativeBaseIso e).inv) ≫
          (nativeBaseIso e).hom ≫ edgeSourceSlice e = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (hemisphereSourcePoint e i), hemisphereSourcePoint_evaluation,
        Category.id_comp]
    have hM : homMk ((representedEdge m).map proj) ≫ sHemi.hom =
        eqToHom (congrArg HomotopyCategory.mk (by
          have hw := ConcreteCategory.congr_hom (NatTrans.congr_app (m ≫ sComp).w (op ⦋0⦌)) j
          exact congrArg (proj.app (op ⦋0⦌))
            ((pointProjection_vertex (Edge.id a₀)).symm.trans hw.symm))) ≫
          (mapHomotopyCategory Q).map
            (t₁.from (HomotopyCategory.mk ((m ≫ sComp).left.app (op ⦋0⦌) j))) ≫
          eqToHom (congrArg HomotopyCategory.mk hSrcVertex) := by
      have hRaw := homMk_representedEdge_comp_sourceIso m sComp t₁ t₁s
      have hMap := congrArg Mproj.map hRaw
      rw [Mproj.map_comp, Mproj.map_comp, eqToHom_map,
        ← mapHomotopyCategory_comp_apply (sourceOver e i).hom proj] at hMap
      rw [← mapHomotopyCategory_map_homMk proj (representedEdge m)]
      dsimp only [sHemi, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
      rw [← Category.assoc, hMap, Category.assoc]
    have hSrcPt : eId.hom ≫ homMk ((representedEdge m).map proj) ≫ sHemi.hom =
        (B.hemiSrc i).basePointHom (hemiSrcBase i) (hemiSrcBase_proj i) := by
      rw [hM, hT]
      simp only [(mapHomotopyCategory Q).map_comp, eqToHom_map, Category.assoc]
      rw [mapHomotopyCategory_comp2_congr (hemisphereSourcePoint e i) Q _ hQ γ,
        mapHomotopyCategory_comp2_congr eSrc.hom Q E hSrcEval]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc eId.hom, hStart]
      dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
      have hFrom : tC.from (HomotopyCategory.mk cConst) =
          (isTerminal_coneSliceVertex (B.hemiSrc i).base_eq (B.hemiSrc i).isLimit).some.from
            (HomotopyCategory.mk cConst) := tC.hom_ext _ _
      rw [hFrom]
      simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    dsimp only [sIso, Iso.trans_hom]
    rw [← Category.assoc (homMk ((representedEdge m).map proj)), ← Category.assoc, hSrcPt]
    dsimp only [ArrowConeBundle.hemiSrcToPullIso, asIso_hom, EdgeLimitCone.res, EdgeLimitCone.basePointHom]
    exact edgeConeBasePoint_comp_resMap e _ _ _ _ _ _ _ _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with the original restriction and its target point. -/
theorem nativeBoundaryEdge_compare_rawδ (e : Edge a b) (B : ArrowConeBundle e) (i : ℕ)
    (τ : SphereTruncation b (i + 1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    let proj := boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
      (sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (i + 1)))
      (tIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (B.fibJoinVertex i)),
      homMk ((nativeBoundaryEdge e i τ P υ).map proj) ≫ tIso.hom = sIso.hom ≫ B.rawδ i ∧
      eId.hom ≫ homMk ((nativeBoundaryTargetPoint e i υ a₀).map proj) ≫ tIso.hom =
        (B.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i) := by
  obtain ⟨eId, sIso, tIso, _, _, hδ, hPt, _, _, _⟩ :=
    nativeBoundaryEdge_compare_rawδ_with_incident e B i τ P υ
  exact ⟨eId, sIso, tIso, hδ, hPt⟩

/-- The original projection `triangleBoundaryProjection σ` equals `boundarySliceToSource` followed
by `triangleSliceEquiv h`. -/
theorem triangleBoundaryProjection_eq_comp_triangleSliceEquiv {X : SSet.{u}}
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    triangleBoundaryProjection σ =
      boundarySliceToSource (triangleEdgeInSlice σ) ≫ triangleSliceEquiv h := by
  have hMap :
      pointSliceMap (simplicialOvercategoryProjection (pointClass z)) (overcategoryVertex h) ≫
        eqToHom (congrArg (pointSlice X) (pointProjection_vertex h)) =
      triangleSliceEquiv h := by
    exact pointSliceMapTo_eq_change (simplicialOvercategoryProjection (pointClass z))
      (pointProjection_vertex h)
  rw [triangleBoundaryProjection, boundarySliceToSource, Category.assoc, hMap]

/-- Comparisons of the original evaluations with the finite source and target hemisphere limits
in the triangle's source slice. -/
structure TriangleHemisphereCharts {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (seq : RelativeHomotopySeq (triangleEdgeInSlice σ)) (i : ℕ)
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) where
  source : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
      (overcategoryVertex P.evaluation)) ≅
    (mapHomotopyCategory (triangleSliceEquiv h)).obj (HomotopyCategory.mk (seq.cones.hemiSrcVertex i))
  target : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
      (overcategoryVertex υ.evaluation)) ≅
    (mapHomotopyCategory (triangleSliceEquiv h)).obj (HomotopyCategory.mk (seq.cones.hemiTgtVertex i))

namespace TriangleHemisphereCharts

variable {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
  {f : Edge x y} {g : Edge y z} {h : Edge x z} {σ : Edge.CompStruct f g h}
  {seq : RelativeHomotopySeq (triangleEdgeInSlice σ)} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}

/-- The outgoing map of the original target model, given by restricting the target hemisphere
to the composite sphere. -/
noncomputable def outgoing (C : TriangleHemisphereCharts σ seq i P υ) :
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
      (overcategoryVertex υ.evaluation)) ⟶
    HomotopyCategory.mk (triangleRawCompVertex σ seq i) :=
  C.target.hom ≫ (mapHomotopyCategory (triangleSliceEquiv h)).map
    (hemiToDomI (triangleEdgeInSlice σ) seq.cones i)

/-- The incoming map into the original source model, given by restricting the composite sphere
to the source hemisphere. -/
noncomputable def incoming (C : TriangleHemisphereCharts σ seq i P υ) :
    HomotopyCategory.mk (triangleRawCompVertex σ seq (i + 1)) ⟶
    HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
      (overcategoryVertex P.evaluation)) :=
  (mapHomotopyCategory (triangleSliceEquiv h)).map
    (domToHemiJ (triangleEdgeInSlice σ) seq.cones i) ≫ C.source.inv

end TriangleHemisphereCharts

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- **Pre-truncation comparison in `pointSlice X x` for a composable triangle `σ`:**
`triangleBoundaryEdge σ i τ P υ` agrees with `triangleRawδ σ seq i` via explicit comparison
isomorphisms `sIso`, `tIso` in `ho(pointSlice X x)`, with `tIso` sending the constant upper
hemisphere point `triangleBoundaryTargetPoint` to the transported basepoint of `seq.cones.fibJoin i`. -/
private theorem triangleBoundaryEdge_compare_triangleRawδ_with_incident {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    (seq : RelativeHomotopySeq (triangleEdgeInSlice σ)) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (triangleRawPullVertex σ seq (i + 1)))
      (tIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
          (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (triangleRawRelVertex σ seq i))
      (C : TriangleHemisphereCharts σ seq i P υ),
      homMk (triangleBoundaryEdge σ i τ P υ) ≫ tIso.hom = sIso.hom ≫ triangleRawδ σ seq i ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫ tIso.hom =
        eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
          (mapHomotopyCategory (triangleSliceEquiv h)).map
            ((seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i)) ∧
      C.outgoing = tIso.hom ≫ triangleRawI σ seq i ∧
      C.incoming ≫ sIso.hom = triangleRawJ σ seq (i + 1) ∧
      (∀ m : pointRepresentable a₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        (m ≫ nativeBoundarySourceComparison (triangleEdgeInSlice σ) i τ P).left =
          (pointRepresentable a₀).hom ≫ (nativeBaseIso (triangleEdgeInSlice σ)).hom ≫
            hemisphereSourcePoint (triangleEdgeInSlice σ) i →
        eId.hom ≫ homMk ((representedEdge m).map (triangleBoundaryProjection σ)) ≫ sIso.hom =
          eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
            (mapHomotopyCategory (triangleSliceEquiv h)).map
              ((seq.cones.pull (i + 1)).basePointHom (pullBase (i + 1)) (pullBase_proj (i + 1)))) := by
  intro a₀
  obtain ⟨eIdZ, sIsoZ, tIsoZ, sHemi, tHemi, hMainZ, hPtZ, hIZ, hJZ, hSrcZ⟩ :=
    nativeBoundaryEdge_compare_rawδ_with_incident (triangleEdgeInSlice σ) seq.cones i τ P υ
  let MΦ := mapHomotopyCategory (triangleSliceEquiv h)
  have hProj := triangleBoundaryProjection_eq_comp_triangleSliceEquiv σ
  have hObjP : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation) =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  have hObjυ : (triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation) =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌)
          (overcategoryVertex υ.evaluation)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  have hObja₀ : (triangleBoundaryProjection σ).app (op ⦋0⦌) a₀ =
      (triangleSliceEquiv h).app (op ⦋0⦌)
        ((boundarySliceToSource (triangleEdgeInSlice σ)).app (op ⦋0⦌) a₀) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hProj (op ⦋0⦌)) _
  let eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀) :=
    eqToIso (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≪≫
      MΦ.mapIso eIdZ ≪≫ eqToIso (congrArg HomotopyCategory.mk hObja₀.symm)
  let sIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex P.evaluation)) ≅
      HomotopyCategory.mk (triangleRawPullVertex σ seq (i + 1)) :=
    eqToIso (congrArg HomotopyCategory.mk hObjP) ≪≫ MΦ.mapIso sIsoZ
  let tIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
        (overcategoryVertex υ.evaluation)) ≅
      HomotopyCategory.mk (triangleRawRelVertex σ seq i) :=
    eqToIso (congrArg HomotopyCategory.mk hObjυ) ≪≫ MΦ.mapIso tIsoZ
  have hEdgeB :
      homMk (triangleBoundaryEdge σ i τ P υ) =
        eqToHom (congrArg HomotopyCategory.mk hObjP) ≫
        MΦ.map (homMk ((nativeBoundaryEdge (triangleEdgeInSlice σ) i τ P υ).map
          (boundarySliceToSource (triangleEdgeInSlice σ)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hObjυ.symm) := by
    rw [mapHomotopyCategory_map_homMk]
    refine homMk_eq_of_edge_eq' hObjP hObjυ _ _ ?_
    change (triangleBoundaryProjection σ).app (op ⦋1⦌) _ =
      (boundarySliceToSource (triangleEdgeInSlice σ) ≫ triangleSliceEquiv h).app (op ⦋1⦌) _
    rw [hProj]
  have hEdgePt :
      homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) =
        eqToHom (congrArg HomotopyCategory.mk hObja₀) ≫
        MΦ.map (homMk ((nativeBoundaryTargetPoint (triangleEdgeInSlice σ) i υ a₀).map
          (boundarySliceToSource (triangleEdgeInSlice σ)))) ≫
        eqToHom (congrArg HomotopyCategory.mk hObjυ.symm) := by
    rw [mapHomotopyCategory_map_homMk]
    refine homMk_eq_of_edge_eq' hObja₀ hObjυ _ _ ?_
    change (triangleBoundaryProjection σ).app (op ⦋1⦌) _ =
      (boundarySliceToSource (triangleEdgeInSlice σ) ≫ triangleSliceEquiv h).app (op ⦋1⦌) _
    rw [hProj]
  let C : TriangleHemisphereCharts σ seq i P υ :=
    ⟨eqToIso (congrArg HomotopyCategory.mk hObjP) ≪≫ MΦ.mapIso sHemi,
      eqToIso (congrArg HomotopyCategory.mk hObjυ) ≪≫ MΦ.mapIso tHemi.symm⟩
  refine ⟨eId, sIso, tIso, C, ?_, ?_, ?_, ?_, ?_⟩
  · have hM := congrArg MΦ.map hMainZ
    rw [MΦ.map_comp, MΦ.map_comp] at hM
    rw [hEdgeB]
    dsimp only [sIso, tIso, triangleRawδ, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) hM
  · have hM := congrArg MΦ.map hPtZ
    rw [MΦ.map_comp, MΦ.map_comp] at hM
    rw [hEdgePt]
    dsimp only [eId, tIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) hM
  · dsimp only [C, TriangleHemisphereCharts.outgoing, tIso, triangleRawI, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom]
    simpa only [MΦ.map_comp, Category.assoc] using
      congrArg (fun q ↦ eqToHom (congrArg HomotopyCategory.mk hObjυ) ≫ MΦ.map q) hIZ
  · dsimp only [C, TriangleHemisphereCharts.incoming, sIso, triangleRawJ, Iso.trans_hom,
      Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom, eqToIso.inv]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simpa only [MΦ.map_comp, Category.assoc] using congrArg MΦ.map hJZ
  · intro m hm
    have hEdgeMark :
        homMk ((representedEdge m).map (triangleBoundaryProjection σ)) =
          eqToHom (congrArg HomotopyCategory.mk hObja₀) ≫
          MΦ.map (homMk ((representedEdge m).map (boundarySliceToSource (triangleEdgeInSlice σ)))) ≫
          eqToHom (congrArg HomotopyCategory.mk hObjP.symm) := by
      rw [mapHomotopyCategory_map_homMk]
      refine homMk_eq_of_edge_eq' hObja₀ hObjP _ _ ?_
      change (triangleBoundaryProjection σ).app (op ⦋1⦌) _ =
        (boundarySliceToSource (triangleEdgeInSlice σ) ≫ triangleSliceEquiv h).app (op ⦋1⦌) _
      rw [hProj]
    have hM := congrArg MΦ.map (hSrcZ m hm)
    rw [MΦ.map_comp, MΦ.map_comp] at hM
    rw [hEdgeMark]
    dsimp only [eId, sIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) hM

set_option backward.isDefEq.respectTransparency false in
/-- The original boundary agrees with the sequence boundary and preserves the target point. -/
theorem triangleBoundaryEdge_compare_triangleRawδ {X : SSet.{u}} [X.Quasicategory]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h)
    (seq : RelativeHomotopySeq (triangleEdgeInSlice σ)) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
        HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
          (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (triangleRawPullVertex σ seq (i + 1)))
      (tIso : HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌)
          (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (triangleRawRelVertex σ seq i)),
      homMk (triangleBoundaryEdge σ i τ P υ) ≫ tIso.hom = sIso.hom ≫ triangleRawδ σ seq i ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫ tIso.hom =
        eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
          (mapHomotopyCategory (triangleSliceEquiv h)).map
            ((seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i)) := by
  obtain ⟨eId, sIso, tIso, _, hδ, hPt, _, _, _⟩ :=
    triangleBoundaryEdge_compare_triangleRawδ_with_incident σ seq i τ P υ
  exact ⟨eId, sIso, tIso, hδ, hPt⟩

end PreTruncationComparison

end RelativeHomotopyDeltaComparison

/-! ### Section 4: Original-space reflected and discrete-topos comparisons with `L.δMap i` -/

namespace RelativeHomotopyBoundary

section ReflectedComparison

variable {X : SSet.{u + 1}} [X.Quasicategory]
  {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  {σ : Edge.CompStruct f g h} {i : ℕ}
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
  {F : pointSlice X y ⟶ pointSlice X x}

private theorem eqToHom_comp_homMk_ofEq {C : SSet.{u + 1}} {a b b' : C _⦋0⦌}
    (hb : b = b') (e : Edge a b) :
    homMk (e.ofEq rfl hb) = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
  subst hb; simp only [eqToHom_refl, Category.comp_id]; rfl

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Original-space geometric boundary comparison in `ho(pointSlice X x)` (HTT Remark 6.5.1.5):**
for every `B : OriginalTriangleBoundary σ τ P υ F` and every
`L : RelativeHomotopyTriangleSequence σ`, the reflected original boundary `B.boundary` agrees with
the transported hemisphere boundary `L.δMap i` via explicit comparison isomorphisms `s'` and `t'`
commuting with both supplied `0`-truncation units and sending the reflected constant upper
hemisphere point `triangleBoundaryTargetPoint` to `(L.relObj i).point`. -/
theorem OriginalTriangleBoundary.exists_compare_δMap_with_incident
    (B : OriginalTriangleBoundary σ τ P υ F)
    (L : RelativeHomotopyTriangleSequence σ) :
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (s : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
          (triangleRawPullVertex σ L.seq (i + 1)))
      (t : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation))
          (triangleRawRelVertex σ L.seq i))
      (s' : Edge (F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))
          (L.pullObj (i + 1)).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj i).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (C : RelativeHomotopyDeltaComparison.TriangleHemisphereCharts σ L.seq i P υ),
      IsIso (homMk s) ∧ IsIso (homMk t) ∧
      IsIso (homMk s') ∧ IsIso (homMk t') ∧
      homMk B.sourceUnit ≫ homMk s' =
        homMk s ≫ homMk (trianglePullTruncEdge σ L.seq (i + 1)) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq (i + 1)).symm) ∧
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk t ≫ homMk (triangleRelTruncEdge σ L.seq i) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq i).symm) ∧
      homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap i).edge ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj i).point ∧
      C.outgoing = homMk t ≫ triangleRawI σ L.seq i ∧
      C.incoming ≫ homMk s = triangleRawJ σ L.seq (i + 1) ∧
      (∀ m : pointRepresentable a₀ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        (m ≫ nativeBoundarySourceComparison (triangleEdgeInSlice σ) i τ P).left =
          (pointRepresentable a₀).hom ≫ (nativeBaseIso (triangleEdgeInSlice σ)).hom ≫
            hemisphereSourcePoint (triangleEdgeInSlice σ) i →
        eId.hom ≫ homMk ((representedEdge m).map (triangleBoundaryProjection σ)) ≫
            homMk B.sourceUnit ≫ homMk s' =
          homMk (L.pullObj (i + 1)).point) := by
  intro a₀
  obtain ⟨eId, sIso, tIso, C, hRaw, hPtRaw, hI, hJ, hSrcRaw⟩ :=
    RelativeHomotopyDeltaComparison.triangleBoundaryEdge_compare_triangleRawδ_with_incident σ L.seq i τ P υ
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom sIso.hom
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom tIso.hom
  obtain ⟨r, hr⟩ := exists_edge_of_homotopyCategory_hom (triangleRawδ σ L.seq i)
  have hsIso : IsIso (homMk s) := hs.symm ▸ inferInstanceAs (IsIso sIso.hom)
  have htIso : IsIso (homMk t) := ht.symm ▸ inferInstanceAs (IsIso tIso.hom)
  let η : Edge (triangleRawPullVertex σ L.seq (i + 1)) (L.pullObj (i + 1)).obj :=
    (trianglePullTruncEdge σ L.seq (i + 1)).ofEq rfl
      (congrArg PointedVertex.obj (L.pullObj_eq (i + 1)).symm)
  let θ : Edge (triangleRawRelVertex σ L.seq i) (L.relObj i).obj :=
    (triangleRelTruncEdge σ L.seq i).ofEq rfl
      (congrArg PointedVertex.obj (L.relObj_eq i).symm)
  have hη : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice X x))
      (SSet.yonedaEquiv.symm η.edge) :=
    isLocalizationMorphism_trianglePullTruncEdge σ L.seq (i + 1)
  have hθ : IsLocalizationMorphism (truncatedObjectProperty 0 (pointSlice X x))
      (SSet.yonedaEquiv.symm θ.edge) :=
    isLocalizationMorphism_triangleRelTruncEdge σ L.seq i
  have hηEq : homMk η = homMk (trianglePullTruncEdge σ L.seq (i + 1)) ≫
      eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq (i + 1)).symm) :=
    eqToHom_comp_homMk_ofEq _ _
  have hθEq : homMk θ = homMk (triangleRelTruncEdge σ L.seq i) ≫
      eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq i).symm) :=
    eqToHom_comp_homMk_ofEq _ _
  have hδSq : homMk η ≫ homMk (L.δMap i).edge = homMk r ≫ homMk θ := by
    have hSq := L.δMap_truncation_square i
    rw [hηEq, hθEq, hr]
    have h1 := congrArg (· ≫ eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj)
      (L.relObj_eq i).symm)) hSq
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h1
  have hrSq : homMk (triangleBoundaryEdge σ i τ P υ) ≫ homMk t = homMk s ≫ homMk r := by
    rw [hs, ht, hr]; exact hRaw
  obtain ⟨s', t', hs'Iso, ht'Iso, hs'Sq, ht'Sq, hBdry⟩ :=
    B.exists_reflectedComparison η θ r (L.δMap i).edge hη hθ hδSq s t hsIso htIso hrSq
  refine ⟨s, t, s', t', eId, C, hsIso, htIso, hs'Iso, ht'Iso, ?_, ?_, hBdry, ?_,
    hI.trans (congrArg (· ≫ triangleRawI σ L.seq i) ht.symm), ?_, ?_⟩
  · simpa only [hηEq, Category.assoc] using hs'Sq
  · simpa only [hθEq, Category.assoc] using ht'Sq
  · rw [ht'Sq, ← Category.assoc (homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀)),
      ← Category.assoc eId.hom, ht, hPtRaw, hθEq]
    have hCommZ :
        (L.seq.cones.fibJoin i).basePointHom (fibJoinBase i) (fibJoinBase_proj i) ≫
          homMk (L.seq.relTrunc i).truncEdge =
        homMk (L.seq.relObj i).point := by
      rw [← EdgeLimitCone.homMk_basePointEdge]
      exact (L.seq.relTrunc i).comm
    have hMap := congrArg (mapHomotopyCategory (triangleSliceEquiv h)).map hCommZ
    rw [(mapHomotopyCategory (triangleSliceEquiv h)).map_comp] at hMap
    rw [Category.assoc (eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm))]
    have hTruncMap : homMk (triangleRelTruncEdge σ L.seq i) =
        (mapHomotopyCategory (triangleSliceEquiv h)).map (homMk (L.seq.relTrunc i).truncEdge) :=
      (mapHomotopyCategory_map_homMk (triangleSliceEquiv h) (L.seq.relTrunc i).truncEdge).symm
    rw [hTruncMap, ← Category.assoc ((mapHomotopyCategory (triangleSliceEquiv h)).map
      ((L.seq.cones.fibJoin i).basePointHom _ _)), hMap]
    have hPtEq :
        eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm) ≫
          homMk ((L.seq.relObj i).point.map (triangleSliceEquiv h)) ≫
          eqToHom (congrArg HomotopyCategory.mk (L.relObj_obj_eq i).symm) =
        homMk (L.relObj i).point := by
      have key : ∀ {a₁ a₂ b₁ b₂ : (pointSlice X x) _⦋0⦌}
          (ha : a₁ = a₂) (hb : b₁ = b₂) (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂),
          e₁.edge = e₂.edge →
          eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
            eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
        rintro a₁ _ b₁ _ rfl rfl e₁ e₂ he
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg homMk (Edge.ext he)
      exact key (triangleSliceEquiv_id h) (L.relObj_obj_eq i).symm
        ((L.seq.relObj i).point.map (triangleSliceEquiv h)) (L.relObj i).point
        (L.relObj_point_edge_eq i).symm
    rw [mapHomotopyCategory_map_homMk]
    simpa only [Category.assoc] using hPtEq
  · rw [hs]
    exact hJ
  · intro m hm
    rw [hs'Sq, ← Category.assoc (homMk ((representedEdge m).map (triangleBoundaryProjection σ))),
      ← Category.assoc eId.hom, hs, hSrcRaw m hm, hηEq]
    have hCommZ :
        (L.seq.cones.pull (i + 1)).basePointHom (pullBase (i + 1)) (pullBase_proj (i + 1)) ≫
          homMk (L.seq.pullTrunc (i + 1)).truncEdge =
        homMk (L.seq.pullObj (i + 1)).point := by
      rw [← EdgeLimitCone.homMk_basePointEdge]
      exact (L.seq.pullTrunc (i + 1)).comm
    let M := mapHomotopyCategory (triangleSliceEquiv h)
    have hTruncMap : homMk (trianglePullTruncEdge σ L.seq (i + 1)) =
        M.map (homMk (L.seq.pullTrunc (i + 1)).truncEdge) :=
      (mapHomotopyCategory_map_homMk (triangleSliceEquiv h) (L.seq.pullTrunc (i + 1)).truncEdge).symm
    have hMap := congrArg M.map hCommZ
    rw [M.map_comp] at hMap
    rw [hTruncMap, Category.assoc (eqToHom (congrArg HomotopyCategory.mk (triangleSliceEquiv_id h).symm)),
      ← Category.assoc (M.map ((L.seq.cones.pull (i + 1)).basePointHom _ _)), hMap,
      mapHomotopyCategory_map_homMk]
    symm
    exact RelativeHomotopyDeltaComparison.homMk_eq_of_edge_eq' (triangleSliceEquiv_id h).symm (L.pullObj_obj_eq (i + 1))
      (L.pullObj (i + 1)).point
      ((L.seq.pullObj (i + 1)).point.map (triangleSliceEquiv h))
      (L.pullObj_point_edge_eq (i + 1))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual boundary comparison through the original units. -/
theorem OriginalTriangleBoundary.exists_compare_δMap
    (B : OriginalTriangleBoundary σ τ P υ F)
    (L : RelativeHomotopyTriangleSequence σ) :
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (s : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex P.evaluation))
          (triangleRawPullVertex σ L.seq (i + 1)))
      (t : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) (overcategoryVertex υ.evaluation))
          (triangleRawRelVertex σ L.seq i))
      (s' : Edge (F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))
          (L.pullObj (i + 1)).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj i).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀)),
      IsIso (homMk s) ∧ IsIso (homMk t) ∧
      IsIso (homMk s') ∧ IsIso (homMk t') ∧
      homMk B.sourceUnit ≫ homMk s' =
        homMk s ≫ homMk (trianglePullTruncEdge σ L.seq (i + 1)) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.pullObj_eq (i + 1)).symm) ∧
      homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk t ≫ homMk (triangleRelTruncEdge σ L.seq i) ≫
          eqToHom (congrArg (fun V ↦ HomotopyCategory.mk V.obj) (L.relObj_eq i).symm) ∧
      homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap i).edge ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj i).point := by
  obtain ⟨s, t, s', t', eId, _, hs, ht, hs', ht', hsu, htu, hd, hpt, _, _, _⟩ :=
    B.exists_compare_δMap_with_incident L
  exact ⟨s, t, s', t', eId, hs, ht, hs', ht', hsu, htu, hd, hpt⟩

set_option backward.isDefEq.respectTransparency false in
/-- **Original-space geometric boundary comparison in `Disc(X_{/x})` (HTT Remark 6.5.1.5):**
for every `B : OriginalTriangleBoundary σ τ P υ F` and every
`L : RelativeHomotopyTriangleSequence σ`, the discrete boundary `B.discEdge` agrees with the
discrete morphism of `L.δMap i` via explicit isomorphisms in
`discreteObjectsCategory (pointSlice X x)` (with `InvStruct` witnesses in `truncatedObjects 0`). -/
theorem OriginalTriangleBoundary.exists_compare_δMap_disc
    (B : OriginalTriangleBoundary σ τ P υ F)
    (L : RelativeHomotopyTriangleSequence σ) :
    letI : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (sDisc : Edge (discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull (i + 1))))
      (tDisc : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel i))),
      Nonempty sDisc.InvStruct ∧ Nonempty tDisc.InvStruct ∧
      homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap i).edge
          (L.isTruncatedObject_pull (i + 1)) (L.isTruncatedObject_rel i)) := by
  let : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨_, _, s', t', _, _, _, hs'Iso, ht'Iso, _, _, hBdry, _⟩ := B.exists_compare_δMap L
  let sDisc : Edge (discreteVertex B.sourceTruncated)
      (discreteObj (L.isTruncatedObject_pull (i + 1))) :=
    discreteEdge s' B.sourceTruncated (L.isTruncatedObject_pull (i + 1))
  let tDisc : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
      (discreteObj (L.isTruncatedObject_rel i)) :=
    discreteEdge t' (OriginalTriangleBoundary.targetTruncated σ υ) (L.isTruncatedObject_rel i)
  let I := mapHomotopyCategory (truncatedObjects 0 (pointSlice X x)).ι
  obtain ⟨ff⟩ : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 (pointSlice X x))).ordinary
  have hsDiscIso : IsIso (homMk sDisc) := by
    have hMap : I.map (homMk sDisc) = homMk s' := by
      rw [mapHomotopyCategory_map_homMk]
      exact congrArg homMk (Edge.ext (discreteEdge_map s' _ _))
    have : IsIso (I.map (homMk sDisc)) := hMap.symm ▸ hs'Iso
    exact ff.isIso_of_isIso_map (homMk sDisc)
  have htDiscIso : IsIso (homMk tDisc) := by
    have hMap : I.map (homMk tDisc) = homMk t' := by
      rw [mapHomotopyCategory_map_homMk]
      exact congrArg homMk (Edge.ext (discreteEdge_map t' _ _))
    have : IsIso (I.map (homMk tDisc)) := hMap.symm ▸ ht'Iso
    exact ff.isIso_of_isIso_map (homMk tDisc)
  refine ⟨sDisc, tDisc, (isIso_homMk_iff_nonempty_invStruct sDisc).1 hsDiscIso,
    (isIso_homMk_iff_nonempty_invStruct tDisc).1 htDiscIso, ?_⟩
  apply ff.map_injective
  rw [I.map_comp, I.map_comp]
  have hB : I.map (homMk B.discEdge) = homMk B.boundary := by
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext B.discEdge_map)
  have hS : I.map (homMk sDisc) = homMk s' := by
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext (discreteEdge_map s' _ _))
  have hT : I.map (homMk tDisc) = homMk t' := by
    rw [mapHomotopyCategory_map_homMk]
    exact congrArg homMk (Edge.ext (discreteEdge_map t' _ _))
  have hδ : I.map (homMk (discreteEdgeOf (L.δMap i).edge
        (L.isTruncatedObject_pull (i + 1)) (L.isTruncatedObject_rel i))) =
      homMk (L.δMap i).edge :=
    mapHomotopyCategory_ι_homMk_discreteEdgeOf (L.δMap i).edge _ _
  rw [hB, hS, hT, hδ]
  exact hBdry

end ReflectedComparison

end RelativeHomotopyBoundary

/-! ### Section 5: Unconditional ∞-topos existence and comparison -/

section InfinityToposAssembly

private theorem exists_rightAdjoint_eqToHom_conj {C : SSet.{u + 1}} [C.Quasicategory]
    {p₀ p₁ q₀ q₁ : (Δ[0] : SSet.{u + 1}) ⟶ C}
    (h₀ : p₀ = q₀) (h₁ : p₁ = q₁)
    {F : simplicialOvercategory p₁ ⟶ simplicialOvercategory p₀}
    {G : simplicialOvercategory p₀ ⟶ simplicialOvercategory p₁}
    (hAdj : IsQuasicategoryLeftAdjoint F G) :
    ∃ G' : simplicialOvercategory q₀ ⟶ simplicialOvercategory q₁,
      IsQuasicategoryLeftAdjoint
        (eqToHom (congrArg simplicialOvercategory h₁.symm) ≫ F ≫
          eqToHom (congrArg simplicialOvercategory h₀)) G' := by
  subst h₀ h₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ⟨G, hAdj⟩

/-- **Unconditional existence of `OriginalTriangleBoundary` in an ∞-topos:**
for any ∞-topos `X`, any composable triangle `σ : Edge.CompStruct f g h`, any degree `i`,
any `τ`, `P`, `υ`, and any slice pullback functor `F` associated to `f`, the original-space
hemisphere boundary `OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` exists. -/
theorem IsInfinityTopos.exists_originalTriangleBoundary_of_isAssociatedRight
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) (i : ℕ)
    (τ : SphereTruncation (overcategoryVertex g) (i + 1))
    (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    Nonempty (OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)) := by
  have hPres : IsIndPresentableQuasicategory.{u, u + 1} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} X).1
      hX.isPresentableQuasicategory_anyUniverse
  obtain ⟨φ, hφ, _⟩ :=
    EtaleSliceFibration.exists_etaleGeometricMorphism_slicePullback hX (SSet.yonedaEquiv.symm f.edge) hF
  have hAdjF : IsQuasicategoryLeftAdjoint F φ.pushforward := hφ ▸ φ.adjunction
  have h0 : edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0 = pointClass x := by
    rw [edgeEndpointPoint_zero, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h1 : edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1 = pointClass y := by
    rw [edgeEndpointPoint_one, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  obtain ⟨G', hAdj'⟩ := exists_rightAdjoint_eqToHom_conj h0 h1 hAdjF
  exact exists_originalTriangleBoundary hPres hX.connectivityAmbient.isCartesianFibration
    σ i τ P υ F hF hAdj'

/-- **Full ∞-topos geometric boundary comparison for `δ` (HTT Remark 6.5.1.5):**
in any ∞-topos `X`, for any composable triangle `σ : Edge.CompStruct f g h`, any
`L : RelativeHomotopyTriangleSequence σ`, and any degree `i : ℕ`, there exist sphere truncations
`τ`, `υ`, evaluated source product `P`, associated slice pullback `F` along `f`, and an
`OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)` whose boundary agrees with `L.δMap i`
in both `ho(pointSlice X x)` (with unit and target-basepoint compatibility) and `Disc(X_{/x})`. -/
theorem IsInfinityTopos.exists_originalTriangleBoundary_compare_δMap
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ) (i : ℕ) :
    letI : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    let a₀ : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌ :=
      overcategoryVertex (Edge.id (overcategoryVertex (triangleEdgeInSlice σ)))
    ∃ (τ : SphereTruncation (overcategoryVertex g) (i + 1))
      (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
      (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
      (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
      (_ : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
      (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
      (s' : Edge ((typedSlicePullback f F).app (op ⦋0⦌)
          ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)) (L.pullObj (i + 1)).obj)
      (t' : Edge ((triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object) (L.relObj i).obj)
      (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
          HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a₀))
      (sDisc : Edge (discreteVertex B.sourceTruncated)
          (discreteObj (L.isTruncatedObject_pull (i + 1))))
      (tDisc : Edge (discreteVertex (OriginalTriangleBoundary.targetTruncated σ υ))
          (discreteObj (L.isTruncatedObject_rel i))),
      IsIso (homMk s') ∧ IsIso (homMk t') ∧
      homMk B.boundary ≫ homMk t' = homMk s' ≫ homMk (L.δMap i).edge ∧
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a₀) ≫
          homMk (υ.unit.map (triangleBoundaryProjection σ)) ≫ homMk t' =
        homMk (L.relObj i).point ∧
      Nonempty sDisc.InvStruct ∧ Nonempty tDisc.InvStruct ∧
      homMk B.discEdge ≫ homMk tDisc =
        homMk sDisc ≫ homMk (discreteEdgeOf (L.δMap i).edge
          (L.isTruncatedObject_pull (i + 1)) (L.isTruncatedObject_rel i)) := by
  let : (truncatedObjects 0 (pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hPres : IsIndPresentableQuasicategory.{u, u + 1} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory.{u, u + 1} X).1
      hX.isPresentableQuasicategory_anyUniverse
  have hXz := isPresentable_pointSlice hPres z
  have hXzg := isPresentable_pointSlice hXz (overcategoryVertex g)
  obtain ⟨τ⟩ := exists_sphereTruncation hXz (overcategoryVertex g) (i + 1)
  obtain ⟨P⟩ := exists_evaluatedProduct hXzg (overcategoryVertex τ.evaluation)
    (overcategoryVertex (triangleEdgeInSlice σ))
  obtain ⟨υ⟩ := exists_sphereTruncation hXzg (overcategoryVertex (triangleEdgeInSlice σ)) i
  obtain ⟨F, hF⟩ := exists_slicePullbackFunctor hX.connectivityAmbient.isCartesianFibration
    (SSet.yonedaEquiv.symm f.edge)
  obtain ⟨B⟩ := hX.exists_originalTriangleBoundary_of_isAssociatedRight σ i τ P υ F hF
  obtain ⟨_, _, s', t', eId, _, _, hs'Iso, ht'Iso, _, _, hBdry, hPt⟩ := B.exists_compare_δMap L
  obtain ⟨sDisc, tDisc, hsDiscInv, htDiscInv, hDisc⟩ := B.exists_compare_δMap_disc L
  exact ⟨τ, P, υ, F, hF, B, s', t', eId, sDisc, tDisc, hs'Iso, ht'Iso, hBdry, hPt,
    hsDiscInv, htDiscInv, hDisc⟩

end InfinityToposAssembly

end

end

end HigherToposTheory
