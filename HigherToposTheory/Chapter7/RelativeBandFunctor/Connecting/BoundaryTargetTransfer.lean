module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.EvaluatedProductCone
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.TerminalBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDeltaComparison
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter1.SimplicialJoinAssociativity
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter2.OvercategoryFiberPushouts
import all HigherToposTheory.Chapter6.PointedCotensorMaps
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroAction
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
import all HigherToposTheory.Chapter6.RelativeHomotopyActionNative
import all HigherToposTheory.Chapter6.OriginalHemisphere.TargetEvaluationCoherentInverse
import HigherToposTheory.Chapter7.SphereComultiplication
import all HigherToposTheory.Chapter6.OriginalHemisphere.HemisphereClassifierComparison
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.RelativeHomotopyTruncation
import all HigherToposTheory.Chapter6.RelativeHomotopyActionCartesian

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation
namespace Degree
variable (n : ℕ)
open ArrowConeBundle
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rawWithEndpoint {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e) {u v : (boundarySlice e) _⦋0⦌}
    (l : pointRepresentable u ⟶ sourceOver e n) (k : targetOver e n ⟶ pointRepresentable v)
    (hl : categoricalEquivalences l.left) (hk : categoricalEquivalences k.left) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let x : (sourceOver e n).left _⦋0⦌ := rawHemiVertex n e B
    let z := l.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u))
    let y := rawTargetHemiVertex n e B
    ∀ (Q : (HomotopyCategory.mk (proj.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk (B.fibJoinVertex n)) → Prop),
      (∀ (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
        (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v))))
        (hy : proj.app (op ⦋0⦌) ((targetOver e n).hom.app (op ⦋0⦌) y) = B.hemiTgtVertex n)
        (t : HomotopyCategory.mk (B.hemiTgtVertex n) ≅ HomotopyCategory.mk (proj.app (op ⦋0⦌) v)),
        homMapEq proj hy.symm rfl (terminalTarget k tk tv).hom = t.hom →
        Q (t.symm ≪≫ (B.fibArrowToHemiTgtIso n).symm ≪≫ (B.fibJoinToArrowIso n).symm)) →
    ∀ (g : HomotopyCategory.mk (proj.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk (B.pullVertex (n+1)))
      (hz : u = (sourceOver e n).hom.app (op ⦋0⦌) z),
      (∀ (α : HomotopyCategory.mk z ⟶ HomotopyCategory.mk x)
        (hx : proj.app (op ⦋0⦌) ((sourceOver e n).hom.app (op ⦋0⦌) x) = B.hemiSrcVertex n),
        homMapEq proj rfl hx (homMapEq (sourceOver e n).hom hz rfl α) ≫
          (B.hemiSrcToPullIso n).hom = g) →
      ∃ (i : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
          HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
        (t : HomotopyCategory.mk (proj.app (op ⦋0⦌) v) ≅ HomotopyCategory.mk (B.fibJoinVertex n)),
        Q t ∧ homMk ((representedEdge (l ≫ rawRestriction n e ≫ k)).map proj) ≫ t.hom = g ≫ B.rawδ n ∧
        i.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e n ≫ k)).map proj) ≫ t.hom =
          (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
  intro proj a₀ x z y Q hQ g hz hg
  let : (hemisphereSource e n).Quasicategory := RelativeHomotopyDeltaComparison.sourceOver_quasicategory e n
  let : (hemisphereTarget e n).Quasicategory := targetOver_quasicategory e n
  let : (pointRepresentable u).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (pointRepresentable v).left.Quasicategory := quasicategory_simplicialOvercategory _
  let : (sourceOver e n).left.Quasicategory :=
    RelativeHomotopyDeltaComparison.sourceOver_quasicategory e n
  let : (targetOver e n).left.Quasicategory := targetOver_quasicategory e n
  let r := rawRestriction n e
  have fx : IsFinal (sourceOver e n).left x :=
    RelativeHomotopyDeltaComparison.isFinal_map_iso (RelativeHomotopyDeltaComparison.hemiSrcOverIso e n)
      (RelativeHomotopyDeltaComparison.isFinal_coneSliceVertex' (B.hemiSrc n).base_eq (B.hemiSrc n).isLimit)
  have fy : IsFinal (targetOver e n).left y :=
    RelativeHomotopyDeltaComparison.isFinal_map_iso (RelativeHomotopyDeltaComparison.hemiTgtOverIso e n)
      (RelativeHomotopyDeltaComparison.isFinal_coneSliceVertex' (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit)
  let tx := ((SimplicialMap.isHFinal_iff_isFinal _).2 fx).isTerminal_homotopyCategory.some
  let ty := ((SimplicialMap.isHFinal_iff_isFinal _).2 fy).isTerminal_homotopyCategory.some
  let tl := (RelativeHomotopyDeltaComparison.isTerminal_of_categoricalEquivalence hl
    (overcategoryVertex_id_final u)).some
  let tv := (RelativeHomotopyDeltaComparison.isTerminal_overcategoryVertex_id v).some
  let tk := (RelativeHomotopyDeltaComparison.isTerminal_of_categoricalEquivalence hk fy).some
  obtain ⟨hx, hy⟩ := rawEndpoints n e B
  have hr := rawComm r x
  have hw := rawComm k y
  obtain ⟨i, t, ht, hp⟩ := rawTargetPoint n e B k tv tk hy hw
  have hf := rawFactor l r k tx tl ty tv tk proj hx hy hz hr hw
  have hf' := rawRewrite hf (rawMiddle n e B ty hr hx hy) ht
  refine ⟨i, t.symm ≪≫ (B.fibArrowToHemiTgtIso n).symm ≪≫ (B.fibJoinToArrowIso n).symm, hQ tk tv hy t ht, ?_⟩
  exact rawFinish _ _ _ t (B.hemiSrcToPullIso n) (B.fibArrowToHemiTgtIso n) (B.fibJoinToArrowIso n)
    g i.hom _ _ _ hf' (hg (tl.uniqueUpToIso tx).hom hx) hp (rawBasePoint n e B)
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Pre-truncation geometric comparison with exact `pullShapeIsoSliceProd.inv` source iso:**
refines `RelativeHomotopyDeltaComparison.nativeBoundaryEdge_compare_rawδ` at arbitrary degree by recording
that the source comparison isomorphism `sIso` is literally `(pullShapeIsoSliceProd ...).inv`. -/
private theorem matchedBoundary
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e)
    (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) n)
    (J : EdgeLimitCone e (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const b) υ.cone = J.cone)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hk : nativeTargetIncl e n ≫ k = evaluatedSphereToRepresentable e n υ)
    (hE : categoricalEquivalences k.left) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let a₀ : (boundarySlice e) _⦋0⦌ := overcategoryVertex (Edge.id (overcategoryVertex e))
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
      ∃ (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id a)) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) a₀))
      (tIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation)) ≅
        HomotopyCategory.mk (B.fibJoinVertex n)),
      (∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
          tIso = eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
            edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)) ∧
      homMk ((representedEdge ((sourceRepresentableComparisonData e n τ P).val ≫ rawRestriction n e ≫ k)).map proj) ≫ tIso.hom = sIso.hom ≫ B.rawδ n ∧
      eId.hom ≫ homMk ((representedEdge (targetPointFamily (a := a₀) e n ≫ k)).map proj) ≫ tIso.hom =
        (B.fibJoin n).basePointHom (fibJoinBase n) (fibJoinBase_proj n) := by
  intro proj P_cone a₀ sIso
  let l := sourceRepresentableComparisonData e n τ P
  refine rawWithEndpoint n e B (u := overcategoryVertex P.evaluation) (v := overcategoryVertex υ.evaluation)
    l.val k l.property hE (fun tIso ↦ ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
          tIso = eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
            edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n))
    (exactEndpoint e n υ J hJ k hk hE B) sIso.hom (rawStartVertex n e τ P) ?_
  intro α hx
  exact rawChartComparison n e B τ P α hx
end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

open RelativeHomotopyDeltaComparison
section
variable {S : SSet.{u}} [S.Quasicategory] {u v : S _⦋0⦌}
    {Y : Over S} [Y.left.Quasicategory] {y : Y.left _⦋0⦌}

theorem compareTerminalTargets {X : Over S} [X.left.Quasicategory] {x : X.left _⦋0⦌}
    (l : pointRepresentable u ⟶ X) (m : X ⟶ Y)
    (k k' : Y ⟶ pointRepresentable v)
    (tx : IsTerminal (HomotopyCategory.mk x))
    (tl : IsTerminal (HomotopyCategory.mk (l.left.app (op ⦋0⦌) (overcategoryVertex (Edge.id u)))))
    (ty : IsTerminal (HomotopyCategory.mk y))
    (tv : IsTerminal (HomotopyCategory.mk (overcategoryVertex (Edge.id v))))
    (tk : IsTerminal (HomotopyCategory.mk (k.left.app (op ⦋0⦌) y)))
    (tk' : IsTerminal (HomotopyCategory.mk (k'.left.app (op ⦋0⦌) y))) :
    homMk (representedEdge (l ≫ m ≫ k)) ≫ (terminalTarget k tk tv).inv =
      homMk (representedEdge (l ≫ m ≫ k')) ≫ (terminalTarget k' tk' tv).inv := by
  have a := homMk_representedEdge_factor_three l m k tx tl ty tv tk
  have b := homMk_representedEdge_factor_three l m k' tx tl ty tv tk'
  have cancel {p q r s t : S.HomotopyCategory} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
      (i j : s ≅ t) :
      (f ≫ g ≫ h ≫ i.hom) ≫ i.inv = (f ≫ g ≫ h ≫ j.hom) ≫ j.inv := by
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [a,b]
  exact cancel _ _ _ (terminalTarget k tk tv) (terminalTarget k' tk' tv)
end

set_option backward.isDefEq.respectTransparency false in
theorem transfer {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌} (e : Edge a b) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) n)
    (B : ArrowConeBundle e)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left) :
    ∃ (I : HomotopyCategory.mk (overcategoryVertex υ.evaluation) ≅
        HomotopyCategory.mk (overcategoryVertex υ.evaluation)),
      ∀ (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ),
        homMk (nativeBoundaryEdge e n τ P υ) ≫ I.hom =
        homMk (representedEdge ((sourceRepresentableComparisonData e n τ P).val ≫
          nativeHemisphereRestriction e n ≫ k)) := by
  let : (sourceOver e n).left.Quasicategory := RelativeHomotopyDeltaComparison.sourceOver_quasicategory e n
  let : (targetOver e n).left.Quasicategory := targetOver_quasicategory e n
  let : (pointRepresentable (overcategoryVertex υ.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (hemisphereSource e n).Quasicategory := RelativeHomotopyDeltaComparison.sourceOver_quasicategory e n
  let : (hemisphereTarget e n).Quasicategory := targetOver_quasicategory e n
  have fx := RelativeHomotopyDeltaComparison.isFinal_map_iso (hemiSrcOverIso e n)
    (isFinal_coneSliceVertex' (B.hemiSrc n).base_eq (B.hemiSrc n).isLimit)
  have fy := RelativeHomotopyDeltaComparison.isFinal_map_iso (hemiTgtOverIso e n)
    (isFinal_coneSliceVertex' (B.hemiTgt n).base_eq (B.hemiTgt n).isLimit)
  let tx := ((SimplicialMap.isHFinal_iff_isFinal _).2 fx).isTerminal_homotopyCategory.some
  let ty := ((SimplicialMap.isHFinal_iff_isFinal _).2 fy).isTerminal_homotopyCategory.some
  let tv := (isTerminal_overcategoryVertex_id (overcategoryVertex υ.evaluation)).some
  let c := targetRepresentableComparisonData e n υ
  let tc := (isTerminal_of_categoricalEquivalence c.property fy).some
  let tk := (isTerminal_of_categoricalEquivalence he fy).some
  refine ⟨(terminalTarget c.val tc tv).symm ≪≫ terminalTarget k tk tv,?_⟩
  intro τ P
  let : (pointRepresentable (overcategoryVertex P.evaluation)).left.Quasicategory :=
    quasicategory_simplicialOvercategory _
  let l := sourceRepresentableComparisonData e n τ P
  let tl := (isTerminal_of_categoricalEquivalence l.property (overcategoryVertex_id_final _)).some
  have w := compareTerminalTargets l.val (nativeHemisphereRestriction e n) c.val k tx tl ty tv tc tk
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (terminalTarget k tk tv).hom) w).trans
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]))

theorem reflectAuto {S : SSet.{u}} [S.Quasicategory] {x y : S _⦋0⦌}
    (unitEdge : Edge x y) (hunitEdge : IsLocalizationMorphism (truncatedObjectProperty 0 S)
      (SSet.yonedaEquiv.symm unitEdge.edge))
    (I : HomotopyCategory.mk x ≅ HomotopyCategory.mk x) :
    ∃ J : HomotopyCategory.mk y ≅ HomotopyCategory.mk y, homMk unitEdge ≫ J.hom = I.hom ≫ homMk unitEdge := by
  obtain ⟨f,hf⟩ := exists_edge_of_homotopyCategory_hom I.hom
  obtain ⟨g,_,⟨h⟩,⟨h'⟩,_⟩ := exists_reflectedUnitSquare _ unitEdge unitEdge hunitEdge hunitEdge f
  have hq := (HomotopyCategory.homMk_comp_homMk h').trans
    (HomotopyCategory.homMk_comp_homMk h).symm
  let _ := isIso_reflectedUnitSquare _ unitEdge unitEdge f g hunitEdge hunitEdge (by erw [hf]; infer_instance) hq
  exact ⟨asIso (homMk g),hq.trans (by erw [hf])⟩

def preservingEdge {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌} (e : Edge a b) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) n)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ) :
    Edge (overcategoryVertex P.evaluation) (overcategoryVertex υ.evaluation) :=
  representedEdge ((sourceRepresentableComparisonData e n τ P).val ≫ nativeHemisphereRestriction e n ≫ k)

theorem reflectMap {A D : SSet.{u}} (p : A ⟶ D) {a b : A _⦋0⦌}
    (l r : Edge a b) (I : HomotopyCategory.mk b ≅ HomotopyCategory.mk b)
    (hl : homMk l ≫ I.hom = homMk r) :
    homMk (l.map p) ≫ ((mapHomotopyCategory p).mapIso I).hom = homMk (r.map p) := by
  have w := congrArg (mapHomotopyCategory p).map hl
  erw [Functor.map_comp,mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at w
  exact w

def Adjusted {A : SSet.{u}} {a b c d : A _⦋0⦌} (s : Edge a b) (l : Edge b c)
    (r : Edge a d) (t : Edge d c) (J : HomotopyCategory.mk c ≅ HomotopyCategory.mk c) : Prop :=
  homMk s ≫ homMk l ≫ J.hom = homMk r ≫ homMk t

theorem adjustSquare {A : SSet.{u}} {a b c d : A _⦋0⦌} {s : Edge a b} {l : Edge b c}
    {r r' : Edge a d} {t : Edge d c} {z : Edge a c}
    {I : HomotopyCategory.mk d ≅ HomotopyCategory.mk d}
    {J : HomotopyCategory.mk c ≅ HomotopyCategory.mk c}
    (p : Edge.CompStruct s l z) (q : Edge.CompStruct r t z)
    (hi : homMk r ≫ I.hom = homMk r') (hj : homMk t ≫ J.hom = I.hom ≫ homMk t) :
    Adjusted s l r' t J := by
  unfold Adjusted
  rw [← Category.assoc, HomotopyCategory.homMk_comp_homMk p,
    ← HomotopyCategory.homMk_comp_homMk q, Category.assoc, hj, ← Category.assoc, hi]

theorem projectTransfer {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {a b : C _⦋0⦌} (e : Edge a b) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) n) (B : ArrowConeBundle e)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left)
    (p : boundarySlice e ⟶ D)
    (ht : IsLocalizationMorphism (truncatedObjectProperty 0 D)
      (SSet.yonedaEquiv.symm (υ.unit.map p).edge)) :
    ∃ J : HomotopyCategory.mk (p.app (op ⦋0⦌) υ.object) ≅ HomotopyCategory.mk (p.app (op ⦋0⦌) υ.object),
    ∀ (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ)
      {v : D _⦋0⦌} {s : Edge (p.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) v}
      {l : Edge v (p.app (op ⦋0⦌) υ.object)}
      {z : Edge (p.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) (p.app (op ⦋0⦌) υ.object)},
      Edge.CompStruct s l z →
      Edge.CompStruct ((nativeBoundaryEdge e n τ P υ).map p) (υ.unit.map p) z →
      Adjusted s l ((preservingEdge e n υ k τ P).map p) (υ.unit.map p) J := by
  obtain ⟨I,hi⟩ := transfer e n υ B k he
  let M := mapHomotopyCategory p
  obtain ⟨J,hJ⟩ := reflectAuto (υ.unit.map p) ht (M.mapIso I)
  refine ⟨J,?_⟩
  intro τ P v s l z hs hl
  have w := reflectMap p (nativeBoundaryEdge e n τ P υ) (preservingEdge e n υ k τ P) I (hi τ P)
  exact adjustSquare (I := M.mapIso I) hs hl w hJ
theorem actualTransfer {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) n)
    (B : ArrowConeBundle (triangleEdgeInSlice σ))
    (k : targetOver (triangleEdgeInSlice σ) n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left)
    (τ : SphereTruncation (overcategoryVertex g) (n+1)) (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (F : RelativeHomotopyBoundary.pointSlice C y ⟶ RelativeHomotopyBoundary.pointSlice C x)
    (W : OriginalTriangleBoundary σ τ P υ F) :
    Adjusted W.sourceUnit W.boundary
      ((preservingEdge (triangleEdgeInSlice σ) n υ k τ P).map (triangleBoundaryProjection σ))
      (υ.unit.map (triangleBoundaryProjection σ))
      (projectTransfer (triangleEdgeInSlice σ) n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose :=
  (projectTransfer (triangleEdgeInSlice σ) n υ B k he (triangleBoundaryProjection σ)
    (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose_spec τ P W.sourceTriangle W.targetTriangle
private theorem isMonHom_of_mul_hom {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    {A B : 𝒞} [GrpObj A] [GrpObj B] (φ : A ⟶ B)
    (hMul : μ[A] ≫ φ = (φ ⊗ₘ φ) ≫ μ[B]) : IsMonHom φ := by
  refine ⟨?_, hMul⟩
  have hOneA : (1 : 𝟙_ 𝒞 ⟶ A) = η[A] := by
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ 𝒞)) (𝟙 _), Category.id_comp]
  have hOneB : (1 : 𝟙_ 𝒞 ⟶ B) = η[B] := by
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ 𝒞)) (𝟙 _), Category.id_comp]
  have hIdem : (η[A] ≫ φ) * (η[A] ≫ φ) = η[A] ≫ φ := by
    have hEta : η[A] * η[A] = η[A] := by rw [← hOneA, one_mul]
    rw [Hom.mul_def, ← lift_map_assoc, ← hMul, ← Category.assoc, ← Hom.mul_def, hEta]
  have h1 := congrArg (· * (η[A] ≫ φ)⁻¹) hIdem
  rw [mul_assoc, mul_inv_cancel, mul_one, hOneB] at h1
  exact h1

theorem tripleMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {e t z : X _⦋0⦌} (θ : Edge e t) (d : HomotopyCategory.mk t ⟶ HomotopyCategory.mk z)
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm θ.edge))
    (hz : IsTruncatedObject 0 z)
    [GrpObj (HomotopyCategory.mk t)] [GrpObj (HomotopyCategory.mk z)]
    {U : X.HomotopyCategory} (l r m : U ⟶ HomotopyCategory.mk e)
    (hs : ∃ a, a ≫ lift l r = 𝟙 _)
    (hm : lift (l ≫ homMk θ) (r ≫ homMk θ) ≫ μ[HomotopyCategory.mk t] = m ≫ homMk θ) :
    IsMonHom (d) ↔
      lift (l ≫ homMk θ ≫ d) (r ≫ homMk θ ≫ d) ≫ μ[HomotopyCategory.mk z] =
        m ≫ homMk θ ≫ d := by
  have key := congrArg (· ≫ d) hm
  rw [← lift_map,Category.assoc,Category.assoc,Category.assoc] at key
  rw [← lift_map,← tensorHom_comp_tensorHom,Category.assoc,Category.assoc,← key]
  constructor
  · intro hd
    rw [hd.mul_hom]
  intro h
  obtain ⟨a,ha⟩ := hs
  apply isMonHom_of_mul_hom
  apply (hX.bijective_tensorHom_zeroTruncation_comp hθ hz).1
  dsimp only
  have H := congrArg (a ≫ ·) h
  simp only [← Category.assoc,ha,Category.id_comp] at H
  simpa only [Category.assoc] using H.symm

end
end HigherToposTheory
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation
namespace Degree
variable (n : ℕ)
open ArrowConeBundle

def projectedIso {A B X : SSet.{u}} (F : A ⟶ B) (G : B ⟶ X)
    {p : A ⟶ X} (hp : p = F ≫ G) {v : A _⦋0⦌} {x : B.HomotopyCategory}
    (i : HomotopyCategory.mk (F.app (op ⦋0⦌) v) ≅ x) :
    HomotopyCategory.mk (p.app (op ⦋0⦌) v) ≅ (mapHomotopyCategory G).obj x :=
  by subst p; exact (mapHomotopyCategory G).mapIso i

theorem projectedSquare {A B X : SSet.{u}} (F : A ⟶ B) (G : B ⟶ X)
    {p : A ⟶ X} (hp : p = F ≫ G) {v w : A _⦋0⦌} (r : Edge v w)
    {x y : B.HomotopyCategory}
    (i : HomotopyCategory.mk (F.app (op ⦋0⦌) v) ≅ x)
    (j : HomotopyCategory.mk (F.app (op ⦋0⦌) w) ≅ y)
    (q : x ⟶ y) (hq : homMk (r.map F) ≫ j.hom = i.hom ≫ q) :
    homMk (r.map p) = (projectedIso F G hp i).hom ≫
      (mapHomotopyCategory G).map q ≫ (projectedIso F G hp j).inv := by
  subst p
  have h := congrArg ((mapHomotopyCategory G).map) hq
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at h
  change homMk ((r.map F).map G) = (mapHomotopyCategory G).map i.hom ≫
    (mapHomotopyCategory G).map q ≫ (mapHomotopyCategory G).map j.inv
  erw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
set_option backward.isDefEq.respectTransparency false in
theorem projectedBoundary
    {D : SSet.{u + 1}} [D.Quasicategory] {a b : D _⦋0⦌}
    (e : Edge a b) (B : ArrowConeBundle e)
    (τ : SphereTruncation b (n+1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) n)
    (J : EdgeLimitCone e (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const b) υ.cone = J.cone)
    (k : targetOver e n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (hk : nativeTargetIncl e n ≫ k = evaluatedSphereToRepresentable e n υ)
    (hE : categoricalEquivalences k.left)
    {X : SSet.{u + 1}} (G : RelativeHomotopyBoundary.pointSlice D a ⟶ X) (p : boundarySlice e ⟶ X)
    (hp : p = RelativeHomotopyDeltaComparison.boundarySliceToSource e ≫ G) :
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
        homMk ((preservingEdge e n υ k τ P).map p) =
          (projectedIso proj G hp sIso).hom ≫ (mapHomotopyCategory G).map (B.rawδ n) ≫
            (projectedIso proj G hp tIso).inv := by
  obtain ⟨_, t, ⟨hv, rfl⟩, h, _⟩ := matchedBoundary n e B τ P υ J hJ k hk hE
  exact ⟨hv, projectedSquare _ G hp (preservingEdge e n υ k τ P) _ _ (B.rawδ n) h⟩

theorem descendSquare {A : SSet.{u}} {a b c d v : A _⦋0⦌} {s : Edge a b} {l : Edge b c}
    {r : Edge a d} {t : Edge d c} {J : HomotopyCategory.mk c ≅ HomotopyCategory.mk c}
    {i : Edge a v} {θ : Edge v b} (hi : IsIso (homMk i))
    (h : Edge.CompStruct i θ s) (ha : Adjusted s l r t J)
    {x y : A.HomotopyCategory} (u : HomotopyCategory.mk a ≅ x)
    (w : HomotopyCategory.mk d ≅ y) (δ : x ⟶ y)
    (hr : homMk r = u.hom ≫ δ ≫ w.inv) :
    homMk θ ≫ homMk l ≫ J.hom = inv (homMk i) ≫ u.hom ≫ δ ≫ w.inv ≫ homMk t := by
  unfold Adjusted at ha
  rw [← HomotopyCategory.homMk_comp_homMk h, hr] at ha
  rw [← cancel_epi (homMk i), IsIso.hom_inv_id_assoc]
  simpa only [Category.assoc] using ha
end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
theorem triangleProjection {C : SSet.{u+1}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    triangleBoundaryProjection σ =
      boundarySliceToSource (triangleEdgeInSlice σ) ≫ sphereSliceProjection h := by
  rw [triangleBoundaryProjection, boundarySliceToSource, Category.assoc]
  rfl

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem triangleDescent {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) n)
    (B : ArrowConeBundle (triangleEdgeInSlice σ))
    (k : targetOver (triangleEdgeInSlice σ) n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left)
    (hk : nativeTargetIncl (triangleEdgeInSlice σ) n ≫ k = evaluatedSphereToRepresentable (triangleEdgeInSlice σ) n υ)
    (J : EdgeLimitCone (triangleEdgeInSlice σ) (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const (overcategoryVertex g)) υ.cone = J.cone)
    (τ : SphereTruncation (overcategoryVertex g) (n+1)) (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (F : RelativeHomotopyBoundary.pointSlice C y ⟶ RelativeHomotopyBoundary.pointSlice C x)
    (W : OriginalTriangleBoundary σ τ P υ F) :
    let e := triangleEdgeInSlice σ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    letI := W.comparison_isIso
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
        homMk (originalSphereUnit τ F) ≫ homMk W.boundary ≫ I.hom =
          inv (homMk W.comparison) ≫ (projectedIso proj G hp sIso).hom ≫
            (mapHomotopyCategory G).map (B.rawδ n) ≫ (projectedIso proj G hp tIso).inv ≫
              homMk (υ.unit.map (triangleBoundaryProjection σ)) := by
  have ha := actualTransfer σ n υ B k he τ P F W
  obtain ⟨hv, hr⟩ := projectedBoundary n (triangleEdgeInSlice σ) B τ P υ J hJ k hk he
    (sphereSliceProjection h) (triangleBoundaryProjection σ) (triangleProjection σ)
  exact ⟨hv, descendSquare W.comparison_isIso W.sourceUnitTriangle ha _ _ _ hr⟩

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation
theorem unshift {A D : Type*} [Category A] [Category D] (M : A ⥤ D)
    {a b u v : A} {x y : D}
    (i : a ≅ u) (j : b ≅ v) (p : u ⟶ v) (q : x ⟶ y)
    (t : M.obj a ⟶ x) (s : M.obj b ⟶ y)
    (h : M.map (i.hom ≫ p ≫ j.inv) ≫ s = t ≫ q) :
    M.map p ≫ M.map j.inv ≫ s = M.map i.inv ≫ t ≫ q := by
  rw [← h, ← M.map_comp_assoc i.inv, Iso.inv_hom_id_assoc, M.map_comp, Category.assoc]
namespace Degree
theorem closeFixed {D : Type*} [Category D] {x y a b c s t : D}
    (l : x ⟶ y) (j : y ≅ b) (i : x ⟶ a) (p : a ⟶ b)
    (e : a ⟶ c) (U : c ⟶ s) (V : b ≅ t) (q : s ⟶ t)
    (hl : l ≫ j.hom = i ≫ p) (hp : p ≫ V.hom = e ≫ U ≫ q) :
    l = (i ≫ e ≫ U) ≫ q ≫ V.inv ≫ j.inv := by
  apply (cancel_mono (j.hom ≫ V.hom)).1
  rw [← Category.assoc,hl,Category.assoc,hp]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

theorem projectFixed {A B D : SSet.{u}} (F : A ⟶ B) (G : B ⟶ D) (P : A ⟶ D)
    (hP : P = F ≫ G) {a v : A.HomotopyCategory} {b w u : A _⦋0⦌} {x y : B.HomotopyCategory}
    {s t : D.HomotopyCategory}
    (i : x ≅ (mapHomotopyCategory F).obj v)
    (j : y ≅ (mapHomotopyCategory F).obj (HomotopyCategory.mk u))
    (e : a ≅ v) (d : b = w) (z : u = w)
    (hv : F.app (op ⦋0⦌) b = F.app (op ⦋0⦌) u)
    (U : (mapHomotopyCategory P).obj a ≅ s)
    (V : (mapHomotopyCategory P).obj (HomotopyCategory.mk b) ≅ t) :
    let S := projectedIso F G hP (v := b)
      (eqToIso (congrArg HomotopyCategory.mk hv) ≪≫ j.symm)
    ∃ I : (mapHomotopyCategory G).obj x ≅ s,
      ∀ (l : x ⟶ y) (p : v ⟶ HomotopyCategory.mk w) (q : s ⟶ t),
        l ≫ (j ≪≫ (mapHomotopyCategory F).mapIso (eqToIso (congrArg HomotopyCategory.mk z))).hom =
          i.hom ≫ (mapHomotopyCategory F).map p →
        (mapHomotopyCategory P).map (e.hom ≫ p ≫ (eqToIso (congrArg HomotopyCategory.mk d)).inv) ≫ V.hom =
          U.hom ≫ q →
        (mapHomotopyCategory G).map l = I.hom ≫ q ≫ V.inv ≫ S.hom := by
  subst P
  subst u
  subst b
  let M := mapHomotopyCategory (F ≫ G)
  let N := mapHomotopyCategory G
  intro S
  refine ⟨N.mapIso i ≪≫ M.mapIso e.symm ≪≫ U, ?_⟩
  intro l p q hl hp
  have hl' : l ≫ j.hom = i.hom ≫ (mapHomotopyCategory F).map p := by
    erw [Iso.trans_hom,Functor.mapIso_hom] at hl
    simpa using hl
  have hp' : M.map p ≫ V.hom = M.map e.inv ≫ U.hom ≫ q := by
    simpa using unshift M e (Iso.refl _) p q U.hom V.hom hp
  have h := congrArg N.map hl'
  erw [N.map_comp,N.map_comp,HigherToposTheory.RelativeHomotopyBoundary.mapHomotopyCategory_comp_map F G] at h
  have hs : S.hom = N.map j.inv := by
    change N.map (eqToHom (congrArg HomotopyCategory.mk hv) ≫ j.inv) = _
    simp
  rw [hs]
  change N.map l = (N.map i.hom ≫ M.map e.inv ≫ U.hom) ≫ q ≫ V.inv ≫ N.map j.inv
  exact closeFixed (N.map l) (N.mapIso j) (N.map i.hom) (M.map p) (M.map e.inv) U.hom V q h hp'

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end

section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation
namespace Degree
open ArrowConeBundle
open RelativeHomotopyDeltaComparison
theorem rawTripleTest {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {e t z : X _⦋0⦌} (θ : Edge e t) (d : HomotopyCategory.mk t ⟶ HomotopyCategory.mk z)
    (hθ : IsLocalizationMorphism (truncatedObjectProperty 0 X) (SSet.yonedaEquiv.symm θ.edge))
    (hz : IsTruncatedObject 0 z)
    [GrpObj (HomotopyCategory.mk t)] [GrpObj (HomotopyCategory.mk z)]
    {U : X.HomotopyCategory} (l r m : U ⟶ HomotopyCategory.mk e)
    (hs : ∃ a, a ≫ lift l r = 𝟙 _)
    (hm : lift (l ≫ homMk θ) (r ≫ homMk θ) ≫ μ[HomotopyCategory.mk t] = m ≫ homMk θ)
    {A B : X.HomotopyCategory} (s : HomotopyCategory.mk e ⟶ A)
    (δ : A ⟶ B) (q : B ⟶ HomotopyCategory.mk z)
    (hδ : homMk θ ≫ d = s ≫ δ ≫ q) :
    IsMonHom d ↔
      lift ((l ≫ s) ≫ δ ≫ q) ((r ≫ s) ≫ δ ≫ q) ≫ μ[HomotopyCategory.mk z] =
        (m ≫ s) ≫ δ ≫ q := by
  rw [tripleMap hX θ d hθ hz l r m hs hm, hδ]
  simp only [Category.assoc]

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem triangleTest {C : SSet.{u + 1}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} (σ : Edge.CompStruct f g h) (n : ℕ)
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) n)
    (B : ArrowConeBundle (triangleEdgeInSlice σ))
    (k : targetOver (triangleEdgeInSlice σ) n ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (he : categoricalEquivalences k.left)
    (hk : nativeTargetIncl (triangleEdgeInSlice σ) n ≫ k = evaluatedSphereToRepresentable (triangleEdgeInSlice σ) n υ)
    (J : EdgeLimitCone (triangleEdgeInSlice σ) (fibJoinProj n))
    (hJ : overcategoryAmbientCone (SSet.const (overcategoryVertex g)) υ.cone = J.cone)
    (τ : SphereTruncation (overcategoryVertex g) (n+1)) (P : BoundarySourceProduct (triangleEdgeInSlice σ) τ)
    (F : RelativeHomotopyBoundary.pointSlice C y ⟶ RelativeHomotopyBoundary.pointSlice C x)
    (W : OriginalTriangleBoundary σ τ P υ F)
    (hX : IsInfinityTopos.{u, u + 1} (RelativeHomotopyBoundary.pointSlice C x))
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory] :
    let e := triangleEdgeInSlice σ
    let G := sphereSliceProjection h
    let hp := triangleProjection σ
    letI := W.comparison_isIso
    let I := (projectTransfer e n υ B k he (triangleBoundaryProjection σ)
        (OriginalTriangleBoundary.targetIsLocalization σ υ)).choose
    let proj := RelativeHomotopyDeltaComparison.boundarySliceToSource e
    let P_cone := evaluatedProductToCotensorSliceProdCone n τ P
    let sIso : HomotopyCategory.mk (proj.app (op ⦋0⦌) (overcategoryVertex P.evaluation)) ≅
        HomotopyCategory.mk (B.pullVertex (n+1)) :=
      eqToIso (congrArg HomotopyCategory.mk
        ((congrArg (proj.app (op ⦋0⦌))
          (overcategoryVertex_evaluatedProductToCotensorSliceProdCone_ev₁ n τ P).symm).trans
          (boundarySliceToSource_eq_iterSliceToSource_app e _))) ≪≫
        (pullShapeIsoSliceProd e (boundaryLastVertex (n+1)) τ.cone_restrict τ.isLimit P_cone (B.pull (n+1))).symm
      ∃ hv : proj.app (op ⦋0⦌) (overcategoryVertex υ.evaluation) = J.eval (fibJoinBase n) (fibJoinProj_base n),
        let tIso := eqToIso (congrArg HomotopyCategory.mk hv) ≪≫
          edgeLimitConeIso J (B.fibJoin n) (fibJoinBase n) (fibJoinProj_base n)
        let s := inv (homMk W.comparison) ≫ (projectedIso proj G hp sIso).hom
        let δ := (mapHomotopyCategory G).map (B.rawδ n)
        let q := (projectedIso proj G hp tIso).inv ≫ homMk (υ.unit.map (triangleBoundaryProjection σ))
        let v := F.app (op ⦋0⦌) ((sphereSliceProjection g).app (op ⦋0⦌) τ.object)
        let w := (triangleBoundaryProjection σ).app (op ⦋0⦌) υ.object
        let θ := originalSphereUnit τ F
        ∀ [GrpObj (HomotopyCategory.mk v)] [GrpObj (HomotopyCategory.mk w)],
        ∀ {U : (RelativeHomotopyBoundary.pointSlice C x).HomotopyCategory}
          (l r m : U ⟶ HomotopyCategory.mk (F.app (op ⦋0⦌)
            ((sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex τ.evaluation)))),
          (∃ a, a ≫ lift l r = 𝟙 _) →
          lift (l ≫ homMk θ) (r ≫ homMk θ) ≫ μ[HomotopyCategory.mk v] = m ≫ homMk θ →
          (IsMonHom (homMk W.boundary ≫ I.hom) ↔
            lift ((l ≫ s) ≫ δ ≫ q) ((r ≫ s) ≫ δ ≫ q) ≫ μ[HomotopyCategory.mk w] =
              (m ≫ s) ≫ δ ≫ q) := by
  obtain ⟨hv, H⟩ := triangleDescent σ n υ B k he hk J hJ τ P F W
  refine ⟨hv, ?_⟩
  intro tIso s δ q v w θ _ _ U l r m hs hm
  apply rawTripleTest hX θ _ W.originalSphereUnit_isLocalization (OriginalTriangleBoundary.targetTruncated σ υ) l r m hs hm s δ q
  unfold s
  rw [Category.assoc]
  exact H

end Degree
end RelativeHomotopyActionReconciliation
end
end HigherToposTheory
end
