module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftRestrict
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VertexUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter6.UniversalFiberTransport

/-! HTT 6.3.5.13 (b″), p. 625. Object comparisons for the actual shift
square (Keima Akasaka, Hub #4060 comment 8021263839). -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories RightMappingComparison
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {A Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
  {r : A ⟶ S} {p : Z ⟶ S} (φ : coherentRealization.obj S ⟶ B)
  (j : Over.mk r ⟶ Over.mk p) (s : Δ[0] ⟶ A)

private theorem cornerLabel :
    straighteningLabel p φ (SSet.yonedaEquiv (s ≫ j.left)) =
      straighteningLabel r φ (SSet.yonedaEquiv s) := by
  unfold straighteningLabel
  rw [SSet.yonedaEquiv_comp, ← types_comp_apply, ← NatTrans.comp_app,
    show j.left ≫ p = r from Over.w j]

private theorem joinedCorner :
    straighteningJoinedVertex r φ s ≫ SimplicialPresheafDiagram.component
      ((coherentStraighteningFunctor φ).map j) (straighteningLabel r φ (SSet.yonedaEquiv s)) =
    straighteningJoinedVertex p φ (s ≫ j.left) ≫
      eqToHom (congrArg (coherentStraighteningPresheaf p φ).value (cornerLabel φ j s)) := by
  let L := coherentRelativeConeMap j.left (show j.left ≫ p = r from Over.w j) φ
  have w : straighteningJoinedOrdinalSimplex r φ s ≫ L =
      straighteningJoinedOrdinalSimplex p φ (s ≫ j.left) := by
    unfold straighteningJoinedOrdinalSimplex L
    rw [Category.assoc, straighteningJoinedSimplex_naturality]
  have hx := congrArg (fun k : B ⟶ coherentRelativeCone p φ ↦
    k.obj (straighteningLabel r φ (SSet.yonedaEquiv s)))
    (coherentRelativeConeMap_base j.left (show j.left ≫ p = r from Over.w j) φ)
  have hy := coherentRelativeConeMap_apex φ j.left (show j.left ≫ p = r from Over.w j)
  have hc := homMap_comp w (joinedOrdinal_vertex_zero r φ s) (joinedOrdinal_vertex_last r φ s)
    hx hy ((joinedOrdinal_vertex_zero p φ (s ≫ j.left)).trans
      (congrArg (coherentRelativeConeBase p φ).obj (cornerLabel φ j s)))
    (joinedOrdinal_vertex_last p φ (s ≫ j.left))
  rw [coherentStraighteningFunctor_map_component]
  change straighteningJoinedVertex r φ s ≫ homMap L hx hy = _
  unfold straighteningJoinedVertex
  rw [Category.assoc, hc, Category.assoc]
  simp [homMap, Category.assoc, eqToHom_trans]

private theorem cornerPrecomp (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F) :
    transposedVertex r φ F (j ≫ m) s =
      transposedVertex p φ F m (s ≫ j.left) ≫
        eqToHom (congrArg F.presheaf.value (cornerLabel φ j s)) := by
  unfold transposedVertex
  rw [Adjunction.homEquiv_naturality_left_symm, SimplicialPresheafDiagram.component_comp,
    ← Category.assoc, joinedCorner]
  exact vertexCast _ (cornerLabel φ j s) _
end

section
variable {A Z : SSet.{v + 1}} {p : Z ⟶ ambientOppositeCatInfinity.{v}}
  {r : A ⟶ ambientOppositeCatInfinity.{v}}
  (x : Δ[0] ⟶ ambientOppositeCatInfinity.{v})

private theorem pointLabel (s : Δ[0] ⟶ Z) (h : s ≫ p = x) :
    straighteningLabel p ambientLabel (SSet.yonedaEquiv s) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x) := by
  unfold straighteningLabel
  rw [← SSet.yonedaEquiv_comp, h, coherentNerveVertexEquiv_apply]

private abbrev readPoint (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (h : s ≫ p = x) : Δ[0] ⟶ (vertexValue x).obj :=
  transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s ≫
    eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value (pointLabel x s h))

private theorem readPoint_restrict (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (h : s ≫ p = x) :
    readPoint x ((Over.homMk s h : Over.mk x ⟶ Over.mk p) ≫ m) (𝟙 _) (Category.id_comp _) = readPoint x m s h := by
  let j : Over.mk x ⟶ Over.mk p := Over.homMk s h
  unfold readPoint
  rw [cornerPrecomp ambientLabel j, Category.assoc, eqToHom_trans]
  change transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m (𝟙 _ ≫ s) ≫ _ = _
  have aux (t : Δ[0] ⟶ Z) (ht : t = s)
      (d : ambientMarkedEvaluation.diagram.presheaf.value
        (straighteningLabel p ambientLabel (SSet.yonedaEquiv t)) = (vertexValue x).obj) :
      transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m t ≫ eqToHom d =
        readPoint x m s h := by
    subst t
    rfl
  apply aux _ (Category.id_comp _)

private theorem readPoint_eq (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (n : Over.mk r ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (t : Δ[0] ⟶ A) (hs : s ≫ p = x) (ht : t ≫ r = x)
    (w : s ≫ m.left = t ≫ n.left) : readPoint x m s hs = readPoint x n t ht := by
  rw [← readPoint_restrict x m s hs, ← readPoint_restrict x n t ht,
    show (Over.homMk s hs : Over.mk x ⟶ Over.mk p) ≫ m = (Over.homMk t ht : Over.mk x ⟶ Over.mk r) ≫ n from Over.OverMorphism.ext w]
end

section
variable {S : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v}) (a : S _⦋0⦌)
local notation "x" => universalPoint χ a

private abbrev fiberReader : Over.mk (SSet.const (χ.app _ a) : pullback ambientUniversalProjection.{v}.hom x ⟶ _) ⟶
    ambientUniversalProjection.{v} :=
  Over.homMk (pullback.fst _ x) (by rw [pullback.condition, universalPoint, SSet.comp_const]; rfl)

private abbrev fiberVertex (t : Δ[0] ⟶ pullback ambientUniversalProjection.{v}.hom x) : Δ[0] ⟶ modelAt χ a :=
  readPoint x (fiberReader χ a) t (SSet.comp_const _ _)

private theorem fiberVertex_lift (s : Δ[0] ⟶ modelAt χ a) :
    fiberVertex χ a (s ≫ universalFiberLift x) = s := by
  let m : Over.mk (SSet.const (χ.app _ a) : modelAt χ a ⟶ _) ⟶ ambientUniversalProjection.{v} :=
    Over.homMk (modelIn χ a ≫ pullback.fst _ χ) (by
      rw [modelIn, pullback.lift_fst, universalFiberInclusion_comp, SSet.comp_const]; rfl)
  refine (readPoint_eq x (fiberReader χ a) m _ s (SSet.comp_const _ _) (SSet.comp_const _ _) ?_).trans
    (transposedVertex_modelIn_fst χ a s)
  change (s ≫ universalFiberLift x) ≫ pullback.fst _ x = s ≫ modelIn χ a ≫ pullback.fst _ χ
  rw [Category.assoc, universalFiberLift_fst, modelIn, pullback.lift_fst]
end

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
  {f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ}
  (hf : f ≫ pullback.snd _ χ = q)
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
  (hm : m.left = f ≫ pullback.fst _ χ)
  (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k))
  (i : Fin 2) (y : Δ[0] ⟶ correspondenceFiber g i)

include w in
private theorem rowVertexBase :
    (y ≫ intoTotal q e k g i) ≫ q ≫ χ = universalPoint χ (node e k i) := by
  rw [Category.assoc, ← Category.assoc (intoTotal _ _ _ _ _), (rowPoint q e k g w i).w,
    Category.assoc, SSet.const_comp, SSet.comp_const, SSet.comp_const]

include hm in
private theorem rowVertexRead :
    fiberVertex χ (node e k i) (y ≫ rowUniversalLift q e χ hf k g w i) =
      readPoint (universalPoint χ (node e k i)) m (y ≫ intoTotal q e k g i)
        (rowVertexBase q e χ k g w i y) := by
  apply readPoint_eq
  change (y ≫ rowUniversalLift q e χ hf k g w i) ≫ pullback.fst _ _ =
    (y ≫ intoTotal q e k g i) ≫ m.left
  rw [Category.assoc, rowUniversalLift_fst, Category.assoc y (intoTotal _ _ _ _ _), hm]

/- Both ends of the actual counit in the strict fiber, evaluated with the
same vertex reader. The chosen inverse in the corner is only quasi-inverse. -/
include hm in
private theorem rowCornerVertex :
    let a := node e k i
    let t := y ≫ rowUniversalLift q e χ hf k g w i
    ∃ s : Δ[0] ⟶ modelAt χ a,
      (rowCornerFunctor q e χ hf k g w i).obj (HomotopyCategory.mk (SSet.yonedaEquiv y)) =
        HomotopyCategory.mk (SSet.yonedaEquiv s) ∧
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (s ≫ universalFiberLift (universalPoint χ a))) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv t)) ∧
      fiberVertex χ a (s ≫ universalFiberLift (universalPoint χ a)) = s ∧
      fiberVertex χ a t = readPoint (universalPoint χ a) m (y ≫ intoTotal q e k g i)
        (rowVertexBase q e χ k g w i y) := by
  intro a t
  let c := (rowCornerFunctor q e χ hf k g w i).obj (HomotopyCategory.mk (SSet.yonedaEquiv y))
  have rep : ∃ s : Δ[0] ⟶ modelAt χ a, c = HomotopyCategory.mk (SSet.yonedaEquiv s) := by
    induction c using HomotopyCategory.rec with
    | mk z => exact ⟨SSet.const z, by rw [SSet.yonedaEquiv_const]⟩
  obtain ⟨s, hs⟩ := rep
  refine ⟨s, hs, ?_, fiberVertex_lift χ a s, rowVertexRead q e χ hf m hm k g w i y⟩
  have iso := (rowCornerLiftIso q e χ hf k g w i).app (HomotopyCategory.mk (SSet.yonedaEquiv y))
  change (mapHomotopyCategory (universalFiberLift (universalPoint χ a))).obj c ≅ _ at iso
  rw [hs] at iso
  unfold t
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  exact ⟨iso⟩

/- The object law is the interface to FiberAction. Keep the component of
rowCornerLiftIso itself, since its naturality is needed on both sides. -/
private def rowCornerVertexIso
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hD : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ (node e k i) t)))
    (hm' : m.left = f ≫ pullback.fst _ χ) :
    (rowCornerFunctor q e χ hf k g w i).obj (HomotopyCategory.mk (SSet.yonedaEquiv y)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readPoint (universalPoint χ (node e k i)) m (y ≫ intoTotal q e k g i)
          (rowVertexBase q e χ k g w i y))) := by
  let a := node e k i
  have left (z : HomotopyCategory (modelAt χ a)) :
      D.obj ((mapHomotopyCategory (universalFiberLift (universalPoint χ a))).obj z) = z := by
    induction z using HomotopyCategory.rec with
    | mk z =>
      have H := hD (SSet.const z ≫ universalFiberLift (universalPoint χ a))
      rw [fiberVertex_lift, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at H
      exact H
  refine eqToIso (left _).symm ≪≫
    D.mapIso ((rowCornerLiftIso q e χ hf k g w i).app
      (HomotopyCategory.mk (SSet.yonedaEquiv y))) ≪≫ eqToIso ?_
  have H := hD (y ≫ rowUniversalLift q e χ hf k g w i)
  rw [rowVertexRead q e χ hf m hm' k g w i y, SSet.yonedaEquiv_comp] at H
  exact H
end

-- Both rows of the same moving square, including the non-definitional
-- projection on the transported row.
example (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsCartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2}) (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e) :
    let χ := inverseImages X
    let r := pullback.snd q (row e 1)
    let P := transport q e H h
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (hf : f ≫ pullback.snd _ χ = q),
      m.left = f ≫ pullback.fst _ χ ∧
      (∀ i y, fiberVertex χ (node e 1 i) (y ≫ rowUniversalLift q e χ hf 1 r rfl i) =
        readPoint _ m (y ≫ intoTotal q e 1 r i) (rowVertexBase q e χ 1 r rfl i y)) ∧
      (∀ i y, fiberVertex χ (node e 0 i)
          (y ≫ rowUniversalLift q e χ hf 0 (P ≫ r) (transport_proj q e H h) i) =
        readPoint _ m (y ≫ intoTotal q e 0 (P ≫ r) i)
          (rowVertexBase q e χ 0 (P ≫ r) (transport_proj q e H h) i y)) := by
  intro χ r P
  obtain ⟨f, m, hf, _, hm, _⟩ := cellCorners X q hq hclass e H h
  exact ⟨f, m, hf, hm, rowVertexRead q e χ hf m hm 1 r rfl,
    rowVertexRead q e χ hf m hm 0 (P ≫ r) (transport_proj q e H h)⟩

-- The reader distinguishes the two endpoints of the walking arrow.
example :
    let C : SmallQuasicategory.{0} := ⟨(Δ[1] : SSet.{0}), inferInstance⟩
    let b := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).symm (op C)
    let χ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0} := SSet.const b
    let a := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    ∃ t t', fiberVertex χ a t ≠ fiberVertex χ a t' := by
  intro C b χ a
  have h : modelAt χ a = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) := by
    have hc : (SSet.const (χ.app (op ⦋0⦌) a) : Δ[0] ⟶ _) = SSet.const b :=
      (SSet.const_comp a χ).symm.trans (SSet.comp_const (SSet.const a) b)
    dsimp only [modelAt]
    rw [hc, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have pair : ∃ s t : Δ[0] ⟶ modelAt χ a, s ≠ t := by
    rw [h]
    refine ⟨SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0)),
      SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 1)), fun w ↦ ?_⟩
    have hw := congrArg SSet.yonedaEquiv w
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hw
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective
      (congrArg ULift.down hw))
  obtain ⟨s, t, hst⟩ := pair
  exact ⟨s ≫ universalFiberLift _, t ≫ universalFiberLift _, by
    rw [fiberVertex_lift, fiberVertex_lift]
    exact hst⟩

end
end HigherToposTheory.ShiftSection
