module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FacePoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ReverseFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierTop
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PrismApply
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles

/-!
HTT 6.3.5.13 (b″), pp. 623–626. For the terminal-shift comparison following
Keima Akasaka (`@Yonoha`, Hub #4060 comment 8021263839), combine
`FacePoint.pointedMixedBoundary` / `FacePoint.shiftPointedBoundaries` and
`JoinedLeg.joinedTop_legIso_inv_app_at_finalVertex` on both triangles of a lifted
shift square `L ≫ q = square e`. Retaining the actual `faceJoin` and final-corner
point identity (which `CellDiagonal.DiagonalFace` forgets), both triangles share
one `mixedEdge` diagonal, evaluate their joined top paths to `(legIso (lTopSqAcrossComp s)).inv.app`
and `(legIso (lTopSqDownComp s)).inv.app` via `ReverseFaces.liftedCellReverseFaces`,
use the same final vertex in `L` derived from their common long edge while
preserving all endpoint casts to `CornerVertex.readPoint` of the original final corner,
and supply the exact paired inputs to `JoinedTopLegEq.faceCoordinates` for the two
`FaceCoordinates` of `ShiftReturn.CornerFaces` / `PrismApply.CylinderFaces`.
-/

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open AugmentedSimplexCategory (inl')
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open MarkedSSet SimplicialPresheaf.Correspondence
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open DisjointCoproductPullback

noncomputable section

/-! ### 1. Common final vertex from the common long edge and endpoint-cast transport -/

private theorem stdSimplex_const_two_eq_δ_zero_comp_δ_one :
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

private theorem stdSimplex_const_two_eq_δ_zero_comp_δ_zero :
    (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) : (Δ[0] : SSet.{v}) ⟶ Δ[2]) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- The final vertex `2` of any `2`-simplex `t` is the target `0`-face of its long `1`-face. -/
private theorem simplexVertexAt_two_eq_δ_zero_δ_one {X : SSet.{v}}
    (t : (Δ[2] : SSet.{v}) ⟶ X) :
    simplexVertexAt t 2 = SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) ≫ t := by
  rw [simplexVertexAt, stdSimplex_const_two_eq_δ_zero_comp_δ_one, Category.assoc]

/-- Two `2`-simplices sharing the same long `δ 1` edge have the exact same final vertex `2`. -/
private theorem simplexVertexAt_two_eq_of_δ_one_eq {X : SSet.{v}}
    {t₁ t₂ : (Δ[2] : SSet.{v}) ⟶ X}
    (h : SSet.stdSimplex.δ (1 : Fin 3) ≫ t₁ = SSet.stdSimplex.δ (1 : Fin 3) ≫ t₂) :
    simplexVertexAt t₁ 2 = simplexVertexAt t₂ 2 := by
  rw [simplexVertexAt_two_eq_δ_zero_δ_one, simplexVertexAt_two_eq_δ_zero_δ_one, h]

/-- The original `(1, 1)` final corner of a square `L : Δ[1] ⊗ Δ[1] ⟶ X`. -/
private abbrev squareFinalCorner {X : SSet.{v}} (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) :
    (Δ[0] : SSet.{v}) ⟶ X :=
  pt 1 ≫ leftCylinderEndpoint 1 Δ[1] ≫ L

/-- Derived from `triangle_one`, both triangles of `L` have the exact same final vertex. -/
private theorem upperTriangle_finalVertex_eq_lowerTriangle_finalVertex {X : SSet.{v}}
    (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) :
    simplexVertexAt (upperTriangle ≫ L) 2 = simplexVertexAt (lowerTriangle ≫ L) 2 :=
  simplexVertexAt_two_eq_of_δ_one_eq (by rw [← Category.assoc, triangle_one, Category.assoc])

private theorem lowerTriangle_finalVertex_eq_rightSide_target {X : SSet.{v}}
    (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) :
    simplexVertexAt (lowerTriangle ≫ L) 2 = SSet.stdSimplex.δ (0 : Fin 2) ≫ rightSide ≫ L := by
  rw [simplexVertexAt, stdSimplex_const_two_eq_δ_zero_comp_δ_zero, Category.assoc,
    ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), lowerTriangle_zero]

private theorem lowerTriangle_finalVertex_eq_bottomSide_target {X : SSet.{v}}
    (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) :
    simplexVertexAt (lowerTriangle ≫ L) 2 = SSet.stdSimplex.δ (0 : Fin 2) ≫ bottomSide ≫ L := by
  rw [← upperTriangle_finalVertex_eq_lowerTriangle_finalVertex, simplexVertexAt,
    stdSimplex_const_two_eq_δ_zero_comp_δ_zero, Category.assoc,
    ← Category.assoc (SSet.stdSimplex.δ (0 : Fin 3)), upperTriangle_zero]

private theorem lowerTriangle_finalVertex_eq_squareFinalCorner {X : SSet.{v}}
    (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) :
    simplexVertexAt (lowerTriangle ≫ L) 2 = squareFinalCorner L := by
  rw [lowerTriangle_finalVertex_eq_rightSide_target, squareFinalCorner,
    SSet.stdSimplex.δ_zero_eq_const]
  rfl

private theorem upperTriangle_finalVertex_eq_squareFinalCorner {X : SSet.{v}}
    (L : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X) :
    simplexVertexAt (upperTriangle ≫ L) 2 = squareFinalCorner L :=
  (upperTriangle_finalVertex_eq_lowerTriangle_finalVertex L).trans
    (lowerTriangle_finalVertex_eq_squareFinalCorner L)

/-- Over `L ≫ q = square e`, `squareFinalCorner L` lies over `universalPoint χ (node e 1 1)`. -/
private theorem squareFinalCorner_base
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (hL : L ≫ q = square e) :
    squareFinalCorner L ≫ (q ≫ χ) = universalPoint χ (node e 1 1) := by
  unfold squareFinalCorner
  rw [Category.assoc, Category.assoc, ← Category.assoc L q χ, hL]
  change pt 1 ≫ (row e 1 ≫ χ) = _
  rw [pt, ← Category.assoc, SSet.const_comp, SSet.const_comp]

/-- On a `LiftedComponent` at `y : (correspondenceFiber f 1) _⦋0⦌`, the original final corner
`squareFinalCorner L` is `SSet.const y ≫ intoTotal q e 1 f 1`. -/
private theorem liftedComponent_squareFinalCorner
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    {M' : SSet.{u + 2}} (P : M' ⟶ pullback q (row e 1)) (s : M' ⟶ Z)
    (hf : IsCartesianFibration (pullback.snd q (row e 1)))
    (hf' : IsCartesianFibration (P ≫ pullback.snd q (row e 1)))
    {r : correspondenceFiber (pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (pullback.snd q (row e 1)) 0}
    {r' : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0}
    (hr : (strictIntervalCorrespondence (pullback.snd q (row e 1))).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ pullback.snd q (row e 1))).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P (pullback.snd q (row e 1)) i,
      mapHomotopyCategory (correspondenceFiberMap P (pullback.snd q (row e 1)) i) ⊣
        mapHomotopyCategory G)
    (J : ∀ i, correspondenceFiber (pullback.snd q (row e 1)) i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z)
    (hL : LiftedComponent P (pullback.snd q (row e 1)) hf hf' hr hr' a q e
      s (pullback.fst q (row e 1)) J y L) :
    squareFinalCorner L = SSet.const y ≫ intoTotal q e 1 (pullback.snd q (row e 1)) 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hRight, _, _⟩ := hL
  rw [← lowerTriangle_finalVertex_eq_squareFinalCorner,
    lowerTriangle_finalVertex_eq_rightSide_target, hRight,
    Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  change SSet.const (((pullback.fst (pullback.snd q (row e 1)) (pt 1) ≫
    pullback.fst q (row e 1)).app (op ⦋0⦌)) y) = _
  exact (SSet.const_comp y (intoTotal q e 1 (pullback.snd q (row e 1)) 1)).symm

private theorem eqToHom_value_app_trans {B : Type*} {V : B → SSet.{v + 1}}
    {a b c : B} (h₁ : a = b) (h₂ : b = c) (h₃ : a = c) (p : (V a) _⦋0⦌) :
    (eqToHom (congrArg V h₃)).app (op ⦋0⦌) p =
      (eqToHom (congrArg V h₂)).app (op ⦋0⦌)
        ((eqToHom (congrArg V h₁)).app (op ⦋0⦌) p) := by
  subst h₁ h₂
  obtain rfl : h₃ = rfl := Subsingleton.elim _ _
  rfl

section
set_option backward.isDefEq.respectTransparency false
variable {Z : SSet.{v + 1}} (qχ : Z ⟶ ambientOppositeCatInfinity.{v})
  (m : Over.mk qχ ⟶ ambientUniversalProjection.{v})

/-- Equality of `0`-simplices `s₁ = s₂` in `Z` preserves `transposedVertex` under the induced
value cast on `rightDiagram`. -/
private theorem transposedVertex_cast_of_eq {s₁ s₂ : (Δ[0] : SSet.{v + 1}) ⟶ Z}
    (hs : s₁ = s₂)
    (hz : straighteningLabel qχ ambientLabel (SSet.yonedaEquiv s₁) =
      straighteningLabel qχ ambientLabel (SSet.yonedaEquiv s₂)) :
    (eqToHom (congrArg rightDiagram.{v}.value hz)).app (op ⦋0⦌)
        (SSet.yonedaEquiv
          (transposedVertex qχ ambientLabel ambientMarkedEvaluation.diagram m s₁)) =
      SSet.yonedaEquiv
        (transposedVertex qχ ambientLabel ambientMarkedEvaluation.diagram m s₂) := by
  subst hs
  obtain rfl : hz = rfl := Subsingleton.elim _ _
  rfl

/-- Equality of `0`-simplices `s₁ = s₂` in `Z` preserves `CornerVertex.readPoint`. -/
private theorem readPoint_congr_vertex
    (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    {s₁ s₂ : (Δ[0] : SSet.{v + 1}) ⟶ Z} (hs : s₁ = s₂)
    (h₁ : s₁ ≫ qχ = x) (h₂ : s₂ ≫ qχ = x) :
    readPoint x m s₁ h₁ = readPoint x m s₂ h₂ := by
  subst hs
  rfl

/-- Transporting a point `p = SSet.yonedaEquiv (transposedVertex ... s₁)` along any label equality
to a presentation `x` of `s₂ ≫ qχ` (where `s₁ = s₂`) yields `SSet.yonedaEquiv (readPoint x m s₂ h₂)`,
and transporting `p` further to any `w` factors through that `readPoint`. -/
private theorem transportedPoint_eq_readPoint
    {s₁ s₂ : (Δ[0] : SSet.{v + 1}) ⟶ Z} (hs : s₁ = s₂)
    {p : (rightDiagram.{v}.value
      (straighteningLabel qχ ambientLabel (SSet.yonedaEquiv s₁))) _⦋0⦌}
    (hp : p = SSet.yonedaEquiv
      (transposedVertex qχ ambientLabel ambientMarkedEvaluation.diagram m s₁))
    (x : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v})
    (h₂ : s₂ ≫ qχ = x) :
    let z₁ := straighteningLabel qχ ambientLabel (SSet.yonedaEquiv s₁)
    let vx := coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x)
    (z₁ = vx) ∧
      (∀ (hl' : z₁ = vx),
        (eqToHom (congrArg rightDiagram.{v}.value hl')).app (op ⦋0⦌) p =
          SSet.yonedaEquiv (readPoint x m s₂ h₂)) ∧
      ∀ {w : ambientOppositeQuasicategories.{v}} (hz : z₁ = w),
        ∃ (hw : vx = w),
          (eqToHom (congrArg rightDiagram.{v}.value hz)).app (op ⦋0⦌) p =
            (eqToHom (congrArg rightDiagram.{v}.value hw)).app (op ⦋0⦌)
              (SSet.yonedaEquiv (readPoint x m s₂ h₂)) := by
  subst hs
  have hEq : (eqToHom (congrArg rightDiagram.{v}.value (pointLabel x s₁ h₂))).app (op ⦋0⦌) p =
      SSet.yonedaEquiv (readPoint x m s₁ h₂) := by
    rw [hp]
    exact (SSet.yonedaEquiv_comp
      (transposedVertex qχ ambientLabel ambientMarkedEvaluation.diagram m s₁)
      (eqToHom (congrArg rightDiagram.{v}.value (pointLabel x s₁ h₂)))).symm
  refine ⟨pointLabel x s₁ h₂, ?_, ?_⟩
  · intro hl'
    obtain rfl : hl' = pointLabel x s₁ h₂ := Subsingleton.elim _ _
    exact hEq
  · intro w hz
    refine ⟨(pointLabel x s₁ h₂).symm.trans hz, ?_⟩
    exact (eqToHom_value_app_trans (V := rightDiagram.{v}.value) (pointLabel x s₁ h₂)
      ((pointLabel x s₁ h₂).symm.trans hz) hz p).trans
      (congrArg ((eqToHom (congrArg rightDiagram.{v}.value
        ((pointLabel x s₁ h₂).symm.trans hz))).app (op ⦋0⦌)) hEq)

end

private abbrev mixedEdgeSrc {Z : SSet.{v + 1}}
    (p : Z ⟶ ambientOppositeCatInfinity.{v})
    (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (e : Δ[1] ⟶ Z) {v₀ : ambientOppositeQuasicategories.{v}}
    (h : straighteningEdgeLabel p ambientLabel e = v₀) :
    (rightDiagram.{v}.value v₀) _⦋0⦌ :=
  SSet.yonedaEquiv (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m
    (SSet.stdSimplex.δ 1 ≫ e) ≫ eqToHom (congrArg rightDiagram.{v}.value h))

private abbrev mixedEdgeTgt {Z : SSet.{v + 1}}
    (p : Z ⟶ ambientOppositeCatInfinity.{v})
    (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (e : Δ[1] ⟶ Z) {v₀ : ambientOppositeQuasicategories.{v}}
    (h : straighteningEdgeLabel p ambientLabel e = v₀) :
    (rightDiagram.{v}.value v₀) _⦋0⦌ :=
  SSet.yonedaEquiv (rightDiagram.{v}.translateSimplex
    (straighteningEdgeMorphism p ambientLabel e)
    (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m
      (SSet.stdSimplex.δ 0 ≫ e)) ≫
    eqToHom (congrArg rightDiagram.{v}.value h))

attribute [local irreducible] edgeInverseImage legIso catInfinity.vertexEquiv
  lTopSqVertex lTopSqHoriz lTopSqVert lTopSqDiag lTopSqDownComp lTopSqAcrossComp reverseShift
  coherentStraighteningAdjunction coherentUnstraighteningHomEquiv straighteningLabel
  straighteningJoinedEdge straighteningJoinedVertex straighteningEdgeMorphism
  straighteningJoinedSimplex

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
/-- `JoinedTopLegEq` depends on `(z', hz, p)` only through the transported point in
`ambientPresheaf.value (op (catInfinity.vertexEquiv x.1))` and is proof-irrelevant in `hv`. -/
private theorem JoinedTopLegEq.congr_point
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c : Edge.CompStruct r e r'}
    {v z₁ z₂ : ambientOppositeQuasicategories.{u + 1}}
    {hv₁ hv₂ : v = op (catInfinity.vertexEquiv z.1)}
    {hz₁ : z₁ = op (catInfinity.vertexEquiv x.1)}
    {hz₂ : z₂ = op (catInfinity.vertexEquiv x.1)}
    {p₁ : (ambientPresheaf.{u + 1}.value z₁) _⦋0⦌}
    {p₂ : (ambientPresheaf.{u + 1}.value z₂) _⦋0⦌}
    {s₀ s₁ : (ambientPresheaf.{u + 1}.value v) _⦋0⦌}
    {d : Edge s₀ s₁}
    (h : JoinedTopLegEq c hv₁ hz₁ p₁ d)
    (hp : (eqToHom (congrArg ambientPresheaf.{u + 1}.value hz₁)).app (op ⦋0⦌) p₁ =
      (eqToHom (congrArg ambientPresheaf.{u + 1}.value hz₂)).app (op ⦋0⦌) p₂) :
    JoinedTopLegEq c hv₂ hz₂ p₂ d := by
  obtain rfl : hv₁ = hv₂ := Subsingleton.elim _ _
  have hx : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz₁)).app (op ⦋0⦌) p₁) =
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hz₂)).app (op ⦋0⦌) p₂) :=
    congrArg ULift.down hp
  let P (u₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌) : Prop :=
    ∃ (hs₀ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₁)).app (op ⦋0⦌) s₀) =
          (edgeInverseImage r').app (op ⦋0⦌) u₀)
      (hs₁ : ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₁)).app (op ⦋0⦌) s₁) =
          (edgeInverseImage r ≫ edgeInverseImage e).app (op ⦋0⦌) u₀),
      (homotopyCategoryULiftDown.{u + 2} (catInfinity.vertexEquiv z.1).1).map
          ((mapHomotopyCategory (eqToHom (congrArg ambientPresheaf.{u + 1}.value hv₁))).map
            (homMk d)) =
        eqToHom (congrArg HomotopyCategory.mk hs₀) ≫
          (legIso c).inv.app (HomotopyCategory.mk u₀) ≫
          eqToHom (congrArg HomotopyCategory.mk hs₁.symm)
  change P _ at h
  change P _
  exact hx ▸ h

/-! ### 2. Pointed single-face diagonal and joined-leg evaluation -/

section
variable {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
  (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
/-- Strengthened diagonal witness for a triangle `t : Δ[2] ⟶ Z` with prescribed long edge `d₀`
and `LTop` composition witness `c`, retaining the actual `a := faceJoin qχ m t`, its final vertex
`p = joinedTopFinalVertex A az ay`, the identification of `p` with `transposedVertex` and with
`CornerVertex.readPoint` of the final corner, `DiagonalEquation` on `mixedEdge qχ m d₀ hv₀`, and
`JoinedTopLegEq c` on every edge realizing the joined top path. -/
private def PointedDiagonalLeg
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom) : Prop :=
  let f := SSet.stdSimplex.δ (2 : Fin 3) ≫ t
  let g := SSet.stdSimplex.δ (0 : Fin 3) ≫ t
  let w := straighteningEdgeLabel qχ ambientLabel g
  let s_pt := simplexVertexAt t 2
  let z' := straighteningLabel qχ ambientLabel (SSet.yonedaEquiv s_pt)
  let a := faceJoin qχ m t
  let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
  let δ := mixedEdge qχ m d₀ hv₀
  ∃ (ha₀ : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ qχ) ≫ ambientLabel ≫
          SimplicialPresheaf.Correspondence.inclusion rightDiagram.{u + 1})
    (ax : A.obj ⟨⊥⟩ = old rightDiagram.{u + 1} v₀)
    (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram.{u + 1} z')
    (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram.{u + 1})
    (hf : straighteningEdgeLabel qχ ambientLabel f = v₀)
    (hx : op (ambientOppositeEdgeSource (f ≫ qχ)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ qχ)) = w),
    let ha := joinedOrdinalOldFace_of_transposed ha₀
    let hv : v₀ = op (catInfinity.vertexEquiv z.1) :=
      (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).1
    let hz : z' = op (catInfinity.vertexEquiv x.1) :=
      (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c) ha ax az).2
    let p : (rightDiagram.{u + 1}.value z') _⦋0⦌ := joinedTopFinalVertex A az ay
    let path := rightDiagram.{u + 1}.translateSimplex
      (joinedTopTriangleEdge ≫ homMap A ax az) (SSet.const p)
    p = SSet.yonedaEquiv (transposedVertex qχ ambientLabel ambientMarkedEvaluation.diagram m s_pt) ∧
    (∀ (x_base : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
        (h : s_pt ≫ qχ = x_base),
      (eqToHom (congrArg rightDiagram.{u + 1}.value (pointLabel x_base s_pt h))).app (op ⦋0⦌) p =
        SSet.yonedaEquiv (readPoint x_base m s_pt h)) ∧
    DiagonalEquation (mixedEdge qχ m f hf)
      ((mixedEdge qχ m g rfl).map (rightFunctor (f ≫ qχ) hx hy)) (homMk δ) path ∧
    ∀ {b : (rightDiagram.{u + 1}.value v₀) _⦋0⦌}
      (topEdge : Edge (mixedEdgeTgt qχ m d₀ hv₀) b),
      SSet.yonedaEquiv.symm topEdge.edge = path →
      JoinedTopLegEq c hv hz p topEdge

/-- Build `PointedDiagonalLeg` from a `FacePoint.PointedMixedBoundary` witness by passing its
exact `a := faceJoin qχ m t`, `ax`, `az`, `ay`, old-face equation, point equality, and top path to
`CellDiagonal.fixDiagonal` and `JoinedLeg.joinedTop_legIso_inv_app_at_finalVertex`. -/
private theorem pointedDiagonalLeg_of_pointedMixedBoundary
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    (hd₀ : SSet.stdSimplex.δ (1 : Fin 3) ≫ t = d₀)
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    (hbnd : PointedMixedBoundary qχ m t)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom) :
    PointedDiagonalLeg qχ m t d₀ hv₀ c ht := by
  subst hd₀
  obtain ⟨ha₀, ax, az, ay, hv_d, hx, hy, hp_eq, hread, hEq⟩ := hbnd
  have hvv₀ : straighteningEdgeLabel qχ ambientLabel (SSet.stdSimplex.δ (2 : Fin 3) ≫ t) = v₀ :=
    hv_d.symm.trans hv₀
  subst hvv₀
  obtain rfl : hv₀ = hv_d := Subsingleton.elim _ _
  refine ⟨ha₀, ax, az, ay, rfl, hx, hy, hp_eq, hread, fixDiagonal _ _ _ _ hEq, ?_⟩
  intro b topEdge htop
  exact joinedTop_legIso_inv_app_at_finalVertex c ht ha₀ ax az ay topEdge htop

/-- General single-face pointed diagonal and joined-leg lemma combining
`FacePoint.pointedMixedBoundary`, `CellDiagonal.fixDiagonal`, and
`JoinedLeg.joinedTop_legIso_inv_app_at_finalVertex` on the actual `faceJoin`. -/
private theorem pointedDiagonalFace_joinedLeg
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    (hd₀ : SSet.stdSimplex.δ (1 : Fin 3) ≫ t = d₀)
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom) :
    PointedDiagonalLeg qχ m t d₀ hv₀ c ht :=
  pointedDiagonalLeg_of_pointedMixedBoundary qχ m t d₀ hd₀ hv₀
    (pointedMixedBoundary qχ m t) c ht

private theorem PointedDiagonalLeg.baseVertex_eq
    {t : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c : Edge.CompStruct r e r'}
    {ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom}
    (hLeg : PointedDiagonalLeg qχ m t d₀ hv₀ c ht) :
    v₀ = op (catInfinity.vertexEquiv z.1) := by
  obtain ⟨ha₀, ax, az, _, _, _, _, _⟩ := hLeg
  exact (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c)
    (joinedOrdinalOldFace_of_transposed ha₀) ax az).1

private theorem PointedDiagonalLeg.cornerVertex_eq
    {t : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c : Edge.CompStruct r e r'}
    {ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom}
    (hLeg : PointedDiagonalLeg qχ m t d₀ hv₀ c ht)
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z} (hs : simplexVertexAt t 2 = s_corner)
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hcorner : s_corner ≫ qχ = x_node) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1) := by
  obtain ⟨ha₀, ax, az, _, _, _, _, hp, _, _, _⟩ := hLeg
  let hz := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c)
    (joinedOrdinalOldFace_of_transposed ha₀) ax az).2
  obtain ⟨_, _, hCast⟩ := transportedPoint_eq_readPoint qχ m hs hp x_node hcorner
  exact (hCast hz).choose

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
/-- Single-face pointed diagonal and joined-leg witness transported to `CornerVertex.readPoint`
of a common final corner `s_corner` over `x_node`, preserving `faceJoin` and all endpoint casts. -/
private def PointedDiagonalLegAtReadPoint
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    (s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z)
    (x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hcorner : s_corner ≫ qχ = x_node)
    (hv : v₀ = op (catInfinity.vertexEquiv z.1))
    (hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)) : Prop :=
  let f := SSet.stdSimplex.δ (2 : Fin 3) ≫ t
  let g := SSet.stdSimplex.δ (0 : Fin 3) ≫ t
  let w := straighteningEdgeLabel qχ ambientLabel g
  let s_pt := simplexVertexAt t 2
  let z' := straighteningLabel qχ ambientLabel (SSet.yonedaEquiv s_pt)
  let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ faceJoin qχ m t
  let p_corner := SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)
  ∃ (ax : A.obj ⟨⊥⟩ = old rightDiagram.{u + 1} v₀)
    (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram.{u + 1} z')
    (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram.{u + 1})
    (hf : straighteningEdgeLabel qχ ambientLabel f = v₀)
    (hx : op (ambientOppositeEdgeSource (f ≫ qχ)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ qχ)) = w)
    (hz : z' = op (catInfinity.vertexEquiv x.1))
    (hl : z' = coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv x_node)),
    let p := joinedTopFinalVertex A az ay
    let path := rightDiagram.{u + 1}.translateSimplex
      (joinedTopTriangleEdge ≫ homMap A ax az) (SSet.const p)
    (eqToHom (congrArg rightDiagram.{u + 1}.value hl)).app (op ⦋0⦌) p = p_corner ∧
    (eqToHom (congrArg ambientPresheaf.{u + 1}.value hz)).app (op ⦋0⦌) p =
      (eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner ∧
    DiagonalEquation (mixedEdge qχ m f hf)
      ((mixedEdge qχ m g rfl).map (rightFunctor (f ≫ qχ) hx hy))
      (homMk (mixedEdge qχ m d₀ hv₀)) path ∧
    ∀ {b : (rightDiagram.{u + 1}.value v₀) _⦋0⦌}
      (topEdge : Edge (mixedEdgeTgt qχ m d₀ hv₀) b),
      SSet.yonedaEquiv.symm topEdge.edge = path →
      JoinedTopLegEq c hv hnode p_corner topEdge

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
private theorem PointedDiagonalLeg.atReadPoint
    {t : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c : Edge.CompStruct r e r'}
    {ht : t ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm c.simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom}
    (hLeg : PointedDiagonalLeg qχ m t d₀ hv₀ c ht)
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z} (hs : simplexVertexAt t 2 = s_corner)
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hcorner : s_corner ≫ qχ = x_node)
    (hv : v₀ = op (catInfinity.vertexEquiv z.1))
    (hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)) :
    PointedDiagonalLegAtReadPoint qχ m t d₀ hv₀ c s_corner x_node hcorner hv hnode := by
  obtain ⟨ha₀, ax, az, ay, hf, hx, hy, hp, _, hDiag, hTop⟩ := hLeg
  let hz := (ambientJoinedVertex_of_boundary ht (compStruct_δ_one c)
    (joinedOrdinalOldFace_of_transposed ha₀) ax az).2
  obtain ⟨hl, hlEq, hCast⟩ := transportedPoint_eq_readPoint qχ m hs hp x_node hcorner
  obtain ⟨hnode', hEq⟩ := hCast hz
  obtain rfl : hnode' = hnode := Subsingleton.elim _ _
  refine ⟨ax, az, ay, hf, hx, hy, hz, hl, hlEq hl, hEq, hDiag, ?_⟩
  intro b topEdge htop
  exact (hTop topEdge htop).congr_point hEq

end

/-! ### 3. Strengthened paired diagonal witnesses on `L ≫ q = square e` -/

/-- Strengthened paired diagonal and joined-leg witness on `L ≫ q = square e`, sharing one
`mixedEdge` diagonal `δ`, both `PointedDiagonalLeg`s for `lTopSqAcrossComp s` and
`lTopSqDownComp s`, equality of the two triangles' final vertices with `squareFinalCorner L`, and
transport of both `p_across` and `p_down` (preserving all endpoint casts) to the `readPoint` of
`squareFinalCorner L` over `universalPoint (inverseImages X) (node e 1 1)`. -/
private def PointedPairedDiagonalLegs
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) : Prop :=
  let qχ := q ≫ inverseImages X
  let s := reverseShift (shiftOpSquare X e)
  let t_across := lowerTriangle ≫ L
  let t_down := upperTriangle ≫ L
  let d₀ := SSet.stdSimplex.δ (1 : Fin 3) ≫ t_across
  let v₀ := straighteningEdgeLabel qχ ambientLabel d₀
  let s_corner := squareFinalCorner L
  let x_node := universalPoint (inverseImages X) (node e 1 1)
  let v_node := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv x_node)
  simplexVertexAt t_down 2 = simplexVertexAt t_across 2 ∧
  simplexVertexAt t_across 2 = s_corner ∧
  simplexVertexAt t_down 2 = s_corner ∧
  ∃ (hcorner : s_corner ≫ qχ = x_node)
    (ht_across : t_across ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopSqAcrossComp s).simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    (ht_down : t_down ≫ qχ = (SSet.stdSimplex.opIso ⦋2⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopSqDownComp s).simplex.1) ≫
      catInfinity.oppositeIso.{u + 1}.hom)
    (hv : v₀ = op (catInfinity.vertexEquiv (lTopSqVertex s 1 1).1))
    (hnode : v_node = op (catInfinity.vertexEquiv (lTopSqVertex s 0 0).1)),
    PointedDiagonalLeg qχ m t_across d₀ rfl (lTopSqAcrossComp s) ht_across ∧
    PointedDiagonalLeg qχ m t_down d₀ rfl (lTopSqDownComp s) ht_down ∧
    PointedDiagonalLegAtReadPoint qχ m t_across d₀ rfl (lTopSqAcrossComp s)
      s_corner x_node hcorner hv hnode ∧
    PointedDiagonalLegAtReadPoint qχ m t_down d₀ rfl (lTopSqDownComp s)
      s_corner x_node hcorner hv hnode

/-- Combine `FacePoint.shiftPointedBoundaries` and `ReverseFaces.liftedCellReverseFaces` with
`pointedDiagonalLeg_of_pointedMixedBoundary` on both triangles of `L ≫ q = square e`, deriving
equality of the final vertices from the common long edge and transporting both `p`s to
`readPoint` of `squareFinalCorner L`. -/
private theorem shiftPointedLegs
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (hL : L ≫ q = square e) :
    PointedPairedDiagonalLegs X q e m L := by
  let qχ := q ≫ inverseImages X
  let s := reverseShift (shiftOpSquare X e)
  obtain ⟨hlo, hup, hdiag⟩ := shiftPointedBoundaries X m L
  obtain ⟨hAcrossRev, hDownRev⟩ := liftedCellReverseFaces X q e L hL
  have hSameFinal : simplexVertexAt (upperTriangle ≫ L) 2 =
      simplexVertexAt (lowerTriangle ≫ L) 2 :=
    simplexVertexAt_two_eq_of_δ_one_eq hdiag
  have hAcrossCorner : simplexVertexAt (lowerTriangle ≫ L) 2 = squareFinalCorner L :=
    lowerTriangle_finalVertex_eq_squareFinalCorner L
  have hDownCorner : simplexVertexAt (upperTriangle ≫ L) 2 = squareFinalCorner L :=
    hSameFinal.trans hAcrossCorner
  have hcorner : squareFinalCorner L ≫ qχ = universalPoint (inverseImages X) (node e 1 1) :=
    squareFinalCorner_base q e (inverseImages X) L hL
  have hLegAcross :=
    pointedDiagonalLeg_of_pointedMixedBoundary qχ m (lowerTriangle ≫ L)
      (SSet.stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L) rfl rfl hlo
      (lTopSqAcrossComp s) hAcrossRev.1
  have hLegDown :=
    pointedDiagonalLeg_of_pointedMixedBoundary qχ m (upperTriangle ≫ L)
      (SSet.stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L) hdiag rfl hup
      (lTopSqDownComp s) hDownRev.1
  have hv := hLegAcross.baseVertex_eq qχ m
  have hnode := hLegAcross.cornerVertex_eq qχ m hAcrossCorner hcorner
  exact ⟨hSameFinal, hAcrossCorner, hDownCorner, hcorner, hAcrossRev.1, hDownRev.1,
    hv, hnode, hLegAcross, hLegDown,
    hLegAcross.atReadPoint qχ m hAcrossCorner hcorner hv hnode,
    hLegDown.atReadPoint qχ m hDownCorner hcorner hv hnode⟩

/-! ### 4. Paired `JoinedTopLegEq.faceCoordinates` client for `CornerFaces` / `CylinderFaces` -/

attribute [local irreducible] homotopyCategoryULiftDown SimplicialPresheaf.translateSimplex
  ambientOppositeEdgeFunctor FaceCoordinates DiagonalEquation

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
/-- Concrete single-face `CellDiagonal.FaceCoordinates` implication on `mixedEdge` sides at
`(hv, hnode, p_corner)` with prescribed source and target casts `hsA` and `ht'`. -/
private def PointedSingleFaceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    (t : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r')
    {v_node : ambientOppositeQuasicategories.{u + 1}}
    (hv : v₀ = op (catInfinity.vertexEquiv z.1))
    (hnode : v_node = op (catInfinity.vertexEquiv x.1))
    (p_corner : (ambientPresheaf.{u + 1}.value v_node) _⦋0⦌)
    {A₀ : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    (hsA : A₀ = (joinedValueDownFunctor hv).obj (HomotopyCategory.mk (mixedEdgeSrc qχ m d₀ hv₀)))
    (ht' : (joinedValueDownFunctor hv).obj (HomotopyCategory.mk (mixedEdgeTgt qχ m d₀ hv₀)) =
      (mapHomotopyCategory (edgeInverseImage r')).obj
        (HomotopyCategory.mk
          (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app
            (op ⦋0⦌) p_corner))))
    (side : A₀ ⟶ (mapHomotopyCategory (edgeInverseImage r) ⋙
      mapHomotopyCategory (edgeInverseImage e)).obj
        (HomotopyCategory.mk
          (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app
            (op ⦋0⦌) p_corner)))) : Prop :=
  let f := SSet.stdSimplex.δ (2 : Fin 3) ≫ t
  let g := SSet.stdSimplex.δ (0 : Fin 3) ≫ t
  let w := straighteningEdgeLabel qχ ambientLabel g
  let F := joinedValueDownFunctor hv
  let δ := mixedEdge qχ m d₀ hv₀
  let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
    ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner)
  ∃ (hf : straighteningEdgeLabel qχ ambientLabel f = v₀)
    (hx : op (ambientOppositeEdgeSource (f ≫ qχ)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ qχ)) = w)
    (hx' : mixedEdgeSrc qχ m f hf = mixedEdgeSrc qχ m d₀ hv₀)
    (ha' : (rightFunctor (f ≫ qχ) hx hy).app (op ⦋0⦌) (mixedEdgeSrc qχ m g rfl) =
      mixedEdgeTgt qχ m f hf)
    (hb' : F.obj (HomotopyCategory.mk
        ((rightFunctor (f ≫ qχ) hx hy).app (op ⦋0⦌) (mixedEdgeTgt qχ m g rfl))) =
      (mapHomotopyCategory (edgeInverseImage r) ⋙
        mapHomotopyCategory (edgeInverseImage e)).obj (HomotopyCategory.mk x₀)),
    (side = eqToHom hsA ≫
        F.map (homMk ((mixedEdge qχ m f hf).ofEq hx' rfl) ≫
          homMk (((mixedEdge qχ m g rfl).map (rightFunctor (f ≫ qχ) hx hy)).ofEq ha' rfl)) ≫
        eqToHom hb' →
      FaceCoordinates F δ hsA ht' side ((legIso c).inv.app (HomotopyCategory.mk x₀)))

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
/-- Single-face `JoinedTopLegEq.faceCoordinates` client on a `PointedDiagonalLegAtReadPoint`
witness, retaining the concrete `mixedEdge` short and right sides without separate choices. -/
private theorem PointedDiagonalLegAtReadPoint.faceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    {t : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    {c : Edge.CompStruct r e r'}
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z}
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {hcorner : s_corner ≫ qχ = x_node}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)}
    (hAt : PointedDiagonalLegAtReadPoint qχ m t d₀ hv₀ c s_corner x_node hcorner hv hnode)
    {A₀ : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    (hsA : A₀ = (joinedValueDownFunctor hv).obj (HomotopyCategory.mk (mixedEdgeSrc qχ m d₀ hv₀)))
    (side : A₀ ⟶ (mapHomotopyCategory (edgeInverseImage r) ⋙
      mapHomotopyCategory (edgeInverseImage e)).obj
        (HomotopyCategory.mk
          (ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app
            (op ⦋0⦌) (SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)))))) :
    let F := joinedValueDownFunctor hv
    let p_corner := SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)
    let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
      ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner)
    ∃ (ht' : F.obj (HomotopyCategory.mk (mixedEdgeTgt qχ m d₀ hv₀)) =
        (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀)),
      PointedSingleFaceCoordinates qχ m t d₀ hv₀ c hv hnode p_corner hsA ht' side := by
  obtain ⟨_, _, _, hf, hx, hy, _, _, _, _, hDiag, hTop⟩ := hAt
  obtain ⟨hx', ha', ht', hb', hImp⟩ :=
    JoinedTopLegEq.faceCoordinates c hv hnode _ _ _ _ _ hDiag hTop hsA side
  exact ⟨ht', hf, hx, hy, hx', ha', hb', hImp⟩

section
attribute [local irreducible] PointedDiagonalLeg PointedDiagonalLegAtReadPoint
  PointedSingleFaceCoordinates SSet.hoFunctor coherentNerveVertexEquiv rTopEt rTopToLTopOp

/-- Polymorphic paired `CellDiagonal.FaceCoordinates` predicate sharing one functor
`F := joinedValueDownFunctor hv`, one diagonal `δ := mixedEdge qχ m d₀ hv₀`, one transported
object `x₀`, and one target cast `ht'` across two `LTop` triangles `c_down` and `c_across` with
common long edge `r'`. -/
private def PairedPointedFaceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    (t_down t_across : (Δ[2] : SSet.{u + 2}) ⟶ Z)
    (d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z)
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    (hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀)
    {x y_down y_across z : Tops.{u} _⦋0⦌}
    {r_down : Edge x y_down} {e_down : Edge y_down z}
    {r_across : Edge x y_across} {e_across : Edge y_across z}
    {r' : Edge x z}
    (c_down : Edge.CompStruct r_down e_down r')
    (c_across : Edge.CompStruct r_across e_across r')
    {v_node : ambientOppositeQuasicategories.{u + 1}}
    (hv : v₀ = op (catInfinity.vertexEquiv z.1))
    (hnode : v_node = op (catInfinity.vertexEquiv x.1))
    (p_corner : (ambientPresheaf.{u + 1}.value v_node) _⦋0⦌) : Prop :=
  let F := joinedValueDownFunctor hv
  let x₀ : (catInfinity.vertexEquiv x.1).1 _⦋0⦌ :=
    ULift.down ((eqToHom (congrArg ambientPresheaf.{u + 1}.value hnode)).app (op ⦋0⦌) p_corner)
  ∀ {A₀ : HomotopyCategory (catInfinity.vertexEquiv z.1).1}
    (hsA : A₀ = F.obj (HomotopyCategory.mk (mixedEdgeSrc qχ m d₀ hv₀)))
    (side_down : A₀ ⟶ (mapHomotopyCategory (edgeInverseImage r_down) ⋙
      mapHomotopyCategory (edgeInverseImage e_down)).obj (HomotopyCategory.mk x₀))
    (side_across : A₀ ⟶ (mapHomotopyCategory (edgeInverseImage r_across) ⋙
      mapHomotopyCategory (edgeInverseImage e_across)).obj (HomotopyCategory.mk x₀)),
    ∃ (ht' : F.obj (HomotopyCategory.mk (mixedEdgeTgt qχ m d₀ hv₀)) =
          (mapHomotopyCategory (edgeInverseImage r')).obj (HomotopyCategory.mk x₀)),
      PointedSingleFaceCoordinates qχ m t_down d₀ hv₀ c_down
        hv hnode p_corner hsA ht' side_down ∧
      PointedSingleFaceCoordinates qχ m t_across d₀ hv₀ c_across
        hv hnode p_corner hsA ht' side_across

-- The pointed leg comparison reduces the joined edge and its transported vertex.
set_option maxHeartbeats 400000 in
/-- Combine two `PointedDiagonalLegAtReadPoint` witnesses sharing `(d₀, hv₀, r', s_corner, x_node,
hcorner, hv, hnode)` into `PairedPointedFaceCoordinates` with one shared target cast `ht'`. -/
private theorem PointedDiagonalLegAtReadPoint.pairedFaceCoordinates
    {Z : SSet.{u + 2}} (qχ : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk qχ ⟶ ambientUniversalProjection.{u + 1})
    {t_down t_across : (Δ[2] : SSet.{u + 2}) ⟶ Z}
    {d₀ : (Δ[1] : SSet.{u + 2}) ⟶ Z}
    {v₀ : ambientOppositeQuasicategories.{u + 1}}
    {hv₀ : straighteningEdgeLabel qχ ambientLabel d₀ = v₀}
    {x y_down y_across z : Tops.{u} _⦋0⦌}
    {r_down : Edge x y_down} {e_down : Edge y_down z}
    {r_across : Edge x y_across} {e_across : Edge y_across z}
    {r' : Edge x z}
    {c_down : Edge.CompStruct r_down e_down r'}
    {c_across : Edge.CompStruct r_across e_across r'}
    {s_corner : (Δ[0] : SSet.{u + 2}) ⟶ Z}
    {x_node : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {hcorner : s_corner ≫ qχ = x_node}
    {hv : v₀ = op (catInfinity.vertexEquiv z.1)}
    {hnode : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv x_node) =
      op (catInfinity.vertexEquiv x.1)}
    (hDown : PointedDiagonalLegAtReadPoint qχ m t_down d₀ hv₀ c_down
      s_corner x_node hcorner hv hnode)
    (hAcross : PointedDiagonalLegAtReadPoint qχ m t_across d₀ hv₀ c_across
      s_corner x_node hcorner hv hnode) :
    PairedPointedFaceCoordinates qχ m t_down t_across d₀ hv₀ c_down c_across hv hnode
      (SSet.yonedaEquiv (readPoint x_node m s_corner hcorner)) := by
  intro A₀ hsA side_down side_across
  obtain ⟨ht', hCoordsD⟩ := hDown.faceCoordinates qχ m hsA side_down
  obtain ⟨htA', hCoordsA⟩ := hAcross.faceCoordinates qχ m hsA side_across
  obtain rfl : htA' = ht' := Subsingleton.elim _ _
  exact ⟨htA', hCoordsD, hCoordsA⟩

end

section
attribute [local irreducible] PointedDiagonalLeg PointedDiagonalLegAtReadPoint
  PointedSingleFaceCoordinates PairedPointedFaceCoordinates
  SSet.hoFunctor coherentNerveVertexEquiv rTopEt rTopToLTopOp

/-- Paired `JoinedTopLegEq.faceCoordinates` conclusion on `L ≫ q = square e` for both
`FaceCoordinates` (`legIso (lTopSqDownComp s)` and `legIso (lTopSqAcrossComp s)`) in
`ShiftReturn.CornerFaces` / `PrismApply.CylinderFaces`. -/
private def ShiftPointedFaceCoordinates
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) : Prop :=
  let qχ := q ≫ inverseImages X
  let s := reverseShift (shiftOpSquare X e)
  let t_across := lowerTriangle ≫ L
  let t_down := upperTriangle ≫ L
  let d₀ := SSet.stdSimplex.δ (1 : Fin 3) ≫ t_across
  let v₀ := straighteningEdgeLabel qχ ambientLabel d₀
  let s_corner := squareFinalCorner L
  let x_node := universalPoint (inverseImages X) (node e 1 1)
  let v_node := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv x_node)
  ∃ (hcorner : s_corner ≫ qχ = x_node)
    (hv : v₀ = op (catInfinity.vertexEquiv (lTopSqVertex s 1 1).1))
    (hnode : v_node = op (catInfinity.vertexEquiv (lTopSqVertex s 0 0).1)),
    PairedPointedFaceCoordinates qχ m t_down t_across d₀ rfl
      (lTopSqDownComp s) (lTopSqAcrossComp s) hv hnode
      (SSet.yonedaEquiv (readPoint x_node m s_corner hcorner))

/-- Exact paired `JoinedTopLegEq.faceCoordinates` client on `L ≫ q = square e`. -/
private theorem shiftPointedFaceCoordinates
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (hL : L ≫ q = square e) :
    ShiftPointedFaceCoordinates X q e m L := by
  obtain ⟨_, _, _, hcorner, _, _, hv, hnode, _, _, hAtA, hAtD⟩ :=
    shiftPointedLegs X q e m L hL
  exact ⟨hcorner, hv, hnode,
    PointedDiagonalLegAtReadPoint.pairedFaceCoordinates (q ≫ inverseImages X) m hAtD hAtA⟩

end

/-- On a `LiftedComponent` at `y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌`,
the `readPoint` of `squareFinalCorner L` in `PointedPairedDiagonalLegs` and
`shiftPointedFaceCoordinates` coincides with `CornerVertex.rowVertexRead` at `SSet.const y`. -/
private theorem liftedComponent_readPoint_eq_rowVertex
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    {M' : SSet.{u + 2}} (P : M' ⟶ pullback q (row e 1)) (s : M' ⟶ Z)
    (hf : IsCartesianFibration (pullback.snd q (row e 1)))
    (hf' : IsCartesianFibration (P ≫ pullback.snd q (row e 1)))
    {r : correspondenceFiber (pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (pullback.snd q (row e 1)) 0}
    {r' : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0}
    (hr : (strictIntervalCorrespondence (pullback.snd q (row e 1))).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ pullback.snd q (row e 1))).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P (pullback.snd q (row e 1)) i,
      mapHomotopyCategory (correspondenceFiberMap P (pullback.snd q (row e 1)) i) ⊣
        mapHomotopyCategory G)
    (J : ∀ i, correspondenceFiber (pullback.snd q (row e 1)) i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z)
    (hSq : L ≫ q = square e)
    (hL : LiftedComponent P (pullback.snd q (row e 1)) hf hf' hr hr' a q e
      s (pullback.fst q (row e 1)) J y L) :
    readPoint (universalPoint (inverseImages X) (node e 1 1)) m (squareFinalCorner L)
        (squareFinalCorner_base q e (inverseImages X) L hSq) =
      readPoint (universalPoint (inverseImages X) (node e 1 1)) m
        (SSet.const y ≫ intoTotal q e 1 (pullback.snd q (row e 1)) 1)
        (rowVertexBase q e (inverseImages X) 1 (pullback.snd q (row e 1)) rfl 1 (SSet.const y)) :=
  readPoint_congr_vertex (q ≫ inverseImages X) m
    (universalPoint (inverseImages X) (node e 1 1))
    (liftedComponent_squareFinalCorner q e P s hf hf' hr hr' a J y L hL) _ _

end

end HigherToposTheory.ShiftSection
