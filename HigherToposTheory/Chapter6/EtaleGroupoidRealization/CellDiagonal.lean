module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellPasting
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeLaw
import all HigherToposTheory.Chapter3.MarkedStraighteningNotation
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories

/-! HTT 6.3.5.13 (b″), p. 625. Read both triangles of the terminal shift
in the fiber of their common diagonal, following Keima Akasaka
(Hub #4060, comment 8021263839). -/

open CategoryTheory MonoidalCategory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl')
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
noncomputable section
open Limits CartesianMonoidalCategory
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms

section
variable {K : SSet.{u}} {x y x' z a b : K _⦋0⦌}

/-- Put the source cast on the first edge so the diagonal itself is unchanged. -/
private def DiagonalEquation (short : Edge x y) (right : Edge a b)
    (diagonal : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk z) (topEval : Δ[1] ⟶ K) : Prop :=
  ∃ (hs : x = x') (hr : a = y) (topEdge : Edge z b),
    SSet.yonedaEquiv.symm topEdge.edge = topEval ∧
    homMk (short.ofEq hs rfl) ≫ homMk (right.ofEq hr rfl) = diagonal ≫ homMk topEdge

private theorem fixDiagonal (short : Edge x y) (long : Edge x' z) (right : Edge a b)
    (topEval : Δ[1] ⟶ K) (h : BoundaryEquation short long right topEval) :
    DiagonalEquation short right (homMk long) topEval := by
  obtain ⟨hs, hr, t, ht, eq⟩ := h
  subst x'
  exact ⟨rfl, hr, t, ht, eq⟩

end

set_option backward.isDefEq.respectTransparency false
variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk p ⟶ ambientUniversalProjection)

/-- Retain the actual top path and its restriction to the classifier. -/
private def DiagonalFace (t : Δ[2] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r) : Prop :=
    let f := stdSimplex.δ 2 ≫ t
    let g := stdSimplex.δ 0 ≫ t
    let w := straighteningEdgeLabel p ambientLabel g
    ∃ a : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram,
      coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ p) ≫ ambientLabel ≫ SimplicialPresheaf.Correspondence.inclusion rightDiagram ∧
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      ∃ (z : ambientOppositeQuasicategories.{u}) (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
        (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram z)
        (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram)
        (hf : straighteningEdgeLabel p ambientLabel f = v)
        (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v)
        (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = w),
        DiagonalEquation (mixedEdge p m f hf)
          ((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy)) diagonal
          (rightDiagram.translateSimplex
            (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
              (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax az)
            (SSet.const ((homMap A az ay).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
                (⊤ : SquareOrdinal.{u + 1}) le_top)))))

private theorem diagonalFace_of_boundary (t : Δ[2] ⟶ Z) (d : Δ[1] ⟶ Z)
    (hd : stdSimplex.δ 1 ≫ t = d) (h : MixedBoundary p m t) :
    DiagonalFace p m t (homMk (mixedEdge p m d rfl)) := by
  subst d
  suffices ∃ (v : ambientOppositeQuasicategories.{u})
      (hv : straighteningEdgeLabel p ambientLabel (stdSimplex.δ 1 ≫ t) = v),
      DiagonalFace p m t (homMk (mixedEdge p m (stdSimplex.δ 1 ≫ t) hv)) by
    obtain ⟨v, hv, face⟩ := this
    subst v
    exact face
  obtain ⟨a, ha, z, ax, az, ay, hv, hx, hy, eq⟩ := h
  exact ⟨_, hv, a, ha, z, ax, az, ay, rfl, hx, hy, fixDiagonal _ _ _ _ eq⟩

private def PairedDiagonal (L : Δ[1] ⊗ Δ[1] ⟶ Z) : Prop :=
    let diagonal := homMk (mixedEdge p m (stdSimplex.δ 1 ≫ lowerTriangle ≫ L) rfl)
    DiagonalFace p m (lowerTriangle ≫ L) diagonal ∧
    DiagonalFace p m (upperTriangle ≫ L) diagonal

private theorem pairedDiagonal (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (diag : stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
      stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L) :
    PairedDiagonal p m L :=
  ⟨diagonalFace_of_boundary p m (lowerTriangle ≫ L) _ rfl (triangleBoundary p m _),
   diagonalFace_of_boundary p m (upperTriangle ≫ L) _ diag (triangleBoundary p m _)⟩

-- The common lifted diagonal carries the two endpoint casts through both faces.
set_option maxHeartbeats 300000 in
/-- Both faces use the same typed arrow at every component of the lifted cylinder. -/
private theorem liftedCellDiagonal
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    let c := inverseImages X
    ∃ (g : Z ⟶ pullback ambientUniversalProjection.hom c)
      (m : Over.mk (q ≫ c) ⟶ ambientUniversalProjection),
      g ≫ pullback.snd _ c = q ∧ SimplicialMap.IsCategoricalEquivalence g ∧
      m.left = g ≫ pullback.fst _ c ∧
      ∀ (e : Δ[1] ⟶ Base) (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
        (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
        (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)),
        let P := transport q e H h
        let f := pullback.snd q (row e 1)
        let hf : IsCartesianFibration f :=
          isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
        let hf' : IsCartesianFibration (P ≫ f) := by
          unfold P f
          rw [transport_proj]
          exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
        let a := verticalAdjunction q e hq H h h₀ hc
        let R := ReadsTransposedTriangle (q ≫ c) ambientLabel ambientMarkedEvaluation.diagram m
        ∃ J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z,
        (∀ i, ReadsColumn q (inc (P ≫ f) i ≫ pullback.fst q (row e 0))
          (inc f i ≫ pullback.fst q (row e 1)) (column e i) (correspondenceFiberMap P f i)
          (restrictColumn (inc (P ≫ f) i) H) (a i) (J i)) ∧
        ∀ y : (correspondenceFiber f 1) _⦋0⦌, ∃ L, L ≫ q = square e ∧ CartesianSides q L ∧
          LiftedComponent P f hf hf' (rightTransport f hf).choose_spec
            (rightTransport (P ≫ f) hf').choose_spec a q e
            (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L ∧
          PairedDiagonal (q ≫ c) m L ∧
          R (lowerTriangle ≫ L) ∧ R (upperTriangle ≫ L) ∧
          stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
            stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L ∧
          reverseShift (shiftOpSquare X e) ≫ LTop.ι =
            reverseShift (C := catInfinity.{u + 1})
              (L ≫ q ≫ c ≫ catInfinity.oppositeIso.inv) ∧
          (∀ T : Δ[2] ⟶ Z, T ≫ q = stdSimplex.σ 0 ≫ column e 0 → R T) ∧
          ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
            IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
              (transposedEdge (q ≫ c) ambientLabel ambientMarkedEvaluation.diagram m d)))) := by
  refine Exists.imp (fun g gm ↦ ?_) (liftedCellTriangles X q hq hclass)
  refine Exists.imp (fun m hgm ↦ ?_) gm
  refine And.intro hgm.1 (And.intro hgm.2.1 (And.intro hgm.2.2.1 ?_))
  refine fun e H h h₀ hc ↦ ?_
  refine Exists.imp (fun J hj ↦ And.intro hj.1 ?_) (hgm.2.2.2 e H h h₀ hc)
  intro y
  refine Exists.imp (fun L hl ↦ ?_) (hj.2 y)
  exact ⟨hl.1, hl.2.1, hl.2.2.1,
    pairedDiagonal (q ≫ inverseImages X) m L hl.2.2.2.2.2.1, hl.2.2.2⟩

section
universe v w
variable {K : SSet.{w}} {N : SSet.{u}} {s t : K _⦋0⦌}
    (F : HomotopyCategory K ⥤ HomotopyCategory N)
    (δ : Edge s t) {A B C : HomotopyCategory N}
    (hs : A = F.obj (.mk s)) (ht : F.obj (.mk t) = B)

/-- The remaining identifications for one face, in the coordinates of the
pasting lemma. The two paths are compared separately to their own legs. -/
private def FaceCoordinates (side : A ⟶ C) (leg : B ⟶ C) : Prop :=
  ∃ (x y a b : K _⦋0⦌) (short : Edge x y) (right : Edge a b) (path : Δ[1] ⟶ K)
    (hx : x = s) (ha : a = y) (hb : F.obj (.mk b) = C),
    DiagonalEquation short right (homMk δ) path ∧
    side = eqToHom hs ≫ F.map (homMk (short.ofEq hx rfl) ≫ homMk (right.ofEq ha rfl)) ≫
      eqToHom hb ∧
    ∀ topEdge : Edge t b, SSet.yonedaEquiv.symm topEdge.edge = path →
      F.map (homMk topEdge) ≫ eqToHom hb = eqToHom ht ≫ leg

private theorem faceCoordinates_eq {side : A ⟶ C} {leg : B ⟶ C}
    (h : FaceCoordinates F δ hs ht side leg) :
    side = (eqToHom hs ≫ F.map (homMk δ) ≫ eqToHom ht) ≫ leg := by
  obtain ⟨x, y, a, b, short, right, path, hx, ha, hb, face, sides, topPath⟩ := h
  obtain ⟨_, _, topEdge, htop, eq⟩ := face
  rw [sides, eq, F.map_comp, Category.assoc, topPath topEdge htop,
    Category.assoc, Category.assoc]

end

section
universe v w
variable {U V W Z : SSet.{v}} {X Y M N : SSet.{u}}
    {I : HomotopyCategory U ⥤ HomotopyCategory W}
    {G : HomotopyCategory U ⥤ HomotopyCategory V}
    {J : HomotopyCategory V ⥤ HomotopyCategory Z}
    {L : HomotopyCategory W ⥤ HomotopyCategory Z}
    {i : HomotopyCategory X ⥤ HomotopyCategory M}
    {g : HomotopyCategory X ⥤ HomotopyCategory Y}
    {r : HomotopyCategory Y ⥤ HomotopyCategory N}
    {k : HomotopyCategory M ⥤ HomotopyCategory N}
    {d : HomotopyCategory X ⥤ HomotopyCategory N}
    (lower : i ⋙ k ≅ d) (upper : g ⋙ r ≅ d) (w : I ⋙ L ⟶ G ⋙ J)

/-- Check the common arrow, including endpoint transports, against the
pointwise premise of cellPaste_of_faces. The charts and the two top
evaluations remain explicit inputs. -/
private theorem cellPaste_of_diagonal
    (A : HomotopyCategory U ⥤ HomotopyCategory X)
      (B : HomotopyCategory V ⥤ HomotopyCategory Y)
      (C : HomotopyCategory W ⥤ HomotopyCategory M)
      (D : HomotopyCategory Z ⥤ HomotopyCategory N)
      (ci : I ⋙ C ≅ A ⋙ i) (cg : G ⋙ B ≅ A ⋙ g)
      (cr : J ⋙ D ≅ B ⋙ r) (ck : L ⋙ D ≅ C ⋙ k)
    (faces : ∀ x : U _⦋0⦌,
      let y := HomotopyCategory.mk x
      ∃ (K : SSet.{w}) (F : HomotopyCategory K ⥤ HomotopyCategory N)
        (s t : K _⦋0⦌) (δ : Edge s t)
        (hs : D.obj (L.obj (I.obj y)) = F.obj (.mk s)) (ht : F.obj (.mk t) = d.obj (A.obj y)),
        FaceCoordinates F δ hs ht (ck.hom.app (I.obj y) ≫ k.map (ci.hom.app y))
          (lower.inv.app (A.obj y)) ∧
        FaceCoordinates F δ hs ht ((D.map (w.app y) ≫ cr.hom.app (G.obj y)) ≫ r.map (cg.hom.app y))
          (upper.inv.app (A.obj y))) :
    (Functor.whiskerLeft I ck.hom ≫ Functor.whiskerRight ci.hom k) ≫
      Functor.whiskerLeft A (lower ≪≫ upper.symm).hom =
    Functor.whiskerRight w D ≫ Functor.whiskerLeft G cr.hom ≫ Functor.whiskerRight cg.hom r := by
  apply cellPaste_of_faces lower upper w A B C D ci cg cr ck
  intro x
  obtain ⟨K, F, s, t, δ, hs, ht, lo, up⟩ := faces x
  exact ⟨eqToHom hs ≫ F.map (homMk δ) ≫ eqToHom ht,
    faceCoordinates_eq F δ hs ht lo, faceCoordinates_eq F δ hs ht up⟩

end
end
end HigherToposTheory.ShiftSection
