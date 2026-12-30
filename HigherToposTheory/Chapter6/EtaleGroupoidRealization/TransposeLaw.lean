module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Composition
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.HornCoordinates
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter1.CoherentTriangleHom

/-!
HTT 6.3.5.13 (b″), p. 625. Evaluate a triangle of the actual lift of the
terminal shift (Keima Akasaka, Hub #4060 comment 8021263839).
-/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl' tensorHomOf)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
noncomputable section

variable {Z S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    {p : Z ⟶ S} {φ : coherentRealization.obj S ⟶ B}
    {F : SimplicialPresheafDiagram B}
    {m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F}

set_option backward.isDefEq.respectTransparency false in
private theorem readJoinedFace
    (a : coherentRealization.obj (Δ[3] : SSet.{u}) ⟶ asSCat F.presheaf)
    (d : ⦋1⦌ ⟶ ⦋2⦌) (v : B) (g : Δ[1] ⟶ F.presheaf.value v)
    (h : let b := coherentRealization.map (stdSimplex.map (tensorHomOf d (𝟙 ⦋0⦌))) ≫ a
         ∃ (hx : b.obj (coherentTriangleVertex 0) = old F.presheaf v)
           (hy : b.obj (coherentTriangleVertex 2) = apex F.presheaf),
           coherentTriangleHomEdge ≫ homMap b hx hy = g) :
    let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
    ∃ (hx : A.obj (joinedOrdinalVertexAt (d.toOrderHom 0)) = old F.presheaf v)
      (hy : A.obj (joinedOrdinalApexAt 2) = apex F.presheaf),
      identityOrdinal_triangleEdge d ≫ homMap A hx hy = g := by
  intro A
  let j := tensorHomOf d (𝟙 ⦋0⦌)
  let b := coherentRealization.map (stdSimplex.map j) ≫ a
  let D := cosimplicialThickening.{u}.map j
  let I := coherentRealizationStdSimplexIso.inv.app ⦋2⦌
  have w : D ≫ A = I ≫ b := by
    exact coherentRealizationStdSimplexIso.inv.naturality_assoc j a
  obtain ⟨s, t, e⟩ := h
  have x : D.obj (triangleOrdinalVertex 0) = joinedOrdinalVertexAt (d.toOrderHom 0) :=
    congrArg (fun k ↦ SimplicialThickening.mk (ULift.up.{u} k)) (joinPointMap_castSucc d 0)
  have y : D.obj (triangleOrdinalVertex 1) = joinedOrdinalVertexAt (d.toOrderHom 1) :=
    congrArg (fun k ↦ SimplicialThickening.mk (ULift.up.{u} k)) (joinPointMap_castSucc d 1)
  have z : D.obj (triangleOrdinalVertex 2) = joinedOrdinalApexAt 2 :=
    congrArg (fun k ↦ SimplicialThickening.mk (ULift.up.{u} k)) (joinPointMap_last d)
  have hx := (congrArg A.obj x.symm).trans
    ((congrArg (fun k ↦ k.obj (triangleOrdinalVertex 0)) w).trans s)
  have hy := (congrArg A.obj z.symm).trans
    ((congrArg (fun k ↦ k.obj (triangleOrdinalVertex 2)) w).trans t)
  refine ⟨hx, hy, Eq.trans ?_ e⟩
  have he := homMap_comp (F := I) (G := b) (H := I ≫ b) rfl
    (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl s t s t
  have H := homMap_comp w x z hx hy s t
  unfold coherentTriangleHomEdge
  change _ = (thickeningTriangleEdge _ _ ≫ homMap I
    (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl) ≫ homMap b s t
  rw [Category.assoc, he, ← H, ← Category.assoc]
  congr 1
  symm
  have hn := thickeningTriangleEdge_naturality (x := triangleOrdinalVertex.{u} 0)
    (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2) j.toOrderHom.uliftMap
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  dsimp only [homMap]
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) hn).trans ?_
  exact pathTriangle_congr x y z _ _ _ _

/- Read the three joined faces in the fiber of the initial vertex.
The old face is retained for identifying the top action with the classifier
triangle. The last conjunct of `JoinedBoundary` is the equation in h(F₀). -/
set_option backward.isDefEq.respectTransparency false in
private theorem transposeLaw {t : Δ[2] ⟶ Z} (h : ReadsTransposedTriangle p φ F m t) :
    let v := straighteningEdgeLabel p φ (stdSimplex.δ 2 ≫ t)
    let w := straighteningEdgeLabel p φ (stdSimplex.δ 0 ≫ t)
    let P := F.presheaf
    ∃ a : coherentRealization.obj (Δ[3] : SSet.{u}) ⟶ asSCat P,
      coherentRealization.map (stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ p) ≫ φ ≫ inclusion P ∧
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      ∃ (z : B) (ax : A.obj ⟨⊥⟩ = old P v)
        (a₁ : A.obj ⟨ULift.up 1⟩ = old P w)
        (a₂ : A.obj ⟨ULift.up 2⟩ = old P z)
        (ay : A.obj ⟨⊤⟩ = apex P)
        (hv : straighteningEdgeLabel p φ (stdSimplex.δ 1 ≫ t) = v),
        JoinedBoundary (joinedTriangleSquare ≫ homMap A ax ay)
          (transposedEdge p φ F m (stdSimplex.δ 2 ≫ t))
          (transposedEdge p φ F m (stdSimplex.δ 1 ≫ t) ≫ eqToHom (congrArg P.value hv))
          (P.translateSimplex (SSet.const ((homMap A ax a₁).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{u})
              (ULift.up 1) bot_le))))
            (transposedEdge p φ F m (stdSimplex.δ 0 ≫ t)))
          (P.translateSimplex
            (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u})) (y := .mk (ULift.up 1))
              (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax a₂)
            (SSet.const ((homMap A a₂ ay).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
                (⊤ : SquareOrdinal.{u}) le_top))))) := by
  intro v w P
  obtain ⟨a, base, faces⟩ := h
  refine ⟨a, base, ?_⟩
  intro A
  obtain ⟨ax, ay, short⟩ := readJoinedFace (F := F) a (SimplexCategory.δ 2) v
    (transposedEdge p φ F m (stdSimplex.δ 2 ≫ t)) (faces 2)
  obtain ⟨al, _, long⟩ := readJoinedFace (F := F) a (SimplexCategory.δ 1) _
    (transposedEdge p φ F m (stdSimplex.δ 1 ≫ t)) (faces 1)
  obtain ⟨a₁, _, last⟩ := readJoinedFace (F := F) a (SimplexCategory.δ 0) w
    (transposedEdge p φ F m (stdSimplex.δ 0 ≫ t)) (faces 0)
  have hv : straighteningEdgeLabel p φ (stdSimplex.δ 1 ≫ t) = v :=
    Option.some.inj (al.symm.trans ax)
  let I := coherentRealizationStdSimplexIso.inv.app ⦋2⦌
  let z := (I ≫ coherentRealization.map (t ≫ p) ≫ φ).obj (triangleOrdinalVertex 2)
  have a₂ : A.obj ⟨ULift.up 2⟩ = old P z := by
    have k := congrArg (I ≫ ·) base
    have l := (coherentRealizationStdSimplexIso.inv.naturality_assoc (inl' ⦋2⦌ ⦋0⦌) a).trans k
    exact congrArg (fun f ↦ f.obj (triangleOrdinalVertex 2)) l
  refine ⟨z, ax, a₁, a₂, ay, hv, ?_⟩
  have law := joinedTriangleLaw (F := P) A ax a₁ a₂ ay
  have hl : joinedSquareLongEdge ≫ homMap A ax ay =
      transposedEdge p φ F m (stdSimplex.δ 1 ≫ t) ≫ eqToHom (congrArg P.value hv) := by
    rw [← long, Category.assoc]
    congr 1
    simp only [homMap, Category.assoc, eqToHom_trans]
    rfl
  change joinedSquareShortEdge ≫ homMap A ax ay = _ at short
  change finalTriangleEdge 1 ≫ homMap A a₁ ay = _ at last
  rw [short, hl, last] at law
  exact law

end
end HigherToposTheory.ShiftSection
