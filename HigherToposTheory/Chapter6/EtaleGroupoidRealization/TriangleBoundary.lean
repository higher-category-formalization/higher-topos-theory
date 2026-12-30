module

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

/-! HTT 6.3.5.13 (b″), p. 625. Evaluate a mixed triangle of the terminal
shift square with its specified commutativity data (Keima Akasaka,
Hub #4060 comment 8021263839). -/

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

private abbrev firstInJoin := SimplexCategory.δ (2 : Fin 3) ≫ inl' ⦋2⦌ ⦋0⦌

set_option backward.isDefEq.respectTransparency false in
private theorem firstPath :
    let D := cosimplicialThickening.{u}.map firstInJoin
    (D.map coherentIntervalSource coherentIntervalTarget).app (op ⦋0⦌)
      (coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit) =
        ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{u}) (ULift.up 1) bot_le) := by
  intro D
  have hp : coherentIntervalPathIso.{u}.hom.app (op ⦋0⦌) PUnit.unit =
      ComposableArrows.mk₀ intervalDirectPath := by
    apply ((ConcreteCategory.bijective_of_isIso
      (coherentIntervalPathIso.{u}.inv.app (op ⦋0⦌))).injective)
    exact @Subsingleton.elim PUnit _ _ _
  rw [hp]
  apply ComposableArrows.ext₀
  apply SimplicialThickening.Path.ext
  simp [D, cosimplicialThickening, CategoryTheory.nerveMap, intervalDirectPath,
    thickeningEndpointPath, Set.image_insert_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem oldFirst
    (A : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat rightDiagram)
    (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    (h : cosimplicialThickening.map firstInJoin ≫ A =
      SSet.yonedaEquiv e ≫ inclusion rightDiagram)
    {v w : ambientOppositeQuasicategories.{u}}
    (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
    (ay : A.obj ⟨ULift.up 1⟩ = old rightDiagram w) :
    ∃ (hx : op (ambientOppositeEdgeSource e) = v)
      (hy : op (ambientOppositeEdgeTarget e) = w),
      (homMap A ax ay).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{u + 1}) (ULift.up 1) bot_le)) =
      coherentNerveEdgeEquiv v w
        ⟨e, (ambientOppositeEdgeAsNerveEdge e).property.1.trans hx,
          (ambientOppositeEdgeAsNerveEdge e).property.2.trans hy⟩ := by
  let D := cosimplicialThickening.{u + 1}.map firstInJoin
  let E : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u} :=
    SSet.yonedaEquiv e
  have sx : E.obj coherentIntervalSource = v :=
    Option.some.inj ((congrArg (fun f ↦ f.obj coherentIntervalSource) h.symm).trans ax)
  have sy : E.obj coherentIntervalTarget = w :=
    Option.some.inj ((congrArg (fun f ↦ f.obj coherentIntervalTarget) h.symm).trans ay)
  have ex := (coherentNerveEdge_source e).trans sx
  have ey := (coherentNerveEdge_target e).trans sy
  refine ⟨(ambientOppositeEdgeAsNerveEdge e).property.1.symm.trans ex,
    (ambientOppositeEdgeAsNerveEdge e).property.2.symm.trans ey, ?_⟩
  rw [coherentNerveEdgeEquiv_apply]
  have k := homMap_comp (F := D) (G := A) (H := E ≫ inclusion rightDiagram) h
    (a := coherentIntervalSource) (b := coherentIntervalTarget) rfl rfl ax ay
    (congrArg (inclusion rightDiagram).obj sx) (congrArg (inclusion rightDiagram).obj sy)
  have l := homMap_comp (F := E) (G := inclusion rightDiagram)
    (H := E ≫ inclusion rightDiagram) rfl sx sy rfl rfl
    (congrArg (inclusion rightDiagram).obj sx) (congrArg (inclusion rightDiagram).obj sy)
  have eq := k.trans l.symm
  exact (congrArg ((homMap A ax ay).app (op ⦋0⦌)) firstPath.symm).trans
    (congrArg (fun f ↦ f.app (op ⦋0⦌)
      (coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit)) eq)

section
variable {K : SSet.{u}} {x y x' z a b : K _⦋0⦌}

private def BoundaryEquation
    (short : Edge x y) (long : Edge x' z) (right : Edge a b) (topEval : Δ[1] ⟶ K) : Prop :=
    ∃ (hs : x' = x) (hr : a = y) (topEdge : Edge z b),
      SSet.yonedaEquiv.symm topEdge.edge = topEval ∧
      homMk short ≫ homMk (right.ofEq hr rfl) =
        homMk (long.ofEq hs rfl) ≫ homMk topEdge

private theorem typedBoundary (s : Δ[1] ⊗ Δ[1] ⟶ K)
    (short : Edge x y) (long : Edge x' z) (right : Edge a b) (topEval : Δ[1] ⟶ K)
    (h : JoinedBoundary s (SSet.yonedaEquiv.symm short.edge)
      (SSet.yonedaEquiv.symm long.edge) (SSet.yonedaEquiv.symm right.edge) topEval) :
    BoundaryEquation short long right topEval := by
  obtain ⟨hb, hl, hr, ht, _⟩ := h
  have eb := SSet.yonedaEquiv.symm.injective hb
  have el := SSet.yonedaEquiv.symm.injective hl
  have er := SSet.yonedaEquiv.symm.injective hr
  have hs : x' = x := long.src_eq.symm.trans ((congrArg (K.δ 1) el.symm).trans
    ((sideEdge (colSide 0 ≫ s)).src_eq.trans ((sideEdge (rowSide 0 ≫ s)).src_eq.symm.trans
      ((congrArg (K.δ 1) eb).trans short.src_eq))))
  have hy : a = y := right.src_eq.symm.trans ((congrArg (K.δ 1) er.symm).trans
    ((sideEdge (colSide 1 ≫ s)).src_eq.trans ((sideEdge (rowSide 0 ≫ s)).tgt_eq.symm.trans
      ((congrArg (K.δ 0) eb).trans short.tgt_eq))))
  let t := sideEdge (rowSide 1 ≫ s)
  have hz := (sideEdge (colSide 0 ≫ s)).tgt_eq.symm.trans
    ((congrArg (K.δ 0) el).trans long.tgt_eq)
  have hb' := (sideEdge (colSide 1 ≫ s)).tgt_eq.symm.trans
    ((congrArg (K.δ 0) er).trans right.tgt_eq)
  refine ⟨hs, hy, t.ofEq hz hb', ht, ?_⟩
  exact homMk_comp_homMk_eq_of_square (σ := s) (sideEdge_eq _).symm
    ((sideEdge_eq _).symm.trans hb) ((sideEdge_eq _).symm.trans hr)
    ((sideEdge_eq _).symm.trans hl)
end

variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj ambientMarkedEvaluation.diagram)

private abbrev mixedEdge (e : Δ[1] ⟶ Z) {v : ambientOppositeQuasicategories.{u}}
    (h : straighteningEdgeLabel p ambientLabel e = v) :
    Edge (SSet.yonedaEquiv (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m
      (stdSimplex.δ 1 ≫ e) ≫ eqToHom (congrArg rightDiagram.value h)))
      (SSet.yonedaEquiv (rightDiagram.translateSimplex (straighteningEdgeMorphism p ambientLabel e)
        (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m (stdSimplex.δ 0 ≫ e)) ≫
          eqToHom (congrArg rightDiagram.value h))) := by
  refine Edge.mk (SSet.yonedaEquiv (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram
    m e ≫ eqToHom (congrArg rightDiagram.value h))) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, transposedEdge_source]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, transposedEdge_target]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictOldFirst (t : Δ[2] ⟶ Z)
    (a : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram)
    (base : coherentRealization.map (stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
      coherentRealization.map (t ≫ p) ≫ ambientLabel ≫ inclusion rightDiagram) :
    cosimplicialThickening.map firstInJoin ≫
        coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a =
      SSet.yonedaEquiv ((stdSimplex.δ 2 ≫ t) ≫ p) ≫ inclusion rightDiagram := by
  refine (coherentRealizationStdSimplexIso.inv.naturality_assoc firstInJoin a).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ inclusion rightDiagram)
    (label_edge_eq_thickening (B := ambientOppositeQuasicategories.{u}) ((stdSimplex.δ 2 ≫ t) ≫ p)))
  erw [firstInJoin,
    Functor.map_comp, Category.assoc _ _ a, base]
  rw [Category.assoc (stdSimplex.δ 2), Functor.map_comp coherentRealization (stdSimplex.δ 2)]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first edge acts on the last edge. The top evaluation is retained
on this very join for comparison with the classifier's natural isomorphism. -/
private def MixedBoundary (t : Δ[2] ⟶ Z) : Prop :=
    let f := stdSimplex.δ 2 ≫ t
    let g := stdSimplex.δ 0 ≫ t
    let d := stdSimplex.δ 1 ≫ t
    let v := straighteningEdgeLabel p ambientLabel f
    let w := straighteningEdgeLabel p ambientLabel g
    ∃ a : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram,
      coherentRealization.map (stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ p) ≫ ambientLabel ≫ inclusion rightDiagram ∧
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      ∃ (z : ambientOppositeQuasicategories.{u}) (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
        (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram z)
        (ay : A.obj ⟨⊤⟩ = apex rightDiagram)
        (hv : straighteningEdgeLabel p ambientLabel d = v)
        (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v)
        (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = w),
        BoundaryEquation (mixedEdge p m f rfl) (mixedEdge p m d hv)
          ((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy))
          (rightDiagram.translateSimplex
            (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
              (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax az)
            (SSet.const ((homMap A az ay).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
                (⊤ : SquareOrdinal.{u + 1}) le_top)))))

set_option backward.isDefEq.respectTransparency false in
private theorem triangleBoundary (t : Δ[2] ⟶ Z) : MixedBoundary p m t := by
  unfold MixedBoundary
  intro f g d v w
  obtain ⟨a, base, z, ax, aw, az, ay, hv, law⟩ :=
    transposeLaw (transposedTriangle p ambientLabel ambientMarkedEvaluation.diagram m t)
  obtain ⟨hx, hy, he⟩ := oldFirst _ _ (restrictOldFirst p t a base) ax aw
  refine ⟨a, base, z, ax, az, ay, hv, hx, hy, ?_⟩
  rw [he, classifierRight _ hx hy] at law
  apply typedBoundary (joinedTriangleSquare ≫ homMap
    (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a) ax ay)
  simp only [mixedEdge, Edge.map_edge, Edge.mk_edge, ← SSet.yonedaEquiv_symm_comp,
    Equiv.symm_apply_apply, eqToHom_refl, Category.comp_id]
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact law

open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

/-- Apply the equation to both moving triangles with one classifier map
and one diagonal, before identifying either top evaluation. -/
private theorem shiftTriangleBoundaries
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {E : SSet.{u + 2}} {q : E ⟶ Base}
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    let c := inverseImages X
    ∃ (m : Over.mk (q ≫ c) ⟶ ambientUniversalProjection),
      ∀ (e : Δ[1] ⟶ Base) (L : Δ[1] ⊗ Δ[1] ⟶ E), L ≫ q = square e →
        MixedBoundary (q ≫ c) m (lowerTriangle ≫ L) ∧
        MixedBoundary (q ≫ c) m (upperTriangle ≫ L) ∧
        stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
          stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L := by
  intro c
  obtain ⟨_, m, _, _, _, ht⟩ := shiftTransposedTriangles X hclass
  refine ⟨m, fun e L hL ↦ ?_⟩
  exact ⟨triangleBoundary _ m _, triangleBoundary _ m _, (ht e L hL).2.2.1⟩

end
end HigherToposTheory.ShiftSection
