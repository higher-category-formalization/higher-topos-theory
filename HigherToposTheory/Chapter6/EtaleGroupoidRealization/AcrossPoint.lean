module
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DownLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointedLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedSides
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeNaturality
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeComparison
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LowerPoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointedSplit

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Terminal shift as in Keima Akasaka,
Hub #4060 comment 8021263839. The initial side of the lower triangle
of the lift splits into the given transport component and column 0.
After reversal this is the across face, completed by the action on row 1.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms DisjointCoproductPullback
noncomputable section

section
variable {K K' : SSet.{v}} {N : SSet.{u}}
  {F : HomotopyCategory K ⥤ HomotopyCategory N}
  {G : HomotopyCategory K' ⥤ HomotopyCategory N}
  {s t a b c d : K _⦋0⦌} {x y : K' _⦋0⦌} {δ : Edge s t}
  {u₀ : Edge x y} {j : Edge a b} {r : Edge c d}
  {A B M P T C : HomotopyCategory N} {ht : F.obj (.mk t) = T} {leg : T ⟶ C}
  {φ : A ⟶ B} {α : B ⟶ M} {β : M ⟶ P} {side : A ⟶ C}

/-- Keep the reader's endpoints on the first factor. The endpoint at the
join of the two cylinders cancels, leaving the cast in the across reading. -/
private theorem AcrossReading.of_components
    (read : AcrossReading F δ ht leg G u₀ j r φ)
    (hφ : InEndpoints φ (G.map (homMk u₀)))
    (hα : InEndpoints α (F.map (homMk j)))
    (hβ : InEndpoints β (F.map (homMk r)))
    {hp : P = C} (eq : side = ((φ ≫ α) ≫ β) ≫ eqToHom hp) :
    ∃ hs : A = F.obj (.mk s), SplitFaceCoordinates F δ hs ht side leg ∧
      FaceCoordinates F δ hs ht side leg := by
  obtain ⟨hs, hm, hj, hr, close⟩ := read
  obtain ⟨h₀, h₁, eφ⟩ := hφ
  obtain ⟨_, hk, eα⟩ := hα
  obtain ⟨_, _, eβ⟩ := hβ
  refine ⟨h₀.trans hs.symm, close h₀ h₁.symm eφ side ?_⟩
  rw [eq, eα, eβ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
end

set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] edgeInverseImage legIso catInfinity.vertexEquiv
  lTopSqVertex lTopSqHoriz lTopSqVert lTopSqDiag lTopSqDownComp lTopSqAcrossComp reverseShift
  coherentStraighteningAdjunction coherentUnstraighteningHomEquiv straighteningLabel
  straighteningJoinedEdge straighteningJoinedVertex straighteningEdgeMorphism
  straighteningJoinedSimplex homotopyCategoryULiftDown SimplicialPresheaf.translateSimplex
  ambientOppositeEdgeFunctor FaceCoordinates SplitFaceCoordinates DiagonalEquation
  SplitDiagonalEquation SSet.hoFunctor coherentNerveVertexEquiv rTopEt rTopToLTopOp
  InEndpoints AcrossReading DownReading transposedFiberEdge

section
variable {Z : SSet.{u + 2}} (p : Z ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk p ⟶ ambientUniversalProjection.{u + 1})

/-- The strict reader formula on just the indicated fiber edge. -/
private def StrictComponent (f₀ : Δ[1] ⟶ Z) (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1})
    {w : ambientOppositeQuasicategories.{u + 1}}
    {A B : HomotopyCategory (rightDiagram.value w)} (φ : A ⟶ B) : Prop :=
  ∃ (hf : f₀ ≫ p = stdSimplex.σ 0 ≫ s₀)
    (h : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = w),
    InEndpoints φ ((labelMap h).map
      (homMk (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf)))

variable {p m}

private theorem StrictComponent.read
    {f₀ : Δ[1] ⟶ Z} {s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    {N : SmallQuasicategory.{u + 1}}
    {A B : HomotopyCategory (rightDiagram.value (op N))} {φ : A ⟶ B}
    (r : StrictComponent p m f₀ s₀ φ)
    (hf : f₀ ≫ p = stdSimplex.σ 0 ≫ s₀)
    (h : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = op N) :
    InEndpoints ((rightValueDownFunctor N).map φ) ((joinedValueDownFunctor h).map
      (homMk (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf))) :=
  r.choose_spec.choose_spec.map (rightValueDownFunctor N)

private theorem MixedComponent.read_action
    {f g : Δ[1] ⟶ Z} {v₀ w w' : ambientOppositeQuasicategories.{u + 1}}
    {E : Δ[1] ⟶ ambientOppositeCatInfinity.{u + 1}} (he : f ≫ p = E)
    (hx' : op (ambientOppositeEdgeSource E) = w)
    (hy' : op (ambientOppositeEdgeTarget E) = w')
    {a b : HomotopyCategory (rightDiagram.value w')} {β : a ⟶ b}
    (hβ : MixedComponent p m g β)
    (hv : v₀ = w) (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v₀)
    (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = straighteningEdgeLabel p ambientLabel g) :
    InEndpoints ((mapHomotopyCategory (rightFunctor E hx' hy')).map β)
      ((labelMap hv).map (homMk ((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy)))) := by
  have hr := ((hβ.read rfl hβ.choose).map (mapHomotopyCategory (rightFunctor E hx' hy'))).trans
    (inEndpoints_map_eq (lower_action he hx hy hx' hy' hv hβ.choose)
      (homMk (mixedEdge p m g rfl)))
  rw [Functor.comp_map, mapHomotopyCategory_map_homMk] at hr
  exact hr

set_option maxHeartbeats 400000 in
/-- Descend the three separate readings to the original end of the diagonal.
Only the row-1 reading needs the action of the column. -/
private theorem PointedSplitAcrossCoordinates.of_components
    {d₀ f₀ col₀ row₁ : Δ[1] ⟶ Z} {s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    {v₀ w : ambientOppositeQuasicategories.{u + 1}}
    {N : SmallQuasicategory.{u + 1}}
    {hd : straighteningEdgeLabel p ambientLabel d₀ = v₀} {hv : v₀ = op N}
    {E : Δ[1] ⟶ ambientOppositeCatInfinity.{u + 1}} (he : col₀ ≫ p = E)
    (hx' : op (ambientOppositeEdgeSource E) = op N)
    (hy' : op (ambientOppositeEdgeTarget E) = w)
    {A B : HomotopyCategory (rightDiagram.value (op N))}
    {M P : HomotopyCategory (rightDiagram.value w)}
    {φ : A ⟶ B} {α : B ⟶ (mapHomotopyCategory (rightFunctor E hx' hy')).obj M} {β : M ⟶ P}
    (hφ : StrictComponent p m f₀ s₀ φ)
    (hα : MixedComponent p m col₀ α) (hβ : MixedComponent p m row₁ β)
    {T C : HomotopyCategory N.1}
    {ht : (joinedValueDownFunctor hv).obj (.mk (mixedEdgeTgt p m d₀ hd)) = T}
    {leg : T ⟶ C} {side : (rightValueDownFunctor N).obj A ⟶ C}
    (read : PointedSplitAcrossCoordinates p m d₀ hd hv ht leg f₀ col₀ row₁ s₀
      ((rightValueDownFunctor N).map φ))
    {hp : (rightValueDownFunctor N).obj ((mapHomotopyCategory (rightFunctor E hx' hy')).obj P) = C}
    (eq : side = (rightValueDownFunctor N).map
      ((φ ≫ α) ≫ (mapHomotopyCategory (rightFunctor E hx' hy')).map β) ≫ eqToHom hp) :
    let F := joinedValueDownFunctor hv
    let δ := mixedEdge p m d₀ hd
    ∃ hs : (rightValueDownFunctor N).obj A = F.obj (.mk (mixedEdgeSrc p m d₀ hd)),
      SplitFaceCoordinates F δ hs ht side leg ∧ FaceCoordinates F δ hs ht side leg := by
  unfold PointedSplitAcrossCoordinates at read
  refine read.elim fun h t ↦ t.elim fun hf t ↦ t.elim fun hg t ↦
    t.elim fun hx t ↦ t.elim fun hy pair ↦ ?_
  rw [Functor.map_comp, Functor.map_comp] at eq
  exact pair.2.of_components (hφ.read hf (h.trans hv))
    ((hα.read hg hv).map (rightValueDownFunctor N))
    ((hβ.read_action he hx' hy' hv hx hy).map (rightValueDownFunctor N)) eq
end

/-- The arrow clause of the sealed strict reader supplies exactly the first
factor, with the inclusion applied to the representative of the component. -/
private theorem ReadsFiberFunctor.strictComponent
    {Z K : SSet.{u + 2}} {p : Z ⟶ ambientOppositeCatInfinity.{u + 1}}
    {m : Over.mk p ⟶ ambientUniversalProjection.{u + 1}}
    {j : K ⟶ Z} {s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    {hj : j ≫ p = stdSimplex.isTerminalObj₀.from K ≫ s₀}
    {w : ambientOppositeQuasicategories.{u + 1}} {hw : pointLabel s₀ = w}
    {D : HomotopyCategory K ⥤ HomotopyCategory (rightDiagram.value w)}
    (read : ReadsFiberFunctor p m j s₀ hj hw D)
    {x y : K _⦋0⦌} (u₀ : Edge x y) :
    StrictComponent p m (SSet.yonedaEquiv.symm (u₀.map j).edge) s₀
      (w := w) (D.map (homMk u₀)) := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  refine ⟨edge_comp_over_point p hj _, hw, ?_⟩
  rw [labelMap, mapHomotopyCategory_map_homMk]
  unfold InEndpoints
  exact ⟨(read.obj_eq x).trans (congrArg HomotopyCategory.mk (fiberReadEdge_src p m j s₀ hj hw u₀).symm),
    (congrArg HomotopyCategory.mk (fiberReadEdge_tgt p m j s₀ hj hw u₀)).trans (read.obj_eq y).symm,
    read.map_homMk u₀⟩

attribute [local irreducible] PointedNamedDownFaceCoordinates PointedSplitAcrossCoordinates
  StrictComponent MixedComponent PointedMixedComponent transportCell

section
variable {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
  {e : Δ[1] ⟶ Base.{u + 2}} {Z : SSet.{u + 2}}
  {q : Z ⟶ Base} {m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1}}
  {L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z}
  {f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z}

/-- Read both named boundaries at the reader's final object, changing the
point just once for the common diagonal and the two inverse legs. -/
private theorem ShiftSplitAt.at_object
    {B D : HomotopyCategory (shiftCornerModel X e 1 1)} {φ : D ⟶ B}
    (split : ShiftSplitAt X q e m L f₀ col₀ row₁ row₀ col₁ φ)
    (hSq : L ≫ q = square e)
    {A : HomotopyCategory (shiftCornerModel X e 0 0)}
    (hA : A = HomotopyCategory.mk (ULift.down
      ((eqToHom (congrArg ambientPresheaf.{u + 1}.value (shiftCornerNodes X e).1)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (readPoint (universalPoint (inverseImages X) (node e 1 1)) m
          (squareFinalCorner L) (squareFinalCorner_base q e (inverseImages X) L hSq)))))) :
    let p := q ≫ inverseImages X
    let s := reverseShift (shiftOpSquare X e)
    let d₀ := stdSimplex.δ 1 ≫ lowerTriangle ≫ L
    ∃ hv : straighteningEdgeLabel p ambientLabel d₀ = shiftCornerLabel X e 1 1,
      let F := joinedValueDownFunctor (C₂ := shiftCornerQuasicategory X e 1 1) hv
      ∃ ht : F.obj (.mk (mixedEdgeTgt p m d₀ rfl)) =
          (mapHomotopyCategory (edgeInverseImage (lTopSqDiag s))).obj A,
        PointedNamedDownFaceCoordinates p m d₀ rfl hv ht
          ((legIso (lTopSqDownComp s)).inv.app A) row₀ col₁ ∧
        PointedSplitAcrossCoordinates p m d₀ rfl hv ht
          ((legIso (lTopSqAcrossComp s)).inv.app A) f₀ col₀ row₁
            (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X) φ := by
  subst A
  unfold ShiftSplitAt at split
  exact split.elim fun _ h ↦ h.elim fun hv h ↦ h.elim fun _ pair ↦ ⟨hv, pair.2⟩

variable {U V W N : SSet.{u + 2}}
  {I : HomotopyCategory U ⥤ HomotopyCategory W}
  {G : HomotopyCategory U ⥤ HomotopyCategory V}
  {J : HomotopyCategory V ⥤ HomotopyCategory N}
  {K : HomotopyCategory W ⥤ HomotopyCategory N}
  (d : LiftedShiftCornerComparisons X e I G J K) (w : I ⋙ K ⟶ G ⋙ J)
  (y : HomotopyCategory U)

set_option maxHeartbeats 400000 in
/-- The across conjunct for `cornerFaces`, together with the split calculation.
The row-0/column-1 reading uses this very diagonal and accepts the same `hs`. -/
private def LiftedShiftCornerComparisons.AcrossPointAt
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (row₀ col₁ : Δ[1] ⟶ Z) : Prop :=
  let p := q ≫ inverseImages X
  let s := reverseShift (shiftOpSquare X e)
  let A := d.downA.obj y
  let D := d.downD.obj (K.obj (I.obj y))
  let r := mapHomotopyCategory (edgeInverseImage (lTopSqVert s 1))
  let side := (d.downD.map (w.app y) ≫ d.downCR.hom.app (G.obj y)) ≫ r.map (d.downCG.hom.app y)
  let leg := (legIso (lTopSqAcrossComp s)).inv.app A
  let d₀ := stdSimplex.δ 1 ≫ lowerTriangle ≫ L
  ∃ hv : straighteningEdgeLabel p ambientLabel d₀ = shiftCornerLabel X e 1 1,
    let F := joinedValueDownFunctor (C₂ := shiftCornerQuasicategory X e 1 1) hv
    let δ := mixedEdge p m d₀ rfl
    ∃ (hs : D = F.obj (.mk (mixedEdgeSrc p m d₀ rfl)))
      (ht : F.obj (.mk (mixedEdgeTgt p m d₀ rfl)) =
        (mapHomotopyCategory (edgeInverseImage (lTopSqDiag s))).obj A),
      PointedNamedDownFaceCoordinates p m d₀ rfl hv ht
        ((legIso (lTopSqDownComp s)).inv.app A) row₀ col₁ ∧
      SplitFaceCoordinates F δ hs ht side leg ∧ FaceCoordinates F δ hs ht side leg

private theorem LiftedShiftCornerComparisons.acrossPointOfComponents
    (hSq : L ≫ q = square e)
    (split : ShiftSplitAt X q e m L f₀ col₀ row₁ row₀ col₁ (d.downD.map (w.app y)))
    (hcol : col₀ ≫ q = column e 0)
    (hA : d.A.obj y = (labelMap (shiftCornerNodes X e).1).obj (.mk (SSet.yonedaEquiv
      (readPoint (universalPoint (inverseImages X) (node e 1 1)) m (squareFinalCorner L)
        (squareFinalCorner_base q e (inverseImages X) L hSq)))))
    (hD : StrictComponent (q ≫ inverseImages X) m f₀ (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X)
      (w := shiftCornerLabel X e 1 1) (d.D.map (w.app y)))
    (hcr : MixedComponent (q ≫ inverseImages X) m col₀
      (w := shiftCornerLabel X e 1 1) (d.cr.hom.app (G.obj y)))
    (hcg : MixedComponent (q ≫ inverseImages X) m row₁
      (w := shiftCornerLabel X e 1 0) (d.cg.hom.app y)) :
    d.AcrossPointAt w y m L row₀ col₁ := by
  have ha := (congrArg (rightValueDownFunctor (shiftCornerQuasicategory X e 0 0)).obj hA).trans
    (lower_read_down (C := shiftCornerQuasicategory X e 0 0) (shiftCornerNodes X e).1
      (SSet.yonedaEquiv (readPoint _ m (squareFinalCorner L)
        (squareFinalCorner_base q e (inverseImages X) L hSq))))
  have he : col₀ ≫ q ≫ inverseImages X = column e 0 ≫ inverseImages X := by
    rw [← Category.assoc, hcol]
  refine (split.at_object hSq (A := d.downA.obj y) ha).elim fun hv coords ↦
    coords.elim fun ht pair ↦ ?_
  exact (PointedSplitAcrossCoordinates.of_components he d.hx_cr d.hy_cr hD hcr hcg
    pair.2 (d.upper_side_eq w y)).elim fun hs faces ↦ ⟨hv, hs, ht, pair.1, faces⟩
end

attribute [local irreducible] LiftedShiftCornerComparisons.AcrossPointAt
  ShiftSplitAt

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {M' M Z : SSet.{u + 2}}
    (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P f i,
      mapHomotopyCategory (correspondenceFiberMap P f i) ⊣ mapHomotopyCategory G)
    (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (s_top : M' ⟶ Z) (t_bot : M ⟶ Z)
    (J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber f 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z)

set_option maxHeartbeats 400000 in
/-- Keep the representative selected by the split. Evaluate the strict reader
on that edge before replacing the two columns by the cylinder restrictions. -/
private theorem ShiftLiftedPointedSplit.read_component
    (split : ShiftLiftedPointedSplit X P f hf hf' hr hr' a q e m s_top t_bot J y L)
    (D : HomotopyCategory (correspondenceFiber (P ≫ f) 0) ⥤
      HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 1)))
    (hD : let x := (a 1).1.app (op ⦋0⦌) y
          let z := r.app (op ⦋0⦌) y
          let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
          ∀ u₀ : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z),
            homMk u₀ = w.app (.mk y) →
            StrictComponent (q ≫ inverseImages X) m
              (SSet.yonedaEquiv.symm (u₀.map (inc (P ≫ f) 0 ≫ s_top)).edge)
              (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X)
              (w := shiftCornerLabel X e 1 1) (D.map (homMk u₀))) :
    let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
    let col₀ := intervalEdge (r.app (op ⦋0⦌) y) ≫ J 0
    let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f)
      hr'.choose ((a 1).1.app (op ⦋0⦌) y)).map s_top).edge
    let row₁ := SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t_bot).edge
    let down := D ⋙ rightValueDownFunctor (shiftCornerQuasicategory X e 1 1)
    ∃ f₀ : Δ[1] ⟶ Z,
      StrictComponent (q ≫ inverseImages X) m f₀ (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X)
        (w := shiftCornerLabel X e 1 1) (D.map (w.app (.mk y))) ∧
      col₀ ≫ q = column e 0 ∧
      ShiftSplitAt X q e m L f₀ col₀ row₁ row₀ (intervalEdge y ≫ J 1) (down.map (w.app (.mk y))) := by
  intro w col₀ row₀ row₁ down
  unfold ShiftLiftedPointedSplit at split
  refine split.elim fun u₀ h ↦ h.elim fun j h ↦ h.elim fun j' sides ↦ ?_
  have hu := sides.1
  have ej := sides.2.1
  have ej' := sides.2.2.1
  have hcol := sides.2.2.2.1
  have read := sides.2.2.2.2.2.2 down
  have hφ := hD u₀ hu
  rw [hu] at hφ
  rw [ej, ej'] at read
  exact ⟨_, hφ, (congrArg (· ≫ q) ej.symm).trans hcol, read⟩

end

/-- Specialize to the actual square over the shift. The reader formula is
needed only for representatives of this component of the transport cell.
The other inputs are the column-0 and pointed row-1 cylinder formulas. -/
private theorem liftedComponent_acrossPoint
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
      s (pullback.fst q (row e 1)) J y L)
    (d : LiftedShiftCornerComparisons X e (mapHomotopyCategory (a 1).1)
      (mapHomotopyCategory r) (mapHomotopyCategory (a 0).1) (mapHomotopyCategory r'))
    (hD : let f := pullback.snd q (row e 1)
          let x := (a 1).1.app (op ⦋0⦌) y
          let z := r.app (op ⦋0⦌) y
          let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
          ∀ u₀ : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z),
            homMk u₀ = w.app (.mk y) →
            StrictComponent (q ≫ inverseImages X) m
              (SSet.yonedaEquiv.symm (u₀.map (inc (P ≫ f) 0 ≫ s)).edge)
              (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X)
              (w := shiftCornerLabel X e 1 1) (d.D.map (homMk u₀)))
    (hcr : MixedComponent (q ≫ inverseImages X) m (intervalEdge (r.app (op ⦋0⦌) y) ≫ J 0)
      (w := shiftCornerLabel X e 1 1)
      (d.cr.hom.app ((mapHomotopyCategory r).obj (.mk y))))
    (hcg : PointedMixedComponent (q ≫ inverseImages X) m
      (SSet.yonedaEquiv.symm ((rightCylinderEdge (pullback.snd q (row e 1))
        hr.choose y).map (pullback.fst q (row e 1))).edge)
      (w := shiftCornerLabel X e 1 0) (w' := shiftCornerLabel X e 0 0)
      (mapHomotopyCategory (rightFunctor (row e 1 ≫ inverseImages X) d.hx_cg d.hy_cg))
      ((labelMap (shiftCornerNodes X e).1).obj (.mk (SSet.yonedaEquiv
        (readPoint (universalPoint (inverseImages X) (node e 1 1)) m
          (SSet.const y ≫ intoTotal q e 1 (pullback.snd q (row e 1)) 1)
          (rowVertexBase q e (inverseImages X) 1 (pullback.snd q (row e 1)) rfl 1 (SSet.const y))))))
      (b := d.A.obj (.mk y)) (d.cg.hom.app (.mk y))) :
    let f := pullback.snd q (row e 1)
    let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
    let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f)
      hr'.choose ((a 1).1.app (op ⦋0⦌) y)).map s).edge
    d.AcrossPointAt w (.mk y) m L row₀ (intervalEdge y ≫ J 1) := by
  intro f w row₀
  have hp := liftedComponent_readPoint_eq_rowVertex X q e m P s hf hf' hr hr' a J y L hSq hL
  have hs := (shiftLiftedPointedSplit X P f hf hf' hr hr' a q e m s
    (pullback.fst q (row e 1)) J y L hSq hL).2
  refine (ShiftLiftedPointedSplit.read_component X P f hf hf' hr hr' a q e m s
    (pullback.fst q (row e 1)) J y L hs d.D hD).elim fun f₀ pair ↦ ?_
  exact d.acrossPointOfComponents w (.mk y) hSq pair.2.2 pair.2.1
    (hcg.read.1.trans (congrArg (fun z ↦ (labelMap (shiftCornerNodes X e).1).obj
      (.mk (SSet.yonedaEquiv z))) hp.symm))
    pair.1 hcr hcg.read.2

/-- Check the pointwise interface of the original consumer. The lower face is
taken directly from LowerPointAt on the same lift. -/
example {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {e : Δ[1] ⟶ Base.{u + 2}} {Z U V W N : SSet.{u + 2}}
    {q : Z ⟶ Base} (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    {I : HomotopyCategory U ⥤ HomotopyCategory W}
    {G : HomotopyCategory U ⥤ HomotopyCategory V}
    {J : HomotopyCategory V ⥤ HomotopyCategory N}
    {K : HomotopyCategory W ⥤ HomotopyCategory N}
    (d : LiftedShiftCornerComparisons X e I G J K) (w : I ⋙ K ⟶ G ⋙ J)
    (points : ∀ x : U _⦋0⦌, ∃ (L : Δ[1] ⊗ Δ[1] ⟶ Z) (row₀ col₁ : Δ[1] ⟶ Z),
      d.LowerPointAt (.mk x) m L ∧ d.AcrossPointAt w (.mk x) m L row₀ col₁) :
    let s := reverseShift (shiftOpSquare X e)
    CornerFaces.{u + 1, u + 2, u + 2}
      (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w := by
  apply d.cornerFaces w
  intro x y s lower upper
  refine (points x).elim fun L h ↦ h.elim fun _ h ↦ h.elim fun _ pair ↦ ?_
  have lo := pair.1
  have up := pair.2
  unfold LiftedShiftCornerComparisons.LowerPointAt at lo
  unfold LiftedShiftCornerComparisons.AcrossPointAt at up
  refine up.elim fun hv h ↦ h.elim fun hs h ↦ h.elim fun ht faces ↦ ?_
  refine ⟨_, joinedValueDownFunctor (C₂ := shiftCornerQuasicategory X e 1 1) hv, _, _,
    mixedEdge (q ≫ inverseImages X) m (stdSimplex.δ 1 ≫ lowerTriangle ≫ L) rfl,
    hs, ht, ?_, faces.2.2⟩
  refine lo.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ given ↦ ?_
  have hb := given ((d.downD.map (w.app y) ≫ d.downCR.hom.app (G.obj y)) ≫
    (mapHomotopyCategory (edgeInverseImage (lTopSqVert s 1))).map (d.downCG.hom.app y))
  exact hb.choose_spec.1

/-- Column 0 moves between the two distinct vertices of the walking arrow.
The strict component and the acted-on row are identities in this test. -/
example :
    let j := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    let F := 𝟭 (HomotopyCategory (Δ[1] : SSet.{0}))
    edgeSrc j ≠ edgeTgt j ∧
      SplitFaceCoordinates F j rfl rfl (homMk j) (𝟙 _) ∧
      FaceCoordinates F j rfl rfl (homMk j) (𝟙 _) := by
  intro j F
  have ht := stdSimplex.δ_comp_yonedaEquiv_symm j.edge (0 : Fin 2)
  have hs := stdSimplex.δ_comp_yonedaEquiv_symm j.edge (1 : Fin 2)
  have he : j.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := rfl
  rw [j.tgt_eq, he, Equiv.symm_apply_apply, Category.comp_id] at ht
  rw [j.src_eq, he, Equiv.symm_apply_apply, Category.comp_id] at hs
  refine ⟨fun h ↦ stdSimplex_δ_zero_ne_δ_one
    (ht.trans ((congrArg SSet.yonedaEquiv.symm h.symm).trans hs.symm)), ?_⟩
  let i := Edge.id (edgeSrc j)
  let r := Edge.id (edgeTgt j)
  have diag : DiagonalEquation j r (homMk j) (SSet.const (edgeTgt j)) := by
    unfold DiagonalEquation
    exact ⟨rfl, rfl, r, yonedaEquiv_symm_id_edge _, by rw [edge_ofEq_rfl, edge_ofEq_rfl]⟩
  have split : homMk (j.ofEq rfl rfl) = homMk (i.map (𝟙 _)) ≫ homMk (j.ofEq rfl rfl) := by
    rw [edge_map_id]
    simp [i]
  have read : AcrossReading F j rfl (𝟙 _) F i j r (homMk i) := by
    refine acrossReading_of_diagonal (fun _ : Unit ↦ (Δ[1] : SSet.{0}))
      (fun _ _ ↦ F) (i := ()) (k := ()) (c := ()) rfl rfl j j i j r
      (SSet.const (edgeTgt j)) diag rfl rfl rfl split rfl rfl (𝟙 _) ?_ (homMk i)
    intro e h
    have eq : e = r := Edge.ext (SSet.yonedaEquiv.symm.injective
      (h.trans (yonedaEquiv_symm_id_edge _).symm))
    simp [eq, r]
  have same {x y : (Δ[1] : SSet.{0}) _⦋0⦌} (a : Edge x y) :
      InEndpoints (homMk a) (F.map (homMk a)) := by
    unfold InEndpoints
    exact ⟨rfl, rfl, by simp [F]⟩
  exact (read.of_components (same i) (same j) (same r) (side := homMk j)
    (hp := rfl) (by simp [i, r])).choose_spec

end
end HigherToposTheory.ShiftSection
