module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ReverseFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeNaturality
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RowCylinders
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter6.UniversalCartesianTransport

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Terminal shift comparison following
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

For `s := reverseShift (shiftOpSquare X e)`, identify all four actual shift
sides (`row e 0`, `row e 1`, `column e 0`, `column e 1` composed with
`inverseImages X`) simultaneously with
`opEdgeMap (catInfinityEdgeOf (edgeInverseImage l)) ≫ catInfinity.oppositeIso.hom`
for the four boundary edges `l` of `lTopSqDownComp s` and `lTopSqAcrossComp s`,
checking orientation directly against the two triangles via
`ReverseFaces.liftedCellReverseFaces` and `TransportCorners.shiftModelEdge`.
Then deduce for all four ambient opposite edges `E` the exact equality
`ClassifierRight.rightFunctor E hx hy = (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage l)`
at the shared `op` corner labels of `s`, using `TransportCorners.modelEdgeOf`,
so that the four Cartesian cylinder comparisons have the exact shared types
required by `ci`, `cg`, `cr`, `ck` of `ShiftReturn.CornerFaces`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section

/-! ### 1. Opposite face extraction from `ReverseFace` -/

set_option backward.isDefEq.respectTransparency false in
private theorem stdSimplex_δ_two_opIso_inv :
    stdSimplex.δ (2 : Fin 3) ≫ (stdSimplex.opIso.{v} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  rw [opObjEquiv_yonedaEquiv_opIso]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stdSimplex_δ_zero_opIso_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (stdSimplex.opIso.{v} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (2 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  rw [opObjEquiv_yonedaEquiv_opIso]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stdSimplex_δ_one_opIso_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (stdSimplex.opIso.{v} ⦋2⦌).inv =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  apply opObjEquiv.injective
  rw [opObjEquiv_yonedaEquiv_opIso]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an opposite `2`-simplex `t` satisfying `ReverseFace t c` (for
`c : Edge.CompStruct f g h`) swaps `δ 2` and `δ 0`: `δ 2 ≫ t` represents `g` and
`δ 0 ≫ t` represents `f`, while `δ 1 ≫ t` represents the diagonal `h`. -/
private theorem reverseFace_edges
    {t : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    {x y z : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} {c : Edge.CompStruct f g h}
    (ht : ReverseFace t c) :
    stdSimplex.δ (2 : Fin 3) ≫ t =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage g)) ≫ catInfinity.oppositeIso.hom ∧
    stdSimplex.δ (0 : Fin 3) ≫ t =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage f)) ≫ catInfinity.oppositeIso.hom ∧
    stdSimplex.δ (1 : Fin 3) ≫ t =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage h)) ≫ catInfinity.oppositeIso.hom := by
  obtain ⟨ht₀, h₂, h₀, h₁⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · rw [ht₀, ← Category.assoc, ← Category.assoc, stdSimplex_δ_two_opIso_inv,
      Category.assoc (stdSimplex.opIso ⦋1⦌).inv, ← opFunctor.map_comp, h₀]
    rfl
  · rw [ht₀, ← Category.assoc, ← Category.assoc, stdSimplex_δ_zero_opIso_inv,
      Category.assoc (stdSimplex.opIso ⦋1⦌).inv, ← opFunctor.map_comp, h₂]
    rfl
  · rw [ht₀, ← Category.assoc, ← Category.assoc, stdSimplex_δ_one_opIso_inv,
      Category.assoc (stdSimplex.opIso ⦋1⦌).inv, ← opFunctor.map_comp, h₁]
    rfl

/-! ### 2. `rightFunctor` on `opEdgeMap (catInfinityEdgeOf F) ≫ catInfinity.oppositeIso.hom` -/

set_option backward.isDefEq.respectTransparency false in
/-- From `E = opEdgeMap (catInfinityEdgeOf F) ≫ catInfinity.oppositeIso.hom`,
`TransportCorners.modelEdgeOf` identifies both endpoints of `E` and yields
`ClassifierRight.rightFunctor E hx hy = (SSet.uliftFunctor.{u + 2, u + 1}).map F`
at the exact `op` labels `hx : op (ambientOppositeEdgeSource E) = op D` and
`hy : op (ambientOppositeEdgeTarget E) = op C`. -/
private theorem rightFunctor_eq_of_modelEdgeOf
    {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1)
    (E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hE : E = opEdgeMap (catInfinityEdgeOf F) ≫ catInfinity.oppositeIso.hom) :
    ambientOppositeEdgeSource E = D ∧
    ambientOppositeEdgeTarget E = C ∧
    ∀ (hx : op (ambientOppositeEdgeSource E) = op D)
      (hy : op (ambientOppositeEdgeTarget E) = op C),
      rightFunctor E hx hy = (SSet.uliftFunctor.{u + 2, u + 1}).map F := by
  obtain ⟨h₀, h₁, hF⟩ := modelEdgeOf F E hE
  refine ⟨h₀, h₁, fun hx hy ↦ ?_⟩
  have hmap := congrArg (SSet.uliftFunctor.{u + 2, u + 1}).map hF
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at hmap
  refine Eq.trans ?_ hmap
  unfold rightFunctor
  have e₁ : eqToHom (congrArg rightDiagram.value hy.symm) =
      eqToHom (congrArg (SSet.uliftFunctor.{u + 2, u + 1}).obj (congrArg Subtype.val h₁.symm)) :=
    congrArg eqToHom (Subsingleton.elim _ _)
  have e₀ : eqToHom (congrArg rightDiagram.value hx) =
      eqToHom (congrArg (SSet.uliftFunctor.{u + 2, u + 1}).obj (congrArg Subtype.val h₀)) :=
    congrArg eqToHom (Subsingleton.elim _ _)
  rw [e₁, e₀]

private theorem pointLabel_edgePoint
    (E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    pointLabel (edgePoint E 0) = Opposite.op (ambientOppositeEdgeSource E) ∧
    pointLabel (edgePoint E 1) = Opposite.op (ambientOppositeEdgeTarget E) := by
  have aux (u : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
      pointLabel u =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv u) := by
    unfold pointLabel straighteningLabel
    rw [← SSet.yonedaEquiv_comp, Category.comp_id, coherentNerveVertexEquiv_apply]
  exact ⟨(aux (edgePoint E 0)).trans (by unfold edgePoint; rw [SSet.const_comp]; rfl),
    (aux (edgePoint E 1)).trans (by unfold edgePoint; rw [SSet.const_comp]; rfl)⟩

/-- Complete identification of an ambient opposite edge `E` with an `LTop.{u}` edge
`l : Edge v w`, including its endpoint quasicategories, `EdgeNaturality.pointLabel`s,
and the exact `rightFunctor` equality at the `op` labels
`op (catInfinity.vertexEquiv w.1)` and `op (catInfinity.vertexEquiv v.1)`. -/
private def ShiftLeg
    (E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (l : Edge v w) : Prop :=
  let C := catInfinity.vertexEquiv v.1
  let D := catInfinity.vertexEquiv w.1
  E = opEdgeMap (catInfinityEdgeOf (edgeInverseImage l)) ≫ catInfinity.oppositeIso.hom ∧
  ambientOppositeEdgeSource E = D ∧
  ambientOppositeEdgeTarget E = C ∧
  (∃ (hx : op (ambientOppositeEdgeSource E) = op D)
     (hy : op (ambientOppositeEdgeTarget E) = op C),
     rightFunctor E hx hy = (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage l)) ∧
  (∀ (hx : op (ambientOppositeEdgeSource E) = op D)
     (hy : op (ambientOppositeEdgeTarget E) = op C),
     rightFunctor E hx hy = (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage l)) ∧
  pointLabel (edgePoint E 0) = op D ∧
  pointLabel (edgePoint E 1) = op C

private theorem shiftLeg_of_opEdgeMap
    {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (l : Edge v w)
    (E : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (hE : E = opEdgeMap (catInfinityEdgeOf (edgeInverseImage l)) ≫ catInfinity.oppositeIso.hom) :
    ShiftLeg E l := by
  obtain ⟨h₀, h₁, hF⟩ := rightFunctor_eq_of_modelEdgeOf (edgeInverseImage l) E hE
  obtain ⟨p₀, p₁⟩ := pointLabel_edgePoint E
  exact ⟨hE, h₀, h₁,
    ⟨congrArg Opposite.op h₀, congrArg Opposite.op h₁,
      hF (congrArg Opposite.op h₀) (congrArg Opposite.op h₁)⟩,
    hF, p₀.trans (congrArg Opposite.op h₀), p₁.trans (congrArg Opposite.op h₁)⟩

/-! ### 3. The four sides of `square e` against `lowerTriangle` and `upperTriangle` -/

private theorem lowerTriangle_δ₂_eq :
    stdSimplex.δ (2 : Fin 3) ≫ lowerTriangle.{v} = horiz 0 :=
  lowerTriangle_two

private theorem lowerTriangle_δ₀_eq :
    stdSimplex.δ (0 : Fin 3) ≫ lowerTriangle.{v} = leftCylinderEndpoint 1 Δ[1] := by
  rw [lowerTriangle_zero]
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, vtx]

private theorem upperTriangle_δ₂_eq :
    stdSimplex.δ (2 : Fin 3) ≫ upperTriangle.{v} = leftCylinderEndpoint 0 Δ[1] := by
  rw [upperTriangle_two]
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, vtx]

private theorem upperTriangle_δ₀_eq :
    stdSimplex.δ (0 : Fin 3) ≫ upperTriangle.{v} = horiz 1 :=
  upperTriangle_zero

private theorem shiftTriangleSides (e : (Δ[1] : SSet.{v}) ⟶ Base.{v}) :
    stdSimplex.δ (2 : Fin 3) ≫ (lowerTriangle ≫ square e) = column e 0 ∧
    stdSimplex.δ (0 : Fin 3) ≫ (lowerTriangle ≫ square e) = row e 1 ∧
    stdSimplex.δ (2 : Fin 3) ≫ (upperTriangle ≫ square e) = row e 0 ∧
    stdSimplex.δ (0 : Fin 3) ≫ (upperTriangle ≫ square e) = column e 1 :=
  ⟨by rw [← Category.assoc, lowerTriangle_δ₂_eq],
   by rw [← Category.assoc, lowerTriangle_δ₀_eq],
   by rw [← Category.assoc, upperTriangle_δ₂_eq],
   by rw [← Category.assoc, upperTriangle_δ₀_eq]⟩

/-! ### 4. Simultaneous identification of all four actual shift sides -/

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : (Δ[1] : SSet.{u + 2}) ⟶ Base.{u + 2})

/-- The four shared `op` corner labels of `s := reverseShift (shiftOpSquare X e)` in
`ambientOppositeQuasicategories.{u + 1}`. Their values under `rightDiagram.value` are
definitionally `(SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.vertexEquiv (lTopSqVertex s a b).1).1`. -/
private abbrev shiftCornerLabel (a b : Fin 2) : ambientOppositeQuasicategories.{u + 1} :=
  op (catInfinity.vertexEquiv (lTopSqVertex (reverseShift (shiftOpSquare X e)) a b).1)

/-- Using `ReverseFaces.liftedCellReverseFaces` directly on `square e`, identify all four
ambient opposite edges (`row e 0`, `row e 1`, `column e 0`, `column e 1` composed with
`inverseImages X`) with `opEdgeMap (catInfinityEdgeOf (edgeInverseImage l)) ≫ catInfinity.oppositeIso.hom`
for the exact boundary edges `l` of `lTopSqDownComp s` and `lTopSqAcrossComp s`:
* `row e 0 ≫ inverseImages X` corresponds to `lTopSqHoriz s 1` (`δ 0` of `down`, `k` in `ShiftReturn`),
* `row e 1 ≫ inverseImages X` corresponds to `lTopSqHoriz s 0` (`δ 2` of `across`, `g` in `ShiftReturn`),
* `column e 0 ≫ inverseImages X` corresponds to `lTopSqVert s 1` (`δ 0` of `across`, `r` in `ShiftReturn`),
* `column e 1 ≫ inverseImages X` corresponds to `lTopSqVert s 0` (`δ 2` of `down`, `i` in `ShiftReturn`). -/
private theorem shiftOppositeEdges :
    let s := reverseShift (shiftOpSquare X e)
    let χ := inverseImages X
    row e 0 ≫ χ =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage (lTopSqHoriz s 1))) ≫
        catInfinity.oppositeIso.hom ∧
    row e 1 ≫ χ =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage (lTopSqHoriz s 0))) ≫
        catInfinity.oppositeIso.hom ∧
    column e 0 ≫ χ =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage (lTopSqVert s 1))) ≫
        catInfinity.oppositeIso.hom ∧
    column e 1 ≫ χ =
      opEdgeMap (catInfinityEdgeOf (edgeInverseImage (lTopSqVert s 0))) ≫
        catInfinity.oppositeIso.hom := by
  intro s χ
  obtain ⟨hAcross, hDown⟩ := liftedCellReverseFaces X (𝟙 Base.{u + 2}) e (square e)
    (Category.comp_id _)
  rw [Category.id_comp (inverseImages X)] at hAcross hDown
  obtain ⟨hA₂, hA₀, _⟩ := reverseFace_edges hAcross
  obtain ⟨hD₂, hD₀, _⟩ := reverseFace_edges hDown
  obtain ⟨sL₂, sL₀, sU₂, sU₀⟩ := shiftTriangleSides e
  rw [← Category.assoc, sL₂] at hA₂
  rw [← Category.assoc, sL₀] at hA₀
  rw [← Category.assoc, sU₂] at hD₂
  rw [← Category.assoc, sU₀] at hD₀
  exact ⟨hD₂, hA₀, hA₂, hD₀⟩

/-- Combine `shiftOppositeEdges` with `TransportCorners.shiftModelEdge` to identify the
four opposite sides in `shiftDiagram X e` directly in `catInfinity.{u + 1}`. -/
private theorem shiftDiagramEdges :
    let s := reverseShift (shiftOpSquare X e)
    opEdgeMap (leftCylinderEndpoint 0 Δ[1]) ≫ shiftDiagram X e =
      catInfinityEdgeOf (edgeInverseImage (lTopSqHoriz s 1)) ∧
    opEdgeMap (leftCylinderEndpoint 1 Δ[1]) ≫ shiftDiagram X e =
      catInfinityEdgeOf (edgeInverseImage (lTopSqHoriz s 0)) ∧
    opEdgeMap (horiz 0) ≫ shiftDiagram X e =
      catInfinityEdgeOf (edgeInverseImage (lTopSqVert s 1)) ∧
    opEdgeMap (horiz 1) ≫ shiftDiagram X e =
      catInfinityEdgeOf (edgeInverseImage (lTopSqVert s 0)) := by
  intro s
  obtain ⟨hR₀, hR₁, hC₀, hC₁⟩ := shiftOppositeEdges X e
  have aux (a : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1])
      {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (l : Edge v w)
      (ha : (a ≫ square e) ≫ inverseImages X =
        opEdgeMap (catInfinityEdgeOf (edgeInverseImage l)) ≫ catInfinity.oppositeIso.hom) :
      opEdgeMap a ≫ shiftDiagram X e = catInfinityEdgeOf (edgeInverseImage l) := by
    have hm := (shiftModelEdge X e a).1
    rw [← Category.assoc a (square e), ← Category.assoc (a ≫ square e), ha,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, reverseOpLeg] at hm
    exact hm.symm
  exact ⟨aux (leftCylinderEndpoint 0 Δ[1]) (lTopSqHoriz s 1) hR₀,
    aux (leftCylinderEndpoint 1 Δ[1]) (lTopSqHoriz s 0) hR₁,
    aux (horiz 0) (lTopSqVert s 1) hC₀,
    aux (horiz 1) (lTopSqVert s 0) hC₁⟩

private theorem shiftRowZeroLeg :
    ShiftLeg (row e 0 ≫ inverseImages X)
      (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 1) :=
  shiftLeg_of_opEdgeMap _ _ (shiftOppositeEdges X e).1

private theorem shiftRowOneLeg :
    ShiftLeg (row e 1 ≫ inverseImages X)
      (lTopSqHoriz (reverseShift (shiftOpSquare X e)) 0) :=
  shiftLeg_of_opEdgeMap _ _ (shiftOppositeEdges X e).2.1

private theorem shiftColumnZeroLeg :
    ShiftLeg (column e 0 ≫ inverseImages X)
      (lTopSqVert (reverseShift (shiftOpSquare X e)) 1) :=
  shiftLeg_of_opEdgeMap _ _ (shiftOppositeEdges X e).2.2.1

private theorem shiftColumnOneLeg :
    ShiftLeg (column e 1 ≫ inverseImages X)
      (lTopSqVert (reverseShift (shiftOpSquare X e)) 0) :=
  shiftLeg_of_opEdgeMap _ _ (shiftOppositeEdges X e).2.2.2

/-- The `EdgeNaturality.edgePoint` endpoints of the two rows and two columns coincide on the
nose with `universalPoint (inverseImages X) (node e k i)`, and their `EdgeNaturality.pointLabel`s
coincide with the four shared `op` corner labels `shiftCornerLabel X e a b`. -/
private theorem shiftEdgePoints :
    let χ := inverseImages X
    (∀ k i : Fin 2, edgePoint (row e k ≫ χ) i = universalPoint χ (node e k i)) ∧
    (∀ k i : Fin 2, edgePoint (column e i ≫ χ) k = universalPoint χ (node e k i)) ∧
    pointLabel (universalPoint χ (node e 1 1)) = shiftCornerLabel X e 0 0 ∧
    pointLabel (universalPoint χ (node e 1 0)) = shiftCornerLabel X e 1 0 ∧
    pointLabel (universalPoint χ (node e 0 1)) = shiftCornerLabel X e 0 1 ∧
    pointLabel (universalPoint χ (node e 0 0)) = shiftCornerLabel X e 1 1 := by
  intro χ
  have hRow (k i : Fin 2) : edgePoint (row e k ≫ χ) i = universalPoint χ (node e k i) := by
    unfold edgePoint universalPoint
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  have hCol (k i : Fin 2) : edgePoint (column e i ≫ χ) k = universalPoint χ (node e k i) := by
    unfold edgePoint
    rw [← Category.assoc]
    change (pt k ≫ column e i) ≫ χ = _
    rw [← corner e i k, Category.assoc]
    exact hRow k i
  refine ⟨hRow, hCol, ?_, ?_, ?_, ?_⟩
  · rw [← hRow 1 1]; exact (shiftRowOneLeg X e).2.2.2.2.2.2
  · rw [← hRow 1 0]; exact (shiftRowOneLeg X e).2.2.2.2.2.1
  · rw [← hRow 0 1]; exact (shiftRowZeroLeg X e).2.2.2.2.2.2
  · rw [← hRow 0 0]; exact (shiftRowZeroLeg X e).2.2.2.2.2.1

/-- Alignment of the four `Base` vertex labels at `node e k i` (used by `CellCorners`,
`TransportCorners`, and `RowCylinders.rowEndpointOver`) with the four shared `op` corner
labels `shiftCornerLabel X e a b` of `s := reverseShift (shiftOpSquare X e)`:
* `(1, 1) ↔ (0, 0)` (corner `A` of `ShiftReturn.CornerFaces`),
* `(1, 0) ↔ (1, 0)` (corner `B` of `ShiftReturn.CornerFaces`),
* `(0, 1) ↔ (0, 1)` (corner `C` of `ShiftReturn.CornerFaces`),
* `(0, 0) ↔ (1, 1)` (corner `D` of `ShiftReturn.CornerFaces`). -/
private theorem shiftCornerNodes :
    let χ := inverseImages X
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 1 1))) =
      shiftCornerLabel X e 0 0 ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 1 0))) =
      shiftCornerLabel X e 1 0 ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 0 1))) =
      shiftCornerLabel X e 0 1 ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 0 0))) =
      shiftCornerLabel X e 1 1 ∧
    modelAt χ (node e 1 1) = rightDiagram.value (shiftCornerLabel X e 0 0) ∧
    modelAt χ (node e 1 0) = rightDiagram.value (shiftCornerLabel X e 1 0) ∧
    modelAt χ (node e 0 1) = rightDiagram.value (shiftCornerLabel X e 0 1) ∧
    modelAt χ (node e 0 0) = rightDiagram.value (shiftCornerLabel X e 1 1) := by
  intro χ
  have h₁₁ : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (universalPoint χ (node e 1 1))) = shiftCornerLabel X e 0 0 :=
    congrArg Opposite.op (shiftRowOneLeg X e).2.2.1
  have h₁₀ : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (universalPoint χ (node e 1 0))) = shiftCornerLabel X e 1 0 :=
    congrArg Opposite.op (shiftRowOneLeg X e).2.1
  have h₀₁ : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (universalPoint χ (node e 0 1))) = shiftCornerLabel X e 0 1 :=
    congrArg Opposite.op (shiftRowZeroLeg X e).2.2.1
  have h₀₀ : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (universalPoint χ (node e 0 0))) = shiftCornerLabel X e 1 1 :=
    congrArg Opposite.op (shiftRowZeroLeg X e).2.1
  exact ⟨h₁₁, h₁₀, h₀₁, h₀₀,
    congrArg (fun v : ambientOppositeQuasicategories.{u + 1} ↦
      (SSet.uliftFunctor.{u + 2, u + 1}).obj v.unop.1) h₁₁,
    congrArg (fun v : ambientOppositeQuasicategories.{u + 1} ↦
      (SSet.uliftFunctor.{u + 2, u + 1}).obj v.unop.1) h₁₀,
    congrArg (fun v : ambientOppositeQuasicategories.{u + 1} ↦
      (SSet.uliftFunctor.{u + 2, u + 1}).obj v.unop.1) h₀₁,
    congrArg (fun v : ambientOppositeQuasicategories.{u + 1} ↦
      (SSet.uliftFunctor.{u + 2, u + 1}).obj v.unop.1) h₀₀⟩

/-- Named simultaneous specialization identifying all four actual shift sides with the
four inverse-image functors of `s := reverseShift (shiftOpSquare X e)` used by
`ci`, `cg`, `cr`, `ck` of `ShiftReturn.CornerFaces`, both as ambient opposite edges
`opEdgeMap (catInfinityEdgeOf (edgeInverseImage l)) ≫ catInfinity.oppositeIso.hom` and
as `ClassifierRight.rightFunctor E hx hy = (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage l)`
at the exact shared `op` corner labels `(v₀₀, v₁₀, v₀₁, v₁₁)`. -/
private theorem shiftLegs :
    let s := reverseShift (shiftOpSquare X e)
    let χ := inverseImages X
    let v₀₀ := shiftCornerLabel X e 0 0
    let v₁₀ := shiftCornerLabel X e 1 0
    let v₀₁ := shiftCornerLabel X e 0 1
    let v₁₁ := shiftCornerLabel X e 1 1
    ShiftLeg (row e 0 ≫ χ) (lTopSqHoriz s 1) ∧
    ShiftLeg (row e 1 ≫ χ) (lTopSqHoriz s 0) ∧
    ShiftLeg (column e 0 ≫ χ) (lTopSqVert s 1) ∧
    ShiftLeg (column e 1 ≫ χ) (lTopSqVert s 0) ∧
    ∃ (hx_ci : op (ambientOppositeEdgeSource (column e 1 ≫ χ)) = v₀₁)
      (hy_ci : op (ambientOppositeEdgeTarget (column e 1 ≫ χ)) = v₀₀)
      (hx_cg : op (ambientOppositeEdgeSource (row e 1 ≫ χ)) = v₁₀)
      (hy_cg : op (ambientOppositeEdgeTarget (row e 1 ≫ χ)) = v₀₀)
      (hx_cr : op (ambientOppositeEdgeSource (column e 0 ≫ χ)) = v₁₁)
      (hy_cr : op (ambientOppositeEdgeTarget (column e 0 ≫ χ)) = v₁₀)
      (hx_ck : op (ambientOppositeEdgeSource (row e 0 ≫ χ)) = v₁₁)
      (hy_ck : op (ambientOppositeEdgeTarget (row e 0 ≫ χ)) = v₀₁),
      rightFunctor (column e 1 ≫ χ) hx_ci hy_ci =
        (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage (lTopSqVert s 0)) ∧
      rightFunctor (row e 1 ≫ χ) hx_cg hy_cg =
        (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage (lTopSqHoriz s 0)) ∧
      rightFunctor (column e 0 ≫ χ) hx_cr hy_cr =
        (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage (lTopSqVert s 1)) ∧
      rightFunctor (row e 0 ≫ χ) hx_ck hy_ck =
        (SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage (lTopSqHoriz s 1)) := by
  intro s χ v₀₀ v₁₀ v₀₁ v₁₁
  have hR₀ := shiftRowZeroLeg X e
  have hR₁ := shiftRowOneLeg X e
  have hC₀ := shiftColumnZeroLeg X e
  have hC₁ := shiftColumnOneLeg X e
  obtain ⟨hx_ci, hy_ci, e_ci⟩ := hC₁.2.2.2.1
  obtain ⟨hx_cg, hy_cg, e_cg⟩ := hR₁.2.2.2.1
  obtain ⟨hx_cr, hy_cr, e_cr⟩ := hC₀.2.2.2.1
  obtain ⟨hx_ck, hy_ck, e_ck⟩ := hR₀.2.2.2.1
  exact ⟨hR₀, hR₁, hC₀, hC₁,
    hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck,
    e_ci, e_cg, e_cr, e_ck⟩

/-- Specialization on the actual transport square data `(q, e, hq, H, h, h₀, hv)` of
`ShiftChange.EtaleShiftComparison` and `ShiftReturn.ShiftCornerFaces`, pairing
`RowCylinders.rowCylinders` with `shiftLegs` and `shiftCornerNodes`. -/
private theorem shiftCylinderLegs
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    let hf : IsCartesianFibration f :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hf' : IsCartesianFibration (P ≫ f) := by
      unfold P f
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let R := rightTransport f hf
    let R' := rightTransport (P ≫ f) hf'
    let s := reverseShift (shiftOpSquare X e)
    let χ := inverseImages X
    RowCylinder q (row e 0) (pullback.fst q (row e 0)) R'.choose_spec ∧
    RowCylinder q (row e 1) (pullback.fst q (row e 1)) R.choose_spec ∧
    ShiftLeg (column e 1 ≫ χ) (lTopSqVert s 0) ∧
    ShiftLeg (row e 1 ≫ χ) (lTopSqHoriz s 0) ∧
    ShiftLeg (column e 0 ≫ χ) (lTopSqVert s 1) ∧
    ShiftLeg (row e 0 ≫ χ) (lTopSqHoriz s 1) ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 1 1))) =
      shiftCornerLabel X e 0 0 ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 1 0))) =
      shiftCornerLabel X e 1 0 ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 0 1))) =
      shiftCornerLabel X e 0 1 ∧
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e 0 0))) =
      shiftCornerLabel X e 1 1 := by
  intro P f hf hf' R R' s χ
  obtain ⟨hrc₀, hrc₁, _, _, _⟩ := rowCylinders X q e hq H h h₀ hv
  obtain ⟨hR₀, hR₁, hC₀, hC₁, _⟩ := shiftLegs X e
  obtain ⟨hn₁₁, hn₁₀, hn₀₁, hn₀₀, _⟩ := shiftCornerNodes X e
  exact ⟨hrc₀, hrc₁, hC₁, hR₁, hC₀, hR₀, hn₁₁, hn₁₀, hn₀₁, hn₀₀⟩

end

-- Moving (nonconstant) witness: on the walking arrow `Δ[1]`, `rightFunctor_eq_of_modelEdgeOf`
-- identifies `rightFunctor` for the identity endofunctor with the nonconstant lifted identity
-- (separating the two vertices `0` and `1`) and distinguishes it from the constant endofunctor.
example :
    let I : SmallQuasicategory.{u + 1} := ⟨(Δ[1] : SSet.{u + 1}), inferInstance⟩
    let F₁ : I.1 ⟶ I.1 := 𝟙 _
    let F₀ : I.1 ⟶ I.1 := SSet.const (stdSimplex.obj₀Equiv.symm 0)
    let E₁ := opEdgeMap (catInfinityEdgeOf F₁) ≫ catInfinity.oppositeIso.hom
    let E₀ := opEdgeMap (catInfinityEdgeOf F₀) ≫ catInfinity.oppositeIso.hom
    ∃ (hx₁ : op (ambientOppositeEdgeSource E₁) = op I)
      (hy₁ : op (ambientOppositeEdgeTarget E₁) = op I)
      (hx₀ : op (ambientOppositeEdgeSource E₀) = op I)
      (hy₀ : op (ambientOppositeEdgeTarget E₀) = op I),
      (rightFunctor E₁ hx₁ hy₁).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0)) ≠
        (rightFunctor E₁ hx₁ hy₁).app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 1)) ∧
      rightFunctor E₁ hx₁ hy₁ ≠ rightFunctor E₀ hx₀ hy₀ := by
  intro I F₁ F₀ E₁ E₀
  obtain ⟨hS₁, hT₁, hR₁⟩ := rightFunctor_eq_of_modelEdgeOf F₁ E₁ rfl
  obtain ⟨hS₀, hT₀, hR₀⟩ := rightFunctor_eq_of_modelEdgeOf F₀ E₀ rfl
  let hx₁ := congrArg Opposite.op hS₁
  let hy₁ := congrArg Opposite.op hT₁
  let hx₀ := congrArg Opposite.op hS₀
  let hy₀ := congrArg Opposite.op hT₀
  refine ⟨hx₁, hy₁, hx₀, hy₀, ?_, ?_⟩
  · rw [hR₁ hx₁ hy₁]
    intro hEq
    exact (by decide : (0 : Fin 2) ≠ 1)
      (stdSimplex.obj₀Equiv.symm.injective (congrArg ULift.down hEq))
  · rw [hR₁ hx₁ hy₁, hR₀ hx₀ hy₀]
    intro hEq
    have hAt1 := congrArg
      (fun k : rightDiagram.value (op I) ⟶ rightDiagram.value (op I) ↦
        k.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))) hEq
    exact (by decide : (1 : Fin 2) ≠ 0)
      (stdSimplex.obj₀Equiv.symm.injective (congrArg ULift.down hAt1))

end
end HigherToposTheory.ShiftSection
