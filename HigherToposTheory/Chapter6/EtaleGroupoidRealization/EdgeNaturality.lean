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
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter5.CoherentCollageCylinder

/-! HTT 6.3.5.13 (b″), p. 625. Naturality along a single edge of the
terminal shift comparison (Keima Akasaka, Hub #4060 comment 8021263839).
Both triangles use the given transpose, including on the diagonal. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl')
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem collapsedOldFace {B : SmallSimplicialCategory.{v}}
    (A : cosimplicialThickening.obj ⦋3⦌ ⟶ B)
    (D : cosimplicialThickening.obj ⦋1⦌ ⟶ B) (i : Fin 2)
    (h : cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌) ≫ A =
      cosimplicialThickening.map (SimplexCategory.σ i) ≫ D)
    {x z : B} (ax : A.obj ⟨⊥⟩ = x) (az : A.obj ⟨ULift.up 2⟩ = z) :
    ∃ b, thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{v})) (y := .mk (ULift.up 1))
      (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax az =
        stdSimplex.σ 0 ≫ b := by
  let j := cosimplicialThickening.{v}.map (inl' ⦋2⦌ ⦋0⦌)
  let k := cosimplicialThickening.{v}.map (SimplexCategory.σ i)
  let a := triangleOrdinalVertex.{v} 0
  let b := triangleOrdinalVertex.{v} 1
  let c := triangleOrdinalVertex.{v} 2
  have ex : (k ≫ D).obj a = x := (congrArg (fun F ↦ F.obj a) h.symm).trans ax
  have ez : (k ≫ D).obj c = z := (congrArg (fun F ↦ F.obj c) h.symm).trans az
  have hw := (homMap_comp (F := j) (G := A) (H := k ≫ D) h (a := a) (b := c)
    rfl rfl ax az ex ez).trans
    (homMap_comp (F := k) (G := D) (H := k ≫ D) rfl (a := a) (b := c)
      rfl rfl ex ez ex ez).symm
  have ha : a.as ≤ b.as := by decide
  have hb : b.as ≤ c.as := by decide
  have hj := thickeningTriangleEdge_naturality (x := a) (y := b) (z := c)
    (inl' ⦋2⦌ ⦋0⦌).toOrderHom.uliftMap ha hb
  have hk := thickeningTriangleEdge_naturality (x := a) (y := b) (z := c)
    (SimplexCategory.σ i).toOrderHom.uliftMap ha hb
  have hd : (k.obj a).as = (k.obj b).as ∨ (k.obj b).as = (k.obj c).as := by
    unfold k
    fin_cases i <;> decide
  have he := thickeningTriangleEdge_degenerate (x := k.obj a) (y := k.obj b) (z := k.obj c)
    ((SimplexCategory.σ i).toOrderHom.uliftMap.monotone ha)
    ((SimplexCategory.σ i).toOrderHom.uliftMap.monotone hb) hd
  refine ⟨thickeningVertexOfPath (thickeningEndpointPath (k.obj a).as (k.obj c).as
    ((SimplexCategory.σ i).toOrderHom.uliftMap.monotone (ha.trans hb)) :
      SimplicialThickening.mk (k.obj a).as ⟶ SimplicialThickening.mk (k.obj c).as) ≫ homMap D ex ez,
    (congrArg (· ≫ homMap A ax az) hj.symm).trans ?_⟩
  have hjk : j.map a c ≫ homMap A ax az = k.map a c ≫ homMap D ex ez := by
    simpa only [homMap, eqToHom_refl, Category.comp_id] using hw
  rw [Category.assoc]
  change _ ≫ (j.map a c ≫ homMap A ax az) = _
  rw [hjk, ← Category.assoc]
  refine (congrArg (· ≫ homMap D ex ez) (hk.trans he)).trans (Category.assoc _ _ _)

section
variable {K : SSet.{v}} {x y z x' a b : K _⦋0⦌}

private def EdgeComposite (f g d : Δ[1] ⟶ K) : Prop :=
  ∃ (s t u : K _⦋0⦌) (F : Edge s t) (G : Edge t u) (D : Edge s u),
    SSet.yonedaEquiv.symm F.edge = f ∧ SSet.yonedaEquiv.symm G.edge = g ∧
    SSet.yonedaEquiv.symm D.edge = d ∧ homMk F ≫ homMk G = homMk D

private theorem dropTop (f : Edge x y) (d : Edge x' z) (g : Edge a b)
    {t : Δ[1] ⟶ K} (law : BoundaryEquation f d g t)
    (ht : ∃ c, t = stdSimplex.σ 0 ≫ c) :
    EdgeComposite (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)
      (SSet.yonedaEquiv.symm d.edge) := by
  obtain ⟨hs, hr, e, he, w⟩ := law
  obtain ⟨c, hc⟩ := ht
  have h : e.edge = (Edge.id (SSet.yonedaEquiv c)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [he, hc, ← Equiv.symm_apply_apply SSet.yonedaEquiv c, stdSimplex.σ_comp_yonedaEquiv_symm]
    simp
  have hz := e.src_eq.symm.trans ((congrArg (K.δ 1) h).trans (Edge.id _).src_eq)
  have hb := e.tgt_eq.symm.trans ((congrArg (K.δ 0) h).trans (Edge.id _).tgt_eq)
  subst z b
  have hi : e = Edge.id _ := by ext; exact h
  rw [hi, HomotopyCategory.homMk_id, Category.comp_id] at w
  exact ⟨_, _, _, f, g.ofEq hr rfl, d.ofEq hs rfl, rfl, rfl, rfl, w⟩

private theorem pasteDiagonal {f g h k d : Δ[1] ⟶ K}
    (l : EdgeComposite f g d) (r : EdgeComposite h k d)
    {s t u w : K _⦋0⦌} (G : Edge t u) (H : Edge s w)
    (eg : SSet.yonedaEquiv.symm G.edge = g) (eh : SSet.yonedaEquiv.symm H.edge = h) :
    ∃ (F : Edge s t) (J : Edge w u), SSet.yonedaEquiv.symm F.edge = f ∧
      SSet.yonedaEquiv.symm J.edge = k ∧ homMk F ≫ homMk G = homMk H ≫ homMk J := by
  obtain ⟨x₀, x₁, x₂, p, q, a, hp, hq, ha, hl⟩ := l
  obtain ⟨y₀, y₁, y₂, i, j, b, hi, hj, hb, hr⟩ := r
  have eq := SSet.yonedaEquiv.symm.injective (hq.trans eg.symm)
  have ei := SSet.yonedaEquiv.symm.injective (hi.trans eh.symm)
  have ed := SSet.yonedaEquiv.symm.injective (ha.trans hb.symm)
  have et := q.src_eq.symm.trans ((congrArg (K.δ 1) eq).trans G.src_eq)
  have eu := q.tgt_eq.symm.trans ((congrArg (K.δ 0) eq).trans G.tgt_eq)
  have es := i.src_eq.symm.trans ((congrArg (K.δ 1) ei).trans H.src_eq)
  have ew := i.tgt_eq.symm.trans ((congrArg (K.δ 0) ei).trans H.tgt_eq)
  have es' := a.src_eq.symm.trans ((congrArg (K.δ 1) ed).trans b.src_eq)
  have eu' := b.tgt_eq.symm.trans ((congrArg (K.δ 0) ed.symm).trans a.tgt_eq)
  subst x₀ y₂ x₁ x₂ y₀ y₁
  refine ⟨p, j, hp, hj, ?_⟩
  rw [← Edge.ext eq, ← Edge.ext ei, hl, hr, Edge.ext ed]

end

variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj ambientMarkedEvaluation.diagram)

private abbrev readEdge (e : Δ[1] ⟶ Z) {x : ambientOppositeQuasicategories.{u}}
    (h : straighteningEdgeLabel p ambientLabel e = x) :=
  transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m e ≫
    eqToHom (congrArg rightDiagram.value h)

set_option backward.isDefEq.respectTransparency false in
private theorem constantPair {K M N : SSet.{v}} (f : Δ[0] ⟶ K) (y : M _⦋0⦌)
    (a : K ⊗ M ⟶ N) :
    ∃ c, lift (stdSimplex.σ 0 ≫ f) (SSet.const y) ≫ a = stdSimplex.σ 0 ≫ c :=
  ⟨lift f (SSet.const y) ≫ a, by rw [← Category.assoc, comp_lift, SSet.comp_const]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem collapsedComposite (t : Δ[2] ⟶ Z)
    (i : Fin 2) (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    (ht : t ≫ p = stdSimplex.σ i ≫ e) :
    let f := stdSimplex.δ 2 ≫ t
    let g := stdSimplex.δ 0 ≫ t
    let d := stdSimplex.δ 1 ≫ t
    let x := straighteningEdgeLabel p ambientLabel f
    let y := straighteningEdgeLabel p ambientLabel g
    ∃ (hd : straighteningEdgeLabel p ambientLabel d = x)
      (hx : op (ambientOppositeEdgeSource (f ≫ p)) = x)
      (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = y),
      EdgeComposite (readEdge p m f rfl)
        (readEdge p m g rfl ≫ rightFunctor (f ≫ p) hx hy) (readEdge p m d hd) := by
  intro f g d x y
  obtain ⟨a, base, z, ax, az, ay, hd, hx, hy, law⟩ := triangleBoundary p m t
  let D := coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫
    coherentRealization.map e ≫ ambientLabel ≫ inclusion rightDiagram
  have hw : cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌) ≫
      coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a =
      cosimplicialThickening.map (SimplexCategory.σ i) ≫ D := by
    unfold D
    refine (coherentRealizationStdSimplexIso.inv.naturality_assoc (inl' ⦋2⦌ ⦋0⦌) a).trans ?_
    rw [Functor.comp_map, base, ht, Functor.map_comp, Category.assoc,
      coherentRealizationStdSimplexIso.inv.naturality_assoc (SimplexCategory.σ i)]
    rfl
  obtain ⟨b, hb⟩ := collapsedOldFace _ D i hw ax az
  have hl := dropTop _ _ _ law (by
    rw [hb, SimplicialPresheaf.translateSimplex_eq]
    exact constantPair _ _ _)
  refine ⟨hd, hx, hy, ?_⟩
  simpa only [mixedEdge, Edge.map_edge, Edge.mk_edge, ← SSet.yonedaEquiv_symm_comp,
    Equiv.symm_apply_apply, readEdge] using hl

set_option backward.isDefEq.respectTransparency false in
private theorem readFace (t : Δ[2] ⟶ Z)
    (i : Fin 2) (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    (ht : t ≫ p = stdSimplex.σ i ≫ e)
    (f g d : Δ[1] ⟶ Z) (hf : stdSimplex.δ 2 ≫ t = f)
    (hg : stdSimplex.δ 0 ≫ t = g) (hd : stdSimplex.δ 1 ≫ t = d)
    (l : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) (hl : f ≫ p = l)
    {x y : ambientOppositeQuasicategories.{u}}
    (ex : straighteningEdgeLabel p ambientLabel f = x)
    (ey : straighteningEdgeLabel p ambientLabel g = y) :
    ∃ (ed : straighteningEdgeLabel p ambientLabel d = x)
      (hx : op (ambientOppositeEdgeSource l) = x)
      (hy : op (ambientOppositeEdgeTarget l) = y),
      EdgeComposite (readEdge p m f ex)
        (readEdge p m g ey ≫ rightFunctor l hx hy) (readEdge p m d ed) := by
  subst x y l f g d
  exact collapsedComposite p m t i e ht

private theorem rightUnit (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {x : ambientOppositeQuasicategories.{u}}
    (hx : op (ambientOppositeEdgeSource (stdSimplex.σ 0 ≫ s)) = x)
    (hy : op (ambientOppositeEdgeTarget (stdSimplex.σ 0 ≫ s)) = x)
    (d : Δ[1] ⟶ rightDiagram.value x) :
    d ≫ rightFunctor (stdSimplex.σ 0 ≫ s) hx hy = d := by
  rw [← classifierRight]
  let v := SSet.yonedaEquiv s
  have hs : stdSimplex.σ (0 : Fin 1) ≫ s = SSet.const v := by
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv s, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  have hv : v.obj ⟨⟨0⟩⟩ = x := by
    have h := (ambientOppositeEdgeAsNerveEdge _).property.1.trans hx
    change coherentNerveVertexEquiv _ (SSet.yonedaEquiv
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 ≫ s)) = x at h
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0) (𝟙 _), Category.id_comp] at h
    exact (coherentNerveVertexEquiv_eval v).symm.trans h
  rw [coherentNerveEdgeEquiv_const v hv _ hs]
  have h := SimplicialPresheaf.translateSimplex_identity (F := rightDiagram) (x := x) d
  have hi : SSet.const (X := 𝟙_ SSet.{u + 1}) (SSet.unitHomEquiv _ (eId SSet.{u + 1} x)) =
      eId SSet.{u + 1} x := (SSet.unitHomEquiv _).symm_apply_apply _
  rw [← hi, SSet.comp_const] at h
  exact h

private abbrev edgePoint (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) (i : Fin 2) :=
  (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ e

private abbrev pointLabel (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) :=
  straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s)

variable (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (hL : L ≫ p = fst _ _ ≫ e)

include hL in
private theorem columnBase (i : Fin 2) :
    (colSide i ≫ L) ≫ p = stdSimplex.σ 0 ≫ edgePoint e i := by
  rw [Category.assoc, hL, colSide, lift_fst_assoc, edgePoint, ← Category.assoc, SSet.comp_const]

include hL in
private theorem rowBase (i : Fin 2) : (rowSide i ≫ L) ≫ p = e := by
  rw [Category.assoc, hL, rowSide, lift_fst_assoc, Category.id_comp]

include hL in
private theorem rowLabel (i : Fin 2) :
    straighteningEdgeLabel p ambientLabel (rowSide i ≫ L) = pointLabel (edgePoint e 0) := by
  unfold straighteningEdgeLabel pointLabel straighteningLabel
  rw [← SSet.yonedaEquiv_comp, Category.assoc, rowBase p e L hL, ← SSet.yonedaEquiv_comp,
    Category.comp_id, edgePoint, stdSimplex.δ_one_eq_const]

private abbrev columnEdge (i : Fin 2) :=
  transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m
    (colSide i ≫ L) (edgePoint e i) (columnBase p e L hL i)

private def NaturalEdges {K : SSet.{v}} {s t u w : K _⦋0⦌}
    (H : Edge s w) (G : Edge t u) (f k : Δ[1] ⟶ K) : Prop :=
  ∃ (F : Edge s t) (J : Edge w u), SSet.yonedaEquiv.symm F.edge = f ∧
    SSet.yonedaEquiv.symm J.edge = k ∧ homMk F ≫ homMk G = homMk H ≫ homMk J

set_option backward.isDefEq.respectTransparency false in
/-- The two rows are the mixed comparisons. Each column is read in its
own fiber, with the target column acted on by the original classifier edge. -/
private theorem edgeNaturality :
    ∃ (hx : op (ambientOppositeEdgeSource e) = pointLabel (edgePoint e 0))
      (hy : op (ambientOppositeEdgeTarget e) = pointLabel (edgePoint e 1)),
      NaturalEdges (columnEdge p m e L hL 0) ((columnEdge p m e L hL 1).map (rightFunctor e hx hy))
        (readEdge p m (rowSide 0 ≫ L) (rowLabel p e L hL 0))
        (readEdge p m (rowSide 1 ≫ L) (rowLabel p e L hL 1)) := by
  let d := stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L
  have hl : (lowerTriangle ≫ L) ≫ p = stdSimplex.σ 1 ≫ e := by
    rw [Category.assoc, hL, lowerTriangle, lift_fst_assoc]
  have hu : (upperTriangle ≫ L) ≫ p = stdSimplex.σ 0 ≫ e := by
    rw [Category.assoc, hL, upperTriangle, lift_fst_assoc]
  obtain ⟨hd, hx, hy, lo⟩ := readFace p m _ 1 e hl (rowSide 0 ≫ L) (colSide 1 ≫ L) d
    (by rw [← Category.assoc, lowerTriangle_two])
    (by rw [← Category.assoc, lowerTriangle_zero]) rfl e (rowBase p e L hL 0)
    (rowLabel p e L hL 0) (collapsedLabel p ambientLabel _ _ (columnBase p e L hL 1) 1)
  obtain ⟨hd', hx', hy', up⟩ := readFace p m _ 0 e hu (colSide 0 ≫ L) (rowSide 1 ≫ L) d
    (by rw [← Category.assoc, upperTriangle_two])
    (by rw [← Category.assoc, upperTriangle_zero])
    (by unfold d; rw [← Category.assoc, triangle_one, Category.assoc])
    _ (columnBase p e L hL 0) (collapsedLabel p ambientLabel _ _ (columnBase p e L hL 0) 1)
    (rowLabel p e L hL 1)
  rw [rightUnit _ hx' hy'] at up
  refine ⟨hx, hy, pasteDiagonal lo up _ _ ?_ ?_⟩
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, columnEdge, transposedFiberEdge_eq]
  · exact transposedFiberEdge_eq _ _ _ _ _ _ _

open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

/-- Restrict the actual shift transport to an arbitrary fiber edge at either
endpoint of the index interval. Both rows and both columns retain the
classifier used for the original shift square. -/
private theorem shiftEdgeNaturality
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {E : SSet.{u + 2}} (q : E ⟶ Base)
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection)
    (b : Δ[1] ⟶ Base) (H : Δ[1] ⊗ top q b ⟶ E) (h : H ≫ q = cylinder q b)
    (i : Fin 2) (a : Δ[1] ⟶ top q b)
    (ha : a ≫ proj q b = SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    let p := q ≫ inverseImages X
    let e := rowSide i ≫ square b ≫ inverseImages X
    let L := (Δ[1] ◁ a) ≫ H
    ∃ (hL : L ≫ p = fst _ _ ≫ e)
      (hx : op (ambientOppositeEdgeSource e) = pointLabel (edgePoint e 0))
      (hy : op (ambientOppositeEdgeTarget e) = pointLabel (edgePoint e 1)),
      NaturalEdges (columnEdge p m e L hL 0) ((columnEdge p m e L hL 1).map (rightFunctor e hx hy))
        (readEdge p m (rowSide 0 ≫ L) (rowLabel p e L hL 0))
        (readEdge p m (rowSide 1 ≫ L) (rowLabel p e L hL 1)) := by
  intro p e L
  have hL : L ≫ p = fst _ _ ≫ e := by
    have w : (Δ[1] ◁ a) ≫ (Δ[1] ◁ proj q b) = fst _ _ ≫ rowSide i := by
      rw [← MonoidalCategory.whiskerLeft_comp, ha]
      apply CartesianMonoidalCategory.hom_ext <;> simp [rowSide]
    unfold L p e
    rw [Category.assoc, ← Category.assoc H, h, cylinder, Category.assoc,
      ← Category.assoc, w, Category.assoc]
  exact ⟨hL, edgeNaturality p m e L hL⟩

end
end HigherToposTheory.ShiftSection
