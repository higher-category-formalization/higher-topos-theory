module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellPasting
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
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
open CartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false

private theorem collapsedRight (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) (h : e = stdSimplex.σ 0 ≫ s)
    {v w : ambientOppositeQuasicategories.{u}}
    (hx : op (ambientOppositeEdgeSource e) = v)
    (hy : op (ambientOppositeEdgeTarget e) = w) (hw : w = v)
    (d : Δ[1] ⟶ rightDiagram.value w) :
    d ≫ rightFunctor e hx hy = d ≫ eqToHom (congrArg rightDiagram.value hw) := by
  cases hw
  rw [← classifierRight, eqToHom_refl, Category.comp_id]
  have he : e = SSet.const (SSet.yonedaEquiv s) := by
    rw [h, ← Equiv.symm_apply_apply SSet.yonedaEquiv s, SSet.yonedaEquiv_symm_zero, SSet.comp_const, SSet.yonedaEquiv_const]
  have hv := (ambientOppositeEdgeAsNerveEdge e).property.1.trans hx
  change coherentNerveVertexEquiv ambientOppositeQuasicategories (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)) = v at hv
  rw [he, SSet.comp_const, SSet.yonedaEquiv_const] at hv
  rw [coherentNerveEdgeEquiv_const _ ((coherentNerveVertexEquiv_eval _).symm.trans hv) _ he]
  have hc (K : SSet.{u + 1}) (k : 𝟙_ SSet.{u + 1} ⟶ K) :
      (SSet.const (X := Δ[1]) (SSet.unitHomEquiv K k)) = toUnit _ ≫ k := by
    conv => rhs; rw [← Equiv.symm_apply_apply (SSet.unitHomEquiv K) k]
    rfl
  rw [hc, SimplicialPresheaf.translateSimplex_identity]

private theorem collapsedTop
    (A : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat rightDiagram)
    (D : ordinals.{u + 1}.obj ⦋1⦌ ⟶ asSCat rightDiagram)
    (h : cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌) ≫ A =
      cosimplicialThickening.map (SimplexCategory.σ 0) ≫ D)
    {v z : ambientOppositeQuasicategories.{u}}
    (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
    (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram z)
    (b : rightDiagram.value z _⦋0⦌) :
    ∃ c, rightDiagram.translateSimplex
      (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
        (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax az)
      (SSet.const b) = SSet.const c := by
  let j := inl' ⦋2⦌ ⦋0⦌
  let I := cosimplicialThickening.{u + 1}.map j
  let K := cosimplicialThickening.{u + 1}.map (SimplexCategory.σ (0 : Fin 2))
  have dx : D.obj coherentIntervalSource = old rightDiagram v :=
    (congrArg (fun f ↦ f.obj (triangleOrdinalVertex 0)) h.symm).trans ax
  have dz : D.obj coherentIntervalTarget = old rightDiagram z :=
    (congrArg (fun f ↦ f.obj (triangleOrdinalVertex 2)) h.symm).trans az
  have w := (homMap_comp (F := I) (G := A) (H := K ≫ D) h
    (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl ax az dx dz).trans
    (homMap_comp (F := K) (G := D) (H := K ≫ D) rfl
      (a := triangleOrdinalVertex 0) (b := triangleOrdinalVertex 2) rfl rfl dx dz dx dz).symm
  let τ := thickeningTriangleEdge (x := triangleOrdinalVertex.{u + 1} 0)
    (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2)
    (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  have hi : τ ≫ homMap I rfl rfl =
      thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
        (z := .mk (ULift.up 2)) bot_le (by decide) := by
    exact thickeningTriangleEdge_naturality (x := triangleOrdinalVertex.{u + 1} 0)
      (y := triangleOrdinalVertex 1) (z := triangleOrdinalVertex 2) j.toOrderHom.uliftMap
        (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
  have hk : τ ≫ homMap K rfl rfl =
      SSet.const (coherentIntervalPathIso.hom.app (op ⦋0⦌) PUnit.unit) := by
    apply (cancel_mono coherentIntervalPathIso.inv).1
    exact Subsingleton.elim _ _
  rw [← hi, Category.assoc, w, ← Category.assoc, hk, SSet.const_comp]
  have pair (x : (v ⟶[SSet.{u + 1}] z) _⦋0⦌) :
      lift (SSet.const x) (SSet.const b) = (SSet.const (X := Δ[1]) (Y := (v ⟶[SSet.{u + 1}] z) ⊗ rightDiagram.value z) (x, b)) := rfl
  rw [SimplicialPresheaf.translateSimplex_eq, pair, SSet.const_comp]
  exact ⟨_, rfl⟩

section
variable {K K' : SSet.{u}}

private theorem alignEdge {x y a b : K _⦋0⦌} (e : Edge x y) (d : Edge a b)
    (h : SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm d.edge) :
    ∃ (hx : x = a) (hy : y = b), e.ofEq hx hy = d := by
  have he := SSet.yonedaEquiv.symm.injective h
  exact ⟨e.src_eq.symm.trans ((congrArg (K.δ 1) he).trans d.src_eq),
    e.tgt_eq.symm.trans ((congrArg (K.δ 0) he).trans d.tgt_eq), Edge.ext he⟩

private theorem castBoundary {x y x' z a b : K _⦋0⦌}
    {short : Edge x y} {long : Edge x' z} {right : Edge a b}
    {c : K _⦋0⦌} (h : BoundaryEquation short long right (SSet.const c))
    (F : K ⟶ K') {i j k l n o : K' _⦋0⦌}
    (u : Edge i j) (r : Edge k l) (d : Edge n o)
    (hu : SSet.yonedaEquiv.symm short.edge ≫ F = SSet.yonedaEquiv.symm u.edge)
    (hr : SSet.yonedaEquiv.symm right.edge ≫ F = SSet.yonedaEquiv.symm r.edge)
    (hd : SSet.yonedaEquiv.symm long.edge ≫ F = SSet.yonedaEquiv.symm d.edge) :
    ∃ (hs : n = i) (ht : o = l) (hm : k = j),
      homMk (d.ofEq hs ht) = homMk u ≫ homMk (r.ofEq hm rfl) := by
  obtain ⟨rfl, rfl, t, et, eq⟩ := h
  obtain ⟨rfl, rfl, et'⟩ := alignEdge t (Edge.id c)
    (et.trans (yonedaEquiv_symm_id_edge _).symm)
  change t = _ at et'
  subst t
  rw [HomotopyCategory.homMk_id, Category.comp_id] at eq
  have eq' := congrArg ((mapHomotopyCategory F).map) eq
  rw [Functor.map_comp, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at eq'
  obtain ⟨rfl, rfl, eu⟩ := alignEdge (short.map F) u (by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hu])
  obtain ⟨rfl, rfl, er⟩ := alignEdge (right.map F) r (by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hr])
  obtain ⟨rfl, rfl, ed⟩ := alignEdge (long.map F) d (by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hd])
  subst u r d
  exact ⟨rfl, rfl, rfl, eq'.symm⟩

end

variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj ambientMarkedEvaluation.diagram)

private def VerticalClass (f g d : Δ[1] ⟶ Z) (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) : Prop :=
  let v := straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s)
  ∃ (hf : f ≫ p = stdSimplex.σ 0 ≫ s)
    (hg : straighteningEdgeLabel p ambientLabel g = v)
    (hd : straighteningEdgeLabel p ambientLabel d = v),
    let u := transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f s hf
    let j := mixedEdge p m g hg
    let l := mixedEdge p m d hd
    ∃ hs ht hm, homMk (l.ofEq hs ht) = homMk u ≫ homMk (j.ofEq hm rfl)

-- Comparing the collapsed triangle requires reducing its three boundary maps.
set_option maxHeartbeats 400000 in
private theorem verticalClassOfTriangle (t : Δ[2] ⟶ Z)
    (b : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) (h : t ≫ p = stdSimplex.σ 0 ≫ b) :
    VerticalClass p m (stdSimplex.δ 2 ≫ t) (stdSimplex.δ 0 ≫ t)
      (stdSimplex.δ 1 ≫ t) (stdSimplex.δ 1 ≫ b) := by
  let f := stdSimplex.δ 2 ≫ t
  let g := stdSimplex.δ 0 ≫ t
  let s := stdSimplex.δ 1 ≫ b
  have hf : f ≫ p = stdSimplex.σ 0 ≫ s := by
    unfold f
    rw [Category.assoc, h, ← Category.assoc,
      stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have vf := collapsedLabel p ambientLabel f s hf 1
  have vg : straighteningEdgeLabel p ambientLabel g =
      straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s) := by
    have hg : g ≫ p = b := by
      unfold g
      rw [Category.assoc, h, ← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
    unfold straighteningEdgeLabel straighteningLabel
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hg, ← SSet.yonedaEquiv_comp, Category.comp_id]
  obtain ⟨a, base, z, ax, az, ay, hv, hx, hy, law⟩ := triangleBoundary p m t
  let D := coherentRealizationStdSimplexIso.inv.app ⦋1⦌ ≫
    coherentRealization.map b ≫ ambientLabel ≫ SimplicialPresheaf.Correspondence.inclusion rightDiagram
  have ha : cosimplicialThickening.map (inl' ⦋2⦌ ⦋0⦌) ≫
      coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a =
      cosimplicialThickening.map (SimplexCategory.σ 0) ≫ D := by
    refine (coherentRealizationStdSimplexIso.inv.naturality_assoc (inl' ⦋2⦌ ⦋0⦌) a).trans ?_
    erw [base, h, Functor.map_comp coherentRealization, Category.assoc (coherentRealization.map _)]
    exact (coherentRealizationStdSimplexIso.inv.naturality_assoc (SimplexCategory.σ 0) _).symm
  obtain ⟨c, hc⟩ := collapsedTop _ D ha ax az
    ((homMap (coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a) az ay).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
        (⊤ : SquareOrdinal.{u + 1}) le_top)))
  rw [hc] at law
  refine ⟨hf, vg, hv.trans vf, castBoundary law (eqToHom (congrArg rightDiagram.value vf))
    _ _ _ ?_ ?_ ?_⟩
  · rw [transposedFiberEdge_eq]
    simp only [mixedEdge, Edge.mk_edge, Equiv.symm_apply_apply, eqToHom_refl, Category.comp_id]
  · simp only [mixedEdge, Edge.map_edge, Edge.mk_edge, ← SSet.yonedaEquiv_symm_comp,
      Equiv.symm_apply_apply, eqToHom_refl, Category.comp_id]
    rw [collapsedRight _ s hf hx hy (vg.trans vf.symm), Category.assoc, eqToHom_trans]
    erw [Equiv.symm_apply_apply]
  · simp only [mixedEdge, Edge.mk_edge, Equiv.symm_apply_apply, Category.assoc, eqToHom_trans]
    erw [Equiv.symm_apply_apply]

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open DisjointCoproductPullback

-- The vertical class comparison reduces the pasted simplex and both casts.
set_option maxHeartbeats 400000 in
/-- The upper path of CellPaste starts on the time axis. In time-first
coordinates this is face 2 of lowerTriangle. The transpose used for that
face also reads the comparison triangle of the chosen column. -/
private theorem cellVertical
    {M' M Z : SSet.{u + 1}}
    (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P f i,
      mapHomotopyCategory (correspondenceFiberMap P f i) ⊣ mapHomotopyCategory G)
    (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 1})
    (χ : Base ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection)
    (s : M' ⟶ Z) (t : M ⟶ Z) (J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber f 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (hL : LiftedComponent P f hf hf' hr hr' a q e s t J y L) :
    let x := (a 1).1.app (op ⦋0⦌) y
    let z := r.app (op ⦋0⦌) y
    let i := inc (P ≫ f) 0 ≫ s
    let k := inc f 0 ≫ t
    let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
    ∃ (u : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z))
      (j : Edge (i.app (op ⦋0⦌) ((a 0).1.app (op ⦋0⦌) z)) (k.app (op ⦋0⦌) z)),
      homMk u = w.app (HomotopyCategory.mk y) ∧
      SSet.yonedaEquiv.symm j.edge = intervalEdge z ≫ J 0 ∧
      IsCartesianEdge q (SSet.yonedaEquiv.symm j.edge) ∧
      MixedBoundary (q ≫ χ) m (lowerTriangle ≫ L) ∧
      VerticalClass (q ≫ χ) m (SSet.yonedaEquiv.symm (u.map i).edge)
        (SSet.yonedaEquiv.symm j.edge) (stdSimplex.δ 2 ≫ lowerTriangle ≫ L)
        (stdSimplex.δ 1 ≫ column e 0 ≫ χ) := by
  intro x z i k w
  obtain ⟨u, j, l, T, _, ej, _, hu, hT, cj, _, _, _, hl, _⟩ := hL
  refine ⟨u, j, hu, ej, cj, triangleBoundary _ m _, ?_⟩
  have h := verticalClassOfTriangle (q ≫ χ) m (SSet.yonedaEquiv.symm T.simplex)
    (column e 0 ≫ χ) (by rw [← Category.assoc, hT, Category.assoc])
  rw [T.δ_two_yonedaEquiv_symm, T.δ_zero_yonedaEquiv_symm, T.δ_one_yonedaEquiv_symm] at h
  rw [← Category.assoc, lowerTriangle_two]
  change VerticalClass _ _ _ _ (upperSide ≫ L) _
  rw [hl]
  exact h

/-- Substitute the computed long edge in the upper face of CellPaste.
After passage to classifier coordinates, the two factors are the image
of the fiber component and the column comparison. The last factor and
the diagonal with its given inverse face comparison are unchanged. -/
private theorem VerticalClass.upperFace {f g d : Δ[1] ⟶ Z}
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}} (h : VerticalClass p m f g d s) :
  let v := straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s)
  ∃ (hf : f ≫ p = stdSimplex.σ 0 ≫ s)
    (hg : straighteningEdgeLabel p ambientLabel g = v)
    (hd : straighteningEdgeLabel p ambientLabel d = v),
    let u := transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f s hf
    let j := mixedEdge p m g hg
    let l := mixedEdge p m d hd
    ∃ hs ht hm, ∀ {N : SSet.{u}}
      (F : HomotopyCategory (rightDiagram.value v) ⥤ HomotopyCategory N)
      {a b : HomotopyCategory N} (last : F.obj (HomotopyCategory.mk _) ⟶ a)
      (diagonal : F.obj (HomotopyCategory.mk _) ⟶ b) (upper : a ≅ b),
      F.map (homMk (l.ofEq hs ht)) ≫ last = diagonal ≫ upper.inv ↔
        (F.map (homMk u) ≫ F.map (homMk (j.ofEq hm rfl))) ≫ last =
          diagonal ≫ upper.inv := by
  obtain ⟨hf, hg, hd, hs, ht, hm, eq⟩ := h
  refine ⟨hf, hg, hd, hs, ht, hm, ?_⟩
  intro N F a b last diagonal upper
  rw [eq, Functor.map_comp]

end
end HigherToposTheory.ShiftSection
