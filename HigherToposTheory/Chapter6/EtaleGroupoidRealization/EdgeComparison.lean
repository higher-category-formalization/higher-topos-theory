module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeNaturality
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VertexUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ReverseFaces
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
import all HigherToposTheory.Chapter1.CatColimitUniverseLift

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Assemble the natural isomorphism of a Cartesian
cylinder over one fixed classifier edge from `EdgeNaturality.NaturalEdges` on the
actual cylinder whiskered by each edge in the parameter space, taking endpoint
functors specified by their object formulas `transposedVertex` and arrow formulas
`transposedFiberEdge`, and supply the four corner comparisons `ci`, `cg`, `cr`, `ck`
for `CornerMate` (following Keima Akasaka, Hub #4060 comment 8021263839).
-/

open CategoryTheory Limits MonoidalCategory BraidedCategory CartesianMonoidalCategory
  EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms ToposSquareCoherence
noncomputable section

/-! ### 1. Point labels, edge casts, and endpoint functors via `transposedVertex` / `transposedFiberEdge` -/

private theorem pointLabel_eq_coherentNerveVertexEquiv
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) :
    pointLabel s =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv s) := by
  unfold pointLabel straighteningLabel
  rw [← SSet.yonedaEquiv_comp, Category.comp_id, coherentNerveVertexEquiv_apply]

private theorem edgeEndpointPoint_eq_edgePoint
    (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) (i : Fin 2) :
    edgeEndpointPoint e i = edgePoint e i := by
  fin_cases i
  · change edgeEndpointPoint e 0 = edgePoint e 0
    rw [edgeEndpointPoint_zero, stdSimplex.δ_one_eq_const]
  · change edgeEndpointPoint e 1 = edgePoint e 1
    rw [edgeEndpointPoint_one, stdSimplex.δ_zero_eq_const]

private theorem op_ambientOppositeEdgeSource_eq_pointLabel
    (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) :
    op (ambientOppositeEdgeSource e) = pointLabel (edgePoint e 0) := by
  change op ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (edgeEndpointPoint e 0))).unop) = _
  rw [edgeEndpointPoint_eq_edgePoint, ← pointLabel_eq_coherentNerveVertexEquiv]
  rfl

private theorem op_ambientOppositeEdgeTarget_eq_pointLabel
    (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u}) :
    op (ambientOppositeEdgeTarget e) = pointLabel (edgePoint e 1) := by
  change op ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv (edgeEndpointPoint e 1))).unop) = _
  rw [edgeEndpointPoint_eq_edgePoint, ← pointLabel_eq_coherentNerveVertexEquiv]
  rfl

private theorem δ_one_yonedaEquiv_symm_edge {A : SSet.{v}} {x y : A _⦋0⦌} (a : A.Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm a.edge = SSet.const x := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq, SSet.yonedaEquiv_symm_zero]

private theorem δ_zero_yonedaEquiv_symm_edge {A : SSet.{v}} {x y : A _⦋0⦌} (a : A.Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm a.edge = SSet.const y := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq, SSet.yonedaEquiv_symm_zero]

private theorem edge_src_eq_of_edge_eq {K : SSet.{v}} {a₁ b₁ a₂ b₂ : K _⦋0⦌}
    (e₁ : K.Edge a₁ b₁) (e₂ : K.Edge a₂ b₂) (he : e₁.edge = e₂.edge) : a₁ = a₂ :=
  e₁.src_eq.symm.trans ((congrArg (K.δ 1) he).trans e₂.src_eq)

private theorem edge_tgt_eq_of_edge_eq {K : SSet.{v}} {a₁ b₁ a₂ b₂ : K _⦋0⦌}
    (e₁ : K.Edge a₁ b₁) (e₂ : K.Edge a₂ b₂) (he : e₁.edge = e₂.edge) : b₁ = b₂ :=
  e₁.tgt_eq.symm.trans ((congrArg (K.δ 0) he).trans e₂.tgt_eq)

private theorem eqToHom_comp_conj {C : Type*} [Category* C] {a b c d e g : C}
    (p₁ : a = b) (p₂ : b = c) (f : c ⟶ d) (q₁ : d = e) (q₂ : e = g)
    (p : a = c) (q : d = g) :
    eqToHom p₁ ≫ (eqToHom p₂ ≫ f ≫ eqToHom q₁) ≫ eqToHom q₂ =
      eqToHom p ≫ f ≫ eqToHom q := by
  subst p₁ p₂ q₁ q₂
  have : p = rfl := Subsingleton.elim _ _
  have : q = rfl := Subsingleton.elim _ _
  subst_vars
  simp

private theorem eqToHom_homMk_eqToHom_congr {K : SSet.{v}}
    {X Y : HomotopyCategory K} {s t : K _⦋0⦌} (e : K.Edge s t)
    (p₁ p₂ : X = HomotopyCategory.mk s) (q₁ q₂ : HomotopyCategory.mk t = Y) :
    eqToHom p₁ ≫ homMk e ≫ eqToHom q₁ = eqToHom p₂ ≫ homMk e ≫ eqToHom q₂ := by
  cases Subsingleton.elim p₁ p₂
  cases Subsingleton.elim q₁ q₂
  rfl

private theorem mapHomotopyCategory_eqToHom_symm_obj {A B : SSet.{v}} (h : A = B) (u : A _⦋0⦌) :
    (mapHomotopyCategory (eqToHom h.symm)).obj
      ((mapHomotopyCategory (eqToHom h)).obj (HomotopyCategory.mk u)) =
    HomotopyCategory.mk u := by
  subst h
  simp only [eqToHom_refl]
  rfl

private theorem not_nonempty_iso_mapHomotopyCategory_eqToHom {A B : SSet.{v}} (h : A = B)
    {u₀ u₁ : A _⦋0⦌}
    (hno : ¬ Nonempty (HomotopyCategory.mk u₀ ≅ HomotopyCategory.mk u₁)) :
    ¬ Nonempty
      ((mapHomotopyCategory (eqToHom h)).obj (HomotopyCategory.mk u₀) ≅
        (mapHomotopyCategory (eqToHom h)).obj (HomotopyCategory.mk u₁)) := by
  subst h
  rw [eqToHom_refl]
  exact hno

private theorem isIso_natIso_hom_app {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : F ≅ G) (X : C) : IsIso (α.hom.app X) :=
  NatIso.isIso_app_of_isIso α.hom X

private theorem conj_homMk_square_of_edge_eq {K : SSet.{v}}
    {s t u w : K _⦋0⦌} {f' : K.Edge s t} {g' : K.Edge t u} {h' : K.Edge s w} {j' : K.Edge w u}
    (hSq : homMk f' ≫ homMk g' = homMk h' ≫ homMk j')
    {sf tf sg tg sh th sj tj : K _⦋0⦌}
    (f : K.Edge sf tf) (g : K.Edge sg tg) (h : K.Edge sh th) (j : K.Edge sj tj)
    (hf : f'.edge = f.edge) (hg : g'.edge = g.edge) (hh : h'.edge = h.edge) (hj : j'.edge = j.edge)
    {X₁ X₂ Y₁ Y₂ : HomotopyCategory K}
    (eh₁ : X₁ = HomotopyCategory.mk sh) (eh₂ : HomotopyCategory.mk th = X₂)
    (ej₁ : X₂ = HomotopyCategory.mk sj) (ej₂ : HomotopyCategory.mk tj = Y₂)
    (ef₁ : X₁ = HomotopyCategory.mk sf) (ef₂ : HomotopyCategory.mk tf = Y₁)
    (eg₁ : Y₁ = HomotopyCategory.mk sg) (eg₂ : HomotopyCategory.mk tg = Y₂) :
    (eqToHom eh₁ ≫ homMk h ≫ eqToHom eh₂) ≫ (eqToHom ej₁ ≫ homMk j ≫ eqToHom ej₂) =
      (eqToHom ef₁ ≫ homMk f ≫ eqToHom ef₂) ≫ (eqToHom eg₁ ≫ homMk g ≫ eqToHom eg₂) := by
  have hsf := edge_src_eq_of_edge_eq f f' hf.symm
  have htf := edge_tgt_eq_of_edge_eq f f' hf.symm
  subst hsf htf
  obtain rfl := Edge.ext hf.symm
  have hsg := edge_src_eq_of_edge_eq g g' hg.symm
  have htg := edge_tgt_eq_of_edge_eq g g' hg.symm
  subst hsg htg
  obtain rfl := Edge.ext hg.symm
  have hsh := edge_src_eq_of_edge_eq h h' hh.symm
  have hth := edge_tgt_eq_of_edge_eq h h' hh.symm
  subst hsh hth
  obtain rfl := Edge.ext hh.symm
  have hsj := edge_src_eq_of_edge_eq j j' hj.symm
  have htj := edge_tgt_eq_of_edge_eq j j' hj.symm
  subst hsj htj
  obtain rfl := Edge.ext hj.symm
  have h₁ : eh₁ = ef₁ := Subsingleton.elim _ _
  have h₂ : ej₂ = eg₂ := Subsingleton.elim _ _
  rw [h₁, h₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (homMk h), ← hSq, Category.assoc]

private theorem mapHomotopyCategory_obj_mk {A B : SSet.{v}} (G : A ⟶ B) (x : A _⦋0⦌) :
    (mapHomotopyCategory G).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (G.app (op ⦋0⦌) x) :=
  rfl

private def hoMkNatTrans {K : SSet.{v}} {D : Type*} [Category* D]
    {F G : HomotopyCategory K ⥤ D}
    (φ : ∀ x : K _⦋0⦌, F.obj (HomotopyCategory.mk x) ⟶ G.obj (HomotopyCategory.mk x))
    (hφ : ∀ {x y : K _⦋0⦌} (a : K.Edge x y),
      F.map (homMk a) ≫ φ y = φ x ≫ G.map (homMk a)) :
    F ⟶ G :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (V := (SSet.truncation 2).obj K) (F := F) (G := G) φ
    (fun {_ _} e ↦ hφ (Edge.ofTruncated e))

private theorem hoMkNatTrans_app {K : SSet.{v}} {D : Type*} [Category* D]
    {F G : HomotopyCategory K ⥤ D}
    (φ : ∀ x : K _⦋0⦌, F.obj (HomotopyCategory.mk x) ⟶ G.obj (HomotopyCategory.mk x))
    (hφ : ∀ {x y : K _⦋0⦌} (a : K.Edge x y),
      F.map (homMk a) ≫ φ y = φ x ≫ G.map (homMk a))
    (x : K _⦋0⦌) :
    (hoMkNatTrans φ hφ).app (HomotopyCategory.mk x) = φ x :=
  rfl

private theorem mapHomotopyCategory_map_eqToHom_homMk_eqToHom
    {A B : SSet.{v}} (R : A ⟶ B) {X Y : HomotopyCategory A}
    {x y : A _⦋0⦌} (b : A.Edge x y)
    (p₁ : X = HomotopyCategory.mk x) (p₂ : HomotopyCategory.mk y = Y) :
    (mapHomotopyCategory R).map (eqToHom p₁ ≫ homMk b ≫ eqToHom p₂) =
      eqToHom ((congrArg (mapHomotopyCategory R).obj p₁).trans
          (mapHomotopyCategory_obj_mk R x)) ≫
        homMk (b.map R) ≫
        eqToHom ((mapHomotopyCategory_obj_mk R y).symm.trans
          (congrArg (mapHomotopyCategory R).obj p₂)) := by
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    mapHomotopyCategory_map_homMk]
  rfl

section FiberFunctor
variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
  (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
    ambientMarkedEvaluation.diagram)

private theorem transposedVertex_cast_eq {s₁ s₂ : Δ[0] ⟶ Z} (hs : s₁ = s₂)
    {V : SSet.{u + 1}}
    {e₁ : rightDiagram.value (straighteningLabel p ambientLabel (SSet.yonedaEquiv s₁)) = V}
    {e₂ : rightDiagram.value (straighteningLabel p ambientLabel (SSet.yonedaEquiv s₂)) = V} :
    SSet.yonedaEquiv
      (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s₁ ≫ eqToHom e₁) =
    SSet.yonedaEquiv
      (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s₂ ≫ eqToHom e₂) := by
  subst hs
  rfl

private theorem transposedEdge_cast_eq {d₁ d₂ : Δ[1] ⟶ Z} (hd : d₁ = d₂)
    {V : SSet.{u + 1}}
    {e₁ : rightDiagram.value
      (straighteningLabel p ambientLabel (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ d₁))) = V}
    {e₂ : rightDiagram.value
      (straighteningLabel p ambientLabel (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ d₂))) = V} :
    transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m d₁ ≫ eqToHom e₁ =
    transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m d₂ ≫ eqToHom e₂ := by
  subst hd
  rfl

private theorem const_comp_over_point {A : SSet.{u + 1}} {j : A ⟶ Z}
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}}
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s) (x : A _⦋0⦌) :
    (SSet.const x ≫ j) ≫ p = s := by
  rw [Category.assoc, hj, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (SSet.const x ≫ stdSimplex.isTerminalObj₀.from A) (𝟙 _),
    Category.id_comp]

private theorem edge_comp_over_point {A : SSet.{u + 1}} {j : A ⟶ Z}
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}}
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s) (g : Δ[1] ⟶ A) :
    (g ≫ j) ≫ p = stdSimplex.σ 0 ≫ s := by
  rw [Category.assoc, hj, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ stdSimplex.isTerminalObj₀.from A) (stdSimplex.σ 0)]

private theorem fiberVertexLabel {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w) (x : A _⦋0⦌) :
    straighteningLabel p ambientLabel (SSet.yonedaEquiv (SSet.const x ≫ j)) = w := by
  refine Eq.trans ?_ hw
  unfold pointLabel straighteningLabel
  rw [← SSet.yonedaEquiv_comp, const_comp_over_point p hj x,
    ← SSet.yonedaEquiv_comp, Category.comp_id]

private def fiberReadVertex {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w) (x : A _⦋0⦌) :
    (rightDiagram.value w) _⦋0⦌ :=
  SSet.yonedaEquiv
    (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m (SSet.const x ≫ j) ≫
      eqToHom (congrArg rightDiagram.value (fiberVertexLabel p j s hj hw x)))

private def fiberReadEdge {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w)
    {x y : A _⦋0⦌} (a : A.Edge x y) :=
  (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m
    (SSet.yonedaEquiv.symm a.edge ≫ j) s
    (edge_comp_over_point p hj (SSet.yonedaEquiv.symm a.edge))).map
    (eqToHom (congrArg rightDiagram.value hw))

private theorem fiberReadEdge_yoneda {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w)
    {x y : A _⦋0⦌} (a : A.Edge x y) :
    SSet.yonedaEquiv.symm (fiberReadEdge p m j s hj hw a).edge =
      transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m
          (SSet.yonedaEquiv.symm a.edge ≫ j) ≫
        eqToHom (congrArg rightDiagram.value
          ((collapsedLabel p ambientLabel (SSet.yonedaEquiv.symm a.edge ≫ j) s
            (edge_comp_over_point p hj (SSet.yonedaEquiv.symm a.edge)) 1).trans hw)) := by
  rw [fiberReadEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, transposedFiberEdge_eq,
    Category.assoc, eqToHom_trans]

private theorem fiberReadEdge_src {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w)
    {x y : A _⦋0⦌} (a : A.Edge x y) :
    ((eqToHom (congrArg rightDiagram.value hw)).app (op ⦋0⦌)
      (SSet.yonedaEquiv
        (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m
          (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm a.edge ≫ j) ≫
          eqToHom (congrArg rightDiagram.value
            (collapsedLabel p ambientLabel (SSet.yonedaEquiv.symm a.edge ≫ j) s
              (edge_comp_over_point p hj (SSet.yonedaEquiv.symm a.edge)) 1))))) =
      fiberReadVertex p m j s hj hw x := by
  rw [fiberReadVertex, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans]
  exact transposedVertex_cast_eq p m (by rw [← Category.assoc, δ_one_yonedaEquiv_symm_edge])

private theorem fiberReadEdge_tgt {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w)
    {x y : A _⦋0⦌} (a : A.Edge x y) :
    ((eqToHom (congrArg rightDiagram.value hw)).app (op ⦋0⦌)
      (SSet.yonedaEquiv
        (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m
          (stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm a.edge ≫ j) ≫
          eqToHom (congrArg rightDiagram.value
            (collapsedLabel p ambientLabel (SSet.yonedaEquiv.symm a.edge ≫ j) s
              (edge_comp_over_point p hj (SSet.yonedaEquiv.symm a.edge)) 0))))) =
      fiberReadVertex p m j s hj hw y := by
  rw [fiberReadVertex, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans]
  exact transposedVertex_cast_eq p m (by rw [← Category.assoc, δ_zero_yonedaEquiv_symm_edge])

/-- Input specification for an endpoint functor `Φ` on a fiber `j : A ⟶ Z` over `s`:
objects are read by `transposedVertex` and generating arrows by `transposedFiberEdge`
(as in `FiberAction`, without proving functoriality here). -/
private structure ReadsFiberFunctor {A : SSet.{u + 1}} (j : A ⟶ Z)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
    {w : ambientOppositeQuasicategories.{u}} (hw : pointLabel s = w)
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (rightDiagram.value w)) : Prop where
  obj_eq : ∀ x : A _⦋0⦌,
    Φ.obj (HomotopyCategory.mk x) = HomotopyCategory.mk (fiberReadVertex p m j s hj hw x)
  map_homMk : ∀ {x y : A _⦋0⦌} (a : A.Edge x y),
    Φ.map (homMk a) =
      eqToHom ((obj_eq x).trans
        (congrArg HomotopyCategory.mk (fiberReadEdge_src p m j s hj hw a).symm)) ≫
      homMk (fiberReadEdge p m j s hj hw a) ≫
      eqToHom ((congrArg HomotopyCategory.mk (fiberReadEdge_tgt p m j s hj hw a)).trans
        (obj_eq y).symm)

private theorem ReadsFiberFunctor.congrPoint {A : SSet.{u + 1}} {j : A ⟶ Z}
    {s s' : Δ[0] ⟶ ambientOppositeCatInfinity.{u}} (hs : s = s')
    {hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s}
    {w : ambientOppositeQuasicategories.{u}} {hw : pointLabel s = w}
    {Φ : HomotopyCategory A ⥤ HomotopyCategory (rightDiagram.value w)}
    (hΦ : ReadsFiberFunctor p m j s hj hw Φ) :
    ReadsFiberFunctor p m j s' (hs ▸ hj) ((congrArg pointLabel hs.symm).trans hw) Φ := by
  subst hs
  exact hΦ

-- The target change transports the functor and its two endpoint labels.
set_option maxHeartbeats 400000 in
private theorem ReadsFiberFunctor.castTarget {A : SSet.{u + 1}} {j : A ⟶ Z}
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u}}
    {hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s}
    {w w' : ambientOppositeQuasicategories.{u}} {hw : pointLabel s = w} (hw' : w = w')
    {Φ : HomotopyCategory A ⥤ HomotopyCategory (rightDiagram.value w)}
    (hΦ : ReadsFiberFunctor p m j s hj hw Φ) :
    ReadsFiberFunctor p m j s hj (hw.trans hw')
      (Φ ⋙ mapHomotopyCategory (eqToHom (congrArg rightDiagram.value hw'))) := by
  let c := eqToHom (congrArg rightDiagram.value hw')
  refine ⟨fun x ↦ ?_, fun a ↦ ?_⟩
  · change (mapHomotopyCategory c).obj (Φ.obj (HomotopyCategory.mk x)) = _
    rw [hΦ.obj_eq x]
    change HomotopyCategory.mk (c.app (op ⦋0⦌) (fiberReadVertex p m j s hj hw x)) = _
    apply congrArg HomotopyCategory.mk
    rw [fiberReadVertex, fiberReadVertex, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans]
  · change (mapHomotopyCategory c).map (Φ.map (homMk a)) = _
    rw [hΦ.map_homMk a, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
      mapHomotopyCategory_map_homMk]
    have hEdge : ((fiberReadEdge p m j s hj hw a).map c).edge =
        (fiberReadEdge p m j s hj (hw.trans hw') a).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, fiberReadEdge_yoneda,
        fiberReadEdge_yoneda, Category.assoc, eqToHom_trans]
    rw [ToposSquareCoherence.homMk_eq_of_edge_eq _ _
      (edge_src_eq_of_edge_eq _ _ hEdge) (edge_tgt_eq_of_edge_eq _ _ hEdge) hEdge]
    exact eqToHom_comp_conj _ _ _ _ _ _ _

end FiberFunctor

private theorem edge_map_eq_of_yoneda_eq {A B : SSet.{v}}
    {x₁ y₁ x₂ y₂ : A _⦋0⦌} (e₁ : A.Edge x₁ y₁) (e₂ : A.Edge x₂ y₂)
    (R₁ R₂ : A ⟶ B) (hR : R₁ = R₂)
    (he : SSet.yonedaEquiv.symm e₁.edge = SSet.yonedaEquiv.symm e₂.edge) :
    (e₁.map R₁).edge = (e₂.map R₂).edge := by
  subst hR
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, he,
    SSet.yonedaEquiv_symm_comp, ← Edge.map_edge]

private theorem rightFunctor_proof_irrel (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    {x y : ambientOppositeQuasicategories.{u}}
    (hx₁ hx₂ : op (ambientOppositeEdgeSource e) = x)
    (hy₁ hy₂ : op (ambientOppositeEdgeTarget e) = y) :
    rightFunctor e hx₁ hy₁ = rightFunctor e hx₂ hy₂ := by
  cases Subsingleton.elim hx₁ hx₂
  cases Subsingleton.elim hy₁ hy₂
  rfl

/-! ### 2. Natural isomorphism of a Cartesian cylinder over one fixed classifier edge -/

section SingleEdgeCylinder
variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
  (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
    ambientMarkedEvaluation.diagram)
  (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})

private def cylEdge {U : SSet.{u + 1}} (H : Δ[1] ⊗ U ⟶ Z) (u : U _⦋0⦌) : Δ[1] ⟶ Z :=
  lift (𝟙 Δ[1]) (SSet.const u) ≫ H

private theorem cylEdge_over {U : SSet.{u + 1}} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e) (u : U _⦋0⦌) :
    cylEdge H u ≫ p = e := by
  rw [cylEdge, Category.assoc, hH, lift_fst_assoc, Category.id_comp]

private theorem cylEdge_label {U : SSet.{u + 1}} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    {w₀ : ambientOppositeQuasicategories.{u}} (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (u : U _⦋0⦌) :
    straighteningEdgeLabel p ambientLabel (cylEdge H u) = w₀ := by
  refine Eq.trans ?_ hw₀
  unfold straighteningEdgeLabel pointLabel straighteningLabel
  rw [← SSet.yonedaEquiv_comp, Category.assoc, cylEdge_over p e hH u,
    ← SSet.yonedaEquiv_comp, Category.comp_id, edgePoint, stdSimplex.δ_one_eq_const]

private theorem cylEdge_src_eq {U V : SSet.{u + 1}} {H : Δ[1] ⊗ U ⟶ Z}
    {F : U ⟶ V} {j₀ : V ⟶ Z} (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀) (u : U _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ cylEdge H u = SSet.const (F.app (op ⦋0⦌) u) ≫ j₀ := by
  have hd : stdSimplex.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (SSet.const u) =
      SSet.const u ≫ leftCylinderEndpoint 0 U := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, stdSimplex.δ_one_eq_const,
        Category.assoc, leftCylinderEndpoint, lift_fst, SSet.comp_const]
    · rw [Category.assoc, lift_snd, SSet.comp_const,
        Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id]
  rw [cylEdge, ← Category.assoc, hd, Category.assoc, h₀, ← Category.assoc, SSet.const_comp]

private theorem whisker_cyl_over {U : SSet.{u + 1}} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e) (g : Δ[1] ⟶ U) :
    ((Δ[1] ◁ g) ≫ H) ≫ p = fst Δ[1] Δ[1] ≫ e := by
  rw [Category.assoc, hH, whiskerLeft_fst_assoc]

private theorem colSide_zero_whisker {U V : SSet.{u + 1}} {H : Δ[1] ⊗ U ⟶ Z}
    {F : U ⟶ V} {j₀ : V ⟶ Z} (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (g : Δ[1] ⟶ U) :
    colSide 0 ≫ (Δ[1] ◁ g) ≫ H = (g ≫ F) ≫ j₀ := by
  have hc : colSide 0 ≫ (Δ[1] ◁ g) = g ≫ leftCylinderEndpoint 0 U := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, colSide, lift_fst, Category.assoc,
        leftCylinderEndpoint, lift_fst, SSet.comp_const]
    · rw [Category.assoc, whiskerLeft_snd, colSide, lift_snd_assoc, Category.id_comp,
        Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id]
  rw [← Category.assoc, hc, Category.assoc, h₀, Category.assoc]

private theorem colSide_one_whisker {U : SSet.{u + 1}} {H : Δ[1] ⊗ U ⟶ Z}
    {j₁ : U ⟶ Z} (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    (g : Δ[1] ⟶ U) :
    colSide 1 ≫ (Δ[1] ◁ g) ≫ H = g ≫ j₁ := by
  have hc : colSide 1 ≫ (Δ[1] ◁ g) = g ≫ leftCylinderEndpoint 1 U := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, colSide, lift_fst, Category.assoc,
        leftCylinderEndpoint, lift_fst, SSet.comp_const]
    · rw [Category.assoc, whiskerLeft_snd, colSide, lift_snd_assoc, Category.id_comp,
        Category.assoc, leftCylinderEndpoint, lift_snd, Category.comp_id]
  rw [← Category.assoc, hc, Category.assoc, h₁]

private theorem rowSide_zero_whisker_edge {U : SSet.{u + 1}} (H : Δ[1] ⊗ U ⟶ Z)
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    rowSide 0 ≫ (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H = cylEdge H u₀ := by
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
      stdSimplex.σ 0 ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have hw : rowSide 0 ≫ (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) =
      lift (𝟙 Δ[1]) (SSet.const u₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, rowSide, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, rowSide, lift_snd_assoc, lift_snd,
        hc, Category.assoc, δ_one_yonedaEquiv_symm_edge, SSet.comp_const]
  rw [cylEdge, ← Category.assoc, hw]

private theorem rowSide_one_whisker_edge {U : SSet.{u + 1}} (H : Δ[1] ⊗ U ⟶ Z)
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    rowSide 1 ≫ (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H = cylEdge H u₁ := by
  have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
      stdSimplex.σ 0 ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hw : rowSide 1 ≫ (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) =
      lift (𝟙 Δ[1]) (SSet.const u₁) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, rowSide, lift_fst, lift_fst]
    · rw [Category.assoc, whiskerLeft_snd, rowSide, lift_snd_assoc, lift_snd,
        hc, Category.assoc, δ_zero_yonedaEquiv_symm_edge, SSet.comp_const]
  rw [cylEdge, ← Category.assoc, hw]

private def mixedEdgeSrc (d : Δ[1] ⟶ Z) {v : ambientOppositeQuasicategories.{u}}
    (hd : straighteningEdgeLabel p ambientLabel d = v) : (rightDiagram.value v) _⦋0⦌ :=
  SSet.yonedaEquiv (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m
    (stdSimplex.δ 1 ≫ d) ≫ eqToHom (congrArg rightDiagram.value hd))

private def mixedEdgeTgt (d : Δ[1] ⟶ Z) {v : ambientOppositeQuasicategories.{u}}
    (hd : straighteningEdgeLabel p ambientLabel d = v) : (rightDiagram.value v) _⦋0⦌ :=
  SSet.yonedaEquiv (rightDiagram.translateSimplex (straighteningEdgeMorphism p ambientLabel d)
    (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m (stdSimplex.δ 0 ≫ d)) ≫
      eqToHom (congrArg rightDiagram.value hd))

private def cylinderMixedEdge (d : Δ[1] ⟶ Z) {v : ambientOppositeQuasicategories.{u}}
    (hd : straighteningEdgeLabel p ambientLabel d = v) :
    (rightDiagram.value v).Edge (mixedEdgeSrc p m d hd) (mixedEdgeTgt p m d hd) :=
  mixedEdge p m d hd

private theorem cylinderMixedEdge_edge (d : Δ[1] ⟶ Z) {v : ambientOppositeQuasicategories.{u}}
    (hd : straighteningEdgeLabel p ambientLabel d = v) :
    (cylinderMixedEdge p m d hd).edge = (mixedEdge p m d hd).edge :=
  rfl

private theorem cylinderMixedEdge_congr_edge {d₁ d₂ : Δ[1] ⟶ Z} (hd : d₁ = d₂)
    {w₀ : ambientOppositeQuasicategories.{u}}
    (l₁ : straighteningEdgeLabel p ambientLabel d₁ = w₀)
    (l₂ : straighteningEdgeLabel p ambientLabel d₂ = w₀) :
    (cylinderMixedEdge p m d₁ l₁).edge = (cylinderMixedEdge p m d₂ l₂).edge := by
  subst hd
  rfl

private theorem readEdge_eq_cylinderMixedEdge_yoneda₀ {d₁ d₂ : Δ[1] ⟶ Z} (hd : d₁ = d₂)
    (h₁ : straighteningEdgeLabel p ambientLabel d₁ = pointLabel (edgePoint e 0))
    (h₂ : straighteningEdgeLabel p ambientLabel d₂ = pointLabel (edgePoint e 0)) :
    readEdge p m d₁ h₁ = SSet.yonedaEquiv.symm (cylinderMixedEdge p m d₂ h₂).edge := by
  subst hd
  cases Subsingleton.elim h₁ h₂
  exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm

-- Both mixed endpoints reduce through the same naturality square.
set_option maxHeartbeats 400000 in
/-- Use `EdgeNaturality.edgeNaturality` on `(Δ[1] ◁ SSet.yonedaEquiv.symm (Edge.id u).edge) ≫ H`
(after `subst hw₀ hw₁` to avoid extra `Edge.map` casts) to identify both endpoints of
`cylinderMixedEdge p m (cylEdge H u) _` in `rightDiagram.value w₀`. -/
private theorem mixedEdge_cylEdge_endpoints
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀}
    (hR_eq : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    (u : U _⦋0⦌) :
    mixedEdgeSrc p m (cylEdge H u) (cylEdge_label p e hH hw₀ u) =
      fiberReadVertex p m j₀ (edgePoint e 0) hj₀ hw₀ (F.app (op ⦋0⦌) u) ∧
    mixedEdgeTgt p m (cylEdge H u) (cylEdge_label p e hH hw₀ u) =
      R.app (op ⦋0⦌)
        (fiberReadVertex p m j₁ (edgePoint e 1) hj₁ hw₁ u) := by
  subst hw₀ hw₁
  refine ⟨by rw [mixedEdgeSrc, fiberReadVertex]; exact transposedVertex_cast_eq p m (cylEdge_src_eq h₀ u), ?_⟩
  let a : U.Edge u u := Edge.id u
  let L := (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H
  have hL : L ≫ p = fst Δ[1] Δ[1] ≫ e := whisker_cyl_over p e hH _
  obtain ⟨hx₀, hy₁, F_id, _, hF_id, _, _⟩ := edgeNaturality p m e L hL
  have hEdge : F_id.edge =
      (cylinderMixedEdge p m (cylEdge H u) (cylEdge_label p e hH rfl u)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [hF_id]
    exact readEdge_eq_cylinderMixedEdge_yoneda₀ p m e (rowSide_zero_whisker_edge H a) _ _
  have hTgt := edge_tgt_eq_of_edge_eq
    (cylinderMixedEdge p m (cylEdge H u) (cylEdge_label p e hH rfl u)) F_id hEdge.symm
  have hCol₁ : (columnEdge p m e L hL 1).edge =
      (fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a).edge := by
    apply SSet.yonedaEquiv.symm.injective
    unfold columnEdge
    rw [transposedFiberEdge_eq, fiberReadEdge_yoneda]
    exact transposedEdge_cast_eq p m (colSide_one_whisker h₁ (SSet.yonedaEquiv.symm a.edge))
  have hSrc₁ := edge_src_eq_of_edge_eq _ _ hCol₁
  have hR₀ : rightFunctor e hx₀ hy₁ = R :=
    (rightFunctor_proof_irrel e hx₀ _ hy₁ _).trans hR_eq.symm
  refine hTgt.trans ?_
  refine Eq.trans ?_
    (congrArg (R.app (op ⦋0⦌))
      (hSrc₁.trans (fiberReadEdge_src p m j₁ (edgePoint e 1) hj₁ rfl a)))
  rw [hR₀]

private theorem whisker_columnEdge_zero_eq
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    (columnEdge p m e ((Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H)
      (whisker_cyl_over p e hH _) 0).edge =
    (fiberReadEdge p m j₀ (edgePoint e 0) hj₀ rfl (a.map F)).edge := by
  let L := (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H
  let hL := whisker_cyl_over p e hH (SSet.yonedaEquiv.symm a.edge)
  have hMapF : SSet.yonedaEquiv.symm (a.map F).edge = SSet.yonedaEquiv.symm a.edge ≫ F := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  apply SSet.yonedaEquiv.symm.injective
  refine (transposedFiberEdge_eq p ambientLabel ambientMarkedEvaluation.diagram m
    (colSide 0 ≫ L) (edgePoint e 0) (columnBase p e L hL 0)).trans ?_
  refine Eq.trans ?_ (fiberReadEdge_yoneda p m j₀ (edgePoint e 0) hj₀ rfl (a.map F)).symm
  exact transposedEdge_cast_eq p m
    ((colSide_zero_whisker h₀ (SSet.yonedaEquiv.symm a.edge)).trans
      (congrArg (· ≫ j₀) hMapF.symm))

private theorem whisker_columnEdge_one_eq
    {U : SSet.{u + 1}} {j₁ : U ⟶ Z}
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    (columnEdge p m e ((Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H)
      (whisker_cyl_over p e hH _) 1).edge =
    (fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a).edge := by
  let L := (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H
  let hL := whisker_cyl_over p e hH (SSet.yonedaEquiv.symm a.edge)
  apply SSet.yonedaEquiv.symm.injective
  refine (transposedFiberEdge_eq p ambientLabel ambientMarkedEvaluation.diagram m
    (colSide 1 ≫ L) (edgePoint e 1) (columnBase p e L hL 1)).trans ?_
  refine Eq.trans ?_ (fiberReadEdge_yoneda p m j₁ (edgePoint e 1) hj₁ rfl a).symm
  exact transposedEdge_cast_eq p m (colSide_one_whisker h₁ (SSet.yonedaEquiv.symm a.edge))

-- Comparing the cartesian cylinder edges unfolds the two endpoint casts.
set_option maxHeartbeats 400000 in
private theorem cartesianCylinder_exists_comm_edges
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    (R : rightDiagram.value (pointLabel (edgePoint e 1)) ⟶
      rightDiagram.value (pointLabel (edgePoint e 0)))
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans rfl)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans rfl))
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    let K := rightDiagram.value (pointLabel (edgePoint e 0))
    ∃ (s t u w : K _⦋0⦌)
      (f' : K.Edge s t) (g' : K.Edge t u) (h' : K.Edge s w) (j' : K.Edge w u),
      (homMk f' ≫ homMk g' = homMk h' ≫ homMk j') ∧
      f'.edge = (cylinderMixedEdge p m (cylEdge H u₀) (cylEdge_label p e hH rfl u₀)).edge ∧
      g'.edge = ((fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a).map R).edge ∧
      h'.edge = (fiberReadEdge p m j₀ (edgePoint e 0) hj₀ rfl (a.map F)).edge ∧
      j'.edge = (cylinderMixedEdge p m (cylEdge H u₁) (cylEdge_label p e hH rfl u₁)).edge := by
  intro K
  let L := (Δ[1] ◁ SSet.yonedaEquiv.symm a.edge) ≫ H
  have hL : L ≫ p = fst Δ[1] Δ[1] ≫ e := whisker_cyl_over p e hH _
  obtain ⟨hx₀, hy₁, F_a, J_a, hF_a, hJ_a, hNat⟩ := edgeNaturality p m e L hL
  have hf_eq : F_a.edge =
      (cylinderMixedEdge p m (cylEdge H u₀) (cylEdge_label p e hH rfl u₀)).edge :=
    SSet.yonedaEquiv.symm.injective
      (hF_a.trans (readEdge_eq_cylinderMixedEdge_yoneda₀ p m e (rowSide_zero_whisker_edge H a) _ _))
  have hj_eq : J_a.edge =
      (cylinderMixedEdge p m (cylEdge H u₁) (cylEdge_label p e hH rfl u₁)).edge :=
    SSet.yonedaEquiv.symm.injective
      (hJ_a.trans (readEdge_eq_cylinderMixedEdge_yoneda₀ p m e (rowSide_one_whisker_edge H a) _ _))
  have hh_eq := whisker_columnEdge_zero_eq p m e hj₀ hH h₀ a
  have hCol₁_eq := whisker_columnEdge_one_eq p m e hj₁ hH h₁ a
  have hCol₁_yon : SSet.yonedaEquiv.symm (columnEdge p m e L hL 1).edge =
      SSet.yonedaEquiv.symm (fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a).edge :=
    congrArg SSet.yonedaEquiv.symm hCol₁_eq
  have hg_eq : ((columnEdge p m e L hL 1).map (rightFunctor e hx₀ hy₁)).edge =
      ((fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a).map R).edge :=
    edge_map_eq_of_yoneda_eq (columnEdge p m e L hL 1)
      (fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a) _ _
      ((rightFunctor_proof_irrel e hx₀ _ hy₁ _).trans hR.symm) hCol₁_yon
  exact ⟨_, _, _, _, F_a, (columnEdge p m e L hL 1).map (rightFunctor e hx₀ hy₁),
    columnEdge p m e L hL 0, J_a, hNat, hf_eq, hg_eq, hh_eq, hj_eq⟩

/-- Explicit component at `u : U _⦋0⦌` of the Cartesian-cylinder transformation for any
target transition morphism `R` equal to `rightFunctor e hx hy`, formed directly from
`cylinderMixedEdge` on `cylEdge H u` with explicit endpoint casts. -/
private def cartesianCylinderComponentR
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    (u : U _⦋0⦌) :
    (mapHomotopyCategory F ⋙ Φ₀).obj (HomotopyCategory.mk u) ⟶
      (Φ₁ ⋙ mapHomotopyCategory R).obj (HomotopyCategory.mk u) :=
  let endpts := mixedEdge_cylEdge_endpoints p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hR u
  eqToHom ((congrArg Φ₀.obj (mapHomotopyCategory_obj_mk F u)).trans
      ((hΦ₀.obj_eq (F.app (op ⦋0⦌) u)).trans (congrArg HomotopyCategory.mk endpts.1.symm))) ≫
    homMk (cylinderMixedEdge p m (cylEdge H u) (cylEdge_label p e hH hw₀ u)) ≫
    eqToHom ((congrArg HomotopyCategory.mk endpts.2).trans
      ((mapHomotopyCategory_obj_mk R (fiberReadVertex p m j₁ (edgePoint e 1) hj₁ hw₁ u)).symm.trans
        (congrArg (mapHomotopyCategory R).obj (hΦ₁.obj_eq u).symm)))

/-- Record a representative without choosing a particular proof of either endpoint equality. -/
private def RepresentedBy {K : SSet.{v}} {X Y : HomotopyCategory K} (f : X ⟶ Y)
    {s t : K _⦋0⦌} (a : K.Edge s t) : Prop :=
  ∃ (p : X = HomotopyCategory.mk s) (q : HomotopyCategory.mk t = Y),
    f = eqToHom p ≫ homMk a ≫ eqToHom q

private theorem representedBy_cast {K : SSet.{v}} {X Y : HomotopyCategory K}
    {s t : K _⦋0⦌} (a : K.Edge s t)
    (p : X = HomotopyCategory.mk s) (q : HomotopyCategory.mk t = Y) :
    RepresentedBy (eqToHom p ≫ homMk a ≫ eqToHom q) a :=
  ⟨p, q, rfl⟩

private theorem representedBy_square {K : SSet.{v}}
    {s t u w : K _⦋0⦌} {f' : K.Edge s t} {g' : K.Edge t u} {h' : K.Edge s w} {j' : K.Edge w u}
    (hSq : homMk f' ≫ homMk g' = homMk h' ≫ homMk j')
    {sf tf sg tg sh th sj tj : K _⦋0⦌}
    (f : K.Edge sf tf) (g : K.Edge sg tg) (h : K.Edge sh th) (j : K.Edge sj tj)
    (hf : f'.edge = f.edge) (hg : g'.edge = g.edge) (hh : h'.edge = h.edge) (hj : j'.edge = j.edge)
    {X₁ X₂ Y₁ Y₂ : HomotopyCategory K}
    {H : X₁ ⟶ X₂} {J : X₂ ⟶ Y₂} {F : X₁ ⟶ Y₁} {G : Y₁ ⟶ Y₂}
    (hH : RepresentedBy H h) (hJ : RepresentedBy J j)
    (hF : RepresentedBy F f) (hG : RepresentedBy G g) :
    H ≫ J = F ≫ G := by
  obtain ⟨ph, qh, rfl⟩ := hH
  obtain ⟨pj, qj, rfl⟩ := hJ
  obtain ⟨pf, qf, rfl⟩ := hF
  obtain ⟨pg, qg, rfl⟩ := hG
  exact conj_homMk_square_of_edge_eq hSq f g h j hf hg hh hj ph qh pj qj pf qf pg qg

private theorem cartesianCylinderComponentR_natural₀
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value (pointLabel (edgePoint e 0)))}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value (pointLabel (edgePoint e 1)))}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ rfl Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ rfl Φ₁)
    (R : rightDiagram.value (pointLabel (edgePoint e 1)) ⟶
      rightDiagram.value (pointLabel (edgePoint e 0)))
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans rfl)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans rfl))
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    (mapHomotopyCategory F ⋙ Φ₀).map (homMk a) ≫
        cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ rfl rfl hΦ₀ hΦ₁ R hR u₁ =
      cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ rfl rfl hΦ₀ hΦ₁ R hR u₀ ≫
        (Φ₁ ⋙ mapHomotopyCategory R).map (homMk a) := by
  obtain ⟨_, _, _, _, f', g', h', j', hNat, hf_eq, hg_eq, hh_eq, hj_eq⟩ :=
    cartesianCylinder_exists_comm_edges p m e hj₀ hj₁ hH h₀ h₁ R hR a
  refine representedBy_square hNat
    (cylinderMixedEdge p m (cylEdge H u₀) (cylEdge_label p e hH rfl u₀))
    ((fiberReadEdge p m j₁ (edgePoint e 1) hj₁ rfl a).map R)
    (fiberReadEdge p m j₀ (edgePoint e 0) hj₀ rfl (a.map F))
    (cylinderMixedEdge p m (cylEdge H u₁) (cylEdge_label p e hH rfl u₁))
    hf_eq hg_eq hh_eq hj_eq ?_ ?_ ?_ ?_
  · rw [Functor.comp_map, mapHomotopyCategory_map_homMk]
    exact ⟨_, _, hΦ₀.map_homMk (a.map F)⟩
  · unfold cartesianCylinderComponentR
    exact representedBy_cast _ _ _
  · unfold cartesianCylinderComponentR
    exact representedBy_cast _ _ _
  · rw [Functor.comp_map, hΦ₁.map_homMk, mapHomotopyCategory_map_eqToHom_homMk_eqToHom]
    exact representedBy_cast _ _ _

private theorem cartesianCylinderComponentR_natural
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    {u₀ u₁ : U _⦋0⦌} (a : U.Edge u₀ u₁) :
    (mapHomotopyCategory F ⋙ Φ₀).map (homMk a) ≫
        cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR u₁ =
      cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR u₀ ≫
        (Φ₁ ⋙ mapHomotopyCategory R).map (homMk a) := by
  cases hw₀
  cases hw₁
  exact cartesianCylinderComponentR_natural₀ p m e hj₀ hj₁ hH h₀ h₁ hΦ₀ hΦ₁ R hR a

private def cartesianCylinderNatTransR
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁)) :
    mapHomotopyCategory F ⋙ Φ₀ ⟶ Φ₁ ⋙ mapHomotopyCategory R :=
  hoMkNatTrans
    (cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR)
    (cartesianCylinderComponentR_natural p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR)

private theorem cartesianCylinderNatTransR_app
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    (u : U _⦋0⦌) :
    (cartesianCylinderNatTransR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR).app
        (HomotopyCategory.mk u) =
      cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR u :=
  rfl

private def cylinderRightFunctor
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁) :
    rightDiagram.value w₁ ⟶ rightDiagram.value w₀ :=
  rightFunctor e
    ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
    ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁)

private theorem cylinderRightFunctor_eq
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁) :
    cylinderRightFunctor e hw₀ hw₁ =
      rightFunctor e
        ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
        ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁) :=
  rfl

private theorem isIso_cylinderMixedEdge_of_transposedEdge
    (d : Δ[1] ⟶ Z) {w₀ : ambientOppositeQuasicategories.{u}}
    (hd : straighteningEdgeLabel p ambientLabel d = w₀)
    (hIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m d))))) :
    IsIso (homMk (cylinderMixedEdge p m d hd)) := by
  let raw := Edge.mk' (SSet.yonedaEquiv
    (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m d))
  let castMap := eqToHom (congrArg rightDiagram.value hd)
  have : IsIso (homMk raw) := hIso
  have : IsIso (homMk (raw.map castMap)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso (mapHomotopyCategory castMap) (homMk raw)
  have hEdge : (cylinderMixedEdge p m d hd).edge = (raw.map castMap).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [cylinderMixedEdge_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    simp only [mixedEdge, raw, castMap, Edge.mk_edge, Edge.mk'_edge, Equiv.symm_apply_apply]
  have hEq := ToposSquareCoherence.homMk_eq_of_edge_eq (cylinderMixedEdge p m d hd) (raw.map castMap)
    (edge_src_eq_of_edge_eq _ _ hEdge) (edge_tgt_eq_of_edge_eq _ _ hEdge) hEdge
  rw [hEq]
  infer_instance

private theorem isIso_cartesianCylinderNatTransR
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    (hIso : ∀ u : U _⦋0⦌, IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (cylEdge H u)))))) :
    IsIso (cartesianCylinderNatTransR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR) := by
  let α := cartesianCylinderNatTransR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR
  have hApp : ∀ X : HomotopyCategory U, IsIso (α.app X) := by
    intro X
    induction X using HomotopyCategory.rec with
    | mk u =>
      rw [cartesianCylinderNatTransR_app]
      unfold cartesianCylinderComponentR
      have : IsIso (homMk (cylinderMixedEdge p m (cylEdge H u) (cylEdge_label p e hH hw₀ u))) :=
        isIso_cylinderMixedEdge_of_transposedEdge p m (cylEdge H u) _ (hIso u)
      infer_instance
  exact NatIso.isIso_of_isIso_app α

/-- Assemble the `NatIso` of a Cartesian cylinder `H : Δ[1] ⊗ U ⟶ Z` over one fixed classifier
edge `e` for any target transition morphism `R` equal to `rightFunctor e hx hy`, from generator
naturality (`cartesianCylinderNatTransR`) and the pointwise `IsIso` mixed comparisons supplied
by `classifierTriangles`. -/
private def cartesianCylinderNatIsoR
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    (hIso : ∀ u : U _⦋0⦌, IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (cylEdge H u)))))) :
    mapHomotopyCategory F ⋙ Φ₀ ≅ Φ₁ ⋙ mapHomotopyCategory R :=
  @asIso _ _ _ _ (cartesianCylinderNatTransR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR)
    (isIso_cartesianCylinderNatTransR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR hIso)

private theorem cartesianCylinderNatIsoR_hom_app
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor e
      ((op_ambientOppositeEdgeSource_eq_pointLabel e).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel e).trans hw₁))
    (hIso : ∀ u : U _⦋0⦌, IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (cylEdge H u))))))
    (u : U _⦋0⦌) :
    (cartesianCylinderNatIsoR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR hIso).hom.app
        (HomotopyCategory.mk u) =
      cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR u :=
  rfl

private def cartesianCylinderNatIso
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (hIso : ∀ u : U _⦋0⦌, IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (cylEdge H u)))))) :
    mapHomotopyCategory F ⋙ Φ₀ ≅
      Φ₁ ⋙ mapHomotopyCategory (cylinderRightFunctor e hw₀ hw₁) :=
  cartesianCylinderNatIsoR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁
    (cylinderRightFunctor e hw₀ hw₁) (cylinderRightFunctor_eq e hw₀ hw₁) hIso

private theorem cartesianCylinderNatIso_hom_app
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ p = stdSimplex.isTerminalObj₀.from V ≫ edgePoint e 0)
    (hj₁ : j₁ ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1)
    {F : U ⟶ V} {H : Δ[1] ⊗ U ⟶ Z}
    (hH : H ≫ p = fst Δ[1] U ≫ e)
    (h₀ : leftCylinderEndpoint 0 U ≫ H = F ≫ j₀)
    (h₁ : leftCylinderEndpoint 1 U ≫ H = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint e 0) = w₀)
    (hw₁ : pointLabel (edgePoint e 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor p m j₀ (edgePoint e 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor p m j₁ (edgePoint e 1) hj₁ hw₁ Φ₁)
    (hIso : ∀ u : U _⦋0⦌, IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (cylEdge H u))))))
    (u : U _⦋0⦌) :
    (cartesianCylinderNatIso p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ hIso).hom.app
        (HomotopyCategory.mk u) =
      cartesianCylinderComponentR p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁
        (cylinderRightFunctor e hw₀ hw₁) (cylinderRightFunctor_eq e hw₀ hw₁) u :=
  rfl

end SingleEdgeCylinder

/-! ### 3. Right-time Cartesian cylinders (`U ⊗ Δ[1] ⟶ Z`) and `classifierTriangles` wrapper -/

section RightTimeCylinder
variable {Z S : SSet.{u + 1}} (q : Z ⟶ S) (χ : S ⟶ ambientOppositeCatInfinity.{u})

private theorem swap_cyl_over {U : SSet.{u + 1}} {b : Δ[1] ⟶ S} {C : U ⊗ Δ[1] ⟶ Z}
    (hC : C ≫ q = snd U Δ[1] ≫ b) :
    ((β_ Δ[1] U).hom ≫ C) ≫ (q ≫ χ) = fst Δ[1] U ≫ (b ≫ χ) := by
  rw [Category.assoc, ← Category.assoc C, hC, Category.assoc, braiding_hom_snd_assoc]

private theorem swap_cyl_face {U : SSet.{u + 1}} (C : U ⊗ Δ[1] ⟶ Z) (k : Fin 2) :
    leftCylinderEndpoint k U ≫ ((β_ Δ[1] U).hom ≫ C) = intervalFace U k ≫ C := by
  have h : leftCylinderEndpoint k U ≫ (β_ Δ[1] U).hom = intervalFace U k := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, leftCylinderEndpoint, lift_snd, intervalFace, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, leftCylinderEndpoint, lift_fst, intervalFace, lift_snd]
  rw [← Category.assoc, h]

private theorem swap_cyl_edge {U : SSet.{u + 1}} (C : U ⊗ Δ[1] ⟶ Z) (u : U _⦋0⦌) :
    cylEdge ((β_ Δ[1] U).hom ≫ C) u = intervalEdge u ≫ C := by
  have h : lift (𝟙 Δ[1]) (SSet.const u) ≫ (β_ Δ[1] U).hom = intervalEdge u := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, lift_snd, intervalEdge, lift_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, intervalEdge, lift_snd]
  rw [cylEdge, ← Category.assoc, h]

private theorem rightCylEdge_isIso
    (m : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d)))))
    {U : SSet.{u + 1}} (C : U ⊗ Δ[1] ⟶ Z)
    (hcart : ∀ u : U _⦋0⦌, IsCartesianEdge q (intervalEdge u ≫ C))
    (u : U _⦋0⦌) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m
        (cylEdge ((β_ Δ[1] U).hom ≫ C) u))))) := by
  rw [swap_cyl_edge]
  exact hi _ (hcart u)

/-- Right-time Cartesian cylinder `C : U ⊗ Δ[1] ⟶ Z` over `b : Δ[1] ⟶ S` for any target
transition morphism `R` equal to `rightFunctor (b ≫ χ) hx hy`, using the pointwise Cartesian
edge isomorphism detection `hi` from `classifierTriangles`. -/
private def rightCartesianCylinderNatIsoR
    (m : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d)))))
    (b : Δ[1] ⟶ S)
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from V ≫ edgePoint (b ≫ χ) 0)
    (hj₁ : j₁ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from U ≫ edgePoint (b ≫ χ) 1)
    {F : U ⟶ V} {C : U ⊗ Δ[1] ⟶ Z}
    (hC : C ≫ q = snd U Δ[1] ≫ b)
    (h₀ : intervalFace U 0 ≫ C = F ≫ j₀)
    (h₁ : intervalFace U 1 ≫ C = j₁)
    (hcart : ∀ u : U _⦋0⦌, IsCartesianEdge q (intervalEdge u ≫ C))
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint (b ≫ χ) 0) = w₀)
    (hw₁ : pointLabel (edgePoint (b ≫ χ) 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor (q ≫ χ) m j₀ (edgePoint (b ≫ χ) 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor (b ≫ χ)
      ((op_ambientOppositeEdgeSource_eq_pointLabel (b ≫ χ)).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel (b ≫ χ)).trans hw₁)) :
    mapHomotopyCategory F ⋙ Φ₀ ≅ Φ₁ ⋙ mapHomotopyCategory R :=
  cartesianCylinderNatIsoR (q ≫ χ) m (b ≫ χ) hj₀ hj₁
    (swap_cyl_over q χ hC)
    ((swap_cyl_face C 0).trans h₀)
    ((swap_cyl_face C 1).trans h₁)
    hw₀ hw₁ hΦ₀ hΦ₁ R hR
    (rightCylEdge_isIso q χ m hi C hcart)

private theorem rightCylEdge_label {U : SSet.{u + 1}} {b : Δ[1] ⟶ S} {C : U ⊗ Δ[1] ⟶ Z}
    (hC : C ≫ q = snd U Δ[1] ≫ b) {w₀ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint (b ≫ χ) 0) = w₀) (u : U _⦋0⦌) :
    straighteningEdgeLabel (q ≫ χ) ambientLabel (intervalEdge u ≫ C) = w₀ := by
  rw [← swap_cyl_edge]
  exact cylEdge_label (q ≫ χ) (b ≫ χ) (swap_cyl_over q χ hC) hw₀ u

private theorem rightCylEdge_endpointsR
    (m : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (b : Δ[1] ⟶ S)
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from V ≫ edgePoint (b ≫ χ) 0)
    (hj₁ : j₁ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from U ≫ edgePoint (b ≫ χ) 1)
    {F : U ⟶ V} {C : U ⊗ Δ[1] ⟶ Z}
    (hC : C ≫ q = snd U Δ[1] ≫ b)
    (h₀ : intervalFace U 0 ≫ C = F ≫ j₀)
    (h₁ : intervalFace U 1 ≫ C = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint (b ≫ χ) 0) = w₀)
    (hw₁ : pointLabel (edgePoint (b ≫ χ) 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor (q ≫ χ) m j₀ (edgePoint (b ≫ χ) 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor (b ≫ χ)
      ((op_ambientOppositeEdgeSource_eq_pointLabel (b ≫ χ)).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel (b ≫ χ)).trans hw₁))
    (u : U _⦋0⦌) :
    ((mapHomotopyCategory F ⋙ Φ₀).obj (HomotopyCategory.mk u) =
      HomotopyCategory.mk
        (mixedEdgeSrc (q ≫ χ) m (intervalEdge u ≫ C) (rightCylEdge_label q χ hC hw₀ u))) ∧
    (HomotopyCategory.mk
        (mixedEdgeTgt (q ≫ χ) m (intervalEdge u ≫ C) (rightCylEdge_label q χ hC hw₀ u)) =
      (Φ₁ ⋙ mapHomotopyCategory R).obj (HomotopyCategory.mk u)) := by
  let hH := swap_cyl_over q χ hC
  have endpts := mixedEdge_cylEdge_endpoints (q ≫ χ) m (b ≫ χ) hj₀ hj₁ hH
    ((swap_cyl_face C 0).trans h₀) ((swap_cyl_face C 1).trans h₁) hw₀ hw₁ hR u
  have hEdgeEq := cylinderMixedEdge_congr_edge (q ≫ χ) m (swap_cyl_edge C u)
    (cylEdge_label (q ≫ χ) (b ≫ χ) hH hw₀ u) (rightCylEdge_label q χ hC hw₀ u)
  have hSrc := edge_src_eq_of_edge_eq _ _ hEdgeEq
  have hTgt := edge_tgt_eq_of_edge_eq _ _ hEdgeEq
  exact ⟨(congrArg Φ₀.obj (mapHomotopyCategory_obj_mk F u)).trans
      ((hΦ₀.obj_eq (F.app (op ⦋0⦌) u)).trans
        (congrArg HomotopyCategory.mk (hSrc.symm.trans endpts.1).symm)),
    (congrArg HomotopyCategory.mk (hTgt.symm.trans endpts.2)).trans
      ((mapHomotopyCategory_obj_mk R
        (fiberReadVertex (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ u)).symm.trans
        (congrArg (mapHomotopyCategory R).obj (hΦ₁.obj_eq u).symm))⟩

private def rightCartesianCylinderComponentR
    (m : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (b : Δ[1] ⟶ S)
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from V ≫ edgePoint (b ≫ χ) 0)
    (hj₁ : j₁ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from U ≫ edgePoint (b ≫ χ) 1)
    {F : U ⟶ V} {C : U ⊗ Δ[1] ⟶ Z}
    (hC : C ≫ q = snd U Δ[1] ≫ b)
    (h₀ : intervalFace U 0 ≫ C = F ≫ j₀)
    (h₁ : intervalFace U 1 ≫ C = j₁)
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint (b ≫ χ) 0) = w₀)
    (hw₁ : pointLabel (edgePoint (b ≫ χ) 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor (q ≫ χ) m j₀ (edgePoint (b ≫ χ) 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor (b ≫ χ)
      ((op_ambientOppositeEdgeSource_eq_pointLabel (b ≫ χ)).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel (b ≫ χ)).trans hw₁))
    (u : U _⦋0⦌) :
    (mapHomotopyCategory F ⋙ Φ₀).obj (HomotopyCategory.mk u) ⟶
      (Φ₁ ⋙ mapHomotopyCategory R).obj (HomotopyCategory.mk u) :=
  let endpts := rightCylEdge_endpointsR q χ m b hj₀ hj₁ hC h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR u
  eqToHom endpts.1 ≫
    homMk (cylinderMixedEdge (q ≫ χ) m (intervalEdge u ≫ C) (rightCylEdge_label q χ hC hw₀ u)) ≫
    eqToHom endpts.2

-- The component formula compares both transports through the cylinder.
set_option maxHeartbeats 400000 in
private theorem rightCartesianCylinderNatIsoR_hom_app
    (m : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d)))))
    (b : Δ[1] ⟶ S)
    {U V : SSet.{u + 1}} {j₀ : V ⟶ Z} {j₁ : U ⟶ Z}
    (hj₀ : j₀ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from V ≫ edgePoint (b ≫ χ) 0)
    (hj₁ : j₁ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from U ≫ edgePoint (b ≫ χ) 1)
    {F : U ⟶ V} {C : U ⊗ Δ[1] ⟶ Z}
    (hC : C ≫ q = snd U Δ[1] ≫ b)
    (h₀ : intervalFace U 0 ≫ C = F ≫ j₀)
    (h₁ : intervalFace U 1 ≫ C = j₁)
    (hcart : ∀ u : U _⦋0⦌, IsCartesianEdge q (intervalEdge u ≫ C))
    {w₀ w₁ : ambientOppositeQuasicategories.{u}}
    (hw₀ : pointLabel (edgePoint (b ≫ χ) 0) = w₀)
    (hw₁ : pointLabel (edgePoint (b ≫ χ) 1) = w₁)
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    (hΦ₀ : ReadsFiberFunctor (q ≫ χ) m j₀ (edgePoint (b ≫ χ) 0) hj₀ hw₀ Φ₀)
    (hΦ₁ : ReadsFiberFunctor (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ Φ₁)
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀)
    (hR : R = rightFunctor (b ≫ χ)
      ((op_ambientOppositeEdgeSource_eq_pointLabel (b ≫ χ)).trans hw₀)
      ((op_ambientOppositeEdgeTarget_eq_pointLabel (b ≫ χ)).trans hw₁))
    (u : U _⦋0⦌) :
    (rightCartesianCylinderNatIsoR q χ m hi b hj₀ hj₁ hC h₀ h₁ hcart hw₀ hw₁ hΦ₀ hΦ₁ R hR).hom.app
        (HomotopyCategory.mk u) =
      rightCartesianCylinderComponentR q χ m b hj₀ hj₁ hC h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ R hR u := by
  let hH := swap_cyl_over q χ hC
  let endpts := mixedEdge_cylEdge_endpoints (q ≫ χ) m (b ≫ χ) hj₀ hj₁ hH
    ((swap_cyl_face C 0).trans h₀) ((swap_cyl_face C 1).trans h₁) hw₀ hw₁ hR u
  have hEdgeEq := cylinderMixedEdge_congr_edge (q ≫ χ) m (swap_cyl_edge C u)
    (cylEdge_label (q ≫ χ) (b ≫ χ) hH hw₀ u) (rightCylEdge_label q χ hC hw₀ u)
  have hSrc := edge_src_eq_of_edge_eq _ _ hEdgeEq
  have hTgt := edge_tgt_eq_of_edge_eq _ _ hEdgeEq
  have h₁_app :
      (rightCartesianCylinderNatIsoR q χ m hi b hj₀ hj₁ hC h₀ h₁ hcart hw₀ hw₁ hΦ₀ hΦ₁ R hR).hom.app
          (HomotopyCategory.mk u) =
        cartesianCylinderComponentR (q ≫ χ) m (b ≫ χ) hj₀ hj₁ hH
          ((swap_cyl_face C 0).trans h₀) ((swap_cyl_face C 1).trans h₁) hw₀ hw₁ hΦ₀ hΦ₁ R hR u :=
    cartesianCylinderNatIsoR_hom_app (q ≫ χ) m (b ≫ χ) hj₀ hj₁ hH
      ((swap_cyl_face C 0).trans h₀) ((swap_cyl_face C 1).trans h₁) hw₀ hw₁ hΦ₀ hΦ₁ R hR
      (rightCylEdge_isIso q χ m hi C hcart) u
  have h₂_app := ToposSquareCoherence.homMk_eq_of_edge_eq
    (cylinderMixedEdge (q ≫ χ) m (cylEdge ((β_ Δ[1] U).hom ≫ C) u)
      (cylEdge_label (q ≫ χ) (b ≫ χ) hH hw₀ u))
    (cylinderMixedEdge (q ≫ χ) m (intervalEdge u ≫ C) (rightCylEdge_label q χ hC hw₀ u))
    hSrc hTgt hEdgeEq
  exact h₁_app.trans
    ((congrArg
      (fun k ↦
        eqToHom ((congrArg Φ₀.obj (mapHomotopyCategory_obj_mk F u)).trans
          ((hΦ₀.obj_eq (F.app (op ⦋0⦌) u)).trans (congrArg HomotopyCategory.mk endpts.1.symm))) ≫
        k ≫
        eqToHom ((congrArg HomotopyCategory.mk endpts.2).trans
          ((mapHomotopyCategory_obj_mk R
            (fiberReadVertex (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ u)).symm.trans
            (congrArg (mapHomotopyCategory R).obj (hΦ₁.obj_eq u).symm))))
      h₂_app).trans (eqToHom_comp_conj _ _ _ _ _ _ _))

end RightTimeCylinder

/-! ### Corner comparisons for the transposed transport cell -/

section CornerComparisons
variable {Z S : SSet.{u + 1}} {q : Z ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{u}}
  {m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection}

/-- The cylinder and the endpoint formulas for one side of the square.
The inclusions are parameters so adjacent sides use the same corner. -/
private structure CornerCylinder (q : Z ⟶ S) (χ : S ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection)
    {U V : SSet.{u + 1}} (j₁ : U ⟶ Z) (j₀ : V ⟶ Z) (F : U ⟶ V)
    {w₁ w₀ : ambientOppositeQuasicategories.{u}}
    (Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁))
    (Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀))
    (R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀) where
  b : Δ[1] ⟶ S
  C : U ⊗ Δ[1] ⟶ Z
  over : C ≫ q = snd U Δ[1] ≫ b
  zero : intervalFace U 0 ≫ C = F ≫ j₀
  one : intervalFace U 1 ≫ C = j₁
  cart : ∀ x : U _⦋0⦌, IsCartesianEdge q (intervalEdge x ≫ C)
  hj₀ : j₀ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from V ≫ edgePoint (b ≫ χ) 0
  hj₁ : j₁ ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from U ≫ edgePoint (b ≫ χ) 1
  hw₀ : pointLabel (edgePoint (b ≫ χ) 0) = w₀
  hw₁ : pointLabel (edgePoint (b ≫ χ) 1) = w₁
  read₀ : ReadsFiberFunctor (q ≫ χ) m j₀ (edgePoint (b ≫ χ) 0) hj₀ hw₀ Φ₀
  read₁ : ReadsFiberFunctor (q ≫ χ) m j₁ (edgePoint (b ≫ χ) 1) hj₁ hw₁ Φ₁
  transition : R = rightFunctor (b ≫ χ)
    ((op_ambientOppositeEdgeSource_eq_pointLabel (b ≫ χ)).trans hw₀)
    ((op_ambientOppositeEdgeTarget_eq_pointLabel (b ≫ χ)).trans hw₁)

variable (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
  IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
    (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d)))))

private def CornerCylinder.comparison
    {U V : SSet.{u + 1}} {j₁ : U ⟶ Z} {j₀ : V ⟶ Z} {F : U ⟶ V}
    {w₁ w₀ : ambientOppositeQuasicategories.{u}}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    {R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀}
    (c : CornerCylinder q χ m j₁ j₀ F Φ₁ Φ₀ R) :
    mapHomotopyCategory F ⋙ Φ₀ ≅ Φ₁ ⋙ mapHomotopyCategory R :=
  rightCartesianCylinderNatIsoR q χ m hi c.b c.hj₀ c.hj₁ c.over c.zero c.one c.cart
    c.hw₀ c.hw₁ c.read₀ c.read₁ R c.transition

/-- Supply all four comparisons to the original cell calculation. The two face
equations still refer to the same diagonal and the given transport cell. -/
private theorem transportSquare_of_cornerCylinders
    {M' M : SSet.{u + 1}} (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {R : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {K : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight R)
    (hk : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight K)
    {B₀ : VerticalRight P f 0} {B₁ : VerticalRight P f 1}
    (a₀ : mapHomotopyCategory (correspondenceFiberMap P f 0) ⊣ mapHomotopyCategory B₀)
    (a₁ : mapHomotopyCategory (correspondenceFiberMap P f 1) ⊣ mapHomotopyCategory B₁)
    {X Y T N : ambientOppositeQuasicategories.{u}}
    {i : rightDiagram.value X ⟶ rightDiagram.value T}
    {g : rightDiagram.value X ⟶ rightDiagram.value Y}
    {r : rightDiagram.value Y ⟶ rightDiagram.value N}
    {k : rightDiagram.value T ⟶ rightDiagram.value N}
    {d : HomotopyCategory (rightDiagram.value X) ⥤ HomotopyCategory (rightDiagram.value N)}
    (lower : mapHomotopyCategory i ⋙ mapHomotopyCategory k ≅ d)
    (upper : mapHomotopyCategory g ⋙ mapHomotopyCategory r ≅ d)
    (hθ : IsLeftAdjointable (lower ≪≫ upper.symm))
    {A : HomotopyCategory (correspondenceFiber f 1) ⥤ HomotopyCategory (rightDiagram.value X)}
    {B : HomotopyCategory (correspondenceFiber f 0) ⥤ HomotopyCategory (rightDiagram.value Y)}
    {C : HomotopyCategory (correspondenceFiber (P ≫ f) 1) ⥤ HomotopyCategory (rightDiagram.value T)}
    {D : HomotopyCategory (correspondenceFiber (P ≫ f) 0) ⥤ HomotopyCategory (rightDiagram.value N)}
    [A.IsEquivalence] [B.IsEquivalence] [C.IsEquivalence] [D.IsEquivalence]
    {jA : correspondenceFiber f 1 ⟶ Z} {jB : correspondenceFiber f 0 ⟶ Z}
    {jC : correspondenceFiber (P ≫ f) 1 ⟶ Z} {jD : correspondenceFiber (P ≫ f) 0 ⟶ Z}
    (ei : CornerCylinder q χ m jA jC B₁ A C i)
    (eg : CornerCylinder q χ m jA jB R A B g)
    (er : CornerCylinder q χ m jB jD B₀ B D r)
    (ek : CornerCylinder q χ m jC jD K C D k) :
    let w := transportCell P f hf hf' hr hk a₀ a₁
    let I := mapHomotopyCategory B₁
    let G := mapHomotopyCategory R
    let L := mapHomotopyCategory K
    (∀ x : (correspondenceFiber f 1) _⦋0⦌,
      let y := HomotopyCategory.mk x
      ∃ diagonal : D.obj (L.obj (I.obj y)) ⟶ d.obj (A.obj y),
        (ek.comparison hi).hom.app (I.obj y) ≫
            (mapHomotopyCategory k).map ((ei.comparison hi).hom.app y) =
          diagonal ≫ lower.inv.app (A.obj y) ∧
        (D.map (w.app y) ≫ (er.comparison hi).hom.app (G.obj y)) ≫
            (mapHomotopyCategory r).map ((eg.comparison hi).hom.app y) =
          diagonal ≫ upper.inv.app (A.obj y)) →
    ∃ _hw : IsIso w, IsLeftAdjointableSquare (p' := R) (p := K)
      (q' := B₁) (q := B₀) (asIso w) :=
  transportSquare_of_cellFaces P f hf hf' hr hk a₀ a₁ lower upper hθ
    (ei.comparison hi) (eg.comparison hi) (er.comparison hi) (ek.comparison hi)

end CornerComparisons

/-! ### 4. Moving witness over the two-object discrete category `nerve (Discrete Bool)` -/

private theorem app_zero_eq_yonedaEquiv_const_comp {A B : SSet.{v}} (c : A ⟶ B) (u : A _⦋0⦌) :
    c.app (op ⦋0⦌) u = SSet.yonedaEquiv (SSet.const u ≫ c) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem isIso_homMk_of_eqToHom_comp_eq_const {A B : SSet.{v}} (hAB : A = B)
    (g : Δ[1] ⟶ A) (u_w : B _⦋0⦌) (h : g ≫ eqToHom hAB = SSet.const u_w) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv g))) := by
  subst hAB
  rw [eqToHom_refl, Category.comp_id] at h
  let raw := Edge.mk' (SSet.yonedaEquiv g)
  have hId : raw.edge = (Edge.id u_w).edge := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv g) = _
    rw [Equiv.symm_apply_apply, h, ← yonedaEquiv_symm_id_edge]
  have hmk := ToposSquareCoherence.homMk_eq_of_edge_eq raw (Edge.id u_w)
    (edge_src_eq_of_edge_eq _ _ hId) (edge_tgt_eq_of_edge_eq _ _ hId) hId
  rw [hmk, HomotopyCategory.homMk_id]
  infer_instance

private theorem diagramVertexCast {D : SmallSimplicialCategory.{v}}
    {P Q : SimplicialPresheafDiagram D} (a : P ⟶ Q)
    {b c : D} (e : b = c) (s : Δ[0] ⟶ P.presheaf.value b) :
    (s ≫ eqToHom (congrArg P.presheaf.value e)) ≫ SimplicialPresheafDiagram.component a c =
      (s ≫ SimplicialPresheafDiagram.component a b) ≫ eqToHom (congrArg Q.presheaf.value e) := by
  subst c
  simp

private theorem transposedEdge_degenerate {Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (p : Z ⟶ S) (φ : coherentRealization.obj S ⟶ B)
    (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)
    (s : Δ[0] ⟶ Z) :
    transposedEdge p φ F m (stdSimplex.σ 0 ≫ s) =
      stdSimplex.σ 0 ≫ transposedVertex p φ F m s ≫
        eqToHom (congrArg F.presheaf.value (straighteningEdgeLabel_degenerate p φ s).symm) :=
  (congrArg (· ≫ SimplicialPresheafDiagram.component
      (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m)
      (straighteningEdgeLabel p φ (stdSimplex.σ 0 ≫ s)))
    (straighteningJoinedEdge_degenerate p φ s)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (stdSimplex.σ 0 ≫ ·)
        ((diagramVertexCast
            (((coherentStraighteningAdjunction φ).homEquiv (Over.mk p) F).symm m)
            (straighteningEdgeLabel_degenerate p φ s).symm
            (straighteningJoinedVertex p φ s)).trans
          (Category.assoc _ _ _))))

private theorem eqToHom_comp_eqToHom_eq {C : Type*} [Category* C] {a b c : C}
    (p₁ : a = b) (p₂ : b = c) (p₃ : a = c) :
    eqToHom p₁ ≫ eqToHom p₂ = eqToHom p₃ := by
  subst p₁ p₂
  have : p₃ = rfl := Subsingleton.elim _ _
  subst this
  simp

private theorem comp_assoc_eqToHom {C : Type*} [Category* C] {w a b c d : C}
    (f : w ⟶ a) (g : a ⟶ b) (p₁ : b = c) (p₂ : c = d) (p₃ : b = d) :
    (f ≫ g ≫ eqToHom p₁) ≫ eqToHom p₂ = f ≫ (g ≫ eqToHom p₃) := by
  rw [Category.assoc, Category.assoc, eqToHom_comp_eqToHom_eq p₁ p₂ p₃]

private theorem vertexValue_eq_rightDiagram (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) :
    (vertexValue x).obj =
      rightDiagram.value
        (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)) :=
  rfl

private theorem transposedVertex_universalFiberInclusion_cast
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) (s : Δ[0] ⟶ (vertexValue x).obj) :
    transposedVertex (fiberBase x) ambientLabel ambientMarkedEvaluation.diagram
        (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)) s ≫
      eqToHom (congrArg rightDiagram.value (fiberLabel x s)) =
    s ≫ eqToHom (vertexValue_eq_rightDiagram x) :=
  let e₀ : rightDiagram.value
      (straighteningLabel (fiberBase x) ambientLabel (SSet.yonedaEquiv s)) =
      (vertexValue x).obj :=
    (congrArg rightDiagram.value (fiberLabel x s)).trans (vertexValue_eq_rightDiagram x).symm
  let e₂ := vertexValue_eq_rightDiagram x
  let t := transposedVertex (fiberBase x) ambientLabel ambientMarkedEvaluation.diagram
    (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)) s
  (congrArg (t ≫ ·) (eqToHom_trans e₀ e₂).symm).trans
    ((Category.assoc t (eqToHom e₀) (eqToHom e₂)).symm.trans
      (congrArg (· ≫ eqToHom e₂) (transposedVertex_universalFiberInclusion x s)))

private theorem transposedEdge_universalFiberInclusion_degenerate_cast
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) (s : Δ[0] ⟶ (vertexValue x).obj) :
    let p := fiberBase x
    let m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
        ambientMarkedEvaluation.diagram :=
      Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)
    transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (stdSimplex.σ 0 ≫ s) ≫
      eqToHom (congrArg rightDiagram.value
        ((straighteningEdgeLabel_degenerate p ambientLabel s).trans (fiberLabel x s))) =
    (stdSimplex.σ 0 ≫ s) ≫ eqToHom (vertexValue_eq_rightDiagram x) := by
  intro p m
  refine (congrArg
    (· ≫ eqToHom (congrArg rightDiagram.value
      ((straighteningEdgeLabel_degenerate p ambientLabel s).trans (fiberLabel x s))))
    (transposedEdge_degenerate p ambientLabel ambientMarkedEvaluation.diagram m s)).trans ?_
  refine (comp_assoc_eqToHom (stdSimplex.σ 0)
    (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s) _ _
    (congrArg rightDiagram.value (fiberLabel x s))).trans ?_
  exact (congrArg (stdSimplex.σ 0 ≫ ·)
    (transposedVertex_universalFiberInclusion_cast x s)).trans
    (Category.assoc (stdSimplex.σ 0) s _).symm

private theorem universalFiberInclusion_readsFiberFunctor_of_all_edges_degenerate
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hDeg : ∀ {u₀ u₁ : (vertexValue x).obj _⦋0⦌} (a : ((vertexValue x).obj).Edge u₀ u₁),
      SSet.yonedaEquiv.symm a.edge = stdSimplex.σ 0 ≫ SSet.const u₀)
    (s : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hji : 𝟙 (vertexValue x).obj ≫ fiberBase x =
      stdSimplex.isTerminalObj₀.from (vertexValue x).obj ≫ s)
    (hwi : pointLabel s =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)) :
    ReadsFiberFunctor (fiberBase x)
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
      (𝟙 (vertexValue x).obj) s hji hwi
      (mapHomotopyCategory (eqToHom (vertexValue_eq_rightDiagram x))) := by
  let c_vw := eqToHom (vertexValue_eq_rightDiagram x)
  have hObj (u : (vertexValue x).obj _⦋0⦌) :
      (mapHomotopyCategory c_vw).obj (HomotopyCategory.mk u) =
        HomotopyCategory.mk
          (fiberReadVertex (fiberBase x)
            (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
            (𝟙 (vertexValue x).obj) s hji hwi u) := by
    refine (mapHomotopyCategory_obj_mk c_vw u).trans (congrArg HomotopyCategory.mk ?_)
    refine (app_zero_eq_yonedaEquiv_const_comp c_vw u).trans ?_
    refine (congrArg SSet.yonedaEquiv
      (transposedVertex_universalFiberInclusion_cast x (SSet.const u)).symm).trans ?_
    rw [fiberReadVertex]
    exact transposedVertex_cast_eq (fiberBase x)
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
      (Category.comp_id (SSet.const u : Δ[0] ⟶ (vertexValue x).obj)).symm
  refine ⟨hObj, fun {u₀ u₁} a ↦ ?_⟩
  have hEdge :
      (fiberReadEdge (fiberBase x)
        (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
        (𝟙 (vertexValue x).obj) s hji hwi a).edge =
      (a.map c_vw).edge := by
    apply SSet.yonedaEquiv.symm.injective
    refine (fiberReadEdge_yoneda (fiberBase x)
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
      (𝟙 (vertexValue x).obj) s hji hwi a).trans ?_
    refine (transposedEdge_cast_eq (fiberBase x)
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
      ((Category.comp_id (SSet.yonedaEquiv.symm a.edge)).trans (hDeg a))
      (e₂ := congrArg rightDiagram.value
        ((straighteningEdgeLabel_degenerate (fiberBase x) ambientLabel (SSet.const u₀)).trans
          (fiberLabel x (SSet.const u₀))))).trans ?_
    refine (transposedEdge_universalFiberInclusion_degenerate_cast x (SSet.const u₀)).trans ?_
    refine (congrArg (· ≫ c_vw) (hDeg a).symm).trans ?_
    exact (SSet.yonedaEquiv_symm_comp a.edge c_vw).trans (congrArg SSet.yonedaEquiv.symm (Edge.map_edge a c_vw).symm)
  have hmk := ToposSquareCoherence.homMk_eq_of_edge_eq (a.map c_vw)
    (fiberReadEdge (fiberBase x)
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
      (𝟙 (vertexValue x).obj) s hji hwi a)
    (edge_src_eq_of_edge_eq _ _ hEdge.symm)
    (edge_tgt_eq_of_edge_eq _ _ hEdge.symm)
    hEdge.symm
  exact (mapHomotopyCategory_map_homMk c_vw a).trans
    (hmk.trans (eqToHom_homMk_eqToHom_congr _ _ _ _ _))

private theorem universalFiberInclusion_const_isIso
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) (u : (vertexValue x).obj _⦋0⦌) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge (fiberBase x) ambientLabel ambientMarkedEvaluation.diagram
        (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
        (cylEdge (snd Δ[1] (vertexValue x).obj) u))))) := by
  let p := fiberBase x
  let m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram :=
    Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)
  let c_vw := eqToHom (vertexValue_eq_rightDiagram x)
  let hEq := congrArg rightDiagram.value
    ((straighteningEdgeLabel_degenerate p ambientLabel (SSet.const u)).trans
      (fiberLabel x (SSet.const u)))
  let castMap := eqToHom hEq
  have hCyl : cylEdge (snd Δ[1] (vertexValue x).obj) u = stdSimplex.σ 0 ≫ SSet.const u := by
    rw [cylEdge]
    exact (lift_snd (𝟙 Δ[1]) (SSet.const u)).trans (SSet.comp_const _ _).symm
  have hComp : transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m
      (cylEdge (snd Δ[1] (vertexValue x).obj) u) ≫ castMap =
      SSet.const (c_vw.app (op ⦋0⦌) u) :=
    (transposedEdge_cast_eq p m hCyl).trans
      ((transposedEdge_universalFiberInclusion_degenerate_cast x (SSet.const u)).trans
        ((Category.assoc (stdSimplex.σ 0) (SSet.const u) c_vw).trans
          ((congrArg (stdSimplex.σ 0 ≫ ·) (SSet.const_comp u c_vw)).trans
            (SSet.comp_const _ _))))
  exact isIso_homMk_of_eqToHom_comp_eq_const hEq _ (c_vw.app (op ⦋0⦌) u) hComp

private theorem uliftDiscreteBool_edge_ext
    {e₁ e₂ : ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))) _⦋1⦌}
    (h₁ : ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))).δ (1 : Fin 2) e₁ =
      ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))).δ (1 : Fin 2) e₂)
    (h₀ : ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))).δ (0 : Fin 2) e₁ =
      ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))).δ (0 : Fin 2) e₂) :
    e₁ = e₂ := by
  apply ULift.ext
  refine ComposableArrows.ext₁
    (congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ z.obj 0) (congrArg ULift.down h₁))
    (congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ z.obj 0) (congrArg ULift.down h₀))
    (Subsingleton.elim _ _)

private theorem uliftDiscreteBool_edge_src_eq_tgt
    {u₀ u₁ : ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))) _⦋0⦌}
    (a : ((SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))).Edge u₀ u₁) :
    u₀ = u₁ := by
  apply ULift.ext
  apply ComposableArrows.ext₀
  apply Discrete.ext
  have h1 : (u₀.down.obj 0).as = a.edge.down.left.as :=
    congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ (z.obj 0).as)
      (congrArg ULift.down a.src_eq).symm
  have h0 : (u₁.down.obj 0).as = a.edge.down.right.as :=
    congrArg (fun z : (nerve (Discrete Bool)) _⦋0⦌ ↦ (z.obj 0).as)
      (congrArg ULift.down a.tgt_eq).symm
  exact h1.trans ((Discrete.eq_of_hom a.edge.down.hom).trans h0.symm)

private theorem uliftDiscreteBool_properties (M : SSet.{1})
    (hM : M = (SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))) :
    (∀ {u₀ u₁ : M _⦋0⦌} (a : M.Edge u₀ u₁),
      SSet.yonedaEquiv.symm a.edge = stdSimplex.σ 0 ≫ SSet.const u₀) ∧
    ∃ u₀ u₁ : M _⦋0⦌, ¬ Nonempty (HomotopyCategory.mk u₀ ≅ HomotopyCategory.mk u₁) := by
  subst hM
  let N₂ := (SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool))
  refine ⟨fun {u₀ u₁} a ↦ ?_, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply uliftDiscreteBool_edge_ext
    · rw [a.src_eq, ← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.comp_const,
        SSet.yonedaEquiv_const]
    · rw [a.tgt_eq, ← uliftDiscreteBool_edge_src_eq_tgt a,
        ← stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const, SSet.comp_const,
        SSet.yonedaEquiv_const]
  · let : N₂.Quasicategory := (quasicategory_ulift_iff (nerve (Discrete Bool))).2 inferInstance
    let v₀ : N₂ _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (Discrete.mk false))
    let v₁ : N₂ _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (Discrete.mk true))
    refine ⟨v₀, v₁, ?_⟩
    rintro ⟨iso⟩
    obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom iso.hom
    let arr : N₂.Edge v₀ v₁ := e
    have hv : v₀ = v₁ := uliftDiscreteBool_edge_src_eq_tgt arr
    exact Bool.false_ne_true
      (congrArg (fun z : N₂ _⦋0⦌ ↦ (z.down.obj 0).as) hv)

private structure TwoPointComparison {U : SSet.{1}} (p : U ⟶ ambientOppositeCatInfinity.{0})
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (e : Δ[1] ⟶ ambientOppositeCatInfinity.{0}) (w : ambientOppositeQuasicategories.{0})
    (Φ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w)) where
  hj₀ : 𝟙 U ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 0
  hj₁ : 𝟙 U ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e 1
  hw₀ : pointLabel (edgePoint e 0) = w
  hw₁ : pointLabel (edgePoint e 1) = w
  read₀ : ReadsFiberFunctor p m (𝟙 U) (edgePoint e 0) hj₀ hw₀ Φ
  read₁ : ReadsFiberFunctor p m (𝟙 U) (edgePoint e 1) hj₁ hw₁ Φ
  α : mapHomotopyCategory (𝟙 U) ⋙ Φ ≅
    Φ ⋙ mapHomotopyCategory (cylinderRightFunctor e hw₀ hw₁)
  u₀ : U _⦋0⦌
  u₁ : U _⦋0⦌
  distinct : ¬ Nonempty (HomotopyCategory.mk u₀ ≅ HomotopyCategory.mk u₁)
  images : ¬ Nonempty (Φ.obj (HomotopyCategory.mk u₀) ≅ Φ.obj (HomotopyCategory.mk u₁))
  iso₀ : IsIso (α.hom.app (HomotopyCategory.mk u₀))
  iso₁ : IsIso (α.hom.app (HomotopyCategory.mk u₁))

-- Specializing both endpoint formulae requires reducing the two-point family.
set_option maxHeartbeats 400000 in
private theorem twoPointComparison_of_formulas
    {U : SSet.{1}} (p : U ⟶ ambientOppositeCatInfinity.{0})
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
      ambientMarkedEvaluation.diagram)
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{0}) (hp : p = stdSimplex.isTerminalObj₀.from U ≫ x)
    (e : Δ[1] ⟶ ambientOppositeCatInfinity.{0}) (he : e = stdSimplex.σ 0 ≫ x)
    (w : ambientOppositeQuasicategories.{0}) (hw : pointLabel x = w)
    (Φ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w))
    (reads : ∀ (s : Δ[0] ⟶ ambientOppositeCatInfinity.{0})
      (hj : 𝟙 U ≫ p = stdSimplex.isTerminalObj₀.from U ≫ s) (hs : pointLabel s = w),
      ReadsFiberFunctor p m (𝟙 U) s hj hs Φ)
    (hi : ∀ u : U _⦋0⦌, IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m (cylEdge (snd Δ[1] U) u))))))
    (u₀ u₁ : U _⦋0⦌)
    (hno : ¬ Nonempty (HomotopyCategory.mk u₀ ≅ HomotopyCategory.mk u₁))
    (hnoΦ : ¬ Nonempty (Φ.obj (HomotopyCategory.mk u₀) ≅ Φ.obj (HomotopyCategory.mk u₁))) :
    Nonempty (TwoPointComparison (U := U) p m e w Φ) := by
  have hx_eq (i : Fin 2) : edgePoint e i = x := by
    rw [he, edgePoint, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext
        ((SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{1}) ⟶ Δ[1]) ≫
          stdSimplex.σ 0) (𝟙 _),
      Category.id_comp]
  have hw_i (i : Fin 2) : pointLabel (edgePoint e i) = w := by
    rw [hx_eq i]
    exact hw
  have hj_i (i : Fin 2) : 𝟙 U ≫ p = stdSimplex.isTerminalObj₀.from U ≫ edgePoint e i := by
    rw [Category.id_comp, hx_eq i, hp]
  have hw₀ := hw_i 0
  have hw₁ := hw_i 1
  have hj₀ := hj_i 0
  have hj₁ := hj_i 1
  have hΦ₀ := reads _ hj₀ hw₀
  have hΦ₁ := reads _ hj₁ hw₁
  have hH : snd Δ[1] U ≫ p = fst Δ[1] U ≫ e := by
    rw [hp, he, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₀ : leftCylinderEndpoint 0 U ≫ snd Δ[1] U = 𝟙 U ≫ 𝟙 U :=
    (lift_snd _ _).trans (Category.id_comp _).symm
  have h₁ : leftCylinderEndpoint 1 U ≫ snd Δ[1] U = 𝟙 U := lift_snd _ _
  let α := cartesianCylinderNatIso p m e hj₀ hj₁ hH h₀ h₁ hw₀ hw₁ hΦ₀ hΦ₁ hi
  exact Nonempty.intro (TwoPointComparison.mk hj₀ hj₁ hw₀ hw₁ hΦ₀ hΦ₁ α u₀ u₁ hno hnoΦ
    (isIso_natIso_hom_app α (HomotopyCategory.mk u₀))
    (isIso_natIso_hom_app α (HomotopyCategory.mk u₁)))

private theorem discreteTwoPointWitnessOfPoint
    (x : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0})
    (hU : (vertexValue x).obj = (SSet.uliftFunctor.{1, 0}).obj (nerve (Discrete Bool)))
    (e : (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0})
    (he : e = stdSimplex.σ 0 ≫ x) :
    let U := (vertexValue x).obj
    let p := fiberBase x
    let m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
        ambientMarkedEvaluation.diagram :=
      Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)
    let w := coherentNerveVertexEquiv ambientOppositeQuasicategories.{0} (SSet.yonedaEquiv x)
    let Φ := mapHomotopyCategory (eqToHom (vertexValue_eq_rightDiagram x))
    Nonempty (TwoPointComparison (U := U) p m e w Φ) := by
  intro U p m w Φ
  obtain ⟨hDeg, u₀, u₁, hno⟩ := uliftDiscreteBool_properties U hU
  exact twoPointComparison_of_formulas p m x rfl e he w (pointLabel_eq_coherentNerveVertexEquiv x) Φ
    (universalFiberInclusion_readsFiberFunctor_of_all_edges_degenerate x hDeg)
    (universalFiberInclusion_const_isIso x) u₀ u₁ hno
    (not_nonempty_iso_mapHomotopyCategory_eqToHom (vertexValue_eq_rightDiagram x) hno)

-- Moving witness: over the two-object discrete quasicategory `nerve (Discrete Bool)`, `Φ` sends
-- `false` and `true` to genuinely non-isomorphic objects of `HomotopyCategory (rightDiagram.value w)`,
-- satisfies `ReadsFiberFunctor` without proving functoriality, and `cartesianCylinderNatIso`
-- assembles the natural isomorphism of the cylinder across both non-isomorphic components.
example :
    ∃ (x : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0}),
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{0} (SSet.yonedaEquiv x) =
        op ⟨nerve (Discrete Bool), inferInstance⟩ ∧
      let U := (vertexValue x).obj
      let p := fiberBase x
      let m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj
          ambientMarkedEvaluation.diagram :=
        Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)
      let e : (Δ[1] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0} := stdSimplex.σ 0 ≫ x
      let w := coherentNerveVertexEquiv ambientOppositeQuasicategories.{0} (SSet.yonedaEquiv x)
      let Φ := mapHomotopyCategory (eqToHom (vertexValue_eq_rightDiagram x))
      Nonempty (TwoPointComparison (U := U) p m e w Φ) := by
  let C₂ : SmallQuasicategory.{0} := ⟨nerve (Discrete Bool), inferInstance⟩
  let x₀ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0} :=
    SSet.const ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).symm (op C₂))
  have hx₀ : coherentNerveVertexEquiv ambientOppositeQuasicategories.{0} (SSet.yonedaEquiv x₀) =
      op C₂ := by
    dsimp only [x₀]
    rw [SSet.yonedaEquiv_const]
    exact (coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).apply_symm_apply (op C₂)
  refine ⟨x₀, hx₀, discreteTwoPointWitnessOfPoint x₀ ?_ (stdSimplex.σ 0 ≫ x₀) rfl⟩
  dsimp only [vertexValue, ambientMarkedValue]
  rw [hx₀]
  rfl

end
end HigherToposTheory.ShiftSection
