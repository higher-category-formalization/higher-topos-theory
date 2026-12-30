module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VertexUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComponent
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedStraighteningNotation
import all HigherToposTheory.Chapter6.UniversalFiberTransport
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter1.IntervalEndomorphisms

/-! HTT 6.3.5.13 (b″), p. 625. The forward chart on a fiber preserves the
whole test edge in the terminal shift comparison of Keima Akasaka
(Hub #4060, comment 8021263839). -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial
universe u v

namespace HigherToposTheory.ShiftSection
open MarkedSSet MarkedSimplicialPresheafDiagram
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "I₀" => straighteningPointIdentity

private theorem edgeCast {D : SmallSimplicialCategory.{v}}
    {P Q : SimplicialPresheafDiagram D} (a : P ⟶ Q)
    {b c : D} (e : b = c) (s : Δ[1] ⟶ P.presheaf.value b) :
    (s ≫ eqToHom (congrArg P.presheaf.value e)) ≫ SimplicialPresheafDiagram.component a c =
      (s ≫ SimplicialPresheafDiagram.component a b) ≫ eqToHom (congrArg Q.presheaf.value e) := by
  subst c
  simp

private abbrev pointEdge (M : MarkedSSet.{v}) (s : Δ[1] ⟶ M.obj) : Δ[1] ⟶ M.obj :=
  let r := (isTerminalSharpPoint.from M).hom
  straighteningJoinedEdge r I₀ s ≫ SimplicialPresheafDiagram.component
    (unitTranspose M).hom (straighteningEdgeLabel r I₀ s)

private theorem pointEdge_interval :
    pointEdge (flat.obj (Δ[1] : SSet.{v})) (𝟙 _) = 𝟙 _ := by
  let M := flat.obj (Δ[1] : SSet.{v})
  let r := (isTerminalSharpPoint.from M).hom
  let s := 𝟙 M.obj
  have hs : stdSimplex.δ 1 ≫ pointEdge M s = stdSimplex.δ 1 ≫ s := by
    unfold pointEdge
    rw [← Category.assoc, straighteningJoinedEdge_source_eq_joinedVertex]
    exact unitPoint M _
  have ht : stdSimplex.δ 0 ≫ pointEdge M s = stdSimplex.δ 0 ≫ s := by
    unfold pointEdge
    rw [← Category.assoc, straighteningJoinedEdge_target_eq_translate]
    let g := straighteningEdgeMorphism r I₀ s
    refine (SimplicialPresheaf.translateSimplex_mapValue (unitTranspose M).hom g
      (straighteningJoinedVertex r I₀ (stdSimplex.δ 0 ≫ s))).trans ?_
    refine (SimplicialPresheaf.translateSimplex_eq _ g _).trans ?_
    refine (congrArg (CartesianMonoidalCategory.lift g _ ≫ ·)
      (SimplicialPresheaf.const_action _ M.obj _ _)).trans ?_
    exact (CartesianMonoidalCategory.lift_snd _ _).trans (unitPoint M _)
  rcases stdSimplex_one_edge_eq_id_or_const (pointEdge M s) with h | ⟨i, h⟩
  · exact h
  · simp only [h, SSet.comp_const, s] at hs ht
    exact (stdSimplex_δ_zero_ne_δ_one (ht.symm.trans hs)).elim

private theorem pointEdge_natural {M N : MarkedSSet.{v}} (f : M ⟶ N) (s : Δ[1] ⟶ M.obj) :
    pointEdge N (s ≫ f.hom) = pointEdge M s ≫ f.hom := by
  have hn : (coherentMarkedStraighteningFunctor I₀).map (overPointFunctor.map f) ≫ unitTranspose N =
      unitTranspose M ≫ markedPointConstantDiagramMap f := by
    unfold unitTranspose
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    exact Over.OverMorphism.ext (markedPointUnitComparison_naturality f)
  let r := (isTerminalSharpPoint.from M).hom
  let q := (isTerminalSharpPoint.from N).hom
  let m : Over.mk r ⟶ Over.mk q := Over.homMk f.hom (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let b := straighteningEdgeLabel r I₀ s
  have h := congrArg (fun a ↦ SimplicialPresheafDiagram.component
    (MarkedSimplicialPresheafDiagram.Hom.hom a) b) hn
  change SimplicialPresheafDiagram.component
    ((coherentStraighteningFunctor I₀).map m ≫ (unitTranspose N).hom) b =
    SimplicialPresheafDiagram.component
      ((unitTranspose M).hom ≫ (markedPointConstantDiagramMap f).hom) b at h
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
    pointConstantMap_component] at h
  have hh := congrArg (straighteningJoinedEdge r I₀ s ≫ ·) h
  rw [← Category.assoc, straighteningJoinedEdge_naturality, ← Category.assoc,
    edgeCast (unitTranspose N).hom (straighteningEdgeLabel_map I₀ m s)] at hh
  have hc : ∀ {a b : coherentRealization.obj straighteningBasePoint.{v}} (e : a = b),
      eqToHom (congrArg (markedPointConstantDiagram N).diagram.presheaf.value e) = 𝟙 N.obj := by
    intro a b e
    subst b
    rfl
  rw [hc (straighteningEdgeLabel_map I₀ m s)] at hh
  exact hh

private theorem pointEdge_eq (M : MarkedSSet.{v}) (s : Δ[1] ⟶ M.obj) : pointEdge M s = s := by
  have h := pointEdge_natural ((flatHomEquiv _ M).symm s) (𝟙 _)
  rw [pointEdge_interval, Category.id_comp] at h
  exact h

section
variable {T S : SSet.{v}} {B D : SmallSimplicialCategory.{v}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
  (F : MarkedSimplicialPresheafDiagram D)

/-- Base change preserves the joined generator with its original label cast. -/
private theorem joinedEdgeUnit (X : MarkedSSetOver T) (s : Δ[1] ⟶ X.left.obj) :
    straighteningJoinedEdge X.hom.hom φ s ≫
      (component (markedBaseChangeUnit p i φ ψ h X)
        (straighteningEdgeLabel X.hom.hom φ s)).hom =
    straighteningJoinedEdge (X.hom.hom ≫ p) ψ s ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (X.hom.hom ≫ p) ψ).value
        (unitLabel p i φ ψ h X (stdSimplex.δ 1 ≫ s))) := by
  let r := X.hom.hom
  have w : straighteningJoinedSimplex r φ s ≫ originalBaseChangeConeMap r p i φ ψ h =
      straighteningJoinedSimplex (r ≫ p) ψ s := by
    unfold straighteningJoinedSimplex
    rw [Category.assoc, originalBaseChangeConeMap_inl]
  have hc := homMap_comp w (straighteningJoinedEdge_obj_source r φ s) (straighteningJoinedEdge_obj_target r φ s)
    (originalBaseChangeConeMap_old r p i φ ψ h _) (originalBaseChangeConeMap_apex r p i φ ψ h)
    ((straighteningJoinedEdge_obj_source (r ≫ p) ψ s).trans
      (congrArg (coherentRelativeConeBase (r ≫ p) ψ).obj (unitLabel p i φ ψ h X (stdSimplex.δ 1 ≫ s))))
    (straighteningJoinedEdge_obj_target (r ≫ p) ψ s)
  rw [markedBaseChangeUnit_component]
  unfold straighteningJoinedEdge
  rw [Category.assoc, hc, Category.assoc]
  simp [homMap, Category.assoc, eqToHom_trans]
  rfl

private theorem test_edge (X : MarkedSSetOver T)
    (m : (Over.map (sharp.map p)).obj X ⟶ (coherentMarkedUnstraighteningFunctor ψ).obj F)
    (s : Δ[1] ⟶ X.left.obj) :
    straighteningJoinedEdge X.hom.hom φ s ≫
      (component (unstraighteningLabelProjectionTest p i φ ψ h F X m)
        (straighteningEdgeLabel X.hom.hom φ s)).hom =
    transposedEdge (X.hom.hom ≫ p) ψ F.diagram ((forgetOver S).map m) s ≫
      eqToHom (congrArg F.diagram.presheaf.value (unitLabel p i φ ψ h X (stdSimplex.δ 1 ≫ s))) := by
  unfold unstraighteningLabelProjectionTest
  rw [comp_component', markedRestrict_component, MarkedSSet.comp_hom, ← Category.assoc,
    joinedEdgeUnit, ← Adjunction.homEquiv_counit, component_hom,
    coherentMarkedStraighteningAdjunction_homEquiv_symm_hom]
  exact edgeCast _ (unitLabel p i φ ψ h X (stdSimplex.δ 1 ≫ s)) _

end

section
variable {S : SSet.{v}} {D : SmallSimplicialCategory.{v}}
    {ψ : coherentRealization.obj S ⟶ D} (x : straighteningBasePoint.{v} ⟶ S)
    {l : coherentRealization.obj straighteningBasePoint.{v} ⟶ D}
    (h : coherentRealization.map x ≫ ψ = 𝟙 _ ≫ l)
    (F : MarkedSimplicialPresheafDiagram D) {M : MarkedSSet.{v}}
    (κ : markedPointConstantDiagram M ⟶ (restrict l).obj F)

private theorem chartEdgeUnit (s : Δ[1] ⟶ M.obj) :
    let r := (isTerminalSharpPoint.from M).hom
    transposedEdge (r ≫ x) ψ F.diagram ((forgetOver S).map (chartOver x h F κ)) s ≫
      eqToHom (congrArg F.diagram.presheaf.value (unitLabel x l I₀ ψ h (overPointFunctor.obj M) (stdSimplex.δ 1 ≫ s))) =
    s ≫ (component κ (straighteningEdgeLabel r I₀ s)).hom := by
  intro r
  refine (test_edge x l I₀ ψ h F (overPointFunctor.obj M) (chartOver x h F κ) s).symm.trans ?_
  rw [test_chart, comp_component', MarkedSSet.comp_hom, ← Category.assoc,
    component_hom]
  exact congrArg (· ≫ (component κ _).hom) (pointEdge_eq M s)

end

private theorem undoEdgeTransport {M N : MarkedSSet.{v}} {A : SSet.{v}}
    (a : Δ[1] ⟶ A) (s : Δ[1] ⟶ M.obj) (e : A = N.obj) (d : M = N)
    (h : a ≫ eqToHom e = s ≫ (eqToHom d).hom) (k : A = M.obj) :
    a ≫ eqToHom k = s := by
  subst N A
  simpa using h

section
variable (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u})

/-- The original transpose on a model edge gives the original edge after
transport from the joined source label to the classifier vertex. -/
private theorem transposedEdge_universalFiberInclusion (s : Δ[1] ⟶ (vertexValue x).obj) :
    transposedEdge (fiberBase x) HigherToposTheory.ambientLabel ambientMarkedEvaluation.diagram
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)) s ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value (fiberLabel x (stdSimplex.δ 1 ≫ s))) = s := by
  let l := coherentRealization.map x ≫ HigherToposTheory.ambientLabel
  let X := overPointFunctor.obj (vertexValue x)
  let b := straighteningEdgeLabel X.hom.hom I₀ s
  obtain ⟨d, hd⟩ := isTransport_vertexDiagramIso x b
  have hc := chartEdgeUnit x (label_id_comp x _) ambientMarkedEvaluation (vertexDiagramIso x).hom s
  dsimp only at hc
  have hc' := hc.trans (congrArg (fun f ↦ s ≫ MarkedSSet.Hom.hom f) hd)
  exact undoEdgeTransport _ s
    (congrArg ambientMarkedEvaluation.diagram.presheaf.value
      (unitLabel x l I₀ HigherToposTheory.ambientLabel (label_id_comp x _) X (stdSimplex.δ 1 ≫ s))) d hc'
    (congrArg ambientMarkedEvaluation.diagram.presheaf.value (fiberLabel x (stdSimplex.δ 1 ≫ s)))

/-- The edge of the actual transpose, transported from its collapsed label,
is the test simplex itself. Both label comparisons use its source vertex. -/
private theorem transposedFiberEdge_universalFiberInclusion
    (s : Δ[1] ⟶ (vertexValue x).obj) :
    let h : s ≫ fiberBase x = stdSimplex.σ 0 ≫ x := by
      rw [fiberBase, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (s ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 0)]
    let k : straighteningLabel (𝟙 _) HigherToposTheory.ambientLabel (SSet.yonedaEquiv x) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) :=
      (collapsedLabel (fiberBase x) HigherToposTheory.ambientLabel s x h 1).symm.trans
        (fiberLabel x (stdSimplex.δ 1 ≫ s))
    SSet.yonedaEquiv.symm (transposedFiberEdge (fiberBase x) HigherToposTheory.ambientLabel
      ambientMarkedEvaluation.diagram
      (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x)) s x h).edge ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value k) = s := by
  intro h k
  rw [transposedFiberEdge_eq, Category.assoc, eqToHom_trans]
  exact transposedEdge_universalFiberInclusion x s

end

end
end HigherToposTheory.ShiftSection
