module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellVertical
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierEdgeUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.VertexUnit
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter6.UniversalFiberTransport

/-!
HTT 6.3.5.13 (b″), pp. 623–626. Pullback evaluation of transposed fiber edges
and arrow agreement for `rowCornerFunctor` on the terminal shift comparison,
following Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### Precomposition invariance of transposed fiber edges -/

section
variable {A Z S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
  {r : A ⟶ S} {p : Z ⟶ S} (φ : coherentRealization.obj S ⟶ B)

private theorem cornerEdgePrecomp (j : Over.mk r ⟶ Over.mk p)
    (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F) (s : Δ[1] ⟶ A) :
    transposedEdge r φ F (j ≫ m) s =
      transposedEdge p φ F m (s ≫ j.left) ≫
        eqToHom (congrArg F.presheaf.value (straighteningEdgeLabel_map φ j s)) := by
  unfold transposedEdge
  rw [Adjunction.homEquiv_naturality_left_symm, SimplicialPresheafDiagram.component_comp,
    ← Category.assoc, straighteningJoinedEdge_naturality]
  exact edgeCast _ (straighteningEdgeLabel_map φ j s) _

private theorem transposedFiberEdge_restrict (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)
    (s : Δ[1] ⟶ Z) (x : Δ[0] ⟶ S) (hs : s ≫ p = stdSimplex.σ 0 ≫ x) :
    let b := stdSimplex.σ 0 ≫ x
    let j : Over.mk b ⟶ Over.mk p := Over.homMk s hs
    (transposedFiberEdge b φ F (j ≫ m) (𝟙 _) x (Category.id_comp b)).edge =
      (transposedFiberEdge p φ F m s x hs).edge := by
  intro b j
  apply SSet.yonedaEquiv.symm.injective
  rw [transposedFiberEdge_eq, cornerEdgePrecomp φ j F m (𝟙 _), Category.assoc, eqToHom_trans]
  change transposedEdge p φ F m (𝟙 _ ≫ s) ≫ _ = _
  have aux (t : Δ[1] ⟶ Z) (ht : t = s)
      (d : F.presheaf.value (straighteningEdgeLabel p φ t) =
        F.presheaf.value (straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv x))) :
      transposedEdge p φ F m t ≫ eqToHom d =
        SSet.yonedaEquiv.symm (transposedFiberEdge p φ F m s x hs).edge := by
    subst t
    rw [transposedFiberEdge_eq]
  exact aux _ (Category.id_comp s) _

private theorem transposedFiberEdge_edge_eq (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)
    (n : Over.mk r ⟶ (coherentUnstraighteningFunctor φ).obj F)
    (s : Δ[1] ⟶ Z) (t : Δ[1] ⟶ A) (x : Δ[0] ⟶ S)
    (hs : s ≫ p = stdSimplex.σ 0 ≫ x) (ht : t ≫ r = stdSimplex.σ 0 ≫ x)
    (w : s ≫ m.left = t ≫ n.left) :
    (transposedFiberEdge p φ F m s x hs).edge =
      (transposedFiberEdge r φ F n t x ht).edge := by
  rw [← transposedFiberEdge_restrict φ F m s x hs,
    ← transposedFiberEdge_restrict φ F n t x ht,
    show (Over.homMk s hs : Over.mk (stdSimplex.σ 0 ≫ x) ⟶ Over.mk p) ≫ m =
      (Over.homMk t ht : Over.mk (stdSimplex.σ 0 ≫ x) ⟶ Over.mk r) ≫ n from
      Over.OverMorphism.ext w]

private theorem transposedFiberEdge_base_eq (F : SimplicialPresheafDiagram B)
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F)
    (s : Δ[1] ⟶ Z) {x₁ x₂ : Δ[0] ⟶ S} (hx : x₁ = x₂)
    (hs₁ : s ≫ p = stdSimplex.σ 0 ≫ x₁) (hs₂ : s ≫ p = stdSimplex.σ 0 ≫ x₂) :
    SSet.yonedaEquiv.symm (transposedFiberEdge p φ F m s x₁ hs₁).edge ≫
      eqToHom (congrArg F.presheaf.value
        (congrArg (fun y ↦ straighteningLabel (𝟙 S) φ (SSet.yonedaEquiv y)) hx)) =
    SSet.yonedaEquiv.symm (transposedFiberEdge p φ F m s x₂ hs₂).edge := by
  subst hx
  simp

end

/-! ### Pullback evaluation of `ClassifierEdgeUnit.transposedFiberEdge_universalFiberInclusion` -/

section
variable (x : Δ[0] ⟶ ambientOppositeCatInfinity.{v})

private theorem collapsedVertexLabel :
    straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv x) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x) := by
  unfold straighteningLabel
  rw [← SSet.yonedaEquiv_comp, Category.comp_id, coherentNerveVertexEquiv_apply]

private theorem pointLabel (Z : SSet.{v + 1})
    {p : Z ⟶ ambientOppositeCatInfinity.{v}} (s : Δ[0] ⟶ Z) (h : s ≫ p = x) :
    straighteningLabel p ShiftSection.ambientLabel (SSet.yonedaEquiv s) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x) := by
  unfold straighteningLabel
  rw [← SSet.yonedaEquiv_comp, h, coherentNerveVertexEquiv_apply]

/-- Any `Over` map over `ambientOppositeCatInfinity` whose underlying map is
`universalFiberInclusion x` evaluates on a fiber edge `s` to `s` itself. -/
private theorem transposedFiberEdge_of_universalFiberInclusion
    {p : (vertexValue x).obj ⟶ ambientOppositeCatInfinity.{v}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (hm : m.left = universalFiberInclusion x) (s : Δ[1] ⟶ (vertexValue x).obj)
    (h : s ≫ p = stdSimplex.σ 0 ≫ x)
    (k : straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv x) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} (SSet.yonedaEquiv x)) :
    SSet.yonedaEquiv.symm (transposedFiberEdge p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram m s x h).edge ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value k) = s := by
  have hb : s ≫ fiberBase x = stdSimplex.σ 0 ≫ x := by
    rw [fiberBase, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      (s ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.σ 0)]
  have he := transposedFiberEdge_edge_eq ShiftSection.ambientLabel
    ambientMarkedEvaluation.diagram m
    (Over.homMk (universalFiberInclusion x) (universalFiberInclusion_comp x))
    s s x h hb (congrArg (s ≫ ·) hm)
  rw [he]
  exact transposedFiberEdge_universalFiberInclusion x s

end

private def asUnstraightened {Z : SSet.{v + 1}} {p : Z ⟶ ambientOppositeCatInfinity.{v}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{v}) :
    Over.mk p ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{v}.diagram :=
  m

private theorem asUnstraightened_left {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{v}) :
    (asUnstraightened m).left = m.left :=
  rfl

private theorem transposedFiberEdge_of_eq_asUnstraightened {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    {m' : Over.mk p ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{v}.diagram}
    (hm' : m' = asUnstraightened m)
    (f_Z : Δ[1] ⟶ Z) (s_base : Δ[0] ⟶ ambientOppositeCatInfinity.{v})
    (hf_over : f_Z ≫ p = stdSimplex.σ 0 ≫ s_base) :
    (transposedFiberEdge p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram m' f_Z s_base hf_over).edge =
    (transposedFiberEdge p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram (asUnstraightened m) f_Z s_base hf_over).edge :=
  congrArg (fun k ↦ (transposedFiberEdge p ShiftSection.ambientLabel
    ambientMarkedEvaluation.diagram k f_Z s_base hf_over).edge) hm'

section
variable {A Z : SSet.{v + 1}} {p : Z ⟶ ambientOppositeCatInfinity.{v}}
  {r : A ⟶ ambientOppositeCatInfinity.{v}}
  (x : Δ[0] ⟶ ambientOppositeCatInfinity.{v})

private abbrev readPoint (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (h : s ≫ p = x) : Δ[0] ⟶ (vertexValue x).obj :=
  transposedVertex p ShiftSection.ambientLabel ambientMarkedEvaluation.diagram
    (asUnstraightened m) s ≫
    eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value (pointLabel x Z s h))

private abbrev readEdge (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[1] ⟶ Z) (h : s ≫ p = stdSimplex.σ 0 ≫ x) : Δ[1] ⟶ (vertexValue x).obj :=
  SSet.yonedaEquiv.symm (transposedFiberEdge p ShiftSection.ambientLabel
    ambientMarkedEvaluation.diagram (asUnstraightened m) s x h).edge ≫
    eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value (collapsedVertexLabel x))

private theorem readEdge_eq (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (n : Over.mk r ⟶ ambientUniversalProjection.{v})
    (s : Δ[1] ⟶ Z) (t : Δ[1] ⟶ A)
    (hs : s ≫ p = stdSimplex.σ 0 ≫ x) (ht : t ≫ r = stdSimplex.σ 0 ≫ x)
    (w : s ≫ m.left = t ≫ n.left) :
    readEdge x m s hs = readEdge x n t ht := by
  unfold readEdge
  rw [transposedFiberEdge_edge_eq ShiftSection.ambientLabel
    ambientMarkedEvaluation.diagram (asUnstraightened m) (asUnstraightened n) s t x hs ht w]

private theorem edgeEndpointOver (s : Δ[1] ⟶ Z) (h : s ≫ p = stdSimplex.σ 0 ≫ x) (d : Fin 2) :
    (stdSimplex.δ d ≫ s) ≫ p = x := by
  rw [Category.assoc, h, ← Category.assoc,
    show stdSimplex.δ d ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v + 1}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]

private theorem readEdge_source (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[1] ⟶ Z) (h : s ≫ p = stdSimplex.σ 0 ≫ x) :
    stdSimplex.δ (1 : Fin 2) ≫ readEdge x m s h =
      readPoint x m (stdSimplex.δ 1 ≫ s) (edgeEndpointOver x s h 1) := by
  unfold readEdge readPoint
  rw [transposedFiberEdge_eq, Category.assoc, eqToHom_trans, ← Category.assoc,
    transposedEdge_source]

private theorem readEdge_target (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[1] ⟶ Z) (h : s ≫ p = stdSimplex.σ 0 ≫ x) :
    stdSimplex.δ (0 : Fin 2) ≫ readEdge x m s h =
      readPoint x m (stdSimplex.δ 0 ≫ s) (edgeEndpointOver x s h 0) := by
  unfold readEdge readPoint
  have ht := (transposedFiberEdge p ShiftSection.ambientLabel
    ambientMarkedEvaluation.diagram (asUnstraightened m) s x h).tgt_eq
  have hd := (stdSimplex.δ_comp_yonedaEquiv_symm
    (transposedFiberEdge p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram (asUnstraightened m) s x h).edge (0 : Fin 2)).trans
    ((congrArg SSet.yonedaEquiv.symm ht).trans (Equiv.symm_apply_apply _ _))
  rw [← Category.assoc, hd, Category.assoc, eqToHom_trans]

private theorem readPoint_eq_readEdge (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (hs : s ≫ p = x) :
    readPoint x m s hs =
      stdSimplex.δ (1 : Fin 2) ≫
        readEdge x m (stdSimplex.σ 0 ≫ s) (by rw [Category.assoc, hs]) := by
  rw [readEdge_source]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 ≫ s = s := by
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v + 1}) from
        stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp]
  have aux (u : Δ[0] ⟶ Z) (hu : u = s) (hu_over : u ≫ p = x) :
      readPoint x m u hu_over = readPoint x m s hs := by
    subst u
    rfl
  exact (aux _ h1 _).symm

private theorem readPoint_eq (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (n : Over.mk r ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (t : Δ[0] ⟶ A) (hs : s ≫ p = x) (ht : t ≫ r = x)
    (w : s ≫ m.left = t ≫ n.left) :
    readPoint x m s hs = readPoint x n t ht := by
  rw [readPoint_eq_readEdge x m s hs, readPoint_eq_readEdge x n t ht]
  exact congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·)
    (readEdge_eq x m n (stdSimplex.σ 0 ≫ s) (stdSimplex.σ 0 ≫ t) _ _
      (by rw [Category.assoc, w, Category.assoc]))

end

/-! ### Pullback chart evaluation on `modelIn`, `universalFiberLift`, and `(f, m)` -/

section
variable {S : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v}) (a : S _⦋0⦌)

/-- Pullback version of `ClassifierEdgeUnit.transposedFiberEdge_universalFiberInclusion` along
`modelIn χ a` into `pullback ambientUniversalProjection.hom χ`. -/
private theorem transposedFiberEdge_modelIn_fst (s : Δ[1] ⟶ modelAt χ a) :
    let x := universalPoint χ a
    let p : modelAt χ a ⟶ ambientOppositeCatInfinity.{v} := SSet.const (χ.app _ a)
    let m : Over.mk p ⟶ ambientUniversalProjection.{v} :=
      Over.homMk (modelIn χ a ≫ pullback.fst _ χ) (by
        rw [modelIn, pullback.lift_fst, universalFiberInclusion_comp, SSet.comp_const]; rfl)
    let h : s ≫ p = stdSimplex.σ 0 ≫ x :=
      (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
    SSet.yonedaEquiv.symm (transposedFiberEdge p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram m s x h).edge ≫
      eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value (collapsedVertexLabel x)) = s := by
  intro x p m h
  exact transposedFiberEdge_of_universalFiberInclusion x m (pullback.lift_fst _ _ _) s h
    (collapsedVertexLabel x)

private abbrev fiberReader :
    Over.mk (SSet.const (χ.app _ a) :
      pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶ _) ⟶
      ambientUniversalProjection.{v} :=
  Over.homMk (pullback.fst _ (universalPoint χ a))
    (by rw [pullback.condition, universalPoint, SSet.comp_const]; rfl)

private abbrev fiberVertex
    (t : Δ[0] ⟶ pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) :
    Δ[0] ⟶ modelAt χ a :=
  readPoint (universalPoint χ a) (fiberReader χ a) t (SSet.comp_const _ _)

private abbrev fiberEdge
    (d : Δ[1] ⟶ pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) :
    Δ[1] ⟶ modelAt χ a :=
  readEdge (universalPoint χ a) (fiberReader χ a) d
    ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)

/-- Pullback version of `ClassifierEdgeUnit.transposedFiberEdge_universalFiberInclusion` on the
strict universal fiber lift `universalFiberLift (universalPoint χ a)`. -/
private theorem fiberEdge_lift (s : Δ[1] ⟶ modelAt χ a) :
    fiberEdge χ a (s ≫ universalFiberLift (universalPoint χ a)) = s := by
  let x := universalPoint χ a
  let p : modelAt χ a ⟶ ambientOppositeCatInfinity.{v} := SSet.const (χ.app _ a)
  let m : Over.mk p ⟶ ambientUniversalProjection.{v} :=
    Over.homMk (modelIn χ a ≫ pullback.fst _ χ) (by
      rw [modelIn, pullback.lift_fst, universalFiberInclusion_comp, SSet.comp_const]; rfl)
  refine (readEdge_eq x (fiberReader χ a) m (s ≫ universalFiberLift x) s _
    ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm) ?_).trans
    (transposedFiberEdge_modelIn_fst χ a s)
  change (s ≫ universalFiberLift x) ≫ pullback.fst _ x = s ≫ modelIn χ a ≫ pullback.fst _ χ
  rw [Category.assoc, universalFiberLift_fst, modelIn, pullback.lift_fst]

private theorem fiberVertex_lift (s : Δ[0] ⟶ modelAt χ a) :
    fiberVertex χ a (s ≫ universalFiberLift (universalPoint χ a)) = s := by
  let x := universalPoint χ a
  unfold fiberVertex
  rw [readPoint_eq_readEdge x (fiberReader χ a) (s ≫ universalFiberLift x)]
  change stdSimplex.δ (1 : Fin 2) ≫
    fiberEdge χ a (stdSimplex.σ 0 ≫ s ≫ universalFiberLift x) = s
  rw [← Category.assoc (stdSimplex.σ 0) s, fiberEdge_lift, ← Category.assoc,
    show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 = 𝟙 (Δ[0] : SSet.{v + 1}) from
      stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp]

/-- Pullback evaluation on any pullback fiber `IsPullback j t q (SSet.const a)` using the
actual forward classifier `(f, m)` with `f ≫ pullback.snd _ χ = q` and
`m.left = f ≫ pullback.fst _ χ`. -/
private theorem fiberUniversalLift_readEdge {Z : SSet.{v + 1}} {q : Z ⟶ S}
    {f : Z ⟶ pullback ambientUniversalProjection.{v}.hom χ}
    (hf : f ≫ pullback.snd _ χ = q)
    (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v})
    (hm : m.left = f ≫ pullback.fst _ χ)
    {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
    (pb : IsPullback j t q (SSet.const a)) (d : Δ[1] ⟶ A) :
    let hd : (d ≫ j) ≫ q ≫ χ = stdSimplex.σ 0 ≫ universalPoint χ a := by
      rw [Category.assoc, ← Category.assoc j, pb.w, Category.assoc, SSet.const_comp,
        SSet.comp_const, SSet.comp_const]
      exact (SSet.comp_const _ _).symm
    fiberEdge χ a (d ≫ fiberUniversalLift χ hf a pb) =
      readEdge (universalPoint χ a) m (d ≫ j) hd := by
  intro hd
  apply readEdge_eq
  change (d ≫ fiberUniversalLift χ hf a pb) ≫ pullback.fst _ _ = (d ≫ j) ≫ m.left
  rw [Category.assoc, fiberUniversalLift_fst, Category.assoc d j, hm]

end

/-! ### Arrow agreement for `fiberCornerFunctor` and `rowCornerFunctor` -/

section
variable {K : SSet.{v}}

private theorem edge_δ_one {y₁ y₂ : K _⦋0⦌} (u : Edge y₁ y₂) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge = SSet.const y₁ :=
  (stdSimplex.δ_comp_yonedaEquiv_symm u.edge (1 : Fin 2)).trans
    ((congrArg SSet.yonedaEquiv.symm u.src_eq).trans (SSet.yonedaEquiv_symm_zero y₁))

private theorem edge_δ_zero {y₁ y₂ : K _⦋0⦌} (u : Edge y₁ y₂) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge = SSet.const y₂ :=
  (stdSimplex.δ_comp_yonedaEquiv_symm u.edge (0 : Fin 2)).trans
    ((congrArg SSet.yonedaEquiv.symm u.tgt_eq).trans (SSet.yonedaEquiv_symm_zero y₂))

private theorem homMk_eq_of_simplex_eq {a₁ b₁ a₂ b₂ : K _⦋0⦌}
    (e₁ : Edge a₁ b₁) (e₂ : Edge a₂ b₂)
    (h : SSet.yonedaEquiv.symm e₁.edge = SSet.yonedaEquiv.symm e₂.edge) :
    ∃ (ha : a₁ = a₂) (hb : b₁ = b₂),
      homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hb).symm := by
  obtain ⟨ha, hb, he⟩ := alignEdge e₁ e₂ h
  subst ha hb
  obtain rfl : e₁ = e₂ := he
  exact ⟨rfl, rfl, by simp⟩

end

section
variable {C : Type*} [Category* C]

private theorem eqToHom_comp_mid {a b c d e f : C} (φ : c ⟶ d)
    (h₁ : a = b) (h₂ : b = c) (h₃ : d = e) (h₄ : e = f) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ φ ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom (h₁.trans h₂) ≫ φ ≫ eqToHom (h₃.trans h₄) := by
  subst h₁ h₂ h₃ h₄
  simp

private theorem eqToHom_right_cancel {a b c d e f : C} (φ : c ⟶ d)
    (h₁ : a = b) (h₂ : b = c) (h₃ : d = e) (h₄ : e = f) (h₅ : f = d) (hl : a = c) :
    (eqToHom h₁ ≫ (eqToHom h₂ ≫ φ ≫ eqToHom h₃) ≫ eqToHom h₄) ≫ eqToHom h₅ =
      eqToHom hl ≫ φ := by
  subst h₁ h₂ h₃ h₄
  simp

private theorem swap_left_eqToHom {a b c d : C} (f : b ⟶ d) (g : a ⟶ c)
    (h₁ : a = b) (h₂ : c = d)
    (heq : g = eqToHom h₁ ≫ f ≫ eqToHom h₂.symm) :
    f ≫ eqToHom h₂.symm = eqToHom h₁.symm ≫ g := by
  subst h₁ h₂
  simpa using heq.symm

end

section
variable {C E M N : Type*} [Category* C] [Category* E] [Category* M] [Category* N]

/-- Arrow agreement between `Φ : C ⥤ M` on `w : y₁ ⟶ y₂` and `F : E ⥤ M` on `ω : z₁ ⟶ z₂`,
casting endpoints with the given object chart `iso₁, iso₂` and canonical object equalities. -/
private def ArrowChartAgreement
    (Φ : C ⥤ M) (F : E ⥤ M)
    {y₁ y₂ : C} (w : y₁ ⟶ y₂)
    {d₁ d₂ : M} (iso₁ : Φ.obj y₁ ≅ d₁) (iso₂ : Φ.obj y₂ ≅ d₂)
    {z₁ z₂ : E} (ω : z₁ ⟶ z₂) : Prop :=
  ∃ (h₁ : d₁ = F.obj z₁) (h₂ : d₂ = F.obj z₂)
    (θ₁ : Φ.obj y₁ ≅ F.obj z₁) (θ₂ : Φ.obj y₂ ≅ F.obj z₂),
    θ₁ = iso₁ ≪≫ eqToIso h₁ ∧
    θ₂ = iso₂ ≪≫ eqToIso h₂ ∧
    Φ.map w ≫ θ₂.hom = θ₁.hom ≫ F.map ω ∧
    F.map ω = θ₁.inv ≫ Φ.map w ≫ θ₂.hom

private theorem ArrowChartAgreement.mk
    {Φ : C ⥤ M} {F : E ⥤ M}
    {y₁ y₂ : C} {w : y₁ ⟶ y₂}
    {d₁ d₂ : M} {iso₁ : Φ.obj y₁ ≅ d₁} {iso₂ : Φ.obj y₂ ≅ d₂}
    {z₁ z₂ : E} {ω : z₁ ⟶ z₂}
    {ψ : d₁ ⟶ d₂} {m₁ m₂ : M} {ψ' : m₁ ⟶ m₂}
    (hφ : Φ.map w ≫ iso₂.hom = iso₁.hom ≫ ψ)
    (ha : d₁ = m₁) (hb : d₂ = m₂)
    (hψ : ψ = eqToHom ha ≫ ψ' ≫ eqToHom hb.symm)
    (ho₁ : F.obj z₁ = m₁) (ho₂ : F.obj z₂ = m₂)
    (hψ' : ψ' = eqToHom ho₁.symm ≫ F.map ω ≫ eqToHom ho₂) :
    ArrowChartAgreement Φ F w iso₁ iso₂ ω := by
  subst ha hb ho₁ ho₂
  let θ₁ := iso₁ ≪≫ eqToIso rfl
  let θ₂ := iso₂ ≪≫ eqToIso rfl
  have hcomm : Φ.map w ≫ θ₂.hom = θ₁.hom ≫ F.map ω := by
    dsimp only [θ₁, θ₂, Iso.trans_hom, eqToIso.hom]
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, hφ, hψ, hψ',
      eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  refine ⟨rfl, rfl, θ₁, θ₂, rfl, rfl, hcomm, ?_⟩
  rw [hcomm, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem ArrowChartAgreement.of_hom_eq
    {Φ : C ⥤ M} {F : E ⥤ M}
    {y₁ y₂ : C} {w₁ w₂ : y₁ ⟶ y₂}
    {d₁ d₂ : M} {iso₁ : Φ.obj y₁ ≅ d₁} {iso₂ : Φ.obj y₂ ≅ d₂}
    {z₁ z₂ : E} {ω : z₁ ⟶ z₂}
    (h : ArrowChartAgreement Φ F w₁ iso₁ iso₂ ω) (hw : w₁ = w₂) :
    ArrowChartAgreement Φ F w₂ iso₁ iso₂ ω := by
  subst hw
  exact h

/-- Upper-face substitution of `Φ.map w` for `F_chart.map ω` along any functor `G : M ⥤ N`,
using the exact endpoint chart `iso₁ ≪≫ eqToIso h₁` and `iso₂ ≪≫ eqToIso h₂`. -/
private def UpperFaceSubstituted
    (Φ : C ⥤ M) (F_chart : E ⥤ M)
    {y₁ y₂ : C} (w : y₁ ⟶ y₂)
    {d₁ d₂ : M} (iso₁ : Φ.obj y₁ ≅ d₁) (iso₂ : Φ.obj y₂ ≅ d₂)
    {z₁ z₂ z₃ : E} (_ : z₁ ⟶ z₂) (ξ : z₂ ⟶ z₃) (ζ : z₁ ⟶ z₃)
    (G : M ⥤ N) : Prop :=
  ∃ (h₁ : d₁ = F_chart.obj z₁) (h₂ : d₂ = F_chart.obj z₂)
    (θ₁ : Φ.obj y₁ ≅ F_chart.obj z₁) (θ₂ : Φ.obj y₂ ≅ F_chart.obj z₂),
    θ₁ = iso₁ ≪≫ eqToIso h₁ ∧
    θ₂ = iso₂ ≪≫ eqToIso h₂ ∧
    ∀ {a_N b_N : N}
      (last : (F_chart ⋙ G).obj z₃ ⟶ a_N)
      (diagonal : (F_chart ⋙ G).obj z₁ ⟶ b_N)
      (upper : a_N ≅ b_N),
      (F_chart ⋙ G).map ζ ≫ last = diagonal ≫ upper.inv ↔
        ((G.map θ₁.inv ≫ (Φ ⋙ G).map w ≫ G.map θ₂.hom) ≫
          (F_chart ⋙ G).map ξ) ≫ last =
          diagonal ≫ upper.inv

private theorem ArrowChartAgreement.upperFaceSubstituted
    {Φ : C ⥤ M} {F_chart : E ⥤ M}
    {y₁ y₂ : C} {w : y₁ ⟶ y₂}
    {d₁ d₂ : M} {iso₁ : Φ.obj y₁ ≅ d₁} {iso₂ : Φ.obj y₂ ≅ d₂}
    {z₁ z₂ z₃ : E} {ω : z₁ ⟶ z₂} {ξ : z₂ ⟶ z₃} {ζ : z₁ ⟶ z₃}
    (h : ArrowChartAgreement Φ F_chart w iso₁ iso₂ ω)
    (G : M ⥤ N)
    (hupper : ∀ {a_N b_N : N}
      (last : (F_chart ⋙ G).obj z₃ ⟶ a_N)
      (diagonal : (F_chart ⋙ G).obj z₁ ⟶ b_N)
      (upper : a_N ≅ b_N),
      (F_chart ⋙ G).map ζ ≫ last = diagonal ≫ upper.inv ↔
        ((F_chart ⋙ G).map ω ≫ (F_chart ⋙ G).map ξ) ≫ last =
          diagonal ≫ upper.inv) :
    UpperFaceSubstituted Φ F_chart w iso₁ iso₂ ω ξ ζ G := by
  obtain ⟨h₁, h₂, θ₁, θ₂, hθ₁, hθ₂, _, hinv⟩ := h
  have hw : (F_chart ⋙ G).map ω = G.map θ₁.inv ≫ (Φ ⋙ G).map w ≫ G.map θ₂.hom :=
    (congrArg G.map hinv).trans
      ((G.map_comp _ _).trans (congrArg (G.map θ₁.inv ≫ ·) (G.map_comp _ _)))
  refine ⟨h₁, h₂, θ₁, θ₂, hθ₁, hθ₂, ?_⟩
  intro a_N b_N last diagonal upper
  rw [← hw]
  exact hupper last diagonal upper

end

section
variable {S : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v}) (a : S _⦋0⦌)

private def fiberTypedEdge
    {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
    (d : Edge t₁ t₂) :
    Edge (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₁)))
      (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₂))) := by
  refine Edge.mk (SSet.yonedaEquiv (fiberEdge χ a (SSet.yonedaEquiv.symm d.edge))) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    rw [fiberEdge, readEdge_source]
    have aux (u : Δ[0] ⟶ pullback ambientUniversalProjection.{v}.hom (universalPoint χ a))
        (hu : u = SSet.const t₁)
        (ho : u ≫ (SSet.const (χ.app _ a) :
          pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶ _) =
          universalPoint χ a) :
        readPoint (universalPoint χ a) (fiberReader χ a) u ho =
          fiberVertex χ a (SSet.const t₁) := by
      subst u
      rfl
    exact aux _ (edge_δ_one d) _
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    rw [fiberEdge, readEdge_target]
    have aux (u : Δ[0] ⟶ pullback ambientUniversalProjection.{v}.hom (universalPoint χ a))
        (hu : u = SSet.const t₂)
        (ho : u ≫ (SSet.const (χ.app _ a) :
          pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶ _) =
          universalPoint χ a) :
        readPoint (universalPoint χ a) (fiberReader χ a) u ho =
          fiberVertex χ a (SSet.const t₂) := by
      subst u
      rfl
    exact aux _ (edge_δ_zero d) _

private theorem fiberTypedEdge_eq
    {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
    (d : Edge t₁ t₂) :
    SSet.yonedaEquiv.symm (fiberTypedEdge χ a d).edge =
      fiberEdge χ a (SSet.yonedaEquiv.symm d.edge) :=
  Equiv.symm_apply_apply _ _

/-- Interface for the strict-fiber reader functor `D` (objects from `CornerVertex`,
functoriality from `FiberAction`). -/
private def ReadsUniversalFiberEdges
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a)) : Prop :=
  (∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
    HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t))) ∧
  ∀ {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
    (d : Edge t₁ t₂),
    ∃ (h₁ : D.obj (.mk t₁) = .mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₁))))
      (h₂ : D.obj (.mk t₂) = .mk (SSet.yonedaEquiv (fiberVertex χ a (SSet.const t₂)))),
      D.map (homMk d) = eqToHom h₁ ≫ homMk (fiberTypedEdge χ a d) ≫ eqToHom h₂.symm

/-- Build `ReadsUniversalFiberEdges` from any edge action whose representing simplex
in `modelAt χ a` agrees with `transposedFiberEdge` on any projection equal to `pullback.fst`. -/
private theorem readsUniversalFiberEdges_of_simplex
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    {p_x : pullback ambientUniversalProjection.{v}.hom (universalPoint χ a) ⟶
      ambientOppositeCatInfinity.{v}}
    (r_x : Over.mk p_x ⟶ ambientUniversalProjection.{v})
    (hr_x : r_x.left = pullback.fst _ (universalPoint χ a))
    (hmap : ∀ {t₁ t₂ : (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) _⦋0⦌}
      (d : Edge t₁ t₂),
      ∃ (a₁ a₂ : (modelAt χ a) _⦋0⦌) (e' : Edge a₁ a₂)
        (hd : SSet.yonedaEquiv.symm d.edge ≫ p_x =
          stdSimplex.σ 0 ≫ universalPoint χ a)
        (h₁ : D.obj (.mk t₁) = .mk a₁) (h₂ : D.obj (.mk t₂) = .mk a₂),
        SSet.yonedaEquiv.symm e'.edge =
          SSet.yonedaEquiv.symm (transposedFiberEdge p_x ShiftSection.ambientLabel
            ambientMarkedEvaluation.diagram r_x (SSet.yonedaEquiv.symm d.edge)
            (universalPoint χ a) hd).edge ≫
            eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value
              (collapsedVertexLabel (universalPoint χ a))) ∧
        D.map (homMk d) = eqToHom h₁ ≫ homMk e' ≫ eqToHom h₂.symm) :
    ReadsUniversalFiberEdges χ a D := by
  refine ⟨hobj, fun {t₁ t₂} d ↦ ?_⟩
  obtain ⟨a₁, a₂, e', hd, h₁, h₂, he', hdmap⟩ := hmap d
  have hfe : SSet.yonedaEquiv.symm e'.edge =
      SSet.yonedaEquiv.symm (fiberTypedEdge χ a d).edge := by
    rw [he', fiberTypedEdge_eq]
    exact readEdge_eq (universalPoint χ a) r_x (fiberReader χ a) _ _ hd _
      (congrArg (SSet.yonedaEquiv.symm d.edge ≫ ·) hr_x)
  obtain ⟨ha, hb, hmk⟩ := homMk_eq_of_simplex_eq e' (fiberTypedEdge χ a d) hfe
  refine ⟨h₁.trans (congrArg HomotopyCategory.mk ha),
    h₂.trans (congrArg HomotopyCategory.mk hb), ?_⟩
  rw [hdmap, hmk]
  exact eqToHom_comp_mid _ _ _ _ _

private theorem universalFiberLift_left_obj
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    (z : HomotopyCategory (modelAt χ a)) :
    D.obj ((mapHomotopyCategory (universalFiberLift (universalPoint χ a))).obj z) = z := by
  induction z using HomotopyCategory.rec with
  | mk z =>
    have H := hobj (SSet.const z ≫ universalFiberLift (universalPoint χ a))
    rw [fiberVertex_lift, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at H
    exact H

/-- `D` is strictly left-inverse on arrows to `mapHomotopyCategory (universalFiberLift _)`,
up to the canonical object equality `universalFiberLift_left_obj`. -/
private theorem universalFiberLift_left_map
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hD : ReadsUniversalFiberEdges χ a D)
    {z₁ z₂ : HomotopyCategory (modelAt χ a)} (ψ : z₁ ⟶ z₂) :
    D.map ((mapHomotopyCategory (universalFiberLift (universalPoint χ a))).map ψ) =
      eqToHom (universalFiberLift_left_obj χ a D hD.1 z₁) ≫ ψ ≫
        eqToHom (universalFiberLift_left_obj χ a D hD.1 z₂).symm := by
  let C := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{v}
    (SSet.yonedaEquiv (universalPoint χ a))).unop
  let : (modelAt χ a).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  induction z₁ using HomotopyCategory.rec with
  | mk v₁ =>
    induction z₂ using HomotopyCategory.rec with
    | mk v₂ =>
      obtain ⟨e_ψ, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
      rw [mapHomotopyCategory_map_homMk]
      obtain ⟨h₁, h₂, hmap⟩ := hD.2 (e_ψ.map (universalFiberLift (universalPoint χ a)))
      have hsimp : SSet.yonedaEquiv.symm
          (fiberTypedEdge χ a (e_ψ.map (universalFiberLift (universalPoint χ a)))).edge =
          SSet.yonedaEquiv.symm e_ψ.edge := by
        rw [fiberTypedEdge_eq, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, fiberEdge_lift]
      obtain ⟨ha, hb, hmk⟩ := homMk_eq_of_simplex_eq _ e_ψ hsimp
      rw [hmap, hmk]
      exact eqToHom_comp_mid _ _ _ _ _

private theorem rightDiagram_value_eq_modelAt
    {s_base : Δ[0] ⟶ ambientOppositeCatInfinity.{v}}
    (hs_base : s_base = universalPoint χ a) :
    rightDiagram.value (straighteningLabel (𝟙 _) ShiftSection.ambientLabel
      (SSet.yonedaEquiv s_base)) = modelAt χ a :=
  (congrArg rightDiagram.value
    ((congrArg (fun y ↦ straighteningLabel (𝟙 _) ShiftSection.ambientLabel
      (SSet.yonedaEquiv y)) hs_base).trans
      (collapsedVertexLabel (universalPoint χ a)))).trans rfl

private def transposedValueChart
    {s_base : Δ[0] ⟶ ambientOppositeCatInfinity.{v}}
    (hs_base : s_base = universalPoint χ a) :
    HomotopyCategory (rightDiagram.value (straighteningLabel (𝟙 _) ShiftSection.ambientLabel
      (SSet.yonedaEquiv s_base))) ⥤ HomotopyCategory (modelAt χ a) :=
  mapHomotopyCategory (eqToHom (rightDiagram_value_eq_modelAt χ a hs_base))

private theorem transposedValueChart_obj
    {s_base : Δ[0] ⟶ ambientOppositeCatInfinity.{v}}
    (hs_base : s_base = universalPoint χ a)
    (v₀ : (rightDiagram.value (straighteningLabel (𝟙 _) ShiftSection.ambientLabel
      (SSet.yonedaEquiv s_base))) _⦋0⦌) :
    (transposedValueChart χ a hs_base).obj (HomotopyCategory.mk v₀) =
      HomotopyCategory.mk ((eqToHom (rightDiagram_value_eq_modelAt χ a hs_base)).app
        (op ⦋0⦌) v₀) :=
  rfl

private theorem transposedValueChart_map_homMk
    {s_base : Δ[0] ⟶ ambientOppositeCatInfinity.{v}}
    (hs_base : s_base = universalPoint χ a)
    {v₁ v₂ : (rightDiagram.value (straighteningLabel (𝟙 _) ShiftSection.ambientLabel
      (SSet.yonedaEquiv s_base))) _⦋0⦌}
    (e₀ : Edge v₁ v₂) :
    homMk (e₀.map (eqToHom (rightDiagram_value_eq_modelAt χ a hs_base))) =
      eqToHom (transposedValueChart_obj χ a hs_base v₁).symm ≫
        (transposedValueChart χ a hs_base).map (homMk e₀) ≫
        eqToHom (transposedValueChart_obj χ a hs_base v₂) := by
  unfold transposedValueChart
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (mapHomotopyCategory_map_homMk
    (eqToHom (rightDiagram_value_eq_modelAt χ a hs_base)) e₀).symm

private theorem readModelPoint_codomain_eq {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}}
    (s : Δ[0] ⟶ Z) (h : s ≫ p = universalPoint χ a) :
    ambientMarkedEvaluation.diagram.presheaf.value
      (straighteningLabel p ShiftSection.ambientLabel (SSet.yonedaEquiv s)) =
    modelAt χ a :=
  (congrArg ambientMarkedEvaluation.diagram.presheaf.value
    (pointLabel (universalPoint χ a) Z s h)).trans rfl

private def readModelPoint {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}}
    (m : Over.mk p ⟶ ambientUniversalProjection.{v})
    (s : Δ[0] ⟶ Z) (h : s ≫ p = universalPoint χ a) : Δ[0] ⟶ modelAt χ a :=
  transposedVertex p ShiftSection.ambientLabel ambientMarkedEvaluation.diagram
    (asUnstraightened m) s ≫
    eqToHom (readModelPoint_codomain_eq χ a s h)

end

section
variable {S Z : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v})
  {q : Z ⟶ S} {f : Z ⟶ pullback ambientUniversalProjection.{v}.hom χ}
  (hf : f ≫ pullback.snd _ χ = q)
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v})
  (hm : m.left = f ≫ pullback.fst _ χ)
  (a : S _⦋0⦌) {A : SSet.{v + 1}} {j : A ⟶ Z} {t : A ⟶ Δ[0]}
  (pb : IsPullback j t q (SSet.const a))

include pb in
private theorem fiberVertexBase (y : Δ[0] ⟶ A) :
    (y ≫ j) ≫ q ≫ χ = universalPoint χ a := by
  rw [Category.assoc, ← Category.assoc j, pb.w, Category.assoc, SSet.const_comp,
    SSet.comp_const, SSet.comp_const]

include hm in
private theorem fiberVertexRead (y : Δ[0] ⟶ A) :
    fiberVertex χ a (y ≫ fiberUniversalLift χ hf a pb) =
      readModelPoint χ a m (y ≫ j) (fiberVertexBase χ a pb y) := by
  unfold readModelPoint
  refine readPoint_eq (universalPoint χ a) (fiberReader χ a) m _ _
    (SSet.comp_const _ _) (fiberVertexBase χ a pb y) ?_
  change (y ≫ fiberUniversalLift χ hf a pb) ≫ pullback.fst _ _ = (y ≫ j) ≫ m.left
  rw [Category.assoc, fiberUniversalLift_fst, Category.assoc y j, hm]

include hm in
private def fiberCornerVertexIso
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    (y : Δ[0] ⟶ A) :
    (fiberCornerFunctor χ hf a pb).obj (HomotopyCategory.mk (SSet.yonedaEquiv y)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readModelPoint χ a m (y ≫ j) (fiberVertexBase χ a pb y))) :=
  eqToIso (universalFiberLift_left_obj χ a D hobj _).symm ≪≫
    D.mapIso ((fiberCornerLiftIso χ hf a pb).app
      (HomotopyCategory.mk (SSet.yonedaEquiv y))) ≪≫
    eqToIso (by
      have H := hobj (y ≫ fiberUniversalLift χ hf a pb)
      rw [fiberVertexRead χ hf m hm a pb y, SSet.yonedaEquiv_comp] at H
      exact H)

include hm in
private theorem fiberCornerObj_right
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    (y₀ : A _⦋0⦌) :
    D.obj ((mapHomotopyCategory (fiberUniversalLift χ hf a pb)).obj (HomotopyCategory.mk y₀)) =
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readModelPoint χ a m (SSet.const y₀ ≫ j)
          (fiberVertexBase χ a pb (SSet.const y₀)))) := by
  have H := hobj (SSet.const y₀ ≫ fiberUniversalLift χ hf a pb)
  rw [fiberVertexRead χ hf m hm a pb (SSet.const y₀), SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const] at H
  exact H

include hm in
private def fiberCornerObjIso
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    (y₀ : A _⦋0⦌) :
    (fiberCornerFunctor χ hf a pb).obj (HomotopyCategory.mk y₀) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readModelPoint χ a m (SSet.const y₀ ≫ j)
          (fiberVertexBase χ a pb (SSet.const y₀)))) :=
  eqToIso (universalFiberLift_left_obj χ a D hobj _).symm ≪≫
    D.mapIso ((fiberCornerLiftIso χ hf a pb).app (HomotopyCategory.mk y₀)) ≪≫
    eqToIso (fiberCornerObj_right χ hf m hm a pb D hobj y₀)

include hm in
private theorem fiberCornerObjIso_eq_vertexIso
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ a t)))
    (y₀ : A _⦋0⦌) :
    fiberCornerObjIso χ hf m hm a pb D hobj y₀ =
      eqToIso (congrArg ((fiberCornerFunctor χ hf a pb).obj ∘ HomotopyCategory.mk)
        (SSet.yonedaEquiv_const y₀).symm) ≪≫
        fiberCornerVertexIso χ hf m hm a pb D hobj (SSet.const y₀) := by
  apply Iso.ext
  dsimp only [fiberCornerVertexIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  have aux (y' : A _⦋0⦌) (hy : y' = y₀)
      (hl : D.obj ((mapHomotopyCategory (universalFiberLift (universalPoint χ a))).obj
        ((fiberCornerFunctor χ hf a pb).obj (HomotopyCategory.mk y'))) =
        (fiberCornerFunctor χ hf a pb).obj (HomotopyCategory.mk y'))
      (hr : D.obj ((mapHomotopyCategory (fiberUniversalLift χ hf a pb)).obj
        (HomotopyCategory.mk y')) =
        HomotopyCategory.mk (SSet.yonedaEquiv
          (readModelPoint χ a m (SSet.const y₀ ≫ j)
            (fiberVertexBase χ a pb (SSet.const y₀))))) :
      (fiberCornerObjIso χ hf m hm a pb D hobj y₀).hom =
        eqToHom (congrArg ((fiberCornerFunctor χ hf a pb).obj ∘ HomotopyCategory.mk) hy.symm) ≫
          (eqToHom hl.symm ≫
            D.map ((fiberCornerLiftIso χ hf a pb).app (HomotopyCategory.mk y')).hom ≫
            eqToHom hr) := by
    subst y'
    dsimp only [fiberCornerObjIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
    rw [eqToHom_refl, Category.id_comp]
  exact aux (SSet.yonedaEquiv (SSet.const y₀)) (SSet.yonedaEquiv_const y₀)
    (universalFiberLift_left_obj χ a D hobj _)
    (by
      have H := hobj (SSet.const y₀ ≫ fiberUniversalLift χ hf a pb)
      rw [fiberVertexRead χ hf m hm a pb (SSet.const y₀), SSet.yonedaEquiv_comp] at H
      exact H)

include pb in
private theorem fiberEdgeBase (d : Δ[1] ⟶ A) :
    (d ≫ j) ≫ q ≫ χ = stdSimplex.σ 0 ≫ universalPoint χ a := by
  rw [Category.assoc, ← Category.assoc j, pb.w, Category.assoc, SSet.const_comp,
    SSet.comp_const, SSet.comp_const]
  exact (SSet.comp_const _ _).symm

private def fiberReadTypedEdge {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂) :
    Edge (SSet.yonedaEquiv (readModelPoint χ a m (SSet.const y₁ ≫ j)
        (fiberVertexBase χ a pb (SSet.const y₁))))
      (SSet.yonedaEquiv (readModelPoint χ a m (SSet.const y₂ ≫ j)
        (fiberVertexBase χ a pb (SSet.const y₂)))) := by
  refine Edge.mk (SSet.yonedaEquiv ((readEdge (universalPoint χ a) m
    (SSet.yonedaEquiv.symm u.edge ≫ j)
    (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm u.edge)) : Δ[1] ⟶ modelAt χ a))) ?_ ?_
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    change stdSimplex.δ (1 : Fin 2) ≫ readEdge (universalPoint χ a) m _ _ = _
    rw [readEdge_source]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge ≫ j =
        SSet.const y₁ ≫ j := by
      rw [← Category.assoc, edge_δ_one u]
    have aux (v : Δ[0] ⟶ Z) (hv : v = SSet.const y₁ ≫ j)
        (ho : v ≫ q ≫ χ = universalPoint χ a) :
        readPoint (universalPoint χ a) m v ho =
          readModelPoint χ a m (SSet.const y₁ ≫ j)
            (fiberVertexBase χ a pb (SSet.const y₁)) := by
      subst v
      unfold readModelPoint
      rfl
    exact aux _ h1 (edgeEndpointOver (universalPoint χ a)
      (SSet.yonedaEquiv.symm u.edge ≫ j)
      (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm u.edge)) 1)
  · rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    change stdSimplex.δ (0 : Fin 2) ≫ readEdge (universalPoint χ a) m _ _ = _
    rw [readEdge_target]
    have h0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u.edge ≫ j =
        SSet.const y₂ ≫ j := by
      rw [← Category.assoc, edge_δ_zero u]
    have aux (v : Δ[0] ⟶ Z) (hv : v = SSet.const y₂ ≫ j)
        (ho : v ≫ q ≫ χ = universalPoint χ a) :
        readPoint (universalPoint χ a) m v ho =
          readModelPoint χ a m (SSet.const y₂ ≫ j)
            (fiberVertexBase χ a pb (SSet.const y₂)) := by
      subst v
      unfold readModelPoint
      rfl
    exact aux _ h0 (edgeEndpointOver (universalPoint χ a)
      (SSet.yonedaEquiv.symm u.edge ≫ j)
      (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm u.edge)) 0)

private theorem fiberReadTypedEdge_eq {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂) :
    SSet.yonedaEquiv.symm (fiberReadTypedEdge χ m a pb u).edge =
      readEdge (universalPoint χ a) m (SSet.yonedaEquiv.symm u.edge ≫ j)
        (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm u.edge)) :=
  Equiv.symm_apply_apply _ _

include hm in
/-- Arrow agreement for `fiberCornerFunctor` on any edge `u` of `A`, using the
exact chart `fiberCornerObjIso` induced by `fiberCornerLiftIso` and `D`. -/
private theorem fiberCornerFunctor_map_homMk
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hD : ReadsUniversalFiberEdges χ a D)
    {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂) :
    (fiberCornerFunctor χ hf a pb).map (homMk u) ≫
        (fiberCornerObjIso χ hf m hm a pb D hD.1 y₂).hom =
      (fiberCornerObjIso χ hf m hm a pb D hD.1 y₁).hom ≫
        homMk (fiberReadTypedEdge χ m a pb u) := by
  let Φ := fiberCornerFunctor χ hf a pb
  let L_x := mapHomotopyCategory (universalFiberLift (universalPoint χ a))
  let α := fiberCornerLiftIso χ hf a pb
  let R_lift := mapHomotopyCategory (fiberUniversalLift χ hf a pb)
  dsimp only [fiberCornerObjIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  have hleft : Φ.map (homMk u) ≫
      eqToHom (universalFiberLift_left_obj χ a D hD.1 (Φ.obj (.mk y₂))).symm =
      eqToHom (universalFiberLift_left_obj χ a D hD.1 (Φ.obj (.mk y₁))).symm ≫
        D.map (L_x.map (Φ.map (homMk u))) :=
    swap_left_eqToHom (Φ.map (homMk u)) (D.map (L_x.map (Φ.map (homMk u))))
      (universalFiberLift_left_obj χ a D hD.1 (Φ.obj (.mk y₁)))
      (universalFiberLift_left_obj χ a D hD.1 (Φ.obj (.mk y₂)))
      (universalFiberLift_left_map χ a D hD (Φ.map (homMk u)))
  rw [← Category.assoc (Φ.map (homMk u)), hleft, Category.assoc, ← Category.assoc (D.map _),
    ← D.map_comp]
  have hnat : L_x.map (Φ.map (homMk u)) ≫ (α.app (.mk y₂)).hom =
      (α.app (.mk y₁)).hom ≫ R_lift.map (homMk u) :=
    α.hom.naturality (homMk u)
  rw [hnat, D.map_comp, Category.assoc, Category.assoc, Category.assoc]
  apply congrArg (eqToHom _ ≫ ·)
  apply congrArg (D.map _ ≫ ·)
  obtain ⟨h₁, h₂, hmap⟩ := hD.2 (u.map (fiberUniversalLift χ hf a pb))
  have hrmap : D.map (R_lift.map (homMk u)) =
      D.map (homMk (u.map (fiberUniversalLift χ hf a pb))) :=
    congrArg D.map (mapHomotopyCategory_map_homMk (fiberUniversalLift χ hf a pb) u)
  have hsimp : SSet.yonedaEquiv.symm
      (fiberTypedEdge χ a (u.map (fiberUniversalLift χ hf a pb))).edge =
      SSet.yonedaEquiv.symm (fiberReadTypedEdge χ m a pb u).edge := by
    rw [fiberTypedEdge_eq, fiberReadTypedEdge_eq, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact fiberUniversalLift_readEdge χ a hf m hm pb (SSet.yonedaEquiv.symm u.edge)
  obtain ⟨ha, hb, hmk⟩ := homMk_eq_of_simplex_eq _ _ hsimp
  rw [hrmap, hmap, hmk]
  exact eqToHom_right_cancel _ _ _ _ _ _ _

include hm in
-- The mapped edge is transported across both fiber chart isomorphisms.
set_option maxHeartbeats 400000 in
/-- Compare `(fiberCornerFunctor χ hf a pb).map (homMk u)` directly with the homotopy
class of `transposedFiberEdge` over any base vertex `s_base` equal to `universalPoint χ a`,
casting endpoints with the very same chart `fiberCornerObjIso`. -/
private theorem fiberCornerFunctor_transposedFiberEdge
    (D : HomotopyCategory (pullback ambientUniversalProjection.{v}.hom (universalPoint χ a)) ⥤
      HomotopyCategory (modelAt χ a))
    (hD : ReadsUniversalFiberEdges χ a D)
    {y₁ y₂ : A _⦋0⦌} (u : Edge y₁ y₂)
    {f_Z : Δ[1] ⟶ Z} (hf_Z : f_Z = SSet.yonedaEquiv.symm (u.map j).edge)
    {s_base : Δ[0] ⟶ ambientOppositeCatInfinity.{v}}
    (hs_base : s_base = universalPoint χ a)
    (hf_over : f_Z ≫ q ≫ χ = stdSimplex.σ 0 ≫ s_base)
    {m' : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{v}.diagram}
    (hm' : m' = asUnstraightened m) :
    ArrowChartAgreement
      (fiberCornerFunctor χ hf a pb)
      (transposedValueChart χ a hs_base)
      (homMk u)
      (fiberCornerObjIso χ hf m hm a pb D hD.1 y₁)
      (fiberCornerObjIso χ hf m hm a pb D hD.1 y₂)
      (homMk (transposedFiberEdge (q ≫ χ) ShiftSection.ambientLabel
        ambientMarkedEvaluation.diagram m' f_Z s_base hf_over)) := by
  let u_trans := transposedFiberEdge (q ≫ χ) ShiftSection.ambientLabel
    ambientMarkedEvaluation.diagram m' f_Z s_base hf_over
  let ι := eqToHom (rightDiagram_value_eq_modelAt χ a hs_base)
  have hsimp : SSet.yonedaEquiv.symm (fiberReadTypedEdge χ m a pb u).edge =
      SSet.yonedaEquiv.symm (u_trans.map ι).edge := by
    rw [fiberReadTypedEdge_eq, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have hu_eq : u_trans.edge =
        (transposedFiberEdge (q ≫ χ) ShiftSection.ambientLabel
          ambientMarkedEvaluation.diagram (asUnstraightened m) f_Z s_base hf_over).edge :=
      transposedFiberEdge_of_eq_asUnstraightened m hm' f_Z s_base hf_over
    rw [hu_eq]
    have hfz : SSet.yonedaEquiv.symm u.edge ≫ j = f_Z := by
      rw [hf_Z, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have ho' : f_Z ≫ q ≫ χ = stdSimplex.σ 0 ≫ universalPoint χ a :=
      hf_over.trans (congrArg (stdSimplex.σ 0 ≫ ·) hs_base)
    have hre : readEdge (universalPoint χ a) m (SSet.yonedaEquiv.symm u.edge ≫ j)
        (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm u.edge)) =
        readEdge (universalPoint χ a) m f_Z ho' :=
      readEdge_eq (universalPoint χ a) m m _ _ _ _ (congrArg (· ≫ m.left) hfz)
    rw [hre]
    unfold readEdge
    have hb := transposedFiberEdge_base_eq ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram (asUnstraightened m) f_Z hs_base hf_over ho'
    have hι_eq : eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value
          (congrArg (fun y ↦ straighteningLabel (𝟙 _) ShiftSection.ambientLabel
            (SSet.yonedaEquiv y)) hs_base)) ≫
        eqToHom (congrArg ambientMarkedEvaluation.diagram.presheaf.value
          (collapsedVertexLabel (universalPoint χ a))) = ι :=
      eqToHom_trans _ _
    rw [← hι_eq, ← Category.assoc]
    exact congrArg (· ≫ _) hb.symm
  obtain ⟨ha, hb, hmk⟩ := homMk_eq_of_simplex_eq (fiberReadTypedEdge χ m a pb u)
    (u_trans.map ι) hsimp
  exact ArrowChartAgreement.mk
    (fiberCornerFunctor_map_homMk χ hf m hm a pb D hD u)
    (congrArg HomotopyCategory.mk ha)
    (congrArg HomotopyCategory.mk hb)
    hmk
    (transposedValueChart_obj χ a hs_base _)
    (transposedValueChart_obj χ a hs_base _)
    (transposedValueChart_map_homMk χ a hs_base u_trans)

end

section
variable {Z : SSet.{v + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{v})
  (m' : Over.mk p ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
    ambientMarkedEvaluation.{v}.diagram)
  (f_col g_col d_col : Δ[1] ⟶ Z)
  (s_col : Δ[0] ⟶ ambientOppositeCatInfinity.{v})

/-- Packaged substitution of an arrow `w_y` (mapped by `Φ` under chart `iso₁, iso₂`)
into `CellVertical.VerticalClass.upperFace`. -/
private def VerticalUpperFaceSubstituted
    {C M : Type*} [Category* C] [Category* M]
    (Φ : C ⥤ M)
    (F_chart : HomotopyCategory (rightDiagram.value
      (straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv s_col))) ⥤ M)
    {y₁ y₂ : C} (w_y : y₁ ⟶ y₂)
    {d₁ d₂ : M} (iso₁ : Φ.obj y₁ ≅ d₁) (iso₂ : Φ.obj y₂ ≅ d₂) : Prop :=
  let v_col := straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv s_col)
  ∃ (hf_col : f_col ≫ p = stdSimplex.σ 0 ≫ s_col)
    (hg_col : straighteningEdgeLabel p ShiftSection.ambientLabel g_col = v_col)
    (hd_col : straighteningEdgeLabel p ShiftSection.ambientLabel d_col = v_col),
    let u_trans := transposedFiberEdge p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram m' f_col s_col hf_col
    let j_edge := mixedEdge p m' g_col hg_col
    let l_edge := mixedEdge p m' d_col hd_col
    ArrowChartAgreement Φ F_chart w_y iso₁ iso₂ (homMk u_trans) ∧
    ∃ hs ht hm_col,
      ∀ {N : SSet.{v}}
        (E : M ⥤ HomotopyCategory N),
        UpperFaceSubstituted Φ F_chart w_y iso₁ iso₂
          (homMk u_trans) (homMk (j_edge.ofEq hm_col rfl)) (homMk (l_edge.ofEq hs ht)) E

-- Substitution reduces both composites of the vertical face in the chart.
set_option maxHeartbeats 400000 in
private theorem verticalUpperFaceSubstituted_of_chartAgreement
    (hv : VerticalClass p m' f_col g_col d_col s_col)
    {C M : Type*} [Category* C] [Category* M]
    (Φ : C ⥤ M)
    (F_chart : HomotopyCategory (rightDiagram.value
      (straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv s_col))) ⥤ M)
    {y₁ y₂ : C} (w_y : y₁ ⟶ y₂)
    {d₁ d₂ : M} (iso₁ : Φ.obj y₁ ≅ d₁) (iso₂ : Φ.obj y₂ ≅ d₂)
    (hagr : ∀ hf_col : f_col ≫ p = stdSimplex.σ 0 ≫ s_col,
      ArrowChartAgreement Φ F_chart w_y iso₁ iso₂
        (homMk (transposedFiberEdge p ShiftSection.ambientLabel
          ambientMarkedEvaluation.diagram m' f_col s_col hf_col))) :
    VerticalUpperFaceSubstituted p m' f_col g_col d_col s_col
      Φ F_chart w_y iso₁ iso₂ := by
  obtain ⟨hf_col, hg_col, hd_col, hs, ht, hm_col, hupper⟩ := VerticalClass.upperFace p m' hv
  have ha := hagr hf_col
  exact ⟨hf_col, hg_col, hd_col, ha, hs, ht, hm_col, fun E ↦
    ha.upperFaceSubstituted E (fun last diagonal upper ↦
      hupper (F_chart ⋙ E) last diagonal upper)⟩

private theorem VerticalClass.over
    (hv : VerticalClass p m' f_col g_col d_col s_col) :
    f_col ≫ p = stdSimplex.σ 0 ≫ s_col :=
  hv.choose

end

/-! ### Specialization to `rowCornerFunctor`, `LiftedCell`, and `CellVertical.VerticalClass.upperFace` -/

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
  {f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ}
  (hf : f ≫ pullback.snd _ χ = q)
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
  (hm : m.left = f ≫ pullback.fst _ χ)

private theorem rowEdgeBase (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (d : Δ[1] ⟶ correspondenceFiber g i) :
    (d ≫ intoTotal q e k g i) ≫ q ≫ χ =
      stdSimplex.σ 0 ≫ universalPoint χ (node e k i) :=
  fiberEdgeBase χ (node e k i) (rowPoint q e k g w i) d

include hm in
/-- Pullback version of `ClassifierEdgeUnit.transposedFiberEdge_universalFiberInclusion` on the
row correspondence lifts of `CellCorners.cellCorners`. -/
private theorem rowEdgeRead (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (d : Δ[1] ⟶ correspondenceFiber g i) :
    fiberEdge χ (node e k i) (d ≫ rowUniversalLift q e χ hf k g w i) =
      readEdge (universalPoint χ (node e k i)) m (d ≫ intoTotal q e k g i)
        (rowEdgeBase q e χ k g w i d) :=
  fiberUniversalLift_readEdge χ (node e k i) hf m hm (rowPoint q e k g w i) d

include hm in
private def rowCornerVertexIso (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ (node e k i) t)))
    (y : Δ[0] ⟶ correspondenceFiber g i) :
    (rowCornerFunctor q e χ hf k g w i).obj (HomotopyCategory.mk (SSet.yonedaEquiv y)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readModelPoint χ (node e k i) m (y ≫ intoTotal q e k g i)
          (fiberVertexBase χ (node e k i) (rowPoint q e k g w i) y))) :=
  fiberCornerVertexIso χ hf m hm (node e k i) (rowPoint q e k g w i) D hobj y

include hm in
private def rowCornerObjIso (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ (node e k i) t)))
    (y₀ : (correspondenceFiber g i) _⦋0⦌) :
    (rowCornerFunctor q e χ hf k g w i).obj (HomotopyCategory.mk y₀) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv
        (readModelPoint χ (node e k i) m
          (SSet.const y₀ ≫ intoTotal q e k g i)
          (fiberVertexBase χ (node e k i) (rowPoint q e k g w i) (SSet.const y₀)))) :=
  fiberCornerObjIso χ hf m hm (node e k i) (rowPoint q e k g w i) D hobj y₀

include hm in
private theorem rowCornerObjIso_eq_vertexIso (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ (node e k i) t)))
    (y₀ : (correspondenceFiber g i) _⦋0⦌) :
    rowCornerObjIso q e χ hf m hm k g w i D hobj y₀ =
      eqToIso (congrArg ((rowCornerFunctor q e χ hf k g w i).obj ∘ HomotopyCategory.mk)
        (SSet.yonedaEquiv_const y₀).symm) ≪≫
        rowCornerVertexIso q e χ hf m hm k g w i D hobj (SSet.const y₀) :=
  fiberCornerObjIso_eq_vertexIso χ hf m hm (node e k i) (rowPoint q e k g w i) D hobj y₀

include hm in
private theorem rowCornerFunctor_map_homMk (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (w : g = pullback.snd q (row e k)) (i : Fin 2)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e k i))) ⥤ HomotopyCategory (modelAt χ (node e k i)))
    (hD : ReadsUniversalFiberEdges χ (node e k i) D)
    {y₁ y₂ : (correspondenceFiber g i) _⦋0⦌} (u : Edge y₁ y₂) :
    (rowCornerFunctor q e χ hf k g w i).map (homMk u) ≫
        (rowCornerObjIso q e χ hf m hm k g w i D hD.1 y₂).hom =
      (rowCornerObjIso q e χ hf m hm k g w i D hD.1 y₁).hom ≫
        homMk (fiberReadTypedEdge χ m (node e k i) (rowPoint q e k g w i) u) :=
  fiberCornerFunctor_map_homMk χ hf m hm (node e k i) (rowPoint q e k g w i) D hD u

private theorem columnZeroBase_eq :
    stdSimplex.δ (1 : Fin 2) ≫ column e 0 ≫ χ = universalPoint χ (node e 0 0) := by
  rw [stdSimplex.δ_one_eq_const, ← Category.assoc]
  change (pt 0 ≫ column e 0) ≫ χ = _
  rw [← corner e 0 0, pt, SSet.const_comp, SSet.const_comp]

include hm in
/-- Packaged arrow agreement between `rowCornerFunctor` at `(0, 0)` on `w_y`
(e.g. `homMk u` or `w.app (HomotopyCategory.mk y)` from `LiftedCell`)
and the class of `transposedFiberEdge` in `CellVertical.VerticalClass.upperFace`,
with endpoints cast by the exact chart `rowCornerObjIso`. -/
private def UpperFaceCornerAgreement
    (m' : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{u + 1}.diagram)
    (g₀ : pullback q (row e 0) ⟶ Δ[1]) (hw : g₀ = pullback.snd q (row e 0))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ (node e 0 0) t)))
    {y₁ y₂ : (correspondenceFiber g₀ 0) _⦋0⦌}
    (w_y : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂)
    (f_col : Δ[1] ⟶ Z)
    (s_col : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1})
    (hs_col : s_col = universalPoint χ (node e 0 0))
    (hf_col : f_col ≫ (q ≫ χ) = stdSimplex.σ 0 ≫ s_col) : Prop :=
  ArrowChartAgreement
    (rowCornerFunctor q e χ hf 0 g₀ hw 0)
    (transposedValueChart χ (node e 0 0) hs_col)
    w_y
    (rowCornerObjIso q e χ hf m hm 0 g₀ hw 0 D hobj y₁)
    (rowCornerObjIso q e χ hf m hm 0 g₀ hw 0 D hobj y₂)
    (homMk (transposedFiberEdge (q ≫ χ) ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram m' f_col s_col hf_col))

include hm in
/-- Prove `UpperFaceCornerAgreement` for any `hf_col` witness on the `(0, 0)` corner. -/
private theorem upperFaceCornerAgreement
    {m' : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{u + 1}.diagram}
    (hm' : m' = asUnstraightened m)
    (g₀ : pullback q (row e 0) ⟶ Δ[1]) (hw : g₀ = pullback.snd q (row e 0))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    {y₁ y₂ : (correspondenceFiber g₀ 0) _⦋0⦌} (u : Edge y₁ y₂)
    (w_y : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂)
    (hu : homMk u = w_y)
    {f_col : Δ[1] ⟶ Z}
    (hf_eq : f_col = SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 g₀ 0)).edge)
    {s_col : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hs_col : s_col = universalPoint χ (node e 0 0))
    (hf_col : f_col ≫ (q ≫ χ) = stdSimplex.σ 0 ≫ s_col) :
    UpperFaceCornerAgreement q e χ hf m hm m' g₀ hw D hD.1 w_y f_col s_col hs_col hf_col :=
  ArrowChartAgreement.of_hom_eq
    (fiberCornerFunctor_transposedFiberEdge χ hf m hm (node e 0 0)
      (rowPoint q e 0 g₀ hw 0) D hD u hf_eq hs_col hf_col hm')
    hu

include hm in
/-- Substitute `rowCornerFunctor` on `w_y` (with `homMk u = w_y`) directly into
`CellVertical.VerticalClass.upperFace` using the exact chart `rowCornerObjIso`. -/
private theorem upperFace_iff_of_verticalClass
    {m' : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{u + 1}.diagram}
    (hm' : m' = asUnstraightened m)
    (g₀ : pullback q (row e 0) ⟶ Δ[1]) (hw : g₀ = pullback.snd q (row e 0))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    {y₁ y₂ : (correspondenceFiber g₀ 0) _⦋0⦌} (u : Edge y₁ y₂)
    (w_y : HomotopyCategory.mk y₁ ⟶ HomotopyCategory.mk y₂)
    (hu : homMk u = w_y)
    {f_col g_col d_col : Δ[1] ⟶ Z}
    (hf_eq : f_col = SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 g₀ 0)).edge)
    {s_col : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hs_col : s_col = universalPoint χ (node e 0 0))
    (hv : VerticalClass (q ≫ χ) m' f_col g_col d_col s_col) :
    VerticalUpperFaceSubstituted (q ≫ χ) m' f_col g_col d_col s_col
      (rowCornerFunctor q e χ hf 0 g₀ hw 0)
      (transposedValueChart χ (node e 0 0) hs_col)
      w_y
      (rowCornerObjIso q e χ hf m hm 0 g₀ hw 0 D hD.1 y₁)
      (rowCornerObjIso q e χ hf m hm 0 g₀ hw 0 D hD.1 y₂) :=
  verticalUpperFaceSubstituted_of_chartAgreement (q ≫ χ) m' f_col g_col d_col s_col hv
    (rowCornerFunctor q e χ hf 0 g₀ hw 0)
    (transposedValueChart χ (node e 0 0) hs_col)
    w_y
    (rowCornerObjIso q e χ hf m hm 0 g₀ hw 0 D hD.1 y₁)
    (rowCornerObjIso q e χ hf m hm 0 g₀ hw 0 D hD.1 y₂)
    (upperFaceCornerAgreement q e χ hf m hm hm' g₀ hw D hD u w_y hu hf_eq hs_col)

include hm in
/-- Specialization of `upperFaceCornerAgreement` to `w.app (HomotopyCategory.mk y)`
of `transportCell` from `CellVertical.cellVertical`. -/
private theorem rowCornerFunctor_upperFace
    {m' : Over.mk (q ≫ χ) ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
      ambientMarkedEvaluation.{u + 1}.diagram}
    (hm' : m' = asUnstraightened m)
    (P : top q e ⟶ pullback q (row e 1))
    (r : pullback q (row e 1) ⟶ Δ[1])
    (hw : P ≫ r = pullback.snd q (row e 0))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (hfr : IsCartesianFibration r) (hfr' : IsCartesianFibration (P ≫ r))
    {R : correspondenceFiber r 1 ⟶ correspondenceFiber r 0}
    {R' : correspondenceFiber (P ≫ r) 1 ⟶ correspondenceFiber (P ≫ r) 0}
    (hr : (strictIntervalCorrespondence r).IsAssociatedRight R)
    (hr' : (strictIntervalCorrespondence (P ≫ r)).IsAssociatedRight R')
    (adj : ∀ i, Σ G : VerticalRight P r i,
      mapHomotopyCategory (correspondenceFiberMap P r i) ⊣
        mapHomotopyCategory G)
    (y : (correspondenceFiber r 1) _⦋0⦌)
    (u : Edge (R'.app (op ⦋0⦌) ((adj 1).1.app (op ⦋0⦌) y))
      ((adj 0).1.app (op ⦋0⦌) (R.app (op ⦋0⦌) y)))
    (hu : homMk u =
      (transportCell P r hfr hfr' hr hr' (adj 0).2 (adj 1).2).app
        (HomotopyCategory.mk y))
    {g_col d_col : Δ[1] ⟶ Z}
    (hv : VerticalClass (q ≫ χ) m'
      (SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge)
      g_col d_col (stdSimplex.δ 1 ≫ column e 0 ≫ χ)) :
    ∃ (hf_col : SSet.yonedaEquiv.symm
          (u.map (intoTotal q e 0 (P ≫ r) 0)).edge ≫ (q ≫ χ) =
        stdSimplex.σ 0 ≫ stdSimplex.δ (1 : Fin 2) ≫ column e 0 ≫ χ),
      UpperFaceCornerAgreement q e χ hf m hm m' (P ≫ r) hw D hD.1
        ((transportCell P r hfr hfr' hr hr' (adj 0).2 (adj 1).2).app
          (HomotopyCategory.mk y))
        (SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge)
        (stdSimplex.δ 1 ≫ column e 0 ≫ χ)
        (columnZeroBase_eq e χ) hf_col := by
  let hf_col := VerticalClass.over (q ≫ χ) m' _ _ _ _ hv
  exact ⟨hf_col, upperFaceCornerAgreement q e χ hf m hm hm' (P ≫ r) hw D hD u _ hu
    rfl (columnZeroBase_eq e χ) hf_col⟩

include hm in
/-- Packaged componentwise witness for a lifted cell square `L` over `square e`,
keeping `(P, r, R, R', adj)` parametric so `verticalAdjunction` and `rightTransport`
are never unfolded during statement elaboration. -/
private def LiftedUpperFaceComponent
    (P : top q e ⟶ pullback q (row e 1))
    (r : pullback q (row e 1) ⟶ Δ[1])
    (hw : P ≫ r = pullback.snd q (row e 0))
    (hfr : IsCartesianFibration r) (hfr' : IsCartesianFibration (P ≫ r))
    {R : correspondenceFiber r 1 ⟶ correspondenceFiber r 0}
    {R' : correspondenceFiber (P ≫ r) 1 ⟶ correspondenceFiber (P ≫ r) 0}
    (hr : (strictIntervalCorrespondence r).IsAssociatedRight R)
    (hr' : (strictIntervalCorrespondence (P ≫ r)).IsAssociatedRight R')
    (adj : ∀ i, Σ G : VerticalRight P r i,
      mapHomotopyCategory (correspondenceFiberMap P r i) ⊣ mapHomotopyCategory G)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hobj : ∀ t, D.obj (HomotopyCategory.mk (SSet.yonedaEquiv t)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (fiberVertex χ (node e 0 0) t)))
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z) : Prop :=
  let y₁ := R'.app (op ⦋0⦌) ((adj 1).1.app (op ⦋0⦌) y)
  let y₂ := (adj 0).1.app (op ⦋0⦌) (R.app (op ⦋0⦌) y)
  let w_cell := transportCell P r hfr hfr' hr hr' (adj 0).2 (adj 1).2
  ∃ (u : Edge y₁ y₂)
    (j : Edge ((intoTotal q e 0 (P ≫ r) 0).app (op ⦋0⦌) y₂)
      ((intoTotal q e 1 r 0).app (op ⦋0⦌) (R.app (op ⦋0⦌) y)))
    (hf_col : SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge ≫ (q ≫ χ) =
      stdSimplex.σ 0 ≫ stdSimplex.δ (1 : Fin 2) ≫ column e 0 ≫ χ),
    homMk u = w_cell.app (HomotopyCategory.mk y) ∧
    IsCartesianEdge q (SSet.yonedaEquiv.symm j.edge) ∧
    MixedBoundary (q ≫ χ) (asUnstraightened m) (lowerTriangle ≫ L) ∧
    VerticalClass (q ≫ χ) (asUnstraightened m)
      (SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge)
      (SSet.yonedaEquiv.symm j.edge) (stdSimplex.δ 2 ≫ lowerTriangle ≫ L)
      (stdSimplex.δ 1 ≫ column e 0 ≫ χ) ∧
    UpperFaceCornerAgreement q e χ hf m hm (asUnstraightened m) (P ≫ r) hw D hobj
      (w_cell.app (HomotopyCategory.mk y))
      (SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge)
      (stdSimplex.δ 1 ≫ column e 0 ≫ χ)
      (columnZeroBase_eq e χ) hf_col

include hm in
private theorem liftedUpperFaceComponent_of_liftedComponent
    (P : top q e ⟶ pullback q (row e 1))
    (r : pullback q (row e 1) ⟶ Δ[1])
    (hw : P ≫ r = pullback.snd q (row e 0))
    (hfr : IsCartesianFibration r) (hfr' : IsCartesianFibration (P ≫ r))
    {R : correspondenceFiber r 1 ⟶ correspondenceFiber r 0}
    {R' : correspondenceFiber (P ≫ r) 1 ⟶ correspondenceFiber (P ≫ r) 0}
    (hr : (strictIntervalCorrespondence r).IsAssociatedRight R)
    (hr' : (strictIntervalCorrespondence (P ≫ r)).IsAssociatedRight R')
    (adj : ∀ i, Σ G : VerticalRight P r i,
      mapHomotopyCategory (correspondenceFiberMap P r i) ⊣ mapHomotopyCategory G)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (J : ∀ i, correspondenceFiber r i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (hcomp : LiftedComponent P r hfr hfr' hr hr' adj q e
      (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L) :
    LiftedUpperFaceComponent q e χ hf m hm P r hw hfr hfr' hr hr' adj D hD.1 y L := by
  obtain ⟨u, j, hu, _, cj, mb, hv⟩ :=
    cellVertical P r hfr hfr' hr hr' adj q e χ m
      (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L hcomp
  obtain ⟨hf_col, hagr⟩ :=
    rowCornerFunctor_upperFace q e χ hf m hm (m' := asUnstraightened m) rfl
      P r hw D hD hfr hfr' hr hr' adj y u hu hv
  exact ⟨u, j, hf_col, hu, cj, mb, hv, hagr⟩

include hm in
/-- Extract the full `CellVertical.VerticalClass.upperFace` substitution with
`rowCornerFunctor` on `w.app (HomotopyCategory.mk y)` from `LiftedUpperFaceComponent`. -/
private theorem LiftedUpperFaceComponent.upperFaceSubstituted
    (P : top q e ⟶ pullback q (row e 1))
    (r : pullback q (row e 1) ⟶ Δ[1])
    (hw : P ≫ r = pullback.snd q (row e 0))
    (hfr : IsCartesianFibration r) (hfr' : IsCartesianFibration (P ≫ r))
    {R : correspondenceFiber r 1 ⟶ correspondenceFiber r 0}
    {R' : correspondenceFiber (P ≫ r) 1 ⟶ correspondenceFiber (P ≫ r) 0}
    (hr : (strictIntervalCorrespondence r).IsAssociatedRight R)
    (hr' : (strictIntervalCorrespondence (P ≫ r)).IsAssociatedRight R')
    (adj : ∀ i, Σ G : VerticalRight P r i,
      mapHomotopyCategory (correspondenceFiberMap P r i) ⊣ mapHomotopyCategory G)
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint χ (node e 0 0))) ⥤ HomotopyCategory (modelAt χ (node e 0 0)))
    (hD : ReadsUniversalFiberEdges χ (node e 0 0) D)
    (y : (correspondenceFiber r 1) _⦋0⦌) (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    (hL : LiftedUpperFaceComponent q e χ hf m hm P r hw hfr hfr' hr hr' adj D hD.1 y L) :
    let y₁ := R'.app (op ⦋0⦌) ((adj 1).1.app (op ⦋0⦌) y)
    let y₂ := (adj 0).1.app (op ⦋0⦌) (R.app (op ⦋0⦌) y)
    let w_cell := transportCell P r hfr hfr' hr hr' (adj 0).2 (adj 1).2
    ∃ (u : Edge y₁ y₂)
      (j : Edge ((intoTotal q e 0 (P ≫ r) 0).app (op ⦋0⦌) y₂)
        ((intoTotal q e 1 r 0).app (op ⦋0⦌) (R.app (op ⦋0⦌) y))),
      homMk u = w_cell.app (HomotopyCategory.mk y) ∧
      VerticalUpperFaceSubstituted (q ≫ χ) (asUnstraightened m)
        (SSet.yonedaEquiv.symm (u.map (intoTotal q e 0 (P ≫ r) 0)).edge)
        (SSet.yonedaEquiv.symm j.edge) (stdSimplex.δ 2 ≫ lowerTriangle ≫ L)
        (stdSimplex.δ 1 ≫ column e 0 ≫ χ)
        (rowCornerFunctor q e χ hf 0 (P ≫ r) hw 0)
        (transposedValueChart χ (node e 0 0) (columnZeroBase_eq e χ))
        (w_cell.app (HomotopyCategory.mk y))
        (rowCornerObjIso q e χ hf m hm 0 (P ≫ r) hw 0 D hD.1 y₁)
        (rowCornerObjIso q e χ hf m hm 0 (P ≫ r) hw 0 D hD.1 y₂) := by
  obtain ⟨u, j, _, hu, _, _, hv, _⟩ := hL
  exact ⟨u, j, hu, upperFace_iff_of_verticalClass q e χ hf m hm rfl (P ≫ r) hw D hD u _ hu
    rfl (columnZeroBase_eq e χ) hv⟩

end

/-- Full pullback and upper-face comparison on the actual classifier `(f, m)` of
`CellCorners.cellCorners` and lifted components of `LiftedCell.liftedCell`. -/
private theorem cellCorners_liftedCell_upperFace
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H))
    (D : HomotopyCategory (pullback ambientUniversalProjection.{u + 1}.hom
        (universalPoint (inverseImages X) (node e 0 0))) ⥤
      HomotopyCategory (modelAt (inverseImages X) (node e 0 0)))
    (hD : ReadsUniversalFiberEdges (inverseImages X) (node e 0 0) D) :
    let χ := inverseImages X
    let P := transport q e H h
    let r := pullback.snd q (row e 1)
    let hfr : IsCartesianFibration r :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hfr' : IsCartesianFibration (P ≫ r) := by
      unfold P r
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hc
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (hf : f ≫ pullback.snd _ χ = q) (hm : m.left = f ≫ pullback.fst _ χ),
      SimplicialMap.IsCategoricalEquivalence f ∧
      (rowCornerFunctor q e χ hf 0 (P ≫ r) (transport_proj q e H h) 0).IsEquivalence ∧
      ∀ y : (correspondenceFiber r 1) _⦋0⦌,
        ∃ L : Δ[1] ⊗ Δ[1] ⟶ Z,
          L ≫ q = square e ∧
          CartesianSides q L ∧
          LiftedUpperFaceComponent q e χ hf m hm P r (transport_proj q e H h) hfr hfr'
            (rightTransport r hfr).choose_spec
            (rightTransport (P ≫ r) hfr').choose_spec a D hD.1 y L := by
  intro χ P r hfr hfr' a
  obtain ⟨f, m, hf, he, hm, _, _, _, hrow₀⟩ := cellCorners X q hq.1 hclass e H h
  obtain ⟨J, _, hlifts⟩ := liftedCell q e hq H h h₀ hc
  refine ⟨f, m, hf, hm, he, (hrow₀ 0).1, fun y ↦ ?_⟩
  obtain ⟨L, hLq, hsides, hcomp⟩ := hlifts y
  exact ⟨L, hLq, hsides,
    liftedUpperFaceComponent_of_liftedComponent q e χ hf m hm P r (transport_proj q e H h)
      hfr hfr' (rightTransport r hfr).choose_spec
      (rightTransport (P ≫ r) hfr').choose_spec a D hD J y L hcomp⟩

/-! ### Moving witnesses -/

-- Both rows of `CellCorners.cellCorners`, including the transported row projection.
example (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsCartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2}) (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e) :
    let χ := inverseImages X
    let r := pullback.snd q (row e 1)
    let P := transport q e H h
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (hf : f ≫ pullback.snd _ χ = q),
      m.left = f ≫ pullback.fst _ χ ∧
      (∀ i d, fiberEdge χ (node e 1 i) (d ≫ rowUniversalLift q e χ hf 1 r rfl i) =
        readEdge _ m (d ≫ intoTotal q e 1 r i) (rowEdgeBase q e χ 1 r rfl i d)) ∧
      (∀ i d, fiberEdge χ (node e 0 i)
          (d ≫ rowUniversalLift q e χ hf 0 (P ≫ r) (transport_proj q e H h) i) =
        readEdge _ m (d ≫ intoTotal q e 0 (P ≫ r) i)
          (rowEdgeBase q e χ 0 (P ≫ r) (transport_proj q e H h) i d)) := by
  intro χ r P
  obtain ⟨f, m, hf, _, hm, _⟩ := cellCorners X q hq hclass e H h
  exact ⟨f, m, hf, hm, rowEdgeRead q e χ hf m hm 1 r rfl,
    rowEdgeRead q e χ hf m hm 0 (P ≫ r) (transport_proj q e H h)⟩

-- Moving non-degenerate arrow witness on the walking arrow Δ[1]:
-- `fiberEdge` recovers a non-degenerate edge with distinct source and target vertices.
example :
    let C₁ : SmallQuasicategory.{0} := ⟨(Δ[1] : SSet.{0}), inferInstance⟩
    let b : (ambientOppositeCatInfinity.{0}) _⦋0⦌ :=
      (coherentNerveVertexEquiv ambientOppositeQuasicategories.{0}).symm (op C₁)
    let χ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0} := SSet.const b
    let a := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    ∃ d : (Δ[1] : SSet.{1}) ⟶ pullback ambientUniversalProjection.{0}.hom (universalPoint χ a),
      stdSimplex.δ (1 : Fin 2) ≫ fiberEdge χ a d ≠
        stdSimplex.δ (0 : Fin 2) ≫ fiberEdge χ a d := by
  intro C₁ b χ a
  have hmodel : modelAt χ a = (SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}) := by
    have hc : (SSet.const (χ.app (op ⦋0⦌) a) : Δ[0] ⟶ _) = SSet.const b :=
      (SSet.const_comp a χ).symm.trans (SSet.comp_const (SSet.const a) b)
    dsimp only [modelAt]
    rw [hc, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
  have hex : ∃ s : (Δ[1] : SSet.{1}) ⟶ modelAt χ a,
      stdSimplex.δ (1 : Fin 2) ≫ s ≠ stdSimplex.δ (0 : Fin 2) ≫ s := by
    rw [hmodel]
    let e₀ : ((SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0})) _⦋1⦌ :=
      ULift.up (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    refine ⟨SSet.yonedaEquiv.symm e₀, fun w ↦ ?_⟩
    have h1 := stdSimplex.δ_comp_yonedaEquiv_symm e₀ (1 : Fin 2)
    have h0 := stdSimplex.δ_comp_yonedaEquiv_symm e₀ (0 : Fin 2)
    have heq := SSet.yonedaEquiv.symm.injective (h1.symm.trans (w.trans h0))
    have hdown := congrArg ULift.down heq
    change (Δ[1] : SSet.{0}).δ (1 : Fin 2) (SSet.yonedaEquiv (𝟙 _)) =
      (Δ[1] : SSet.{0}).δ (0 : Fin 2) (SSet.yonedaEquiv (𝟙 _)) at hdown
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      Category.comp_id, Category.comp_id, stdSimplex.δ_one_eq_const,
      stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hdown
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hdown)
  obtain ⟨s, hs⟩ := hex
  exact ⟨s ≫ universalFiberLift (universalPoint χ a), by
    rw [fiberEdge_lift]
    exact hs⟩

end
end HigherToposTheory.ShiftSection
