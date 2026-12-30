module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellVertical
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellPasting
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeLaw
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftMateClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter6.UniversalFiberTransport
import all HigherToposTheory.Chapter3.MarkedStraighteningNotation
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter1.CoherentTriangleHom
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter1.IntervalEndomorphisms

/-!
HTT Theorem 6.3.5.13 Step `(b″)`, printed pp. 623–626.
Terminal shift comparison following Jacob Lurie's shift argument and
Keima Akasaka (`@Yonoha`), Hub #4060 comment 8021263839.

Combine `CellVertical.cellVertical` (together with `VerticalClass.upperFace`)
and `CellDiagonal.pairedDiagonal` on the very same `LiftedComponent` witness
`(L, T, u)` from `LiftedCell` and classifier morphism `m` from `CellCorners`.
Both triangles of `L` are evaluated on the common diagonal class in the initial
fiber, replacing only the vertical composite on the time-first face by the
transposed fiber edge of `u` (representing `w.app y`) followed by the column-0
`mixedEdge`, while keeping the original `L`, `T`, corner charts, and top join
evaluations untouched.
-/

open CategoryTheory Limits MonoidalCategory EnrichedCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl')
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms DisjointCoproductPullback
noncomputable section

section
variable {K : SSet.{u}}

private abbrev edgeSrc {a b : K _⦋0⦌} (_ : Edge a b) : K _⦋0⦌ := a
private abbrev edgeTgt {a b : K _⦋0⦌} (_ : Edge a b) : K _⦋0⦌ := b

private theorem edge_ofEq_rfl {a b : K _⦋0⦌} (e : Edge a b) :
    e.ofEq rfl rfl = e :=
  Edge.ext rfl

private theorem edge_map_id {a b : K _⦋0⦌} (e : Edge a b) :
    e.map (𝟙 K) = e :=
  Edge.ext (by simp [Edge.map_edge])

/-- A three-step boundary factorization on a fixed diagonal class, obtained
after splitting the first composite edge into a vertical fiber edge followed
by the chosen column edge. The diagonal itself is unchanged. -/
private def SplitDiagonalEquation {x₀ y₀ x₁ y₁ a b x' z : K _⦋0⦌}
    (first : Edge x₀ y₀) (second : Edge x₁ y₁) (right : Edge a b)
    (diagonal : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk z) (topEval : Δ[1] ⟶ K) : Prop :=
  ∃ (hs : x₀ = x') (hm : x₁ = y₀) (hr : a = y₁) (topEdge : Edge z b),
    SSet.yonedaEquiv.symm topEdge.edge = topEval ∧
    (homMk (first.ofEq hs rfl) ≫ homMk (second.ofEq hm rfl)) ≫ homMk (right.ofEq hr rfl) =
      diagonal ≫ homMk topEdge

private theorem splitDiagonalEquation
    {x y x₀ y₀ x₁ y₁ a b x' z : K _⦋0⦌}
    (short : Edge x y) (first : Edge x₀ y₀) (second : Edge x₁ y₁) (right : Edge a b)
    (diagonal : HomotopyCategory.mk x' ⟶ HomotopyCategory.mk z) (topEval : Δ[1] ⟶ K)
    (hdiag : DiagonalEquation short right diagonal topEval)
    (hs_v : x = x₀) (ht_v : y = y₁) (hm_v : x₁ = y₀)
    (hvert : homMk (short.ofEq hs_v ht_v) = homMk first ≫ homMk (second.ofEq hm_v rfl)) :
    SplitDiagonalEquation first second right diagonal topEval := by
  obtain ⟨hs, hr, topEdge, htop, eq⟩ := hdiag
  subst hs hr hs_v ht_v hm_v
  rw [edge_ofEq_rfl, edge_ofEq_rfl] at eq
  rw [edge_ofEq_rfl, edge_ofEq_rfl] at hvert
  refine ⟨rfl, rfl, rfl, topEdge, htop, ?_⟩
  rw [edge_ofEq_rfl, edge_ofEq_rfl, edge_ofEq_rfl, ← hvert]
  exact eq

private theorem edge_homMk_comp_eqToHom
    {α : Type*} (G : α → SSet.{u}) {v₀ : α}
    {x_l y_l x_u y_u x_j y_j : (G v₀) _⦋0⦌}
    (l : Edge x_l y_l) (u : Edge x_u y_u) (j : Edge x_j y_j)
    (hs : x_l = x_u) (ht : y_l = y_j) (hm : x_j = y_u)
    (eq : homMk (l.ofEq hs ht) = homMk u ≫ homMk (j.ofEq hm rfl)) :
    let u' := u.map (eqToHom (congrArg G (rfl : v₀ = v₀)))
    ∃ (hs' : x_l = edgeSrc u') (ht' : y_l = y_j) (hm' : x_j = edgeTgt u'),
      homMk (l.ofEq hs' ht') = homMk u' ≫ homMk (j.ofEq hm' rfl) := by
  dsimp only
  rw [eqToHom_refl, edge_map_id]
  exact ⟨hs, ht, hm, eq⟩

private theorem lowerTriangle_two_comp (L : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ (2 : Fin 3) ≫ lowerTriangle ≫ L = upperSide ≫ L := by
  rw [← Category.assoc, lowerTriangle_two]

private theorem lowerTriangle_zero_comp (L : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ (0 : Fin 3) ≫ lowerTriangle ≫ L = rightSide ≫ L := by
  rw [← Category.assoc, lowerTriangle_zero]

private theorem upperTriangle_two_comp (L : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L = leftSide ≫ L := by
  rw [← Category.assoc, upperTriangle_two]

private theorem upperTriangle_zero_comp (L : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ (0 : Fin 3) ≫ upperTriangle ≫ L = bottomSide ≫ L := by
  rw [← Category.assoc, upperTriangle_zero]

private theorem triangle_one_comp (L : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
      stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L := by
  rw [← Category.assoc, triangle_one, Category.assoc]

end

private theorem liftedColumnZeroBase {Z : SSet.{u + 1}}
    (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 1})
    (χ : Base ⟶ ambientOppositeCatInfinity.{u})
    (L : Δ[1] ⊗ Δ[1] ⟶ Z)
    {x₀ m₀ z₀ : Z _⦋0⦌}
    (f₀ : Edge x₀ m₀) (j₀ : Edge m₀ z₀) (l₀ : Edge x₀ z₀)
    (T₀ : Edge.CompStruct f₀ j₀ l₀) (col₀ : Δ[1] ⟶ Z)
    (hcol : col₀ = SSet.yonedaEquiv.symm j₀.edge)
    (hT₀ : SSet.yonedaEquiv.symm T₀.simplex ≫ q = stdSimplex.σ 0 ≫ column e 0)
    (hupper : upperSide ≫ L = SSet.yonedaEquiv.symm l₀.edge) :
    col₀ ≫ q = column e 0 ∧
      (stdSimplex.δ 2 ≫ lowerTriangle ≫ L) ≫ (q ≫ χ) = col₀ ≫ (q ≫ χ) := by
  have hcol_q : col₀ ≫ q = column e 0 := by
    rw [hcol, ← T₀.δ_zero_yonedaEquiv_symm, Category.assoc, hT₀, ← Category.assoc,
      stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  have hup_q : (stdSimplex.δ 2 ≫ lowerTriangle ≫ L) ≫ q = column e 0 := by
    rw [lowerTriangle_two_comp L, hupper, ← T₀.δ_one_yonedaEquiv_symm, Category.assoc,
      hT₀, ← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  refine ⟨hcol_q, ?_⟩
  rw [← Category.assoc, hup_q, ← Category.assoc, hcol_q]

-- Moving witness on Δ[1]: the first edge and diagonal move strictly from 0 to 1
-- and are not isomorphisms in HomotopyCategory Δ[1].
example :
    let e := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))
    SplitDiagonalEquation e (Edge.id (edgeTgt e)) (Edge.id (edgeTgt e)) (homMk e)
      (SSet.const (edgeTgt e)) ∧
      edgeSrc e ≠ edgeTgt e ∧ ¬ IsIso (homMk e) := by
  intro e
  have hv₁_map : SSet.yonedaEquiv.symm (edgeTgt e) = stdSimplex.δ (0 : Fin 2) := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (0 : Fin 2)
    have he : e.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := rfl
    rw [e.tgt_eq, he, Equiv.symm_apply_apply, Category.comp_id] at h
    exact h.symm
  have hv₀_map : SSet.yonedaEquiv.symm (edgeSrc e) = stdSimplex.δ (1 : Fin 2) := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm e.edge (1 : Fin 2)
    have he : e.edge = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := rfl
    rw [e.src_eq, he, Equiv.symm_apply_apply, Category.comp_id] at h
    exact h.symm
  have hdiag : DiagonalEquation e (Edge.id (edgeTgt e)) (homMk e) (SSet.const (edgeTgt e)) :=
    ⟨rfl, rfl, Edge.id (edgeTgt e), yonedaEquiv_symm_id_edge (edgeTgt e),
      by rw [edge_ofEq_rfl, edge_ofEq_rfl]⟩
  have hvert : homMk (e.ofEq rfl rfl) = homMk e ≫ homMk ((Edge.id (edgeTgt e)).ofEq rfl rfl) := by
    rw [edge_ofEq_rfl, edge_ofEq_rfl, HomotopyCategory.homMk_id, Category.comp_id]
  have hv : edgeSrc e ≠ edgeTgt e := fun h ↦
    stdSimplex_δ_zero_ne_δ_one
      (hv₁_map.symm.trans ((congrArg SSet.yonedaEquiv.symm h.symm).trans hv₀_map))
  refine ⟨splitDiagonalEquation e e (Edge.id (edgeTgt e)) (Edge.id (edgeTgt e))
    (homMk e) (SSet.const (edgeTgt e)) hdiag rfl rfl rfl hvert, hv, ?_⟩
  rintro ⟨⟨g, _, _⟩⟩
  obtain ⟨d, _⟩ := exists_edge_of_homotopyCategory_hom g
  let w : (Δ[1] : SSet.{0}) ⟶ Δ[1] := SSet.yonedaEquiv.symm d.edge
  have hw1 : stdSimplex.δ (1 : Fin 2) ≫ w = stdSimplex.δ (0 : Fin 2) := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm d.edge (1 : Fin 2)
    rw [d.src_eq] at h
    exact h.trans hv₁_map
  have hw0 : stdSimplex.δ (0 : Fin 2) ≫ w = stdSimplex.δ (1 : Fin 2) := by
    have h := stdSimplex.δ_comp_yonedaEquiv_symm d.edge (0 : Fin 2)
    rw [d.tgt_eq] at h
    exact h.trans hv₀_map
  rcases stdSimplex_one_edge_eq_id_or_const w with hw | ⟨k, hw⟩
  · rw [hw, Category.comp_id] at hw0
    exact stdSimplex_δ_zero_ne_δ_one hw0
  · rw [hw, SSet.comp_const] at hw1 hw0
    exact stdSimplex_δ_zero_ne_δ_one (hw1.symm.trans hw0)

set_option backward.isDefEq.respectTransparency false

local instance (y : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}) :
    (mapHomotopyCategory (universalFiberLift y)).IsEquivalence :=
  isEquivalence_universalFiberLift y

/-- Three-factor upper-face transport equation under any functor `F` to
`HomotopyCategory N`, obtained by combining `DiagonalEquation` with
`VerticalClass.upperFace`. -/
private def UpperFaceEquation {K : SSet.{u + 1}}
    {x_u y_u x_j y_j a_r b_r s_δ r_δ : K _⦋0⦌}
    (u : Edge x_u y_u) (j : Edge x_j y_j)
    (right : Edge a_r b_r) (δ : Edge s_δ r_δ) : Prop :=
  ∃ (hs : x_u = s_δ) (hm : x_j = y_u) (hr : a_r = y_j) (topEdge : Edge r_δ b_r),
    ∀ {N : SSet.{u}} (F : HomotopyCategory K ⥤ HomotopyCategory N)
      {a' b' : HomotopyCategory N}
      (tail : F.obj (HomotopyCategory.mk b_r) ⟶ a')
      (dtail : F.obj (HomotopyCategory.mk r_δ) ⟶ b') (upper : a' ≅ b'),
      F.map (homMk topEdge) ≫ tail = dtail ≫ upper.inv →
      (F.map (homMk (u.ofEq hs rfl)) ≫ F.map (homMk (j.ofEq hm rfl))) ≫
        (F.map (homMk (right.ofEq hr rfl)) ≫ tail) =
      (F.map (homMk δ) ≫ dtail) ≫ upper.inv

/-- Replace the composite first edge in a `DiagonalEquation` after applying any
functor `F`, using the equivalence characterization of `VerticalClass.upperFace`. -/
private theorem upperFace_of_diagonalEquation {K : SSet.{u + 1}}
    {x_l y_l x_u y_u x_j y_j a_r b_r s_δ r_δ : K _⦋0⦌}
    (l : Edge x_l y_l) (u : Edge x_u y_u) (j : Edge x_j y_j)
    (right : Edge a_r b_r) (δ : Edge s_δ r_δ) (topEval : Δ[1] ⟶ K)
    (deq : DiagonalEquation l right (homMk δ) topEval)
    (hs_v : x_l = x_u) (ht_v : y_l = y_j) (hm_v : x_j = y_u)
    (hupper : ∀ {N : SSet.{u}} (F : HomotopyCategory K ⥤ HomotopyCategory N)
      {a b : HomotopyCategory N} (last : F.obj (HomotopyCategory.mk y_j) ⟶ a)
      (diag : F.obj (HomotopyCategory.mk x_u) ⟶ b) (upper : a ≅ b),
      F.map (homMk (l.ofEq hs_v ht_v)) ≫ last = diag ≫ upper.inv ↔
        (F.map (homMk u) ≫ F.map (homMk (j.ofEq hm_v rfl))) ≫ last =
          diag ≫ upper.inv) :
    UpperFaceEquation u j right δ := by
  obtain ⟨hs_lo, hr_lo, topEdge, _, eq⟩ := deq
  subst hs_lo hr_lo hs_v ht_v
  rw [edge_ofEq_rfl, edge_ofEq_rfl] at eq
  refine ⟨rfl, hm_v, rfl, topEdge, ?_⟩
  intro N F a b tail dtail upper htail
  rw [edge_ofEq_rfl, edge_ofEq_rfl]
  refine (hupper F (F.map (homMk right) ≫ tail) (F.map (homMk δ) ≫ dtail) upper).mp ?_
  rw [edge_ofEq_rfl, ← Category.assoc, ← F.map_comp, eq, F.map_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) htail).trans (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency true in
private theorem edge_upperFace_eqToHom
    {α : Type*} (G : α → SSet.{u + 1}) {v₀ : α}
    {x_l y_l x_u y_u x_j y_j : (G v₀) _⦋0⦌}
    (l : Edge x_l y_l) (u : Edge x_u y_u) (j : Edge x_j y_j)
    (hs : x_l = x_u) (ht : y_l = y_j) (hm : x_j = y_u)
    (hupper : ∀ {N : SSet.{u}} (F : HomotopyCategory (G v₀) ⥤ HomotopyCategory N)
      {a b : HomotopyCategory N} (last : F.obj (HomotopyCategory.mk y_j) ⟶ a)
      (diag : F.obj (HomotopyCategory.mk x_u) ⟶ b) (upper : a ≅ b),
      F.map (homMk (l.ofEq hs ht)) ≫ last = diag ≫ upper.inv ↔
        (F.map (homMk u) ≫ F.map (homMk (j.ofEq hm rfl))) ≫ last =
          diag ≫ upper.inv) :
    let u' := u.map (eqToHom (congrArg G (rfl : v₀ = v₀)))
    ∃ (hs' : x_l = edgeSrc u') (ht' : y_l = y_j) (hm' : x_j = edgeTgt u'),
      ∀ {N : SSet.{u}} (F : HomotopyCategory (G v₀) ⥤ HomotopyCategory N)
        {a b : HomotopyCategory N} (last : F.obj (HomotopyCategory.mk y_j) ⟶ a)
        (diag : F.obj (HomotopyCategory.mk (edgeSrc u')) ⟶ b) (upper : a ≅ b),
        F.map (homMk (l.ofEq hs' ht')) ≫ last = diag ≫ upper.inv ↔
          (F.map (homMk u') ≫ F.map (homMk (j.ofEq hm' rfl))) ≫ last =
            diag ≫ upper.inv := by
  dsimp only
  rw [eqToHom_refl, edge_map_id]
  exact ⟨hs, ht, hm, hupper⟩

section
variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk p ⟶ ambientUniversalProjection)

private theorem diagonalFace_label_eq (t : Δ[2] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r)
    (h : DiagonalFace p m t diagonal) :
    straighteningEdgeLabel p ambientLabel (stdSimplex.δ 2 ≫ t) = v := by
  obtain ⟨_, _, _, _, _, _, hf, _, _, _⟩ := h
  exact hf

private theorem verticalClass_label_eq
    (f₀ g₀ d' : Δ[1] ⟶ Z) (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (h : VerticalClass p m f₀ g₀ d' s₀) :
    straighteningEdgeLabel p ambientLabel d' =
      straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) := by
  obtain ⟨_, _, hd, _, _, _, _⟩ := h
  exact hd

private theorem verticalClass_at
    (f₀ g₀ d' : Δ[1] ⟶ Z) (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {v : ambientOppositeQuasicategories.{u}}
    (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
    (h : VerticalClass p m f₀ g₀ d' s₀) :
    ∃ (hf₀ : f₀ ≫ p = stdSimplex.σ 0 ≫ s₀)
      (hg₀ : straighteningEdgeLabel p ambientLabel g₀ = v)
      (hd_t : straighteningEdgeLabel p ambientLabel d' = v),
      let u := (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀).map
        (eqToHom (congrArg rightDiagram.value hv))
      let j := mixedEdge p m g₀ hg₀
      let l := mixedEdge p m d' hd_t
      ∃ (hs : edgeSrc l = edgeSrc u) (ht : edgeTgt l = edgeTgt j) (hm : edgeSrc j = edgeTgt u),
        homMk (l.ofEq hs ht) = homMk u ≫ homMk (j.ofEq hm rfl) := by
  cases hv
  obtain ⟨hf₀, hg₀, hd_t, hs, ht, hm, eq⟩ := h
  exact ⟨hf₀, hg₀, hd_t, edge_homMk_comp_eqToHom rightDiagram.value
    (mixedEdge p m d' hd_t)
    (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀)
    (mixedEdge p m g₀ hg₀) hs ht hm eq⟩

private theorem verticalUpperFace_at
    (f₀ g₀ d' : Δ[1] ⟶ Z) (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {v : ambientOppositeQuasicategories.{u}}
    (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
    (h : VerticalClass p m f₀ g₀ d' s₀) :
    ∃ (hf₀ : f₀ ≫ p = stdSimplex.σ 0 ≫ s₀)
      (hg₀ : straighteningEdgeLabel p ambientLabel g₀ = v)
      (hd_t : straighteningEdgeLabel p ambientLabel d' = v),
      let u := (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀).map
        (eqToHom (congrArg rightDiagram.value hv))
      let j := mixedEdge p m g₀ hg₀
      let l := mixedEdge p m d' hd_t
      ∃ (hs : edgeSrc l = edgeSrc u) (ht : edgeTgt l = edgeTgt j) (hm : edgeSrc j = edgeTgt u),
        ∀ {N : SSet.{u}} (F : HomotopyCategory (rightDiagram.value v) ⥤ HomotopyCategory N)
          {a b : HomotopyCategory N} (last : F.obj (HomotopyCategory.mk (edgeTgt j)) ⟶ a)
          (diag : F.obj (HomotopyCategory.mk (edgeSrc u)) ⟶ b) (upper : a ≅ b),
          F.map (homMk (l.ofEq hs ht)) ≫ last = diag ≫ upper.inv ↔
            (F.map (homMk u) ≫ F.map (homMk (j.ofEq hm rfl))) ≫ last =
              diag ≫ upper.inv := by
  cases hv
  obtain ⟨hf₀, hg₀, hd_t, hs, ht, hm, hupper⟩ := VerticalClass.upperFace p m h
  exact ⟨hf₀, hg₀, hd_t, edge_upperFace_eqToHom rightDiagram.value
    (mixedEdge p m d' hd_t)
    (transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀)
    (mixedEdge p m g₀ hg₀) hs ht hm hupper⟩

private theorem diagonalFace_of_eq (t : Δ[2] ⟶ Z) (d : Δ[1] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    (hd : straighteningEdgeLabel p ambientLabel d = v)
    (h : DiagonalFace p m t (homMk (mixedEdge p m d rfl))) :
    DiagonalFace p m t (homMk (mixedEdge p m d hd)) := by
  cases hd
  exact h

private theorem diagonalEquation_congr_base {e₁ e₂ : Δ[1] ⟶ ambientOppositeCatInfinity.{u}}
    (he : e₁ = e₂) {v w : ambientOppositeQuasicategories.{u}}
    (hx : op (ambientOppositeEdgeSource e₁) = v)
    (hy : op (ambientOppositeEdgeTarget e₁) = w)
    {x y s r : (rightDiagram.value v) _⦋0⦌}
    {c' d' : (rightDiagram.value w) _⦋0⦌}
    {short : Edge x y} {g : Edge c' d'}
    {diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r}
    {topEval : Δ[1] ⟶ rightDiagram.value v}
    (h : DiagonalEquation short (g.map (rightFunctor e₁ hx hy)) diagonal topEval) :
    ∃ (hx' : op (ambientOppositeEdgeSource e₂) = v)
      (hy' : op (ambientOppositeEdgeTarget e₂) = w),
      DiagonalEquation short (g.map (rightFunctor e₂ hx' hy')) diagonal topEval := by
  subst he
  exact ⟨hx, hy, h⟩

private theorem diagonalEquation_congr_first_proof
    {f : Δ[1] ⟶ Z} {v : ambientOppositeQuasicategories.{u}}
    (h₁ h₂ : straighteningEdgeLabel p ambientLabel f = v)
    {a b s r : (rightDiagram.value v) _⦋0⦌}
    {right : Edge a b} {diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r}
    {topEval : Δ[1] ⟶ rightDiagram.value v}
    (h : DiagonalEquation (mixedEdge p m f h₁) right diagonal topEval) :
    DiagonalEquation (mixedEdge p m f h₂) right diagonal topEval := by
  cases Subsingleton.elim h₁ h₂
  exact h

/-- One triangle face on a specified diagonal in fiber `v`, parameterized
explicitly by its two boundary 1-simplices `f` and `g` while retaining the
original `Δ[3]` join `a` of `t` and its top evaluation. -/
private def SideDiagonalFace (t : Δ[2] ⟶ Z) (f g : Δ[1] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r) : Prop :=
  let w := straighteningEdgeLabel p ambientLabel g
  ∃ a : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram,
    coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
      coherentRealization.map (t ≫ p) ≫ ambientLabel ≫
        SimplicialPresheaf.Correspondence.inclusion rightDiagram ∧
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

private theorem sideDiagonalFace_of_diagonalFace (t : Δ[2] ⟶ Z) (f g : Δ[1] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r)
    (hf : stdSimplex.δ 2 ≫ t = f) (hg : stdSimplex.δ 0 ≫ t = g)
    (h : DiagonalFace p m t diagonal) :
    SideDiagonalFace p m t f g diagonal := by
  subst hf hg
  exact h

/-- A `DiagonalFace` on fiber `v` after rewriting its second boundary face to
`g₁` and the base projection of its first boundary face to `g₀ ≫ p`. -/
private def PreparedDiagonalFace (t : Δ[2] ⟶ Z) (g₀ g₁ : Δ[1] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r) : Prop :=
  ∃ a : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram,
    coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
      coherentRealization.map (t ≫ p) ≫ ambientLabel ≫
        SimplicialPresheaf.Correspondence.inclusion rightDiagram ∧
    let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
    ∃ (z : ambientOppositeQuasicategories.{u}) (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
      (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram z)
      (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram)
      (hf_v : straighteningEdgeLabel p ambientLabel (stdSimplex.δ 2 ≫ t) = v)
      (hx : op (ambientOppositeEdgeSource (g₀ ≫ p)) = v)
      (hy : op (ambientOppositeEdgeTarget (g₀ ≫ p)) =
        straighteningEdgeLabel p ambientLabel g₁),
      DiagonalEquation (mixedEdge p m (stdSimplex.δ 2 ≫ t) hf_v)
        ((mixedEdge p m g₁ rfl).map (rightFunctor (g₀ ≫ p) hx hy))
        diagonal
        (rightDiagram.translateSimplex
          (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
            (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax az)
          (SSet.const ((homMap A az ay).app (op ⦋0⦌)
            (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
              (⊤ : SquareOrdinal.{u + 1}) le_top)))))

private theorem prepareDiagonalFace
    (t : Δ[2] ⟶ Z) (g₀ g₁ : Δ[1] ⟶ Z)
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r)
    (hg₁ : stdSimplex.δ 0 ≫ t = g₁)
    (hgp : (stdSimplex.δ 2 ≫ t) ≫ p = g₀ ≫ p)
    (hdiag : DiagonalFace p m t diagonal) :
    PreparedDiagonalFace p m t g₀ g₁ diagonal := by
  subst hg₁
  obtain ⟨a, ha, z, ax, az, ay, hf_v, hx, hy, deq⟩ := hdiag
  obtain ⟨hx', hy', deq'⟩ := diagonalEquation_congr_base hgp hx hy deq
  exact ⟨a, ha, z, ax, az, ay, hf_v, hx', hy', deq'⟩

-- Both sides of the diagonal are cast into the specified fiber.
set_option maxHeartbeats 400000 in
/-- The triangle face on a specified diagonal in fiber `v`, after replacing
only its first composite edge by the transposed vertical edge of `f₀` followed
by `mixedEdge` of `g₀`, retaining the original `Δ[3]` join `a` of `t` and its
top evaluation. -/
private def SplitDiagonalFace (t : Δ[2] ⟶ Z) (f₀ g₀ g₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {v : ambientOppositeQuasicategories.{u}}
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r) : Prop :=
  let w := straighteningEdgeLabel p ambientLabel g₁
  ∃ hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v,
    ∃ a : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram,
      coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ p) ≫ ambientLabel ≫
          SimplicialPresheaf.Correspondence.inclusion rightDiagram ∧
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      ∃ (z : ambientOppositeQuasicategories.{u}) (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
        (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram z)
        (ay : A.obj ⟨⊤⟩ = SimplicialPresheaf.Correspondence.apex rightDiagram)
        (hf₀ : f₀ ≫ p = stdSimplex.σ 0 ≫ s₀)
        (hg₀ : straighteningEdgeLabel p ambientLabel g₀ = v)
        (hx : op (ambientOppositeEdgeSource (g₀ ≫ p)) = v)
        (hy : op (ambientOppositeEdgeTarget (g₀ ≫ p)) = w),
        SplitDiagonalEquation
          ((transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀).map
            (eqToHom (congrArg rightDiagram.value hv)))
          (mixedEdge p m g₀ hg₀)
          ((mixedEdge p m g₁ rfl).map (rightFunctor (g₀ ≫ p) hx hy))
          diagonal
          (rightDiagram.translateSimplex
            (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
              (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap A ax az)
            (SSet.const ((homMap A az ay).app (op ⦋0⦌)
              (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2)
                (⊤ : SquareOrdinal.{u + 1}) le_top)))))

-- Splitting the prepared face compares both endpoint transports in the fiber.
set_option maxHeartbeats 400000 in
private theorem splitDiagonalFace_of_prepared
    (t : Δ[2] ⟶ Z) (f₀ g₀ g₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {v : ambientOppositeQuasicategories.{u}}
    (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
    {s r : (rightDiagram.value v) _⦋0⦌}
    (diagonal : HomotopyCategory.mk s ⟶ HomotopyCategory.mk r)
    (hprep : PreparedDiagonalFace p m t g₀ g₁ diagonal)
    (hvert : VerticalClass p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀) :
    SplitDiagonalFace p m t f₀ g₀ g₁ s₀ diagonal := by
  obtain ⟨hf₀, hg₀, hd_t, hs_v, ht_v, hm_v, hv_eq⟩ :=
    verticalClass_at p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀ hv hvert
  obtain ⟨a, ha, z, ax, az, ay, hf_v, hx, hy, deq⟩ := hprep
  have deq' := diagonalEquation_congr_first_proof p m hf_v hd_t deq
  exact ⟨hv, a, ha, z, ax, az, ay, hf₀, hg₀, hx, hy,
    splitDiagonalEquation
      (mixedEdge p m (stdSimplex.δ 2 ≫ t) hd_t)
      ((transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀).map
        (eqToHom (congrArg rightDiagram.value hv)))
      (mixedEdge p m g₀ hg₀)
      ((mixedEdge p m g₁ rfl).map (rightFunctor (g₀ ≫ p) hx hy))
      diagonal _ deq' hs_v ht_v hm_v hv_eq⟩

-- Substitution of the vertical class reduces both transported endpoints.
set_option maxHeartbeats 400000 in
private theorem splitDiagonalFace_of_verticalClass
    (t : Δ[2] ⟶ Z) (d f₀ g₀ g₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hdiag : DiagonalFace p m t (homMk (mixedEdge p m d rfl)))
    (hvert : VerticalClass p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀)
    (hg₁ : stdSimplex.δ 0 ≫ t = g₁)
    (hgp : (stdSimplex.δ 2 ≫ t) ≫ p = g₀ ≫ p) :
    ∃ (v : ambientOppositeQuasicategories.{u}),
      straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v ∧
      ∃ (hd : straighteningEdgeLabel p ambientLabel d = v),
        SplitDiagonalFace p m t f₀ g₀ g₁ s₀ (homMk (mixedEdge p m d hd)) := by
  have hf_d : straighteningEdgeLabel p ambientLabel (stdSimplex.δ 2 ≫ t) =
      straighteningEdgeLabel p ambientLabel d :=
    diagonalFace_label_eq p m t _ hdiag
  have hd_t : straighteningEdgeLabel p ambientLabel (stdSimplex.δ 2 ≫ t) =
      straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) :=
    verticalClass_label_eq p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀ hvert
  have step : ∀ (v : ambientOppositeQuasicategories.{u})
      (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v),
      ∃ (hd : straighteningEdgeLabel p ambientLabel d = v),
        SplitDiagonalFace p m t f₀ g₀ g₁ s₀ (homMk (mixedEdge p m d hd)) := by
    intro v hv
    have hd : straighteningEdgeLabel p ambientLabel d = v := hf_d.symm.trans (hd_t.trans hv)
    have hdiag_v := diagonalFace_of_eq p m t d hd hdiag
    have hprep := prepareDiagonalFace p m t g₀ g₁ (homMk (mixedEdge p m d hd)) hg₁ hgp hdiag_v
    exact ⟨hd, splitDiagonalFace_of_prepared p m t f₀ g₀ g₁ s₀ hv
      (homMk (mixedEdge p m d hd)) hprep hvert⟩
  obtain ⟨hd, hsplit⟩ := step _ rfl
  exact ⟨_, rfl, hd, hsplit⟩

/-- Apply `VerticalClass.upperFace` directly to a `PreparedDiagonalFace` at a
specified fiber `v` and abstract diagonal edge `δ`. -/
private def SplitUpperFaceAt
    (f₀ g₀ g₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {v : ambientOppositeQuasicategories.{u}}
    (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
    {s_δ r_δ : (rightDiagram.value v) _⦋0⦌}
    (δ : Edge s_δ r_δ) : Prop :=
  ∃ (hf₀ : f₀ ≫ p = stdSimplex.σ 0 ≫ s₀)
    (hg₀ : straighteningEdgeLabel p ambientLabel g₀ = v)
    (hx : op (ambientOppositeEdgeSource (g₀ ≫ p)) = v)
    (hy : op (ambientOppositeEdgeTarget (g₀ ≫ p)) = straighteningEdgeLabel p ambientLabel g₁),
    UpperFaceEquation
      ((transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀).map
        (eqToHom (congrArg rightDiagram.value hv)))
      (mixedEdge p m g₀ hg₀)
      ((mixedEdge p m g₁ rfl).map (rightFunctor (g₀ ≫ p) hx hy))
      δ

-- The upper face calculation checks the dependent diagonal casts.
set_option maxHeartbeats 400000 in
private theorem splitUpperFace_of_prepared
    (t : Δ[2] ⟶ Z) (f₀ g₀ g₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    {v : ambientOppositeQuasicategories.{u}}
    (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
    {s_δ r_δ : (rightDiagram.value v) _⦋0⦌}
    (δ : Edge s_δ r_δ)
    (hprep : PreparedDiagonalFace p m t g₀ g₁ (homMk δ))
    (hvert : VerticalClass p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀) :
    SplitUpperFaceAt p m f₀ g₀ g₁ s₀ hv δ := by
  obtain ⟨hf₀, hg₀, hd_t, hs_v, ht_v, hm_v, hupper⟩ :=
    verticalUpperFace_at p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀ hv hvert
  obtain ⟨_, _, _, _, _, _, hf_v, hx, hy, deq⟩ := hprep
  have deq' := diagonalEquation_congr_first_proof p m hf_v hd_t deq
  exact ⟨hf₀, hg₀, hx, hy,
    upperFace_of_diagonalEquation
      (mixedEdge p m (stdSimplex.δ 2 ≫ t) hd_t)
      ((transposedFiberEdge p ambientLabel ambientMarkedEvaluation.diagram m f₀ s₀ hf₀).map
        (eqToHom (congrArg rightDiagram.value hv)))
      (mixedEdge p m g₀ hg₀)
      ((mixedEdge p m g₁ rfl).map (rightFunctor (g₀ ≫ p) hx hy))
      δ _ deq' hs_v ht_v hm_v hupper⟩

/-- Apply `VerticalClass.upperFace` directly to a `DiagonalFace` to replace only
the vertical composite under any functor `F` to `HomotopyCategory N`. -/
private theorem splitUpperFace_of_verticalClass
    (t : Δ[2] ⟶ Z) (d f₀ g₀ g₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hdiag : DiagonalFace p m t (homMk (mixedEdge p m d rfl)))
    (hvert : VerticalClass p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀)
    (hg₁ : stdSimplex.δ 0 ≫ t = g₁)
    (hgp : (stdSimplex.δ 2 ≫ t) ≫ p = g₀ ≫ p) :
    ∃ (v : ambientOppositeQuasicategories.{u})
      (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v)
      (hd : straighteningEdgeLabel p ambientLabel d = v),
      SplitUpperFaceAt p m f₀ g₀ g₁ s₀ hv (mixedEdge p m d hd) := by
  have hf_d : straighteningEdgeLabel p ambientLabel (stdSimplex.δ 2 ≫ t) =
      straighteningEdgeLabel p ambientLabel d :=
    diagonalFace_label_eq p m t _ hdiag
  have hd_t : straighteningEdgeLabel p ambientLabel (stdSimplex.δ 2 ≫ t) =
      straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) :=
    verticalClass_label_eq p m f₀ g₀ (stdSimplex.δ 2 ≫ t) s₀ hvert
  have step : ∀ (v : ambientOppositeQuasicategories.{u})
      (hv : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v),
      ∃ (hd : straighteningEdgeLabel p ambientLabel d = v),
        SplitUpperFaceAt p m f₀ g₀ g₁ s₀ hv (mixedEdge p m d hd) := by
    intro v hv
    have hd : straighteningEdgeLabel p ambientLabel d = v := hf_d.symm.trans (hd_t.trans hv)
    have hdiag_v := diagonalFace_of_eq p m t d hd hdiag
    have hprep := prepareDiagonalFace p m t g₀ g₁ (homMk (mixedEdge p m d hd)) hg₁ hgp hdiag_v
    exact ⟨hd, splitUpperFace_of_prepared p m t f₀ g₀ g₁ s₀ hv (mixedEdge p m d hd) hprep hvert⟩
  obtain ⟨hd, hsplit⟩ := step _ rfl
  exact ⟨_, rfl, hd, hsplit⟩

/-- Paired triangle readings on a common diagonal `d` in fiber `v`, expressed in
terms of the four side 1-simplices `row₀`, `col₁`, `col₀`, `row₁` and the
vertical fiber 1-simplex `f₀`. -/
private def PairedSplitSidesAux
    (t_lo t_up : Δ[2] ⟶ Z) (d f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) : Prop :=
  ∃ (v : ambientOppositeQuasicategories.{u})
    (hd : straighteningEdgeLabel p ambientLabel d = v),
    straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv s₀) = v ∧
    SideDiagonalFace p m t_up row₀ col₁ (homMk (mixedEdge p m d hd)) ∧
    SplitDiagonalFace p m t_lo f₀ col₀ row₁ s₀ (homMk (mixedEdge p m d hd))

/-- Both triangles of a square `L` evaluated on the common diagonal class in
fiber `v`, expressed in terms of the four side 1-simplices `row₀`, `col₁`,
`col₀`, `row₁` and the vertical fiber 1-simplex `f₀`. -/
private abbrev PairedSplitSides
    (L : Δ[1] ⊗ Δ[1] ⟶ Z) (f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) : Prop :=
  PairedSplitSidesAux p m (lowerTriangle ≫ L) (upperTriangle ≫ L)
    (stdSimplex.δ 1 ≫ lowerTriangle ≫ L) f₀ col₀ row₁ row₀ col₁ s₀

private theorem pairedSplitSides_aux
    (t_lo t_up : Δ[2] ⟶ Z) (d f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hlo : DiagonalFace p m t_lo (homMk (mixedEdge p m d rfl)))
    (hup : DiagonalFace p m t_up (homMk (mixedEdge p m d rfl)))
    (hv : VerticalClass p m f₀ col₀ (stdSimplex.δ 2 ≫ t_lo) s₀)
    (h_up2 : stdSimplex.δ (2 : Fin 3) ≫ t_up = row₀)
    (h_up0 : stdSimplex.δ (0 : Fin 3) ≫ t_up = col₁)
    (h_lo0 : stdSimplex.δ (0 : Fin 3) ≫ t_lo = row₁)
    (hgp : (stdSimplex.δ 2 ≫ t_lo) ≫ p = col₀ ≫ p) :
    PairedSplitSidesAux p m t_lo t_up d f₀ col₀ row₁ row₀ col₁ s₀ := by
  obtain ⟨v, hv_eq, hd, hsplit⟩ :=
    splitDiagonalFace_of_verticalClass p m t_lo d f₀ col₀ row₁ s₀ hlo hv h_lo0 hgp
  have hup_v := diagonalFace_of_eq p m t_up d hd hup
  have hside := sideDiagonalFace_of_diagonalFace p m t_up row₀ col₁
    (homMk (mixedEdge p m d hd)) h_up2 h_up0 hup_v
  exact ⟨v, hd, hv_eq, hside, hsplit⟩

-- Both faces use the same diagonal and transported endpoint.
set_option maxHeartbeats 400000 in
private theorem pairedSplitSides
    (L : Δ[1] ⊗ Δ[1] ⟶ Z) (f₀ col₀ row₁ row₀ col₁ : Δ[1] ⟶ Z)
    (s₀ : Δ[0] ⟶ ambientOppositeCatInfinity.{u})
    (hpd : PairedDiagonal p m L)
    (hv : VerticalClass p m f₀ col₀ (stdSimplex.δ 2 ≫ lowerTriangle ≫ L) s₀)
    (h_up2 : stdSimplex.δ (2 : Fin 3) ≫ upperTriangle ≫ L = row₀)
    (h_up0 : stdSimplex.δ (0 : Fin 3) ≫ upperTriangle ≫ L = col₁)
    (h_lo0 : stdSimplex.δ (0 : Fin 3) ≫ lowerTriangle ≫ L = row₁)
    (hgp : (stdSimplex.δ 2 ≫ lowerTriangle ≫ L) ≫ p = col₀ ≫ p) :
    PairedSplitSides p m L f₀ col₀ row₁ row₀ col₁ s₀ :=
  pairedSplitSides_aux p m (lowerTriangle ≫ L) (upperTriangle ≫ L)
    (stdSimplex.δ 1 ≫ lowerTriangle ≫ L) f₀ col₀ row₁ row₀ col₁ s₀
    (And.left hpd) (And.right hpd) hv h_up2 h_up0 h_lo0 hgp

end

section
variable {M' M Z : SSet.{u + 1}}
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

-- The two class formulae reduce the same classifier point.
set_option maxHeartbeats 400000 in
/-- The two typed classes on the common diagonal of `L` at `y` under classifier
map `m`, expressed in terms of the four `mixedEdge` side classes (`row₀`,
`col₁`, `col₀`, `row₁`) and the transposed `u` with `homMk u = w.app y`. -/
private def LiftedSidesAt : Prop :=
  let p := q ≫ χ
  let x := (a 1).1.app (op ⦋0⦌) y
  let z := r.app (op ⦋0⦌) y
  let i := inc (P ≫ f) 0 ≫ s
  let k := inc f 0 ≫ t
  let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
  let s₀ := stdSimplex.δ 1 ≫ column e 0 ≫ χ
  let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f) hr'.choose x).map s).edge
  let row₁ := SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t).edge
  ∃ (u : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z))
    (j : Edge (i.app (op ⦋0⦌) ((a 0).1.app (op ⦋0⦌) z)) (k.app (op ⦋0⦌) z))
    (j' : Edge ((inc (P ≫ f) 1 ≫ s).app (op ⦋0⦌) x) ((inc f 1 ≫ t).app (op ⦋0⦌) y)),
    let f₀ := SSet.yonedaEquiv.symm (u.map i).edge
    let col₀ := SSet.yonedaEquiv.symm j.edge
    let col₁ := SSet.yonedaEquiv.symm j'.edge
    homMk u = w.app (HomotopyCategory.mk y) ∧
    col₀ = intervalEdge z ≫ J 0 ∧
    col₁ = intervalEdge y ≫ J 1 ∧
    col₀ ≫ q = column e 0 ∧
    IsCartesianEdge q col₀ ∧
    IsCartesianEdge q col₁ ∧
    PairedDiagonal p m L ∧
    VerticalClass p m f₀ col₀ (stdSimplex.δ 2 ≫ lowerTriangle ≫ L) s₀ ∧
    PairedSplitSides p m L f₀ col₀ row₁ row₀ col₁ s₀

/-- Apply `CellVertical.cellVertical` (and `VerticalClass.upperFace`) and
`CellDiagonal.pairedDiagonal` to the very same `LiftedComponent` witness `L`
and classifier map `m`. -/
private theorem liftedComponentSides
    (hL : LiftedComponent P f hf hf' hr hr' a q e s t J y L) :
    LiftedSidesAt P f hf hf' hr hr' a q e χ m s t J y L := by
  let p := q ≫ χ
  let x := (a 1).1.app (op ⦋0⦌) y
  let i := inc (P ≫ f) 0 ≫ s
  let s₀ := stdSimplex.δ 1 ≫ column e 0 ≫ χ
  let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f) hr'.choose x).map s).edge
  let row₁ := SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t).edge
  have hpd : PairedDiagonal p m L := pairedDiagonal p m L (triangle_one_comp L)
  obtain ⟨u, j, hu, ej, cj, _, hv⟩ :=
    cellVertical P f hf hf' hr hr' a q e χ m s t J y L hL
  obtain ⟨u₀, j₀, l₀, T₀, j', ej₀, ej', _, hT₀, _, cj', hleft, hright, hupper, hbottom⟩ := hL
  obtain ⟨hcol₀_q, hgp⟩ := liftedColumnZeroBase q e χ L (u₀.map i) j₀ l₀ T₀
    (SSet.yonedaEquiv.symm j.edge) (ej.trans ej₀.symm) hT₀ hupper
  exact ⟨u, j, j', hu, ej, ej', hcol₀_q, cj, cj', hpd, hv,
    pairedSplitSides p m L (SSet.yonedaEquiv.symm (u.map i).edge)
      (SSet.yonedaEquiv.symm j.edge) row₁ row₀ (SSet.yonedaEquiv.symm j'.edge) s₀
      hpd hv ((upperTriangle_two_comp L).trans hleft)
      ((upperTriangle_zero_comp L).trans hbottom)
      ((lowerTriangle_zero_comp L).trans hright) hgp⟩

end

/-- The forward classifier equivalence, triangle/Cartesian-edge reading, and
four `rowCornerFunctor` equivalences supplied by `CellCorners.cellCorners`. -/
private def ShiftCornerCharts
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom (inverseImages X))
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (hf : f ≫ pullback.snd _ (inverseImages X) = q) : Prop :=
  let χ := inverseImages X
  let P := transport q e H h
  let r := pullback.snd q (row e 1)
  SimplicialMap.IsCategoricalEquivalence f ∧
  m.left = f ≫ pullback.fst _ χ ∧
  (∀ t : Δ[2] ⟶ Z, ReadsTransposedTriangle (q ≫ χ) ambientLabel
    ambientMarkedEvaluation.diagram m t) ∧
  (∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d))))) ∧
  (∀ i : Fin 2,
    let c₁ := rowCornerFunctor q e χ hf 1 r rfl i
    let u₁ := rowUniversalLift q e χ hf 1 r rfl i
    c₁.IsEquivalence ∧
    categoricalEquivalences u₁ ∧
    u₁ ≫ pullback.fst _ (universalPoint χ (node e 1 i)) =
      intoTotal q e 1 r i ≫ m.left ∧
    c₁ = mapHomotopyCategory u₁ ⋙
      (mapHomotopyCategory (universalFiberLift (universalPoint χ (node e 1 i)))).inv ∧
    Nonempty (c₁ ⋙ mapHomotopyCategory
        (universalFiberInclusion (universalPoint χ (node e 1 i))) ≅
      mapHomotopyCategory (intoTotal q e 1 r i ≫ m.left)) ∧
    Nonempty (c₁ ⋙ mapHomotopyCategory (modelIn χ (node e 1 i)) ≅
      mapHomotopyCategory (intoTotal q e 1 r i ≫ f))) ∧
  (∀ i : Fin 2,
    let c₀ := rowCornerFunctor q e χ hf 0 (P ≫ r) (transport_proj q e H h) i
    let u₀ := rowUniversalLift q e χ hf 0 (P ≫ r) (transport_proj q e H h) i
    c₀.IsEquivalence ∧
    categoricalEquivalences u₀ ∧
    u₀ ≫ pullback.fst _ (universalPoint χ (node e 0 i)) =
      intoTotal q e 0 (P ≫ r) i ≫ m.left ∧
    c₀ = mapHomotopyCategory u₀ ⋙
      (mapHomotopyCategory (universalFiberLift (universalPoint χ (node e 0 i)))).inv ∧
    Nonempty (c₀ ⋙ mapHomotopyCategory
        (universalFiberInclusion (universalPoint χ (node e 0 i))) ≅
      mapHomotopyCategory (intoTotal q e 0 (P ≫ r) i ≫ m.left)) ∧
    Nonempty (c₀ ⋙ mapHomotopyCategory (modelIn χ (node e 0 i)) ≅
      mapHomotopyCategory (intoTotal q e 0 (P ≫ r) i ≫ f)))

private theorem shiftedRowCartesian {Z : SSet.{v}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{v})
    (hq : IsCartesianFibration q) (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e) :
    IsCartesianFibration (transport q e H h ≫ pullback.snd q (row e 1)) := by
  rw [transport_proj]
  exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq

/-- Column readings and lifted squares at every terminal-fiber vertex `y` for a
given classifier map `m`, together with `LiftedSidesAt` on that very `m` and `L`. -/
private def ShiftLiftedCells
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H))
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1}) : Prop :=
  let χ := inverseImages X
  let P := transport q e H h
  let r := pullback.snd q (row e 1)
  let hr_cart : IsCartesianFibration r :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
  let hr'_cart := shiftedRowCartesian q e hq.1 H h
  let a := verticalAdjunction q e hq H h h₀ hc
  let R := rightTransport r hr_cart
  let R' := rightTransport (P ≫ r) hr'_cart
  ∃ J : ∀ i, correspondenceFiber r i ⊗ Δ[1] ⟶ Z,
    (∀ i, ReadsColumn q (inc (P ≫ r) i ≫ pullback.fst q (row e 0))
      (inc r i ≫ pullback.fst q (row e 1)) (column e i) (correspondenceFiberMap P r i)
      (restrictColumn (inc (P ≫ r) i) H) (a i) (J i)) ∧
    ∀ y : (correspondenceFiber r 1) _⦋0⦌,
      ∃ L : Δ[1] ⊗ Δ[1] ⟶ Z,
        L ≫ q = square e ∧
        CartesianSides q L ∧
        LiftedComponent P r hr_cart hr'_cart R.choose_spec R'.choose_spec a q e
          (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L ∧
        reverseShift (shiftOpSquare X e) ≫ LTop.ι =
          reverseShift (C := catInfinity.{u + 1})
            (L ≫ q ≫ χ ≫ catInfinity.oppositeIso.inv) ∧
        LiftedSidesAt P r hr_cart hr'_cart R.choose_spec R'.choose_spec a q e χ m
          (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L

/-- Combine `CellCorners.cellCorners` and `LiftedCell.liftedCell` on the shift
transport cylinder `H`, applying `liftedComponentSides` (and hence both
`CellVertical.cellVertical` and `CellDiagonal.pairedDiagonal`) to the very same
classifier witness `m` from `CellCorners` and `LiftedComponent` witness `L`
from `LiftedCell` at every object `y` of the terminal fiber. -/
private theorem liftedCellSides
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let χ := inverseImages X
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (hf : f ≫ pullback.snd _ χ = q),
      ShiftCornerCharts X q e H h f m hf ∧
      ShiftLiftedCells X q hq e H h h₀ hc m := by
  intro χ
  obtain ⟨f, m, hf, he_f, hm, ht_m, hi_m, corners₁, corners₀⟩ :=
    cellCorners X q hq.1 hclass e H h
  obtain ⟨J, hJ, lifts⟩ := liftedCell q e hq H h h₀ hc
  refine ⟨f, m, hf, ⟨he_f, hm, ht_m, hi_m, corners₁, corners₀⟩, J, hJ, ?_⟩
  intro y
  obtain ⟨L, hLq, sides, hL⟩ := lifts y
  have hrev : reverseShift (shiftOpSquare X e) ≫ LTop.ι =
      reverseShift (C := catInfinity.{u + 1}) (L ≫ q ≫ χ ≫ catInfinity.oppositeIso.inv) := by
    rw [← Category.assoc L, hLq]
    exact shiftPushout_classifier X e
  exact ⟨L, hLq, sides, hL, hrev,
    liftedComponentSides _ _ _ _ _ _ _ q e χ m _ _ J y L hL⟩

section
universe w
variable {K : SSet.{w}} {N : SSet.{u}} {s t : K _⦋0⦌}
    (F : HomotopyCategory K ⥤ HomotopyCategory N)
    (δ : Edge s t) {A B C : HomotopyCategory N}
    (hs : A = F.obj (.mk s)) (ht : F.obj (.mk t) = B)

/-- The remaining identifications for the split upper face of `CellPaste`, in
terms of the transposed `u` (`first`), the column-0 `mixedEdge` (`second`),
the row-1 `mixedEdge` (`right`), and the top path (`path`). -/
private def SplitFaceCoordinates (side : A ⟶ C) (leg : B ⟶ C) : Prop :=
  ∃ (x₀ y₀ x₁ y₁ a b : K _⦋0⦌) (first : Edge x₀ y₀) (second : Edge x₁ y₁)
    (right : Edge a b) (path : Δ[1] ⟶ K)
    (hx : x₀ = s) (hm : x₁ = y₀) (ha : a = y₁) (hb : F.obj (.mk b) = C),
    SplitDiagonalEquation first second right (homMk δ) path ∧
    side = eqToHom hs ≫
      ((F.map (homMk (first.ofEq hx rfl)) ≫ F.map (homMk (second.ofEq hm rfl))) ≫
        F.map (homMk (right.ofEq ha rfl))) ≫ eqToHom hb ∧
    ∀ topEdge : Edge t b, SSet.yonedaEquiv.symm topEdge.edge = path →
      F.map (homMk topEdge) ≫ eqToHom hb = eqToHom ht ≫ leg

private theorem splitFaceCoordinates_eq {side : A ⟶ C} {leg : B ⟶ C}
    (h : SplitFaceCoordinates F δ hs ht side leg) :
    side = (eqToHom hs ≫ F.map (homMk δ) ≫ eqToHom ht) ≫ leg := by
  obtain ⟨x₀, y₀, x₁, y₁, a, b, first, second, right, path,
    hx, hm, ha, hb, face, sides, topPath⟩ := h
  obtain ⟨_, _, _, topEdge, htop, eq⟩ := face
  rw [sides, ← F.map_comp, ← F.map_comp, eq, F.map_comp, Category.assoc,
    topPath topEdge htop, Category.assoc, Category.assoc]

end

section
universe w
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

/-- Companion to `CellDiagonal.cellPaste_of_diagonal` matching the split
output of `liftedComponentSides` / `liftedCellSides`: the `lower` face uses
`FaceCoordinates` (for the two sides `row₀` and `col₁` of `upperTriangle ≫ L`)
and the `upper` face uses `SplitFaceCoordinates` (for the transposed `u`,
`col₀`, and `row₁` of `lowerTriangle ≫ L` + `T`), on the same diagonal `δ`. -/
private theorem cellPaste_of_liftedSides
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
        SplitFaceCoordinates F δ hs ht ((D.map (w.app y) ≫ cr.hom.app (G.obj y)) ≫ r.map (cg.hom.app y))
          (upper.inv.app (A.obj y))) :
    (Functor.whiskerLeft I ck.hom ≫ Functor.whiskerRight ci.hom k) ≫
      Functor.whiskerLeft A (lower ≪≫ upper.symm).hom =
    Functor.whiskerRight w D ≫ Functor.whiskerLeft G cr.hom ≫ Functor.whiskerRight cg.hom r := by
  apply cellPaste_of_faces lower upper w A B C D ci cg cr ck
  intro x
  obtain ⟨K, F, s, t, δ, hs, ht, lo, up⟩ := faces x
  exact ⟨eqToHom hs ≫ F.map (homMk δ) ≫ eqToHom ht,
    faceCoordinates_eq F δ hs ht lo, splitFaceCoordinates_eq F δ hs ht up⟩

end

end
end HigherToposTheory.ShiftSection
