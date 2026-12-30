module

public import HigherToposTheory.Chapter6.SpacesSubobjectClassifier
public import HigherToposTheory.Chapter6.EquivalencePullbackSquares
public import HigherToposTheory.Chapter6.SpacesEdgeHomotopy

import all HigherToposTheory.Chapter6.PullbackStableArrowClasses
import all HigherToposTheory.Chapter6.SpacesEdgeHomotopy
import all HigherToposTheory.Chapter6.SpacesSubobjectClassifier
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.MonomorphismCriteria

/-!
# The subobject classifier of spaces

[HTT Example 6.1.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=584), April 9, 2017,
printed p. 566: the two-point discrete space `{0, 1}` is a subobject classifier of the
∞-category `spaces` (`isSubobjectClassifier_spaces`). The module
`Chapter6/SpacesSubobjectClassifier` reduces this to the finality of the inclusion of `true` in
`O^(mono)`, and that finality to two conditions over every object `Y` of `spaces`
(`isHFinal_spacesTrueVertex_iff`). This module proves both (`isHFinal_spacesTrueVertex`).

* **The fibers are homotopy discrete.** For any ∞-category `C` with pullbacks, the strict fiber
  of `O_C^(mono) → C` over `d` is a `0`-truncated Kan complex
  (`isHomotopyTruncated_zero_monomorphismFiber`). It is the subcomplex of the fiber of target
  evaluation `Fun(Δ¹, C) → C` over `d` spanned by the monomorphisms and the pullback squares.
  A monomorphism is a `(-1)`-truncated object of that fiber (Remarks 5.5.6.10 and 5.5.6.12,
  through `arrowTargetFiberIsoFatOvercategory`), so every boundary of dimension at least two in the
  subcomplex extends to a simplex of the fiber (Lemma 5.5.6.3), and the extension lies in the
  subcomplex because its vertices and edges do.
* **The fiber map is surjective on components.** A monomorphism `f : X → Y` of spaces is a
  homotopy equivalence `g` followed by the inclusion `ι` of the components cut out by some
  `χ : Y → {0, 1}`. The strict square with sides `g`, `f`, `ι` and the identity of `Y` is a
  pullback square because two parallel sides are equivalences
  (`isPullbackSquare_of_isEquivalenceEdge_ι`, `isEquivalenceEdge_spacesEdge_iff`), so it is a
  path from `f` to `ι` in the fiber over `Y`. The square of `isPullbackSquare_discreteFiber` is
  an edge of `O^(mono)` from `ι` to the inclusion of `true`, that is, a vertex of the fiber of
  the overcategory over `Y` that the fiber map sends to `ι`.
* **The fiber map is injective on components.** A vertex of the overcategory fiber is
  connected to the square of `isPullbackSquare_discreteFiber` for its image `χ` in `spaces`,
  because the overcategory fiber maps to the mapping space into `{0, 1}` by a trivial
  fibration. The vertices `y` of `Y` for which the point at `y` factors through an arrow in the
  homotopy category of `spaces` are constant along paths in the fiber over `Y`: an edge of
  that fiber is a pullback square over the degenerate edge, whose source side is an
  equivalence. For the inclusion of the components labelled `true` they are exactly those
  components, by `mapπ₀_eq_of_homMk_spacesEdge_eq`. So the image of a vertex determines `χ`.

HTT states the example without proof; the argument here is the Book's own. Both conditions
express that every monomorphism into `Y` is the pullback of `true` along exactly one map
`Y → {0, 1}`, up to the equivalences of the fiber.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint HasSimplicialHomotopyInverse)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The fibers of `O^(mono)` are homotopy discrete -/

section MonomorphismFibers

variable {C : SSet.{u}} [C.Quasicategory]

/-- A vertex of the strict fiber of target evaluation `Fun(Δ¹, C) → C` is a `k`-truncated object
of that fiber exactly when its arrow is a `k`-truncated morphism of `C`. This is the inner step
of the proof of `IsLimitDiagram.isTruncatedMorphism_of_pullback`: the fiber is the fat
overcategory (Remark 5.5.6.12), and Remark 5.5.6.10 compares the two notions of truncation. -/
private theorem isTruncatedObject_arrowTargetFiber_iff (k : ℤ) {d : C _⦋0⦌}
    (w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) (hw : (arrowEndpoint C 1).app (op ⦋0⦌) w = d) :
    IsTruncatedObject k (strictFiberVertex (arrowEndpoint C 1) w hw) ↔
      IsTruncatedMorphism k (arrowVertexEdge w) := by
  subst hw
  let p := arrowEndpoint C 1
  let dw := p.app (op ⦋0⦌) w
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory k (arrowVertexEdge w)]
  have : (simplicialOvercategory (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (fatOvercategory (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_fatOvercategory _
  have : (pullback p (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_of_iso (arrowTargetFiberIsoFatOvercategory dw)
  have hA := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
    (categoricalEquivalences_fatOvercategoryComparison
      (SSet.const dw : (Δ[0] : SSet.{u}) ⟶ C)) (overcategoryVertex (arrowVertexEdge w))
  have hB := isTruncatedObject_iff_of_categoricalEquivalence (k := k)
    (SSet.categoricalEquivalences.of_isIso (arrowTargetFiberIsoFatOvercategory dw).hom)
    (strictFiberVertex p w rfl)
  have hVtx := fatOvercategoryComparison_overcategoryVertex (v := w) (d := dw) rfl
  have hEqEdge : SSet.Edge.mk (arrowVertexEdge w).edge (arrowVertexEdge w).src_eq
      ((arrowVertexEdge w).tgt_eq.trans rfl) = arrowVertexEdge w := SSet.Edge.ext rfl
  rw [hEqEdge] at hVtx
  rw [hVtx] at hA
  exact (hA.symm.trans hB).symm

omit [C.Quasicategory] in
/-- A vertex of a strict fiber over a point lies over that point. -/
private theorem app_fst_strictFiber {E B : SSet.{u}} (r : E ⟶ B) {b : B _⦋0⦌}
    (z : (pullback r (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌) :
    r.app (op ⦋0⦌) ((pullback.fst r _).app (op ⦋0⦌) z) = b := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := r) (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) (op ⦋0⦌)) z
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.const_app] at h
  refine h.trans ?_
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op b = b
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  simp

omit [C.Quasicategory] in
/-- A vertex of a strict fiber over a point is the lift of its image. -/
private theorem eq_strictFiberVertex {E B : SSet.{u}} (r : E ⟶ B) {b : B _⦋0⦌}
    (z : (pullback r (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌) :
    z = strictFiberVertex r ((pullback.fst r _).app (op ⦋0⦌) z) (app_fst_strictFiber r z) := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, strictFiberVertex_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The arrow of a vertex of `O_C^(mono)` is a monomorphism. -/
private theorem isMonomorphism_arrowVertexEdge_of_mem {w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (hw : arrowVertexEquiv C w ∈ monomorphismArrows C) :
    IsTruncatedMorphism (-1) (arrowVertexEdge w) :=
  (isMonomorphism_congr_edge (Edge.mk' (SSet.yonedaEquiv (arrowVertexEquiv C w)))
    (arrowVertexEdge w) (by rw [Edge.mk'_edge, arrowVertexEdge_edge_eq])).1 hw

/-- **The fibers of `O^(mono)` are homotopy discrete.** Let `C` be an ∞-category with pullbacks.
The strict fiber over an object `d` of the right fibration `O_C^(mono) → C` is a `0`-truncated
Kan complex. Its objects are monomorphisms into `d`, which are `(-1)`-truncated objects of the
fiber of `Fun(Δ¹, C) → C` over `d`, so boundaries of dimension at least two extend there. The
extension lies in `O_C^(mono)` again, since its vertices and edges lie in the boundary. -/
theorem isHomotopyTruncated_zero_monomorphismFiber
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) (d : C _⦋0⦌) :
    IsHomotopyTruncated 0 (pullback (arrowClassPullbackTarget (monomorphismArrows C))
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) := by
  let S := monomorphismArrows C
  let A := arrowClassFullSubcategory S
  let O := arrowClassPullbackSubcategory S
  let p := arrowClassPullbackTarget S
  let q := arrowEndpoint C 1
  let Q := pullback q (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  have : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hp : LeanFormalizations.Quasicategories.rightFibrations p :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_arrowClassPullbackTarget
      (isPullbackStableArrowClass_monomorphismArrows C) hX)
  have : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hp _
  have : (fatOvercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_fatOvercategory _
  have : Q.Quasicategory := quasicategory_of_iso (arrowTargetFiberIsoFatOvercategory d)
  let j : (O : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C := O.ι ≫ A.ι
  have hjq : j ≫ q = p := rfl
  let ι : pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) ⟶ Q :=
    pullback.lift (pullback.fst p _ ≫ j) (pullback.snd p _)
      (by rw [Category.assoc, hjq, pullback.condition])
  rw [isHomotopyTruncated_iff_exists_simplex_extension 0]
  intro m hm a
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let z₀ := (pullback.fst p _).app (op ⦋0⦌) (a.app (op ⦋0⦌)
    (LeanFormalizations.Quasicategories.boundaryLastVertex n))
  have hc : IsTruncatedObject (-1) ((a ≫ ι).app (op ⦋0⦌)
      (LeanFormalizations.Quasicategories.boundaryLastVertex n)) := by
    rw [eq_strictFiberVertex q ((a ≫ ι).app (op ⦋0⦌) _), isTruncatedObject_arrowTargetFiber_iff]
    have hfst : (pullback.fst q _).app (op ⦋0⦌) ((a ≫ ι).app (op ⦋0⦌)
        (LeanFormalizations.Quasicategories.boundaryLastVertex n)) = j.app (op ⦋0⦌) z₀ := by
      change (a ≫ ι ≫ pullback.fst q _).app _ _ = _
      rw [pullback.lift_fst]
      rfl
    rw [hfst]
    exact isMonomorphism_arrowVertexEdge_of_mem (arrowVertexEquiv_mem_of_arrowClassPullback z₀)
  obtain ⟨b, hb⟩ := (isTruncatedObject_iff_exists_boundary_extension (k := -1)).1 hc n
    (by omega) (a ≫ ι) rfl
  let σ := b ≫ pullback.fst q _
  have hσ : (boundary (n + 1)).ι ≫ σ = a ≫ pullback.fst p _ ≫ j := by
    rw [← Category.assoc, hb, Category.assoc, pullback.lift_fst]
  have hA : Subcomplex.range σ ≤ A := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨x', rfl⟩ : ∃ x' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, (boundary (n + 1)).ι.app _ x' = x :=
      ⟨⟨x, by rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]; trivial⟩, rfl⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) x'
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    change (σ.app _ ((boundary (n + 1)).ι.app _ x')) = _ at h
    rw [h]
    exact (mem_fullSubcategory_obj_zero _ _).1 (O.ι.app _ _).2
  let σA := Subcomplex.lift σ hA
  have hσA : (boundary (n + 1)).ι ≫ σA = a ≫ pullback.fst p _ ≫ O.ι := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hσ]
    rfl
  have hO : Subcomplex.range σA ≤ O := by
    apply range_le_cartesianEdgeSubcomplex
    intro e
    have he : Subcomplex.range e ≤ boundary (n + 1) := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff,
        boundary_obj_eq_univ 1 (n + 1) (by omega)]
      trivial
    rw [← Subcomplex.lift_ι e he, Category.assoc, hσA, ← Category.assoc, ← Category.assoc]
    exact isCartesianEdge_comp_cartesianEdgeSubcomplex_ι _
  let σO := Subcomplex.lift σA hO
  have hσO : σO ≫ O.ι ≫ A.ι = σ := by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine ⟨pullback.lift σO (b ≫ pullback.snd q _) ?_, ?_⟩
  · change σO ≫ O.ι ≫ A.ι ≫ q = _
    rw [← Category.assoc O.ι, ← Category.assoc, hσO, Category.assoc, pullback.condition,
      Category.assoc]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply (cancel_mono O.ι).1
      rw [Category.assoc, Subcomplex.lift_ι, hσA, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _


/-! ### Objects and edges of `O^(mono)` from squares -/

omit [C.Quasicategory] in
private theorem uncurry_horizontalArrowDiagram_eq (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    MonoidalClosed.uncurry (horizontalArrowDiagram P) = (β_ _ _).hom ≫ P := by
  conv_rhs => rw [← uncurry_horizontalArrowDiagram P]
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

omit [C.Quasicategory] in
/-- The arrow at the vertex `0` of `horizontalArrowDiagram P` is the side `(0, j)` of `P`. -/
private theorem arrowVertexEquiv_horizontalArrowDiagram_zero
    (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ horizontalArrowDiagram P)) =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[1] ≫ P := by
  rw [arrowVertexEquiv_δ_comp, uncurry_horizontalArrowDiagram_eq, ← Category.assoc]
  congr 1

omit [C.Quasicategory] in
/-- The arrow at the vertex `1` of `horizontalArrowDiagram P` is the side `(1, j)` of `P`. -/
private theorem arrowVertexEquiv_horizontalArrowDiagram_one
    (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ horizontalArrowDiagram P)) =
      LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[1] ≫ P := by
  rw [arrowVertexEquiv_δ_comp, uncurry_horizontalArrowDiagram_eq, ← Category.assoc]
  congr 1

/-- **Pullback squares of monomorphisms are edges of `O^(mono)`.** A pullback square `P` whose
two sides `(i, 0) → (i, 1)` are monomorphisms is an edge of `O_C^(mono)` from the side at
`i = 0` to the side at `i = 1`. -/
private theorem exists_monoEdge_of_isPullbackSquare
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (P : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (hP : IsPullbackSquare P)
    (h₀ : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[1] ≫ P ∈
      monomorphismArrows C)
    (h₁ : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[1] ≫ P ∈
      monomorphismArrows C) :
    ∃ E : (Δ[1] : SSet.{u}) ⟶ (arrowClassPullbackSubcategory (monomorphismArrows C) : SSet.{u}),
      E ≫ (arrowClassPullbackSubcategory (monomorphismArrows C)).ι ≫
        (arrowClassFullSubcategory (monomorphismArrows C)).ι = horizontalArrowDiagram P := by
  let S := monomorphismArrows C
  have hA := range_le_arrowClassFullSubcategory S (horizontalArrowDiagram P) (fun j ↦ by
    fin_cases j
    · change arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ _)) ∈ S
      rw [arrowVertexEquiv_horizontalArrowDiagram_one]
      exact h₁
    · change arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ _)) ∈ S
      rw [arrowVertexEquiv_horizontalArrowDiagram_zero]
      exact h₀)
  let EA := Subcomplex.lift _ hA
  have hEA : EA ≫ (arrowClassFullSubcategory S).ι = horizontalArrowDiagram P :=
    Subcomplex.lift_ι _ _
  have hcart : IsCartesianFibration (arrowClassTarget S) :=
    isCartesianFibration_arrowClassTarget (isPullbackStableArrowClass_monomorphismArrows C) hX
  have hO : Subcomplex.range EA ≤ arrowClassPullbackSubcategory S := by
    apply range_le_cartesianEdgeSubcomplex
    intro a
    rcases stdSimplex_one_edge_cases a with h | rfl
    · exact hcart.isCartesianEdge_comp_of_apply_eq a h EA
    · rw [Category.id_comp]
      apply isCartesianEdge_arrowClassTarget
      rw [hEA]
      exact (isCartesianEdge_horizontalArrowDiagram_iff P).2 hP
  exact ⟨Subcomplex.lift _ hO, by rw [← Category.assoc, Subcomplex.lift_ι, hEA]⟩

omit [C.Quasicategory] in
/-- Two objects of `O_C^(S)` with the same arrow are equal. -/
private theorem arrowClassPullback_vertex_ext {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {v w : (arrowClassPullbackSubcategory S : SSet.{u}) _⦋0⦌}
    (h : arrowVertexEquiv C v.1.1 = arrowVertexEquiv C w.1.1) : v = w :=
  Subtype.ext (Subtype.ext ((arrowVertexEquiv C).injective h))

omit [C.Quasicategory] in
/-- The arrow of the vertex `yonedaEquiv (δ i ≫ E)` of an edge `E` of `O_C^(S)`. -/
private theorem arrowVertexEquiv_δ_comp_arrowClassPullback {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (E : (Δ[1] : SSet.{u}) ⟶ (arrowClassPullbackSubcategory S : SSet.{u})) (i : Fin 2) :
    arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ E)).1.1 =
      arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i ≫ E ≫
        (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι)) := by
  rw [SSet.yonedaEquiv_comp (stdSimplex.δ i) (E ≫ _)]
  rfl


omit [C.Quasicategory] in
/-- A vertex of a strict fiber over a point is determined by its image. -/
private theorem strictFiber_vertex_ext {E B : SSet.{u}} {r : E ⟶ B} {b : B _⦋0⦌}
    {z z' : (pullback r (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) _⦋0⦌}
    (h : (pullback.fst r _).app (op ⦋0⦌) z = (pullback.fst r _).app (op ⦋0⦌) z') : z = z' := by
  rw [eq_strictFiberVertex r z, eq_strictFiberVertex r z']
  congr 1

omit [C.Quasicategory] in
/-- An edge of `O_C^(S)` lying over the degenerate edge at `d` joins its two ends in the strict
fiber over `d`. -/
private theorem π₀_mk_eq_of_arrowClassPullback_edge {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    {d : C _⦋0⦌} (E : (Δ[1] : SSet.{u}) ⟶ (arrowClassPullbackSubcategory S : SSet.{u}))
    (hE : E ≫ arrowClassPullbackTarget S = SSet.const d)
    (m m' : (pullback (arrowClassPullbackTarget S) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hm : (pullback.fst (arrowClassPullbackTarget S) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).app
      (op ⦋0⦌) m = SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))
    (hm' : (pullback.fst (arrowClassPullbackTarget S) (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).app
      (op ⦋0⦌) m' = SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) :
    π₀.mk m = π₀.mk m' := by
  let Ed := pullback.lift E (stdSimplex.isTerminalObj₀.from _)
    (by rw [hE, SSet.comp_const])
  have hv (i : Fin 2) : (pullback.fst (arrowClassPullbackTarget S)
      (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ Ed)) = SSet.yonedaEquiv (stdSimplex.δ i ≫ E) := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_fst]
  have h := π₀.sound (Edge.mk' (SSet.yonedaEquiv Ed))
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp] at h
  rwa [strictFiber_vertex_ext (hm.trans (hv 1).symm),
    strictFiber_vertex_ext (hm'.trans (hv 0).symm)]


omit [C.Quasicategory] in
/-- The degenerate edge at a vertex, as a map from `Δ[1]`, is constant. -/
private theorem yonedaEquiv_symm_id_edge (x : C _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id x).edge = SSet.const x := by
  rw [SSet.Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

/-- **The square of an edge of `Fun(Δ¹, C)` over a degenerate edge, in `hC`.** Let `F` be a
Cartesian edge of `Fun(Δ¹, C)` for target evaluation whose target component is the degenerate
edge at `d`. Its source arrow is the composite of the source component, an equivalence, with
its target arrow, in the homotopy category. The square is read through its two triangles, as in
`MonomorphismCriteria.square_two_of_three`. -/
private theorem exists_homMk_square (F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hF : IsCartesianEdge (arrowEndpoint C 1) F) {d : C _⦋0⦌}
    (hd : F ≫ arrowEndpoint C 1 = SSet.const d) :
    ∃ (x₁ x₂ : C _⦋0⦌) (e₁ : SSet.Edge x₁ d) (e₂ : SSet.Edge x₂ d) (h : SSet.Edge x₁ x₂),
      e₁.edge = SSet.yonedaEquiv (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ F))) ∧
      e₂.edge = SSet.yonedaEquiv (arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ F))) ∧
      IsIso (SSet.HomotopyCategory.homMk h) ∧
      SSet.HomotopyCategory.homMk h ≫ SSet.HomotopyCategory.homMk e₂ =
        SSet.HomotopyCategory.homMk e₁ := by
  open CartesianMonoidalCategory MonomorphismCriteria in
  let Ta : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2))
  let Tb : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2))
  let diag : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))
  have ext2 {f g : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      (h₁ : f ≫ CartesianMonoidalCategory.fst _ _ = g ≫ CartesianMonoidalCategory.fst _ _)
      (h₂ : f ≫ CartesianMonoidalCategory.snd _ _ = g ≫ CartesianMonoidalCategory.snd _ _) :
      f = g :=
    CartesianMonoidalCategory.hom_ext _ _ h₁ h₂
  have hmap {f g : (Δ[1] : SSet.{u}) ⟶ Δ[1]}
      (h : ∀ i : Fin 2, (SSet.yonedaEquiv f) i = (SSet.yonedaEquiv g) i) : f = g := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    exact h
  have ha₂ : stdSimplex.δ 2 ≫ Ta = CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 1) := by
    apply ext2 <;> simp only [Ta, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have ha₀ : stdSimplex.δ 0 ≫ Ta =
      CartesianMonoidalCategory.lift (SSet.const (MonomorphismCriteria.iv 1))
        (𝟙 (Δ[1] : SSet.{u})) := by
    apply ext2 <;> simp only [Ta, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have ha₁ : stdSimplex.δ 1 ≫ Ta = diag := by
    apply ext2 <;> simp only [Ta, diag, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hb₂ : stdSimplex.δ 2 ≫ Tb =
      CartesianMonoidalCategory.lift (SSet.const (MonomorphismCriteria.iv 0))
        (𝟙 (Δ[1] : SSet.{u})) := by
    apply ext2 <;> simp only [Tb, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hb₀ : stdSimplex.δ 0 ≫ Tb = CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ 0) := by
    apply ext2 <;> simp only [Tb, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  have hb₁ : stdSimplex.δ 1 ≫ Tb = diag := by
    apply ext2 <;> simp only [Tb, diag, CartesianMonoidalCategory.comp_lift,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd] <;> apply hmap <;>
      intro i <;> fin_cases i <;> (with_unfolding_all rfl)
  obtain ⟨a₀, a₁, a₂, ea₀₁, ea₁₂, ea₀₂, ha, hsa⟩ :=
    SSet.Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv (Ta ≫ MonoidalClosed.uncurry F))
  obtain ⟨b₀, b₁, b₂, eb₀₁, eb₁₂, eb₀₂, hb, hsb⟩ :=
    SSet.Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv (Tb ≫ MonoidalClosed.uncurry F))
  have face (T : (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]) {x₀ x₁ x₂ : C _⦋0⦌}
      {e₀₁ : SSet.Edge x₀ x₁} {e₁₂ : SSet.Edge x₁ x₂} {e₀₂ : SSet.Edge x₀ x₂}
      (hc : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
      (hs : hc.simplex = SSet.yonedaEquiv (T ≫ MonoidalClosed.uncurry F)) :
      e₀₁.edge = SSet.yonedaEquiv ((stdSimplex.δ 2 ≫ T) ≫ MonoidalClosed.uncurry F) ∧
      e₁₂.edge = SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ T) ≫ MonoidalClosed.uncurry F) ∧
      e₀₂.edge = SSet.yonedaEquiv ((stdSimplex.δ 1 ≫ T) ≫ MonoidalClosed.uncurry F) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hc.d₂, hs, Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
    · rw [← hc.d₀, hs, Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
    · rw [← hc.d₁, hs, Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  obtain ⟨hfa₂, hfa₀, hfa₁⟩ := face Ta ha hsa
  obtain ⟨hfb₂, hfb₀, hfb₁⟩ := face Tb hb hsb
  rw [ha₂, ← arrowVertexEquiv_δ_comp] at hfa₂
  rw [ha₀, ← MonomorphismCriteria.curry_arrowEndpoint_eq, hd] at hfa₀
  rw [ha₁] at hfa₁
  rw [hb₂, ← MonomorphismCriteria.curry_arrowEndpoint_eq] at hfb₂
  rw [hb₀, ← arrowVertexEquiv_δ_comp] at hfb₀
  rw [hb₁, ← hfa₁] at hfb₁
  -- The target component is the degenerate edge at `d`.
  have hid : SSet.yonedaEquiv (SSet.const d : (Δ[1] : SSet.{u}) ⟶ C) = (SSet.Edge.id d).edge := by
    rw [← yonedaEquiv_symm_id_edge, Equiv.apply_symm_apply]
  rw [hid] at hfa₀
  obtain rfl : a₁ = d := by rw [← ea₁₂.src_eq, hfa₀]; exact (SSet.Edge.id d).src_eq
  obtain rfl : a₂ = a₁ := by rw [← ea₁₂.tgt_eq, hfa₀]; exact (SSet.Edge.id a₁).tgt_eq
  obtain rfl : ea₁₂ = SSet.Edge.id a₂ := SSet.Edge.ext hfa₀
  obtain rfl : b₀ = a₀ := by rw [← eb₀₂.src_eq, hfb₁]; exact ea₀₂.src_eq
  obtain rfl : b₂ = a₂ := by rw [← eb₀₂.tgt_eq, hfb₁]; exact ea₀₂.tgt_eq
  obtain rfl : eb₀₂ = ea₀₂ := SSet.Edge.ext hfb₁
  have hiso : IsEquivalenceEdge (F ≫ arrowEndpoint C 1) := by
    rw [hd, IsEquivalenceEdge, hid, isIso_homMk_mk'_iff, SSet.HomotopyCategory.homMk_id]
    infer_instance
  have hsrc := (isCartesianEdge_arrowTarget_iff_isEquivalenceEdge F hiso).1 hF
  rw [IsEquivalenceEdge, ← hfb₂, isIso_homMk_mk'_iff] at hsrc
  refine ⟨b₀, b₁, ea₀₁, eb₁₂, eb₀₁, hfa₂, hfb₀, hsrc, ?_⟩
  rw [SSet.HomotopyCategory.homMk_comp_homMk hb, ← SSet.HomotopyCategory.homMk_comp_homMk ha,
    SSet.HomotopyCategory.homMk_id, Category.comp_id]

end MonomorphismFibers

/-! ### Squares of Kan complexes as squares of `spaces` -/

section StrictSquare

variable {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
  (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) (w : fst ≫ f = snd ≫ g)

private theorem comp_strictKanSquareNerve {e : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1]}
    {i j k l : Fin 2} {hik : i ≤ k} {hjl : j ≤ l}
    (he : SSet.yonedaEquiv e = squareTensorEdge i j k l hik hjl) :
    e ≫ strictKanSquareNerve fst snd f g w = SSet.yonedaEquiv.symm
      ((strictKanSquareNerve fst snd f g w).app (op ⦋1⦌) (squareTensorEdge i j k l hik hjl)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, he, Equiv.apply_symm_apply]

/-- The edge `(0, 0) → (1, 0)` of the square of a commutative square of Kan complexes. -/
private theorem ι₀_strictKanSquareNerve :
    SSet.ι₀ ≫ strictKanSquareNerve fst snd f g w = SSet.yonedaEquiv.symm (spacesEdge fst).edge := by
  rw [comp_strictKanSquareNerve fst snd f g w (e := SSet.ι₀) (i := 0) (j := 0) (k := 1) (l := 0)
    (hik := by decide) (hjl := by decide)
    (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl),
    strictKanSquareNerve_edge₁_eq_spacesEdge]

/-- The edge `(0, 1) → (1, 1)` of the square of a commutative square of Kan complexes. -/
private theorem ι₁_strictKanSquareNerve :
    SSet.ι₁ ≫ strictKanSquareNerve fst snd f g w = SSet.yonedaEquiv.symm (spacesEdge g).edge := by
  rw [comp_strictKanSquareNerve fst snd f g w (e := SSet.ι₁) (i := 0) (j := 1) (k := 1) (l := 1)
    (hik := by decide) (hjl := by decide)
    (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl),
    strictKanSquareNerve_edge₄_eq_spacesEdge]

/-- The edge `(0, 0) → (0, 1)` of the square of a commutative square of Kan complexes. -/
private theorem leftCylinderEndpoint_zero_strictKanSquareNerve :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[1] ≫
      strictKanSquareNerve fst snd f g w = SSet.yonedaEquiv.symm (spacesEdge snd).edge := by
  rw [comp_strictKanSquareNerve fst snd f g w
    (e := LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 Δ[1])
    (i := 0) (j := 0) (k := 0) (l := 1) (hik := by decide) (hjl := by decide)
    (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl),
    strictKanSquareNerve_edge₂_eq_spacesEdge]

/-- The edge `(1, 0) → (1, 1)` of the square of a commutative square of Kan complexes. -/
private theorem leftCylinderEndpoint_one_strictKanSquareNerve :
    LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[1] ≫
      strictKanSquareNerve fst snd f g w = SSet.yonedaEquiv.symm (spacesEdge f).edge := by
  rw [comp_strictKanSquareNerve fst snd f g w
    (e := LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 Δ[1])
    (i := 1) (j := 0) (k := 1) (l := 1) (hik := by decide) (hjl := by decide)
    (by apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl),
    strictKanSquareNerve_edge₃_eq_spacesEdge]

end StrictSquare

/-- The arrow of `spaces` given by a monomorphism lies in the class of monomorphisms. -/
private theorem spacesEdge_mem_monomorphismArrows {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] {f : X ⟶ Y} (hf : IsMonomorphism (spacesEdge f)) :
    SSet.yonedaEquiv.symm (spacesEdge f).edge ∈ monomorphismArrows spaces.{u} := by
  change IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (spacesEdge f).edge)))
  rw [Equiv.apply_symm_apply]
  exact (isMonomorphism_congr_edge (Edge.mk' (spacesEdge f).edge) (spacesEdge f) rfl).2 hf


/-! ### The fibers of `O^(mono) → spaces` and of the overcategory of `true` -/

section SpacesFibers

open LeanFormalizations.Quasicategories (leftJoinExtensionsProjection
  leftJoinExtensionsSimplexEquiv)

/-- The vertices `y` of `Y` such that the map from the point at `y`, as a morphism of `hS`,
factors through the arrow `a` of `spaces` into `Y`. For an inclusion of a union of components
these are the vertices of the union (`hitVertices_discreteFiber`), and they do not change along
a path in the fiber of `O^(mono)` over `Y` (`hitVertices_eq_of_π₀_mk_eq`). -/
private def hitVertices (Y : SSet.{u}) [Y.KanComplex] (a : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    Set (Y _⦋0⦌) :=
  {y | ∃ (x : spaces.{u} _⦋0⦌)
    (φ : SSet.HomotopyCategory.mk (spaces.ofKan (KanCat.of onePointSpace.{u}.obj)) ⟶
      SSet.HomotopyCategory.mk x) (e : SSet.Edge x (spaces.ofKan (KanCat.of Y))),
    e.edge = SSet.yonedaEquiv a ∧ φ ≫ SSet.HomotopyCategory.homMk e =
      SSet.HomotopyCategory.homMk (spacesEdge (SSet.const y : onePointSpace.{u}.obj ⟶ Y))}

/-- Vertices of the same component of the fiber of `O^(mono)` over `Y` hit the same vertices of
`Y`. An edge of the fiber is a pullback square over the degenerate edge at `Y`, so its source
component is an equivalence that identifies the two arrows in `hS`. -/
private theorem hitVertices_eq_of_π₀_mk_eq (Y : SSet.{u}) [Y.KanComplex]
    {m₁ m₂ : (pullback (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
      (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (h : π₀.mk m₁ = π₀.mk m₂) :
    hitVertices Y (arrowVertexEquiv spaces.{u}
        ((pullback.fst (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
          (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
            (op ⦋0⦌) m₁).1.1) =
      hitVertices Y (arrowVertexEquiv spaces.{u}
        ((pullback.fst (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
          (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
            (op ⦋0⦌) m₂).1.1) := by
  let S := monomorphismArrows spaces.{u}
  let p := arrowClassPullbackTarget S
  let d := spaces.ofKan (KanCat.of Y)
  let Φ : (pullback p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌ →
      Set (Y _⦋0⦌) := fun m ↦
    hitVertices Y (arrowVertexEquiv spaces.{u} ((pullback.fst p _).app (op ⦋0⦌) m).1.1)
  suffices hΦ : ∀ ⦃m m'⦄ (_ : SSet.Edge m m'), Φ m = Φ m' by
    simpa only [Φ, π₀.lift_mk] using congrArg (π₀.lift Φ hΦ) h
  intro m m' e
  let E := SSet.yonedaEquiv.symm e.edge ≫ pullback.fst p (SSet.const d)
  let F := E ≫ (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι
  have hFd : F ≫ arrowEndpoint spaces.{u} 1 = SSet.const d := by
    change (SSet.yonedaEquiv.symm e.edge ≫ pullback.fst p _) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  have hFc : IsCartesianEdge (arrowEndpoint spaces.{u} 1) F := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram]
    have := (isCartesianEdge_arrowClassTarget_iff (isPullbackStableArrowClass_monomorphismArrows _)
      exists_isInfinityLimit_spaces_horn22 _).1
      (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι E)
    rw [show F = (E ≫ (arrowClassPullbackSubcategory S).ι) ≫ (arrowClassFullSubcategory S).ι from
      (Category.assoc _ _ _).symm]
    exact this
  obtain ⟨x₁, x₂, e₁, e₂, k, he₁, he₂, hk, hcomp⟩ := exists_homMk_square F hFc hFd
  have hv (i : Fin 2) : (pullback.fst p (SSet.const d)).app (op ⦋0⦌)
      ((pullback p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).δ i e.edge) =
        SSet.yonedaEquiv (stdSimplex.δ i ≫ E) := by
    have hδ : (pullback p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).δ i e.edge =
        SSet.yonedaEquiv (stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge) := by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    rw [hδ, ← SSet.yonedaEquiv_comp, Category.assoc]
  have ha₁ : e₁.edge = SSet.yonedaEquiv (arrowVertexEquiv spaces.{u}
      ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) m).1.1) := by
    rw [he₁, ← e.src_eq, hv 1, arrowVertexEquiv_δ_comp_arrowClassPullback]
  have ha₂ : e₂.edge = SSet.yonedaEquiv (arrowVertexEquiv spaces.{u}
      ((pullback.fst p (SSet.const d)).app (op ⦋0⦌) m').1.1) := by
    rw [he₂, ← e.tgt_eq, hv 0, arrowVertexEquiv_δ_comp_arrowClassPullback]
  ext y
  constructor
  · rintro ⟨x, φ, e', he', hφ⟩
    have hee : e'.edge = e₁.edge := he'.trans ha₁.symm
    obtain rfl : x = x₁ := by rw [← e'.src_eq, hee, e₁.src_eq]
    obtain rfl : e' = e₁ := SSet.Edge.ext hee
    exact ⟨x₂, φ ≫ SSet.HomotopyCategory.homMk k, e₂, ha₂, by rw [Category.assoc, hcomp, hφ]⟩
  · rintro ⟨x, φ, e', he', hφ⟩
    have hee : e'.edge = e₂.edge := he'.trans ha₂.symm
    obtain rfl : x = x₂ := by rw [← e'.src_eq, hee, e₂.src_eq]
    obtain rfl : e' = e₂ := SSet.Edge.ext hee
    refine ⟨x₁, φ ≫ inv (SSet.HomotopyCategory.homMk k), e₁, ha₁, ?_⟩
    rw [← hcomp, Category.assoc, IsIso.inv_hom_id_assoc, hφ]

/-- The inclusion of the components labelled `true` hits exactly the vertices labelled `true`.
The converse inclusion reads components from the homotopy category of `spaces`
(`mapπ₀_eq_of_homMk_spacesEdge_eq`). -/
private theorem hitVertices_discreteFiber (Y : SSet.{u}) [Y.KanComplex]
    (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj) :
    hitVertices Y (SSet.yonedaEquiv.symm (spacesEdge (discreteFiber χ ⟨true⟩).ι).edge) =
      {y | χ.app (op ⦋0⦌) y = ⟨true⟩} := by
  let ι := (discreteFiber χ ⟨true⟩).ι
  ext y
  constructor
  · rintro ⟨x, φ, e, he, hφ⟩
    rw [Equiv.apply_symm_apply] at he
    obtain rfl : x = spaces.ofKan (KanCat.of (discreteFiber χ ⟨true⟩ : SSet.{u})) := by
      rw [← e.src_eq, he]
      exact (spacesEdge ι).src_eq
    obtain rfl : e = spacesEdge ι := SSet.Edge.ext he
    obtain ⟨a, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
    let a' : SSet.Edge (spaces.ofKan (KanCat.of onePointSpace.{u}.obj))
        (spaces.ofKan (KanCat.of (discreteFiber χ ⟨true⟩ : SSet.{u}))) := a
    have hφ' : SSet.HomotopyCategory.homMk (spacesEdge (spacesEdgeMap a')) ≫
        SSet.HomotopyCategory.homMk (spacesEdge ι) =
          SSet.HomotopyCategory.homMk (spacesEdge (SSet.const y : onePointSpace.{u}.obj ⟶ Y)) := by
      rw [spacesEdge_spacesEdgeMap]
      exact hφ
    rw [SSet.HomotopyCategory.homMk_comp_homMk (spacesEdgeCompStruct _ _)] at hφ'
    have h := congrFun (mapπ₀_eq_of_homMk_spacesEdge_eq hφ') (π₀.mk PUnit.unit)
    rw [mapπ₀_mk, mapπ₀_mk] at h
    have hl := congrArg (discreteLabelComponents χ ⟨true⟩) h
    have hy : (SSet.const y : onePointSpace.{u}.obj ⟶ Y).app (op ⦋0⦌) PUnit.unit = y :=
      map_const_zero_zero y
    simp only [discreteLabelComponents, π₀.lift_mk, hy] at hl
    change χ.app (op ⦋0⦌) y = ⟨true⟩
    rw [← hl]
    exact ((spacesEdgeMap a').app (op ⦋0⦌) PUnit.unit).2
  · intro hy
    let z : (discreteFiber χ ⟨true⟩ : SSet.{u}) _⦋0⦌ := ⟨y, hy⟩
    refine ⟨_, SSet.HomotopyCategory.homMk
      (spacesEdge (SSet.const z : onePointSpace.{u}.obj ⟶ _)), spacesEdge ι,
      (Equiv.apply_symm_apply _ _).symm, ?_⟩
    rw [SSet.HomotopyCategory.homMk_comp_homMk (spacesEdgeCompStruct _ _), SSet.const_comp]
    rfl

/-- A map to the discrete space `{0, 1}` is determined by the vertices it labels `true`. -/
private theorem discreteLabel_ext {Y : SSet.{u}} {χ χ' : Y ⟶ (discreteKan (ULift.{u} Bool)).obj}
    (h : ∀ y : Y _⦋0⦌, χ.app (op ⦋0⦌) y = ⟨true⟩ ↔ χ'.app (op ⦋0⦌) y = ⟨true⟩) : χ = χ' := by
  ext ⟨n⟩ σ
  change χ.app (op n) σ = χ'.app (op n) σ
  rw [← discreteLabel_map χ (SimplexCategory.const ⦋0⦌ n 0).op σ,
    ← discreteLabel_map χ' (SimplexCategory.const ⦋0⦌ n 0).op σ]
  have := h (Y.map (SimplexCategory.const ⦋0⦌ n 0).op σ)
  revert this
  generalize χ.app (op ⦋0⦌) _ = a
  generalize χ'.app (op ⦋0⦌) _ = b
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> simp


/-- **Every monomorphism into `Y` is connected to a union of components.** A vertex `m` of the
fiber of `O^(mono)` over `Y` is a monomorphism `f : X → Y`, which factors as a homotopy
equivalence `g` followed by the inclusion `ι` of a union of components cut out by some `χ`. The
strict square with sides `g`, `f`, `ι` and the identity of `Y` is a pullback square, since `g`
and the identity are equivalences (`isPullbackSquare_of_isEquivalenceEdge_ι`). It is an edge of
the fiber from `m` to the arrow `ι`. -/
private theorem exists_discreteFiber_π₀_mk_eq (Y : SSet.{u}) [Y.KanComplex]
    (m : (pullback (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
      (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    ∃ χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj, ∀ n : (pullback
      (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
      (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌,
      arrowVertexEquiv spaces.{u} ((pullback.fst
        (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
        (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
          (op ⦋0⦌) n).1.1 =
        SSet.yonedaEquiv.symm (spacesEdge (discreteFiber χ ⟨true⟩).ι).edge →
      π₀.mk m = π₀.mk n := by
  let S := monomorphismArrows spaces.{u}
  let p := arrowClassPullbackTarget S
  let d := spaces.ofKan (KanCat.of Y)
  let z := (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌) m
  let f₀ := arrowVertexEquiv spaces.{u} z.1.1
  have hf₀ : f₀ ∈ S := arrowVertexEquiv_mem_of_arrowClassPullback z
  have htgt : spaces.{u}.δ 0 (SSet.yonedaEquiv f₀) = d := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← arrowClassPullbackTarget_app_zero]
    exact app_fst_strictFiber p m
  let x := spaces.{u}.δ 1 (SSet.yonedaEquiv f₀)
  let X := spaces.vertexEquiv x
  have : X.obj.KanComplex := X.property
  let e : SSet.Edge (spaces.ofKan (KanCat.of X.obj)) d :=
    SSet.Edge.mk (SSet.yonedaEquiv f₀) (spaces.ofKan_vertexEquiv x).symm htgt
  have he : IsMonomorphism e :=
    (isMonomorphism_congr_edge (Edge.mk' (SSet.yonedaEquiv f₀)) e rfl).1 hf₀
  obtain ⟨f, χ, g, hfe, hgι, hinv⟩ := (isMonomorphism_spaces_iff_exists_discreteFiber e).1 he
  refine ⟨χ, fun n hn ↦ ?_⟩
  let ι := (discreteFiber χ ⟨true⟩).ι
  have w : g ≫ ι = f ≫ 𝟙 Y := by rw [hgι, Category.comp_id]
  let P := strictKanSquareNerve g f ι (𝟙 Y) w
  have hP : IsPullbackSquare P := isPullbackSquare_of_isEquivalenceEdge_ι P
    (by rw [ι₀_strictKanSquareNerve]; exact (isEquivalenceEdge_spacesEdge_iff g).2 hinv)
    (by
      rw [ι₁_strictKanSquareNerve]
      exact (isEquivalenceEdge_spacesEdge_iff _).2 (hasSimplicialHomotopyInverse_of_isIso _))
  have hf : SSet.yonedaEquiv.symm (spacesEdge f).edge = f₀ := by
    rw [hfe]
    exact Equiv.symm_apply_apply _ _
  obtain ⟨E, hE⟩ := exists_monoEdge_of_isPullbackSquare exists_isInfinityLimit_spaces_horn22 P hP
    (by rw [leftCylinderEndpoint_zero_strictKanSquareNerve, hf]; exact hf₀)
    (by
      rw [leftCylinderEndpoint_one_strictKanSquareNerve]
      exact spacesEdge_mem_monomorphismArrows (isMonomorphism_spacesEdge_discreteFiber_ι χ _))
  have hEp : E ≫ p = SSet.const d := by
    change E ≫ (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι ≫
      arrowEndpoint spaces.{u} 1 = _
    rw [← Category.assoc (arrowClassPullbackSubcategory S).ι, ← Category.assoc, hE,
      horizontalArrowDiagram_endpoint_one, ι₁_strictKanSquareNerve, spacesEdge_id,
      yonedaEquiv_symm_id_edge]
  refine π₀_mk_eq_of_arrowClassPullback_edge E hEp m n ?_ ?_
  · apply arrowClassPullback_vertex_ext
    rw [arrowVertexEquiv_δ_comp_arrowClassPullback, hE,
      arrowVertexEquiv_horizontalArrowDiagram_zero, leftCylinderEndpoint_zero_strictKanSquareNerve,
      hf]
  · apply arrowClassPullback_vertex_ext
    rw [hn, arrowVertexEquiv_δ_comp_arrowClassPullback, hE,
      arrowVertexEquiv_horizontalArrowDiagram_one, leftCylinderEndpoint_one_strictKanSquareNerve]

/-- The face `δ 1` of `Δ[0] ⋆ Δ[0] ≅ Δ[1]` is the inclusion of the first factor. -/
private theorem δ_one_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ 1 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  rw [← cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
  rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl

/-- The face `δ 0` of `Δ[0] ⋆ Δ[0] ≅ Δ[1]` is the inclusion of the second factor. -/
private theorem δ_zero_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ 0 ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  rw [← cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id,
    LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
  rw [CosimplicialObject.δ]; congr 1; ext i : 3; fin_cases i; rfl

/-- **The label of a vertex of the overcategory fiber.** A vertex of the fiber over `Y` of the
overcategory of `true` is an edge of `O^(mono)` into the inclusion of `true`. Its image in
`spaces` is an arrow from `Y` to `{0, 1}`, that is, `spacesEdge χ` for a map `χ`. -/
private theorem exists_sliceFiber_label (Y : SSet.{u}) [Y.KanComplex]
    (s : (pullback (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫
      arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
      (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌) :
    ∃ χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj,
      (leftJoinExtensionsSimplexEquiv (SSet.const spacesTrueVertex.{u}) ⦋0⦌
        ((pullback.fst (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫
          arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
          (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
            (op ⦋0⦌) s)).val ≫
          arrowClassPullbackTarget (monomorphismArrows spaces.{u}) =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          SSet.yonedaEquiv.symm (spacesEdge χ).edge := by
  let p := arrowClassPullbackTarget (monomorphismArrows spaces.{u})
  let d := spaces.ofKan (KanCat.of Y)
  let t := (pullback.fst (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫ p)
    (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌) s
  let c := leftJoinExtensionsSimplexEquiv (SSet.const spacesTrueVertex.{u}) ⦋0⦌ t
  let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0
  let e := j.inv ≫ c.val ≫ p
  have h₁ : spaces.{u}.δ 1 (SSet.yonedaEquiv e) = d := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv,
      ← Category.assoc, SSet.yonedaEquiv_comp]
    exact app_fst_strictFiber _ s
  have h₀ : spaces.{u}.δ 0 (SSet.yonedaEquiv e) =
      spaces.ofKan (KanCat.of (discreteKan (ULift.{u} Bool)).obj) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv,
      ← Category.assoc, c.property, SSet.const_comp, SSet.yonedaEquiv_const]
    exact spacesTrueVertex_target
  let e' : SSet.Edge d (spaces.ofKan (KanCat.of (discreteKan (ULift.{u} Bool)).obj)) :=
    SSet.Edge.mk (SSet.yonedaEquiv e) h₁ h₀
  refine ⟨spacesEdgeMap e', ?_⟩
  rw [spacesEdge_spacesEdgeMap]
  change c.val ≫ p = j.hom ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv e)
  rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- **The pullback of `true` along `χ` as a vertex of the overcategory fiber.** The square of
`isPullbackSquare_discreteFiber` is an edge of `O^(mono)` from the inclusion of the components
labelled `true` to the inclusion of `true`. As a vertex of the fiber over `Y` of the overcategory
of `true`, the fiber map `rightFibrationSliceFiberMap` sends it to that inclusion, and its image
in `spaces` is `spacesEdge χ`. -/
private theorem exists_sliceFiber_discreteFiber (Y : SSet.{u}) [Y.KanComplex]
    (χ : Y ⟶ (discreteKan (ULift.{u} Bool)).obj) :
    ∃ s : (pullback (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫
      arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
      (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌,
      arrowVertexEquiv spaces.{u} ((pullback.fst
        (arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
        (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
          (op ⦋0⦌) ((rightFibrationSliceFiberMap
            (arrowClassPullbackTarget (monomorphismArrows spaces.{u})) spacesTrueVertex
            (spaces.ofKan (KanCat.of Y))).app (op ⦋0⦌) s)).1.1 =
        SSet.yonedaEquiv.symm (spacesEdge (discreteFiber χ ⟨true⟩).ι).edge ∧
      (leftJoinExtensionsSimplexEquiv (SSet.const spacesTrueVertex.{u}) ⦋0⦌
        ((pullback.fst (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫
          arrowClassPullbackTarget (monomorphismArrows spaces.{u}))
          (SSet.const (spaces.ofKan (KanCat.of Y)) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app
            (op ⦋0⦌) s)).val ≫
          arrowClassPullbackTarget (monomorphismArrows spaces.{u}) =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u + 1} 0 0).hom ≫
          SSet.yonedaEquiv.symm (spacesEdge χ).edge := by
  let S := monomorphismArrows spaces.{u}
  let p := arrowClassPullbackTarget S
  let d := spaces.ofKan (KanCat.of Y)
  let P := strictKanSquareNerve (discreteFiberToPoint χ ⟨true⟩) (discreteFiber χ ⟨true⟩).ι
    (discreteKanPoint ⟨true⟩) χ (isPullback_discreteFiber χ ⟨true⟩).w
  obtain ⟨E, hE⟩ := exists_monoEdge_of_isPullbackSquare exists_isInfinityLimit_spaces_horn22 P
    (isPullbackSquare_discreteFiber χ ⟨true⟩)
    (by
      rw [leftCylinderEndpoint_zero_strictKanSquareNerve]
      exact spacesEdge_mem_monomorphismArrows (isMonomorphism_spacesEdge_discreteFiber_ι χ _))
    (by
      rw [leftCylinderEndpoint_one_strictKanSquareNerve]
      exact spacesTrueArrow_mem_monomorphismArrows)
  have hEp : E ≫ p = SSet.yonedaEquiv.symm (spacesEdge χ).edge := by
    change E ≫ (arrowClassPullbackSubcategory S).ι ≫ (arrowClassFullSubcategory S).ι ≫
      arrowEndpoint spaces.{u} 1 = _
    rw [← Category.assoc (arrowClassPullbackSubcategory S).ι, ← Category.assoc, hE,
      horizontalArrowDiagram_endpoint_one, ι₁_strictKanSquareNerve]
  have htgt : SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E) = spacesTrueVertex.{u} := by
    apply arrowClassPullback_vertex_ext
    rw [arrowVertexEquiv_δ_comp_arrowClassPullback, hE, arrowVertexEquiv_horizontalArrowDiagram_one,
      leftCylinderEndpoint_one_strictKanSquareNerve, spacesTrueVertex,
      arrowVertexEquiv_arrowClassPullbackVertex]
    rfl
  let eO : SSet.Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)) spacesTrueVertex.{u} :=
    SSet.Edge.mk (SSet.yonedaEquiv E) (by rw [← stdSimplex.yonedaEquiv_δ_comp])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, htgt])
  have hproj := sharedOvercategoryVertex_projection eO
  have hpc : p.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E)) = d := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hEp, SSet.Edge.δ_one_yonedaEquiv_symm,
      Equiv.apply_symm_apply]
  let s := strictFiberVertex (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫ p)
    (sharedOvercategoryVertex eO) (by
      change p.app (op ⦋0⦌) ((leftJoinExtensionsProjection _).app (op ⦋0⦌) _) = d
      rw [hproj, hpc])
  refine ⟨s, ?_, ?_⟩
  · have hR : (pullback.fst p (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌)
        ((rightFibrationSliceFiberMap p spacesTrueVertex d).app (op ⦋0⦌) s) =
          SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E) := by
      change ((rightFibrationSliceFiberMap p spacesTrueVertex d) ≫ pullback.fst p _).app _ s = _
      rw [rightFibrationSliceFiberMap, LeanFormalizations.Quasicategories.vertexFiberMap,
        pullback.lift_fst]
      change (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u})).app (op ⦋0⦌)
        ((pullback.fst (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫ p)
          (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌) s) = _
      rw [strictFiberVertex_fst, hproj]
    rw [hR, arrowVertexEquiv_δ_comp_arrowClassPullback, hE,
      arrowVertexEquiv_horizontalArrowDiagram_zero, leftCylinderEndpoint_zero_strictKanSquareNerve]
  · change (leftJoinExtensionsSimplexEquiv _ ⦋0⦌
      ((pullback.fst (leftJoinExtensionsProjection (SSet.const spacesTrueVertex.{u}) ≫ p)
        (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).app (op ⦋0⦌) s)).val ≫ p = _
    rw [strictFiberVertex_fst, sharedOvercategoryVertex_simplexEquiv_val, Category.assoc]
    change _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv E) ≫ p = _
    rw [Equiv.symm_apply_apply, hEp]


/-- The fiber map is surjective on components: every monomorphism into `Y` is connected to the
inclusion of a union of components, which is the image of its pullback square with `true`. -/
private theorem surjective_mapπ₀_spacesTrueSliceFiberMap (Y : SSet.{u}) [Y.KanComplex] :
    Function.Surjective (mapπ₀ (rightFibrationSliceFiberMap
      (arrowClassPullbackTarget (monomorphismArrows spaces.{u})) spacesTrueVertex
      (spaces.ofKan (KanCat.of Y)))) := by
  intro c
  obtain ⟨m, rfl⟩ := π₀.mk_surjective c
  obtain ⟨χ, hχ⟩ := exists_discreteFiber_π₀_mk_eq Y m
  obtain ⟨u, hu, -⟩ := exists_sliceFiber_discreteFiber Y χ
  exact ⟨π₀.mk u, by rw [mapπ₀_mk]; exact (hχ _ hu).symm⟩

/-- The fiber map is injective on components. A vertex of the overcategory fiber is determined up
to a path by its image `χ` in `spaces`, because the overcategory fiber maps to the mapping space
into `{0, 1}` by a trivial fibration (`rlp_rightFibrationSlicePostcompFiberMap`). So it is
connected to the square of `isPullbackSquare_discreteFiber`, whose image in the fiber of
`O^(mono)` is the inclusion of the components labelled `true`. The vertices of `Y` that this
inclusion hits recover `χ` and are constant along paths (`hitVertices_eq_of_π₀_mk_eq`). -/
private theorem injective_mapπ₀_spacesTrueSliceFiberMap (Y : SSet.{u}) [Y.KanComplex] :
    Function.Injective (mapπ₀ (rightFibrationSliceFiberMap
      (arrowClassPullbackTarget (monomorphismArrows spaces.{u})) spacesTrueVertex
      (spaces.ofKan (KanCat.of Y)))) := by
  let p := arrowClassPullbackTarget (monomorphismArrows spaces.{u})
  let d := spaces.ofKan (KanCat.of Y)
  let v := spacesTrueVertex.{u}
  let K : (Δ[0] : SSet.{u + 1}) ⟶ _ := SSet.const v
  have : (Δ[0] : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hp : LeanFormalizations.Quasicategories.rightFibrations p :=
    rightFibrations_spacesMonoTarget
  let : SSet.InnerFibration p := (SSet.innerFibration_iff _).2
    (LeanFormalizations.Quasicategories.rightFibrations_le_innerFibrations _ hp)
  let : (arrowClassPullbackSubcategory (monomorphismArrows spaces.{u}) :
    SSet.{u + 1}).Quasicategory := SSet.quasicategory_of_innerFibration p
  have hq : LeanFormalizations.Quasicategories.rightFibrations
      (leftJoinExtensionsProjection K ≫ p) :=
    LeanFormalizations.Quasicategories.rightFibrations.comp_mem _ _
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _) hp
  have : (pullback (leftJoinExtensionsProjection K ≫ p)
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _ hq _
  have : (pullback (leftJoinExtensionsProjection (K ≫ p))
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations _
      (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _) _
  let T := rightFibrationSlicePostcompFiberMap p v d
  have hl := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    _ (rlp_rightFibrationSlicePostcompFiberMap p hp v d)
  have hTinj : Function.Injective (mapπ₀ T) :=
    (bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory T
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan T).2 hl)).1
  let fstS := pullback.fst (leftJoinExtensionsProjection K ≫ p)
    (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  let fstM := pullback.fst (leftJoinExtensionsProjection (K ≫ p))
    (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  have hT : ∀ s s' : (pullback (leftJoinExtensionsProjection K ≫ p)
      (SSet.const d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌,
      (leftJoinExtensionsSimplexEquiv K ⦋0⦌ (fstS.app (op ⦋0⦌) s)).val ≫ p =
        (leftJoinExtensionsSimplexEquiv K ⦋0⦌ (fstS.app (op ⦋0⦌) s')).val ≫ p →
      π₀.mk s = π₀.mk s' := by
    intro s s' hss
    have hfst (t) : fstM.app (op ⦋0⦌) (T.app (op ⦋0⦌) t) =
        (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp K p).app (op ⦋0⦌)
          (fstS.app (op ⦋0⦌) t) := by
      change (T ≫ fstM).app (op ⦋0⦌) t = _
      simp only [T, fstM, LeanFormalizations.Quasicategories.vertexFiberMap]
      rw [pullback.lift_fst]
      rfl
    apply hTinj
    rw [mapπ₀_mk, mapπ₀_mk]
    congr 1
    apply strictFiber_vertex_ext
    change fstM.app (op ⦋0⦌) _ = fstM.app (op ⦋0⦌) _
    rw [hfst, hfst]
    apply (leftJoinExtensionsSimplexEquiv (K ≫ p) ⦋0⦌).injective
    exact Subtype.ext hss
  intro c₁ c₂ h
  obtain ⟨s₁, rfl⟩ := π₀.mk_surjective c₁
  obtain ⟨s₂, rfl⟩ := π₀.mk_surjective c₂
  rw [mapπ₀_mk, mapπ₀_mk] at h
  obtain ⟨χ₁, hχ₁⟩ := exists_sliceFiber_label Y s₁
  obtain ⟨χ₂, hχ₂⟩ := exists_sliceFiber_label Y s₂
  obtain ⟨u₁, hu₁, hu₁'⟩ := exists_sliceFiber_discreteFiber Y χ₁
  obtain ⟨u₂, hu₂, hu₂'⟩ := exists_sliceFiber_discreteFiber Y χ₂
  have h₁ : π₀.mk s₁ = π₀.mk u₁ := hT _ _ (hχ₁.trans hu₁'.symm)
  have h₂ : π₀.mk s₂ = π₀.mk u₂ := hT _ _ (hχ₂.trans hu₂'.symm)
  have hR : π₀.mk ((rightFibrationSliceFiberMap p v d).app (op ⦋0⦌) u₁) =
      π₀.mk ((rightFibrationSliceFiberMap p v d).app (op ⦋0⦌) u₂) := by
    have e₁ := congrArg (mapπ₀ (rightFibrationSliceFiberMap p v d)) h₁
    have e₂ := congrArg (mapπ₀ (rightFibrationSliceFiberMap p v d)) h₂
    rw [mapπ₀_mk, mapπ₀_mk] at e₁ e₂
    rw [← e₁, ← e₂, h]
  have hhit := hitVertices_eq_of_π₀_mk_eq Y hR
  rw [hu₁, hu₂, hitVertices_discreteFiber, hitVertices_discreteFiber] at hhit
  obtain rfl : χ₁ = χ₂ := discreteLabel_ext fun y ↦ Iff.of_eq (congrArg (y ∈ ·) hhit)
  exact hT _ _ (hχ₁.trans hχ₂.symm)

end SpacesFibers

/-! ### Example 6.1.6.2 -/

/-- **The inclusion of `true` is final in `O^(mono)`.** Both conditions of
`isHFinal_spacesTrueVertex_iff` hold: the fibers of `O^(mono) → spaces` are homotopy discrete
(`isHomotopyTruncated_zero_monomorphismFiber`), and the fiber maps from the overcategory of
`true` are bijective on components. -/
theorem isHFinal_spacesTrueVertex : SimplicialMap.IsHFinal spacesTrueVertex.{u} := by
  refine isHFinal_spacesTrueVertex_iff.2 ⟨fun d ↦
    isHomotopyTruncated_zero_monomorphismFiber exists_isInfinityLimit_spaces_horn22 d,
    fun d ↦ ?_⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : KanCat.{u}, d = spaces.ofKan Y :=
    ⟨_, (spaces.ofKan_vertexEquiv d).symm⟩
  have : Y.obj.KanComplex := Y.property
  exact ⟨injective_mapπ₀_spacesTrueSliceFiberMap Y.obj,
    surjective_mapπ₀_spacesTrueSliceFiberMap Y.obj⟩

/-- **HTT Example 6.1.6.2.** The two-point discrete space `{0, 1}` is a subobject classifier of
the ∞-category of spaces: the inclusion of `true` is a final object of `O^(mono)`
(`isHFinal_spacesTrueVertex`). -/
theorem isSubobjectClassifier_spaces :
    IsSubobjectClassifier (spaces.ofKan (discreteKan (ULift.{u} Bool))) :=
  isSubobjectClassifier_of_isHFinal isHFinal_spacesTrueVertex

end

end HigherToposTheory
