import HigherToposTheory.Chapter4.RelativeColimitTwoVertexCounterexample

/-!
Mathematical witnesses for the hub #3120 two-vertex counterexample to the second paragraph of
HTT Remark 4.3.1.2 (April 9, 2017, printed p. 261 / PDF p. 279).

* **Cell structure of `D = twoVertexComplex.{0}`:** two distinct vertices `0, 1`, exactly two
  opposite nondegenerate edges `a : 0 ⟶ 1` and `b : 1 ⟶ 0`, exactly two nondegenerate 2-simplices
  `(0, 1, 0)` and `(1, 0, 1)` witnessing inverse triangles, and no nondegenerate simplices in
  dimension `≥ 3` (verified explicitly at dimension `3`).
* **Affirmative side (valid for arbitrary `D`):** `f = twoVertexPointMap.{0} : Δ[0] ⟶ D` is an
  inner fibration, the relative undercategory comparison `φ` for the empty cone `p` is an
  isomorphism (hence a categorical equivalence), and `p` is an `f`-colimit diagram.
* **Negative side (failure when `D` is not an ∞-category):** `D` is not a quasicategory, every
  map `coherentIso ⟶ D` is constant on vertices (explaining why lifting an equivalence edge
  cannot run directly over the fixed base `D`), and the square of undercategories fails both the
  fixed-base Joyal homotopy Cartesian predicate `IsJoyalHomotopyCartesian` and the arbitrary-base
  predicate `IsJoyalHomotopyCartesianOver`.
* **Quasicategory contrast:** replacing `D` by the quasicategory `Δ[0]` with `f = 𝟙 Δ[0]` and the
  same empty cone yields both an `f`-colimit diagram and a Joyal homotopy Cartesian square.
-/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

namespace RelativeColimitTwoVertexCounterexampleExamples

noncomputable section

/-- Concrete cell classification of `twoVertexComplex.{0}`: two distinct vertices, two opposite
nondegenerate 1-simplices, two inverse nondegenerate 2-simplices, and no nondegenerate 3-simplices. -/
example :
    twoVertexZero.{0} ≠ twoVertexOne.{0} ∧
    (∀ v : twoVertexComplex.{0} _⦋0⦌, v = twoVertexZero ∨ v = twoVertexOne) ∧
    (∀ e : twoVertexComplex.{0} _⦋1⦌,
      e ∈ twoVertexComplex.{0}.nonDegenerate 1 ↔ e = twoVertexEdge01 ∨ e = twoVertexEdge10) ∧
    (∀ t : twoVertexComplex.{0} _⦋2⦌,
      t ∈ twoVertexComplex.{0}.nonDegenerate 2 ↔ t = twoVertexTri010 ∨ t = twoVertexTri101) ∧
    IsEmpty (twoVertexComplex.{0}.nonDegenerate 3) :=
  ⟨twoVertexZero_ne_one,
    twoVertexComplex_eq_zero_or_one,
    twoVertexComplex_nonDegenerate_one,
    twoVertexComplex_nonDegenerate_two,
    isEmpty_nonDegenerate_twoVertexComplex (n := 3) (by decide)⟩

/-- Concrete boundary equations for the two edges and two inverse triangles. -/
example :
    twoVertexComplex.{0}.δ (1 : Fin 2) twoVertexEdge01 = twoVertexZero ∧
    twoVertexComplex.{0}.δ (0 : Fin 2) twoVertexEdge01 = twoVertexOne ∧
    twoVertexComplex.{0}.δ (1 : Fin 2) twoVertexEdge10 = twoVertexOne ∧
    twoVertexComplex.{0}.δ (0 : Fin 2) twoVertexEdge10 = twoVertexZero ∧
    twoVertexComplex.{0}.δ (2 : Fin 3) twoVertexTri010 = twoVertexEdge01 ∧
    twoVertexComplex.{0}.δ (0 : Fin 3) twoVertexTri010 = twoVertexEdge10 ∧
    twoVertexComplex.{0}.δ (1 : Fin 3) twoVertexTri010 =
      twoVertexComplex.{0}.σ (0 : Fin 1) twoVertexZero ∧
    twoVertexComplex.{0}.δ (2 : Fin 3) twoVertexTri101 = twoVertexEdge10 ∧
    twoVertexComplex.{0}.δ (0 : Fin 3) twoVertexTri101 = twoVertexEdge01 ∧
    twoVertexComplex.{0}.δ (1 : Fin 3) twoVertexTri101 =
      twoVertexComplex.{0}.σ (0 : Fin 1) twoVertexOne :=
  ⟨twoVertexEdge01_d₁, twoVertexEdge01_d₀, twoVertexEdge10_d₁, twoVertexEdge10_d₀,
    twoVertexTri010_d₂, twoVertexTri010_d₀, twoVertexTri010_d₁,
    twoVertexTri101_d₂, twoVertexTri101_d₀, twoVertexTri101_d₁⟩

/-- Affirmative half of the counterexample: `twoVertexPointMap` is an inner fibration, its relative
undercategory comparison is an isomorphism (hence a categorical equivalence), and the empty cone is
a relative colimit diagram. -/
example :
    InnerFibration twoVertexPointMap.{0} ∧
    IsIso (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) twoVertexEmptyCone twoVertexPointMap) ∧
    SimplicialMap.IsCategoricalEquivalence (simplicialUndercategoryRelativeComparison
      (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) twoVertexEmptyCone twoVertexPointMap) ∧
    IsPRelativeColimitDiagram twoVertexPointMap.{0} twoVertexEmptyCone.{0} :=
  ⟨innerFibration_twoVertexPointMap,
    isIso_relativeComparison_twoVertex,
    (isPRelativeColimitDiagram_iff_isCategoricalEquivalence _ _).1
      isPRelativeColimitDiagram_twoVertex,
    isPRelativeColimitDiagram_twoVertex⟩

/-- Negative half of the counterexample: `twoVertexComplex` is not a quasicategory, every
`coherentIso ⟶ twoVertexComplex` is constant on vertices, and the square of undercategories fails
both the fixed-base predicate `IsJoyalHomotopyCartesian` and the arbitrary-base predicate
`IsJoyalHomotopyCartesianOver`. -/
example :
    ¬ twoVertexComplex.{0}.Quasicategory ∧
    (∀ g : coherentIso.{0} ⟶ twoVertexComplex.{0},
      g.app (Opposite.op ⦋0⦌) coherentIso.x₀ = g.app (Opposite.op ⦋0⦌) coherentIso.x₁) ∧
    ¬ IsJoyalHomotopyCartesian
        (simplicialUndercategoryChange (r := twoVertexEmptyCone.{0} ≫ twoVertexPointMap)
          twoVertexEmptyCone (𝟙 _) twoVertexPointMap (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
          twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
          (𝟙 _) twoVertexPointMap (by simp)) ∧
    ¬ IsJoyalHomotopyCartesianOver
        (simplicialUndercategoryChange (r := twoVertexEmptyCone.{0} ≫ twoVertexPointMap)
          twoVertexEmptyCone (𝟙 _) twoVertexPointMap (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
          twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ twoVertexPointMap)
          (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
          (𝟙 _) twoVertexPointMap (by simp)) :=
  ⟨not_quasicategory_twoVertexComplex,
    coherentIso_map_twoVertexComplex_const,
    not_isJoyalHomotopyCartesian_twoVertex,
    not_isJoyalHomotopyCartesianOver_twoVertex⟩

local instance : InnerFibration (𝟙 (Δ[0] : SSet.{0})) :=
  (innerFibration_iff _).2 (innerHornInclusions.rlp.of_isIso _)

/-- Affirmative contrast over a quasicategory base: for `f = 𝟙 Δ[0]` and the same empty cone
`twoVertexEmptyCone.{0}`, the cone is an `f`-colimit diagram and its square of undercategories
is Joyal homotopy Cartesian. -/
example :
    IsPRelativeColimitDiagram (𝟙 (Δ[0] : SSet.{0})) twoVertexEmptyCone.{0} ∧
    IsJoyalHomotopyCartesian
      (simplicialUndercategoryChange (r := twoVertexEmptyCone.{0} ≫ 𝟙 Δ[0])
        twoVertexEmptyCone (𝟙 _) (𝟙 Δ[0]) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
        twoVertexEmptyCone (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ 𝟙 Δ[0])
        (twoVertexEmptyCone ≫ 𝟙 Δ[0])
        (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))
      (simplicialUndercategoryChange
        (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ 𝟙 Δ[0])
        (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
        (𝟙 _) (𝟙 Δ[0]) (by simp)) := by
  have hcolim : IsPRelativeColimitDiagram (𝟙 (Δ[0] : SSet.{0})) twoVertexEmptyCone.{0} := by
    rw [isPRelativeColimitDiagram_iff_categoricalEquivalences]
    have hTerm : ∀ (T : SSet.{0}) (r : T ⟶ Δ[0]), IsTerminal (simplicialUndercategory r) := by
      intro T r
      refine IsTerminal.ofUniqueHom
        (fun S ↦ (simplicialUndercategoryHomEquiv r S).symm
          ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
        fun S z ↦ ?_
      apply (simplicialUndercategoryHomEquiv r S).injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hTermPB : IsTerminal (pullback
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ 𝟙 Δ[0])
          (simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone)
          (𝟙 _) (𝟙 Δ[0]) (by simp))
        (simplicialUndercategoryChange
          (r := simplicialJoinInl (⊥_ SSet.{0}) Δ[0] ≫ twoVertexEmptyCone ≫ 𝟙 Δ[0])
          (twoVertexEmptyCone ≫ 𝟙 Δ[0])
          (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) (𝟙 _) (by simp))) := by
      refine IsTerminal.ofUniqueHom
        (fun S ↦ pullback.lift ((hTerm _ _).from S) ((hTerm _ _).from S) ((hTerm _ _).hom_ext _ _))
        fun S z ↦ ?_
      apply pullback.hom_ext
      · exact (hTerm _ _).hom_ext _ _
      · exact (hTerm _ _).hom_ext _ _
    have : IsIso (simplicialUndercategoryRelativeComparison
        (simplicialJoinInl (⊥_ SSet.{0}) Δ[0]) twoVertexEmptyCone (𝟙 Δ[0])) :=
      isIso_of_isTerminal (hTerm _ _) hTermPB _
    exact categoricalEquivalences.of_isIso _
  exact ⟨hcolim, (isPRelativeColimitDiagram_iff_isJoyalHomotopyCartesian _ _).1 hcolim⟩

end

end RelativeColimitTwoVertexCounterexampleExamples
