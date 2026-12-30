module

public import HigherToposTheory.Chapter6.SpacesSliceSphereBridge
public import HigherToposTheory.Chapter6.SpacesSliceSphereLimit
public import HigherToposTheory.Chapter6.ConnectivityInvariance
public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.UniversalColimits

/-!
# Connectivity of the original weighted realization in spaces

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697),
the classical step on pp. 679–680, after passing to strict simplicial diagrams.
We use the standard-simplex weighted coend model of the homotopy colimit
(`BisimplicialDiagonal.isIso_weightedGamma`). The map is the coend map of
the original transformation, viewed in `spaces` via realization–singular.
For Kan coends the two units transport connectivity back to the literal map.
This does not require, or prove, the reduction from an arbitrary ∞-topos.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

section KanSquare

variable {X Y X' Y' : SSet.{u}} [X.KanComplex] [Y.KanComplex] [X'.KanComplex] [Y'.KanComplex]
  (f : X ⟶ Y) (g : X' ⟶ Y') (i : X ⟶ X') (j : Y ⟶ Y')

open SimplicialSquareGluing in
/-- The coherent square of a strictly commuting square of Kan maps, with all
four sides specified. The two triangles have the *same* diagonal in `spaces`. -/
theorem exists_spacesEdge_square (h : i ≫ g = f ≫ j) :
    ∃ B : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ spaces.{u},
      SSet.ι₀ ≫ B = SSet.yonedaEquiv.symm (spacesEdge f).edge ∧
      SSet.ι₁ ≫ B = SSet.yonedaEquiv.symm (spacesEdge g).edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ B = SSet.yonedaEquiv.symm (spacesEdge i).edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ B = SSet.yonedaEquiv.symm (spacesEdge j).edge := by
  obtain ⟨t⟩ := spacesEdge_compStruct f j
  obtain ⟨r⟩ := spacesEdge_compStruct i g
  let a := SSet.yonedaEquiv.symm t.simplex
  let b := SSet.yonedaEquiv.symm r.simplex
  have hd : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      t.d₁, r.d₁, h]
  refine ⟨glue a b hd, ?_, ?_, ?_, ?_⟩
  · rw [horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
  · rw [horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, r.d₀]
  · rw [vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm, r.d₂]
  · rw [vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]

/-- A weak equivalence of strict Kan arrows is an equivalence of the actual
edges in the arrow ∞-category, without a monomorphism assumption on either leg. -/
theorem areHomotopic_spacesEdge_of_square (h : i ≫ g = f ≫ j)
    (hi : simplicialGeometricWeakEquivalences i) (hj : simplicialGeometricWeakEquivalences j) :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge f).edge)
      (SSet.yonedaEquiv.symm (spacesEdge g).edge) := by
  obtain ⟨B, h₀, h₁, hi', hj'⟩ := exists_spacesEdge_square f g i j h
  rw [← h₀, ← h₁]
  apply areHomotopic_of_square
  intro v
  rcases stdSimplex_one_vertex_cases v with rfl | rfl
  · change IsEquivalenceEdge (leftCylinderEndpoint 0 Δ[1] ≫ B)
    rw [hi']
    exact isEquivalenceEdge_yonedaEquiv_symm _ (isIso_homMk_spacesEdge i hi)
  · change IsEquivalenceEdge (leftCylinderEndpoint 1 Δ[1] ≫ B)
    rw [hj']
    exact isEquivalenceEdge_yonedaEquiv_symm _ (isIso_homMk_spacesEdge j hj)

end KanSquare

namespace RealizationConnectivity

open BisimplicialDiagonal SpacesSliceMapping

attribute [local instance] kanQuillenModelCategory

/-- Limit recognition for the sphere cones used in the connectivity test. -/
def StrictSphereLimitsBelow (Y : SSet.{u}) [Y.KanComplex] (n : ℕ) : Prop :=
  ∀ {Z : SSet.{u}} [Z.KanComplex] (q : Z ⟶ Y) [Fibration q],
    ∀ k : ℕ, k < n → IsLimitDiagram (strictSphereCone q k)

/-- The actual relative cotensor cone is limiting for every fibration over
`Y` and every required sphere, including the two-point boundary at `k = 0`. -/
theorem strictSphereLimitsBelow (Y : SSet.{u}) [Y.KanComplex] (n : ℕ) :
    StrictSphereLimitsBelow Y n := by
  intro Z _ q _ k _
  exact strictSphereCone_limit q k

/-- In degree zero the range of homotopy groups is empty. -/
theorem strictSphereLimitsBelow_zero (Y : SSet.{u}) [Y.KanComplex] :
    StrictSphereLimitsBelow Y 0 := by
  intro Z _ q _ k hk
  exact False.elim (Nat.not_lt_zero k hk)

variable {F G : Diagram.{u}} (g : F ⟶ G)

/-- The actual geometric realization–singular composite used to view arbitrary
simplicial sets, in particular weighted coends, as objects of spaces. -/
theorem kanReplacementFunctor_kanComplex (A : SSet.{u}) :
    (kanReplacementFunctor.obj A).KanComplex := by
  let X := cgGeometricRealization.obj A
  let e := cgSingularIso.app X
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj X))

attribute [local instance] kanReplacementFunctor_kanComplex

/-- The edge in spaces induced by the original weighted realization map. -/
abbrev realizationEdge := spacesEdge (kanReplacementFunctor.map (realizationMap g))

/-- When the coends are Kan, the realization–singular units at the two coends
give an equivalence in `Fun(Δ¹, spaces)` from the original arrow to the
canonical replacement. No levelwise hypothesis on `g` is needed. -/
theorem areHomotopic_realizationMap_realizationEdge
    [(realization F).KanComplex] [(realization G).KanComplex] :
    AreHomotopic (SSet.yonedaEquiv.symm (spacesEdge (realizationMap g)).edge)
      (SSet.yonedaEquiv.symm (realizationEdge g).edge) := by
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  exact areHomotopic_spacesEdge_of_square (realizationMap g)
    (kanReplacementFunctor.map (realizationMap g)) (η.app (realization F)) (η.app (realization G))
    (η.naturality (realizationMap g)).symm (cgGeometricRealization_unit_weakEquivalence _)
    (cgGeometricRealization_unit_weakEquivalence _)

/-- Kan coends and their canonical replacements give the same connectivity
test at every index, independently of strict sphere limit recognition. -/
theorem isNConnective_realizationMap_iff_realizationEdge
    [(realization F).KanComplex] [(realization G).KanComplex] (n : WithBot (WithTop ℕ)) :
    IsNConnective n (spacesEdge (realizationMap g)) ↔ IsNConnective n (realizationEdge g) :=
  isNConnective_iff_of_areHomotopic (f := spacesEdge (realizationMap g)) (g := realizationEdge g)
    (areHomotopic_realizationMap_realizationEdge g) n

/-- HTT 6.5.3.10, classical step: weak equivalences through degree `n` induce
an `n`-connective realization edge in spaces. Neither the input diagrams nor
their coends need to satisfy Kan or cofibrancy hypotheses. -/
theorem isNConnective_realizationEdge (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (g.app (op ⦋d⦌))) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (realizationEdge g) := by
  let η : 𝟭 SSet.{u} ⟶ kanReplacementFunctor := cgGeometricRealizationAdjunction.unit
  exact isNConnective_spacesEdge_of_replacement_of_strictSphereCone_limits g n h
    (η.app (realization F)) (η.app (realization G)) (kanReplacementFunctor.map (realizationMap g))
    (cgGeometricRealization_unit_weakEquivalence _) (cgGeometricRealization_unit_weakEquivalence _)
    (η.naturality (realizationMap g)).symm (strictSphereLimitsBelow _ n)

/-- For Kan coends, transport along the realization–singular unit square
gives connectivity of the original weighted map itself. -/
theorem isNConnective_realizationMap [(realization F).KanComplex] [(realization G).KanComplex]
    (n : ℕ) (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (g.app (op ⦋d⦌))) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) (spacesEdge (realizationMap g)) :=
  (isNConnective_realizationMap_iff_realizationEdge g _).2 (isNConnective_realizationEdge g n h)

/-- In degree zero only the map on the zeroth row is tested. -/
theorem isNConnective_zero_realizationEdge
    (h : simplicialGeometricWeakEquivalences (g.app (op ⦋0⦌))) :
    IsNConnective 0 (realizationEdge g) := by
  refine isNConnective_realizationEdge g 0 ?_
  intro d hd
  rwa [Nat.eq_zero_of_le_zero hd]

/-- The result applies to any equivalent edge in `Fun(Δ¹, spaces)`. No strict
choice of comparison maps at its endpoints is required. -/
theorem isNConnective_of_equivalent_realizationEdge (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (g.app (op ⦋d⦌)))
    {a b : spaces.{u} _⦋0⦌} (e : Edge a b)
    (he : AreHomotopic (SSet.yonedaEquiv.symm (realizationEdge g).edge)
      (SSet.yonedaEquiv.symm e.edge)) :
    IsNConnective (((n : WithTop ℕ) : WithBot (WithTop ℕ))) e :=
  (isNConnective_iff_of_areHomotopic (f := realizationEdge g) (g := e) he _).1
    (isNConnective_realizationEdge g n h)

end RealizationConnectivity

end HigherToposTheory
