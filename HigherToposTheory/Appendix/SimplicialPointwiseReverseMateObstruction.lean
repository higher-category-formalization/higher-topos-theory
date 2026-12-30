module

public import HigherToposTheory.Appendix.EnrichedTensorMateVarianceRefutation
public import HigherToposTheory.Chapter1.RealizedAdditiveCircle

import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

/-!
# Pointwise reverse-mate obstruction for HTT Remark A.3.1.9 via `K → Sd K`

In `HigherToposTheory.Appendix.EnrichedTensorMateVarianceRefutation`,
`not_printedSimplicialReverseTensorMateStatement` refutes the **natural** reverse tensor mate
`β : (- ⊗ F X) ⟶ F (- ⊗ X)` for the Kan–Quillen simplicial Quillen equivalence
`SSet.sd ⊣ exEnriched` (HTT Remark A.3.1.9 and Proposition A.3.1.10,
[HTT §A.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873), IAS April 9, 2017, printed
pp. 854–856; [Hub #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938))
by showing that at `X = Δ[0]`, `K = Δ[1]`, no morphism `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])`
commutes with both endpoint inclusions `δ 1, δ 0 : Δ[0] ⟶ Δ[1]`.

Following the independent pointwise obstruction constructed by **`@u9lyfish`** in
[Hub #2938 (`#issuecomment-8114691375`)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938#issuecomment-8114691375)
(tracked as [Hub #4901](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4901)),
this module proves a strictly stronger **pointwise** refutation that drops naturality, endpoint
commutativity, and chosen inverses completely:

1. **Simplicial rigidity of `simplicialCircleU ⟶ sd simplicialCircleU`** (any universe `u`,
   definitionally `HigherToposTheory.simplicialCircle` at `u = 0`):
   - `simplicialCircleU.{u} := coequalizer (stdSimplex.δ.{u} 0) (stdSimplex.δ.{u} 1)` is the
     one-edge simplicial circle.
   - Because `SSet.sd` is a left adjoint (`SSet.sdExAdjunction`), it preserves this coequalizer,
     and colimits in `SSet` are computed degreewise.
   - The vertex subset-cardinality function `sdDelta1VertexCard` on `(sd Δ[1])₀` sends both
     endpoint vertices `sd(δ 0)(sdZeroVertex)` and `sd(δ 1)(sdZeroVertex)` to `1`, so it descends
     to `sdCircleVertexCard : (sd simplicialCircleU)₀ → ℕ`.
   - Every `1`-simplex `e` of `sd simplicialCircleU` lifts along the surjection
     `(sd simplicialCircleU_edge)₁` to a chain `A ⊆ B` of nonempty subsets of `{0, 1}`. If `e` is
     a loop (`d₀ e = d₁ e`), then `|A| = |B|` via `sdCircleVertexCard`, forcing `A = B`, so `e` is
     degenerate (`sdCircle_loop_eq_degen`).
   - Consequently, **every** simplicial map `f : simplicialCircleU ⟶ sd simplicialCircleU` is
     constant (`eq_const_of_hom_simplicialCircleU_sd`) and factors through `Δ[0]`
     (`factors_through_delta0_of_hom_simplicialCircleU_sd`).

2. **Kan–Quillen weak-equivalence obstruction**:
   - The geometric realization `|simplicialCircleU.{u}|` is homeomorphic to `AddCircle (1 : ℝ)`
     (`realizedCircleHomeoU`, recovering `realizedCircleIso` at `u = 0`), whose fundamental group
     `π₁(AddCircle 1, 0)` is nontrivial via `AddCircle.windingNumber_zsmulLoop`
     (`not_subsingleton_pi1_addCircle`).
   - Any continuous map factoring through a point (in particular, the realization of any constant
     simplicial map) induces the trivial homomorphism on `π₁`, so it cannot be a weak homotopy
     equivalence on a space with nontrivial `π₁` (`not_weakEquivalence_of_hom_simplicialCircleU_sd`,
     and at `u = 0`, `not_weakEquivalence_of_hom_simplicialCircle_sd`).

3. **Pointwise reverse tensor-mate refutation and sharp contrasts**:
   - Using `sdZeroIsoDeltaZero : sd Δ[0] ≅ Δ[0]`, the tensor comparisons
     `sd Δ[0] ⊗ K ≅ K` and `sd (Δ[0] ⊗ K) ≅ sd K` show that **no** Kan–Quillen weak equivalence
     `sd Δ[0] ⊗ simplicialCircleU ⟶ sd (Δ[0] ⊗ simplicialCircleU)` exists at all
     (`not_exists_sdPointwiseReverseMate_weakEquivalence`), refuting
     `PrintedSimplicialPointwiseReverseTensorMateStatement`
     (`not_printedSimplicialPointwiseReverseTensorMateStatement`).
   - **Strictly stronger than the naturality refutation**:
     `PrintedSimplicialReverseTensorMateStatement.toPointwise` proves the literal implication from
     the natural statement to the pointwise statement.
   - **Same-input positive contrast**: on the exact same pair `(Δ[0], simplicialCircleU)`, the
     corrected tensor mate `sd (Δ[0] ⊗ simplicialCircleU) ⟶ sd Δ[0] ⊗ simplicialCircleU` IS a
     Kan–Quillen weak equivalence (`sdEx_tensorMate_weakEquivalence_simplicialCircleU`).
   - **`K = Δ[1]` positive contrast**: for `K = Δ[1]` (where the naturality/endpoint obstruction
     already fires), a constant simplicial map `Δ[1] ⟶ sd Δ[1]` — and hence a pointwise morphism
     `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])` — IS a Kan–Quillen weak equivalence
     (`exists_sdPointwiseReverseMate_weakEquivalence_delta1`), demonstrating why `simplicialCircle`
     genuinely separates the pointwise obstruction from the naturality obstruction.

## Attribution

- The pointwise `K → Sd K` obstruction via the one-edge simplicial circle `K = coeq(Δ[0] ⇉ Δ[1])`,
  vertex-cardinality descent on `Sd K`, factorization through `Δ[0]`, and contrast with `K = Δ[1]`
  are due to **`@u9lyfish`** in
  [Hub #2938 (`#issuecomment-8114691375`)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938#issuecomment-8114691375).
- Built directly on the mounted `SimplicialSdExCounterexample` fixture from
  `HigherToposTheory.Appendix.EnrichedTensorMateVarianceRefutation` and `simplicialCircle` /
  `realizedCircleIso` from `HigherToposTheory.Chapter1.RealizedAdditiveCircle`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty Opposite SSet Topology AddCircle
open scoped Simplicial
open HigherToposTheory.SimplicialSdExCounterexample

universe u v

namespace HigherToposTheory

namespace SimplicialPointwiseReverseMateObstruction

/-! ### Section 1: Universe-polymorphic one-edge simplicial circle -/

/-- The one-edge simplicial circle `coeq(δ 0, δ 1 : Δ[0] ⇉ Δ[1])` in arbitrary universe `u`.
At `u = 0` this is definitionally `HigherToposTheory.simplicialCircle`. -/
def simplicialCircleU : SSet.{u} :=
  coequalizer (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

/-- The generating edge quotient map `Δ[1] ⟶ simplicialCircleU`.
At `u = 0` this is definitionally `HigherToposTheory.simplicialCircle_edge`. -/
def simplicialCircleU_edge : (Δ[1] : SSet.{u}) ⟶ simplicialCircleU.{u} :=
  coequalizer.π (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

@[simp]
theorem simplicialCircleU_zero_eq : simplicialCircleU.{0} = simplicialCircle := rfl

@[simp]
theorem simplicialCircleU_edge_zero_eq : simplicialCircleU_edge.{0} = simplicialCircle_edge := rfl

theorem simplicialCircleU_condition :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ simplicialCircleU_edge.{u} =
      stdSimplex.δ.{u} (1 : Fin 2) ≫ simplicialCircleU_edge.{u} :=
  coequalizer.condition (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

instance : Epi simplicialCircleU_edge.{u} :=
  inferInstanceAs (Epi (coequalizer.π (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))))

/-! ### Section 2: `sd Δ[0] ≅ Δ[0]` and vertex-cardinality descent on `sd simplicialCircleU` -/

private theorem sdZero_subsingleton_all (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((SSet.sd.{u}.obj (Δ[0] : SSet.{u})).obj n) := by
  have hsub : Subsingleton ((SimplexCategory.sd.{u}.obj ⦋0⦌).obj n) := by
    have : Subsingleton
        (PartOrd.nonemptyFiniteChainsFunctor.obj (SimplexCategory.toPartOrd.{u}.obj ⦋0⦌)) := by
      have : Subsingleton (SimplexCategory.toPartOrd.{u}.obj ⦋0⦌) :=
        inferInstanceAs (Subsingleton (ULift.{u} (Fin 1)))
      constructor
      intro a b
      apply PartialOrder.NonemptyFiniteChains.ext
      ext i
      obtain ⟨j, hj⟩ := a.nonempty
      obtain ⟨k, hk⟩ := b.nonempty
      exact iff_of_true (Subsingleton.elim i j ▸ hj) (Subsingleton.elim i k ▸ hk)
    constructor
    intro x y
    refine CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ ↦ Subsingleton.elim _ _)
  constructor
  intro a b
  have heq : (stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app n a =
      (stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app n b := Subsingleton.elim _ _
  have hinv := congrArg ((stdSimplex.sdIso.{u}.app ⦋0⦌).inv.app n) heq
  have hl (z : (SSet.sd.{u}.obj (Δ[0] : SSet.{u})).obj n) :
      (stdSimplex.sdIso.{u}.app ⦋0⦌).inv.app n
        ((stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app n z) = z := by
    change ((stdSimplex.sdIso.{u}.app ⦋0⦌).hom ≫ (stdSimplex.sdIso.{u}.app ⦋0⦌).inv).app n z = z
    rw [Iso.hom_inv_id]
    rfl
  rwa [hl a, hl b] at hinv

/-- `SSet.sd.obj Δ[0]` is strictly isomorphic to `Δ[0]` in `SSet.{u}`. -/
def sdZeroIsoDeltaZero : SSet.sd.{u}.obj (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}) where
  hom := stdSimplex.isTerminalObj₀.from (SSet.sd.{u}.obj (Δ[0] : SSet.{u}))
  inv := SSet.const sdZeroVertex.{u}
  hom_inv_id := by
    ext n x
    have := sdZero_subsingleton_all.{u} n
    exact Subsingleton.elim _ _
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Canonical isomorphism `Δ[0] ≅ 𝟙_ SSet.{u}`. -/
def deltaZeroIsoUnit : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

/-- Vertex subset cardinality on `SSet.sd.obj Δ[1]`: each vertex corresponds to a nonempty subset
of `{0, 1}` of size `1` (the two endpoints `{0}`, `{1}`) or `2` (the barycenter `{0, 1}`). -/
def sdDelta1VertexCard (v : (SSet.sd.{u}.obj (Δ[1] : SSet.{u})) _⦋0⦌) : ℕ :=
  (((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌) v).obj 0 :
    PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))).finset.card

private theorem sd_map_delta_vertex_card (i : Fin 2)
    (v : (SSet.sd.{u}.obj (Δ[0] : SSet.{u})) _⦋0⦌) :
    sdDelta1VertexCard.{u} ((SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌) v) = 1 := by
  have hv : v = sdZeroVertex.{u} := by
    have := sdZero_subsingleton_all.{u} (op ⦋0⦌)
    exact Subsingleton.elim _ _
  subst hv
  dsimp only [sdDelta1VertexCard]
  have hnat := stdSimplex.sdIso.{u}.hom.naturality (SimplexCategory.δ i)
  have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op ⦋0⦌)) sdZeroVertex.{u}
  have hcancel :
      (stdSimplex.sdIso.{u}.app ⦋0⦌).hom.app (op ⦋0⦌) sdZeroVertex.{u} = sdZeroSingleton.{u} := by
    change ((stdSimplex.sdIso.{u}.app ⦋0⦌).inv ≫ (stdSimplex.sdIso.{u}.app ⦋0⦌).hom).app _ _ = _
    rw [Iso.inv_hom_id]
    rfl
  have hmem (x : ULift.{u} (Fin 2)) :
      x ∈ (((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
        ((SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌) sdZeroVertex.{u})).obj 0 :
        PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))).finset ↔
      x = ULift.up (i.succAbove (0 : Fin 1)) := by
    change x ∈ ((((SSet.sd.map (stdSimplex.δ.{u} i) ≫ (stdSimplex.sdIso.{u}.app ⦋1⦌).hom).app
      (op ⦋0⦌) sdZeroVertex.{u}).obj 0 :
      PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))).finset) ↔ _
    erw [happ]
    rw [comp_app, types_comp_apply]
    erw [hcancel]
    erw [PartialOrder.NonemptyFiniteChains.mem_map_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha' : (a : ULift.{u} (Fin 1)) = ULift.up (0 : Fin 1) := Finset.mem_singleton.1 ha
      subst ha'
      rfl
    · rintro rfl
      exact ⟨ULift.up (0 : Fin 1), Finset.mem_singleton_self _, rfl⟩
  have hset :
      ((((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋0⦌)
        ((SSet.sd.map (stdSimplex.δ.{u} i)).app (op ⦋0⦌) sdZeroVertex.{u})).obj 0 :
        PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 2))).finset) =
      ({ULift.up (i.succAbove (0 : Fin 1))} : Finset (ULift.{u} (Fin 2))) := by
    ext x
    exact (hmem x).trans Finset.mem_singleton.symm
  exact (congrArg Finset.card hset).trans (Finset.card_singleton _)

/-- The degree-`n` coequalizer colimit cocone of `SSet.sd.obj simplicialCircleU`. -/
def sdCircleEvalColimit (n : SimplexCategoryᵒᵖ) :=
  isColimitOfHasCoequalizerOfPreservesColimit
    (SSet.sd.{u} ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
    (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))

/-- Vertex cardinality on `sd simplicialCircleU`, descended from `sdDelta1VertexCard` via the
preservation of the coequalizer by `SSet.sd` and degree-`0` evaluation. -/
def sdCircleVertexCard (v : (SSet.sd.{u}.obj simplicialCircleU.{u}) _⦋0⦌) : ℕ :=
  let F : SSet.{u} ⥤ Type u := SSet.sd.{u} ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  let c : Cofork (F.map (stdSimplex.δ.{u} (0 : Fin 2))) (F.map (stdSimplex.δ.{u} (1 : Fin 2))) :=
    Cofork.ofπ (TypeCat.ofHom fun w ↦ ULift.up.{u} (sdDelta1VertexCard.{u} w)) (by
      ext w
      change sdDelta1VertexCard.{u} ((SSet.sd.map (stdSimplex.δ.{u} 0)).app _ w) =
        sdDelta1VertexCard.{u} ((SSet.sd.map (stdSimplex.δ.{u} 1)).app _ w)
      rw [sd_map_delta_vertex_card, sd_map_delta_vertex_card])
  ((sdCircleEvalColimit.{u} (op ⦋0⦌)).desc c v).down

theorem sdCircleVertexCard_map_edge (v : (SSet.sd.{u}.obj (Δ[1] : SSet.{u})) _⦋0⦌) :
    sdCircleVertexCard.{u} ((SSet.sd.map simplicialCircleU_edge.{u}).app (op ⦋0⦌) v) =
      sdDelta1VertexCard.{u} v := by
  dsimp only [sdCircleVertexCard]
  let F : SSet.{u} ⥤ Type u := SSet.sd.{u} ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  let c : Cofork (F.map (stdSimplex.δ.{u} (0 : Fin 2))) (F.map (stdSimplex.δ.{u} (1 : Fin 2))) :=
    Cofork.ofπ (TypeCat.ofHom fun w ↦ ULift.up.{u} (sdDelta1VertexCard.{u} w)) (by
      ext w
      change sdDelta1VertexCard.{u} ((SSet.sd.map (stdSimplex.δ.{u} 0)).app _ w) =
        sdDelta1VertexCard.{u} ((SSet.sd.map (stdSimplex.δ.{u} 1)).app _ w)
      rw [sd_map_delta_vertex_card, sd_map_delta_vertex_card])
  have hfac := (sdCircleEvalColimit.{u} (op ⦋0⦌)).fac c WalkingParallelPair.one
  exact congrArg ULift.down (ConcreteCategory.congr_hom hfac v)

private theorem sdCircle_edge_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((SSet.sd.map simplicialCircleU_edge.{u}).app n) := by
  have hepi : Epi ((SSet.sd.map simplicialCircleU_edge.{u}).app n) :=
    Cofork.IsColimit.epi (sdCircleEvalColimit.{u} n)
  exact (epi_iff_surjective _).1 hepi

/-! ### Section 3: Every loop in `sd simplicialCircleU` is degenerate; every map is constant -/

/-- Every `1`-simplex `e` of `sd simplicialCircleU` whose two endpoints coincide (`d₀ e = d₁ e`)
is degenerate (`e = s₀ (d₁ e)`). -/
theorem sdCircle_loop_eq_degen
    (e : (SSet.sd.{u}.obj simplicialCircleU.{u}) _⦋1⦌)
    (hloop : (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e =
      (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e) :
    e = (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.σ (0 : Fin 1)).op
      ((SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e) := by
  obtain ⟨e', he'⟩ := sdCircle_edge_surjective.{u} (op ⦋1⦌) e
  let ch : (SimplexCategory.sd.{u}.obj ⦋1⦌) _⦋1⦌ :=
    (stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app (op ⦋1⦌) e'
  have hsub : (ch.obj 0).finset ⊆ (ch.obj 1).finset :=
    leOfHom (ch.map (homOfLE (Fin.zero_le 1)))
  have hcard0 :
      (ch.obj 1).finset.card =
        sdDelta1VertexCard.{u}
          ((SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (0 : Fin 2)).op e') := by
    dsimp only [sdDelta1VertexCard]
    have hnat := NatTrans.naturality_apply (stdSimplex.sdIso.{u}.app ⦋1⦌).hom
      (SimplexCategory.δ (0 : Fin 2)).op e'
    exact (congrArg (fun c : (SimplexCategory.sd.{u}.obj ⦋1⦌) _⦋0⦌ ↦ (c.obj 0).finset.card)
      hnat).symm
  have hcard1 :
      (ch.obj 0).finset.card =
        sdDelta1VertexCard.{u}
          ((SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (1 : Fin 2)).op e') := by
    dsimp only [sdDelta1VertexCard]
    have hnat := NatTrans.naturality_apply (stdSimplex.sdIso.{u}.app ⦋1⦌).hom
      (SimplexCategory.δ (1 : Fin 2)).op e'
    exact (congrArg (fun c : (SimplexCategory.sd.{u}.obj ⦋1⦌) _⦋0⦌ ↦ (c.obj 0).finset.card)
      hnat).symm
  have hcard_eq : (ch.obj 1).finset.card = (ch.obj 0).finset.card := by
    rw [hcard0, hcard1, ← sdCircleVertexCard_map_edge, ← sdCircleVertexCard_map_edge]
    have hn0 := NatTrans.naturality_apply (SSet.sd.map simplicialCircleU_edge.{u})
      (SimplexCategory.δ (0 : Fin 2)).op e'
    have hn1 := NatTrans.naturality_apply (SSet.sd.map simplicialCircleU_edge.{u})
      (SimplexCategory.δ (1 : Fin 2)).op e'
    rw [he'] at hn0 hn1
    rw [hn0, hn1, hloop]
  have hobj_eq : ch.obj 0 = ch.obj 1 :=
    PartialOrder.NonemptyFiniteChains.ext
      (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq))
  have hch_degen : ch =
      (SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.σ (0 : Fin 1)).op
        ((SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op ch) := by
    refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
    intro k
    fin_cases k
    · rfl
    · exact hobj_eq.symm
  have he'_degen : e' =
      (SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.σ (0 : Fin 1)).op
        ((SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (1 : Fin 2)).op e') := by
    have hinv := congrArg ((stdSimplex.sdIso.{u}.app ⦋1⦌).inv.app (op ⦋1⦌)) hch_degen
    have hnatσ := NatTrans.naturality_apply (stdSimplex.sdIso.{u}.app ⦋1⦌).inv
      (SimplexCategory.σ (0 : Fin 1)).op
      ((SimplexCategory.sd.{u}.obj ⦋1⦌).map (SimplexCategory.δ (1 : Fin 2)).op ch)
    have hnatδ := NatTrans.naturality_apply (stdSimplex.sdIso.{u}.app ⦋1⦌).inv
      (SimplexCategory.δ (1 : Fin 2)).op ch
    have hcancel (n : SimplexCategoryᵒᵖ) (z : (SSet.sd.{u}.obj (Δ[1] : SSet.{u})).obj n) :
        (stdSimplex.sdIso.{u}.app ⦋1⦌).inv.app n
          ((stdSimplex.sdIso.{u}.app ⦋1⦌).hom.app n z) = z := by
      change ((stdSimplex.sdIso.{u}.app ⦋1⦌).hom ≫ (stdSimplex.sdIso.{u}.app ⦋1⦌).inv).app n z = z
      rw [Iso.hom_inv_id]
      rfl
    rw [hnatσ, hnatδ] at hinv
    change (stdSimplex.sdIso.{u}.app ⦋1⦌).inv.app (op ⦋1⦌) ch =
      (SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.σ (0 : Fin 1)).op
        ((SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (1 : Fin 2)).op
          ((stdSimplex.sdIso.{u}.app ⦋1⦌).inv.app (op ⦋1⦌) ch)) at hinv
    simpa only [ch, hcancel] using hinv
  have hpush := congrArg ((SSet.sd.map simplicialCircleU_edge.{u}).app (op ⦋1⦌)) he'_degen
  have hnatσ := NatTrans.naturality_apply (SSet.sd.map simplicialCircleU_edge.{u})
    (SimplexCategory.σ (0 : Fin 1)).op
    ((SSet.sd.{u}.obj (Δ[1] : SSet.{u})).map (SimplexCategory.δ (1 : Fin 2)).op e')
  have hnatδ := NatTrans.naturality_apply (SSet.sd.map simplicialCircleU_edge.{u})
    (SimplexCategory.δ (1 : Fin 2)).op e'
  rw [hnatσ, hnatδ, he'] at hpush
  exact hpush

/-- **Every simplicial map `simplicialCircleU ⟶ sd simplicialCircleU` is constant.** -/
theorem eq_const_of_hom_simplicialCircleU_sd
    (f : simplicialCircleU.{u} ⟶ SSet.sd.{u}.obj simplicialCircleU.{u}) :
    ∃ v : (SSet.sd.{u}.obj simplicialCircleU.{u}) _⦋0⦌, f = SSet.const v := by
  let e : (SSet.sd.{u}.obj simplicialCircleU.{u}) _⦋1⦌ :=
    (simplicialCircleU_edge.{u} ≫ f).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))
  have hloop :
      (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ (0 : Fin 2)).op e =
        (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e := by
    have hstep (i : Fin 2) :
        (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ i).op e =
          (stdSimplex.δ.{u} i ≫ simplicialCircleU_edge.{u} ≫ f).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) := by
      have hnat := NatTrans.naturality_apply (simplicialCircleU_edge.{u} ≫ f)
        (SimplexCategory.δ i).op (SSet.yonedaEquiv (𝟙 _))
      have hsrc :
          (Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op (SSet.yonedaEquiv (𝟙 _)) =
            (stdSimplex.δ.{u} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
        apply stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hsrc] at hnat
      exact hnat.symm
    rw [hstep 0, hstep 1, ← Category.assoc, ← Category.assoc, simplicialCircleU_condition]
  let v : (SSet.sd.{u}.obj simplicialCircleU.{u}) _⦋0⦌ :=
    (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.δ (1 : Fin 2)).op e
  refine ⟨v, ?_⟩
  have hedge : simplicialCircleU_edge.{u} ≫ f = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    have he_degen : e =
        (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.σ (0 : Fin 1)).op v :=
      sdCircle_loop_eq_degen.{u} e hloop
    have hy1 : SSet.yonedaEquiv (simplicialCircleU_edge.{u} ≫ f) = e := rfl
    have hy2 : SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u}) ⟶ _) =
        (SSet.sd.{u}.obj simplicialCircleU.{u}).map (SimplexCategory.σ (0 : Fin 1)).op v := by
      change (SSet.const v : (Δ[1] : SSet.{u}) ⟶ _).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _)) = _
      simp only [SSet.const_app]
      exact congrArg (fun m : op ⦋0⦌ ⟶ op ⦋1⦌ ↦
        (SSet.sd.{u}.obj simplicialCircleU.{u}).map m v) (Subsingleton.elim _ _)
    rw [hy1, hy2]
    exact he_degen
  have hconst : simplicialCircleU_edge.{u} ≫ (SSet.const v : simplicialCircleU.{u} ⟶ _) =
      SSet.const v := SSet.comp_const _ _
  exact (cancel_epi simplicialCircleU_edge.{u}).1 (hedge.trans hconst.symm)

/-- **Every simplicial map `simplicialCircleU ⟶ sd simplicialCircleU` factors through `Δ[0]`.** -/
theorem factors_through_delta0_of_hom_simplicialCircleU_sd
    (f : simplicialCircleU.{u} ⟶ SSet.sd.{u}.obj simplicialCircleU.{u}) :
    ∃ g : (Δ[0] : SSet.{u}) ⟶ SSet.sd.{u}.obj simplicialCircleU.{u},
      f = stdSimplex.isTerminalObj₀.from simplicialCircleU.{u} ≫ g := by
  obtain ⟨v, rfl⟩ := eq_const_of_hom_simplicialCircleU_sd.{u} f
  exact ⟨SSet.const v, (SSet.comp_const _ _).symm⟩

/-! ### Section 4: Geometric realization of `simplicialCircleU` and `π₁` obstruction -/

/-- Any continuous map that is constant on its domain induces the trivial map on `π₁`, so if it is
a weak homotopy equivalence then `π₁` of the domain is a `Subsingleton` at every basepoint. -/
theorem subsingleton_pi1_of_isWeakHomotopyEquivalence_of_eq_const
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {y₀ : Y} (hf : ∀ x, f x = y₀)
    (hwe : IsWeakHomotopyEquivalence f) (x : X) :
    Subsingleton (π_ 1 X x) := by
  have hfc : f = ContinuousMap.const X y₀ := ContinuousMap.ext hf
  subst hfc
  constructor
  intro a b
  apply (hwe.2 x 0).1
  have htriv (z : π_ 1 X x) : homotopyGroupMap (ContinuousMap.const X y₀) x 0 z = 1 := by
    induction z using Quotient.inductionOn with
    | h p =>
      change (⟦postcomposeGenLoop (ContinuousMap.const X y₀) p⟧ : π_ 1 Y y₀) = ⟦GenLoop.const⟧
      congr 1
  rw [htriv a, htriv b]

/-- A homeomorphism transports nontriviality of `π₁` across arbitrary universes. -/
theorem not_subsingleton_pi1_of_homeomorph
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {y : Y} (h : ¬ Subsingleton (π_ 1 Y y)) :
    ¬ Subsingleton (π_ 1 X (e.symm y)) := by
  intro hsub
  apply h
  constructor
  intro a b
  let ef : C(X, Y) := ⟨e, e.continuous⟩
  let eg : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hrec (z : π_ 1 Y y) :
      homotopyGroupMap ef (e.symm y) 0 (homotopyGroupMap eg y 0 z) =
        cast (congrArg (π_ 1 Y) (e.apply_symm_apply y).symm) z := by
    induction z using Quotient.inductionOn with
    | h p =>
      have hcast :
          ∀ {y₁ y₂ : Y} (hy : y₁ = y₂) (q : GenLoop (Fin 1) Y y₁),
            (⟦⟨q.val, fun t ht ↦ (GenLoop.boundary q t ht).trans hy⟩⟧ : π_ 1 Y y₂) =
              cast (congrArg (π_ 1 Y) hy) (⟦q⟧ : π_ 1 Y y₁) := by
        rintro _ _ rfl q; rfl
      rw [← hcast (e.apply_symm_apply y).symm p]
      change (⟦postcomposeGenLoop ef (postcomposeGenLoop eg p)⟧ : π_ 1 Y (e (e.symm y))) = _
      congr 1
      apply GenLoop.ext
      intro t
      exact e.apply_symm_apply (p t)
  have hcomp :
      homotopyGroupMap ef (e.symm y) 0 (homotopyGroupMap eg y 0 a) =
        homotopyGroupMap ef (e.symm y) 0 (homotopyGroupMap eg y 0 b) :=
    congrArg (homotopyGroupMap ef (e.symm y) 0) (Subsingleton.elim _ _)
  rw [hrec a, hrec b] at hcomp
  exact (cast_inj _).1 hcomp

/-- The fundamental group `π₁(AddCircle (1 : ℝ), 0)` is nontrivial, witnessed by the winding
numbers `0` and `1` of `AddCircle.zsmulLoop 1 0 0` and `AddCircle.zsmulLoop 1 0 1`. -/
theorem not_subsingleton_pi1_addCircle :
    ¬ Subsingleton (π_ 1 (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ))) := by
  let : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  intro hsub
  let e := HomotopyGroup.pi1EquivFundamentalGroup (X := AddCircle (1 : ℝ))
    (x := (0 : AddCircle (1 : ℝ)))
  let g0 : FundamentalGroup (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) :=
    .of (.mk (AddCircle.zsmulLoop (1 : ℝ) 0 0))
  let g1 : FundamentalGroup (AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) :=
    .of (.mk (AddCircle.zsmulLoop (1 : ℝ) 0 1))
  have hpi : e.symm g0 = e.symm g1 := Subsingleton.elim _ _
  have hg : g0 = g1 := e.symm.injective hpi
  have hw := congrArg (AddCircle.windingNumber (p := (1 : ℝ))) hg
  have hw0 : AddCircle.windingNumber (p := (1 : ℝ)) g0 = 0 :=
    AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 0
  have hw1 : AddCircle.windingNumber (p := (1 : ℝ)) g1 = 1 :=
    AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1
  rw [hw0, hw1] at hw
  exact zero_ne_one hw

/-- Realization of the first endpoint `δ 0 : Δ[0] ⟶ Δ[1]` in arbitrary universe `u`. -/
theorem realizedCircleU_endpoint_zero :
    toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.{u}.hom =
      TopCat.const (1 : TopCat.I.{u}) := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.toSSetObjI.{u} = _
  rw [sSetTopAdj_homEquiv_stdSimplex_zero]
  simp

/-- Realization of the second endpoint `δ 1 : Δ[0] ⟶ Δ[1]` in arbitrary universe `u`. -/
theorem realizedCircleU_endpoint_one :
    toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)) ≫ stdSimplex.toTopObjIsoI.{u}.hom =
      TopCat.const (0 : TopCat.I.{u}) := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.toSSetObjI.{u} = _
  rw [sSetTopAdj_homEquiv_stdSimplex_zero]
  simp

/-- The real closed interval chart on `|Δ[1]|` in arbitrary universe `u`. -/
def realizedCircleIntervalChartU :
    (toTop.{u}.obj (Δ[1] : SSet.{u})) ≃ₜ Set.Icc (0 : ℝ) (0 + 1) :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI.{u}).trans
    (Homeomorph.ulift.trans (Homeomorph.setCongr (by simp)))

/-- The geometric realization `|simplicialCircleU.{u}|` is homeomorphic to `AddCircle (1 : ℝ)` in
every universe `u` (recovering `realizedCircleIso` at `u = 0`). -/
def realizedCircleHomeoU :
    (toTop.{u}.obj simplicialCircleU.{u}) ≃ₜ AddCircle (1 : ℝ) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let edgeMap : toTop.{u}.obj (Δ[1] : SSet.{u}) ⟶ TopCat.of (ULift.{u} (AddCircle (1 : ℝ))) :=
    TopCat.ofHom
      ⟨fun x ↦ ULift.up.{u} ((realizedCircleIntervalChartU.{u} x).val : AddCircle (1 : ℝ)),
        continuous_uliftUp.comp
          ((AddCircle.continuous_mk' 1).comp
            (continuous_subtype_val.comp realizedCircleIntervalChartU.{u}.continuous))⟩
  have hcond :
      toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) ≫ edgeMap =
        toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)) ≫ edgeMap := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    have h0 := congrArg (fun f : toTop.{u}.obj (Δ[0] : SSet.{u}) ⟶ TopCat.I.{u} ↦ f x)
      realizedCircleU_endpoint_zero.{u}
    have h1 := congrArg (fun f : toTop.{u}.obj (Δ[0] : SSet.{u}) ⟶ TopCat.I.{u} ↦ f x)
      realizedCircleU_endpoint_one.{u}
    change (stdSimplex.toTopObjIsoI.{u}.hom
      (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) x)) = 1 at h0
    change (stdSimplex.toTopObjIsoI.{u}.hom
      (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)) x)) = 0 at h1
    change (((stdSimplex.toTopObjIsoI.{u}.hom
        (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) x)).down : ℝ) : AddCircle (1 : ℝ)) =
      (((stdSimplex.toTopObjIsoI.{u}.hom
        (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)) x)).down : ℝ) : AddCircle (1 : ℝ))
    rw [h0, h1]
    exact AddCircle.coe_period (1 : ℝ)
  let cofork := Cofork.ofπ edgeMap hcond
  have hchart0 (x : toTop.{u}.obj (Δ[0] : SSet.{u})) :
      realizedCircleIntervalChartU.{u} (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) x) =
        ⟨0 + 1, by norm_num⟩ := by
    apply Subtype.ext
    have h := congrArg (fun f : toTop.{u}.obj (Δ[0] : SSet.{u}) ⟶ TopCat.I.{u} ↦ f x)
      realizedCircleU_endpoint_zero.{u}
    have hh := congrArg (fun y : TopCat.I.{u} ↦ (y.down : ℝ)) h
    change ((stdSimplex.toTopObjIsoI.{u}.hom
      (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) x)).down : ℝ) = 0 + 1
    exact hh.trans (zero_add (1 : ℝ)).symm
  have hchart1 (x : toTop.{u}.obj (Δ[0] : SSet.{u})) :
      realizedCircleIntervalChartU.{u} (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)) x) =
        ⟨0, by norm_num⟩ := by
    apply Subtype.ext
    have h := congrArg (fun f : toTop.{u}.obj (Δ[0] : SSet.{u}) ⟶ TopCat.I.{u} ↦ f x)
      realizedCircleU_endpoint_one.{u}
    exact congrArg (fun y : TopCat.I.{u} ↦ (y.down : ℝ)) h
  let e := AddCircle.homeoIccQuot (1 : ℝ) 0
  have hquot (x : toTop.{u}.obj (Δ[1] : SSet.{u})) :
      (edgeMap x).down = e.symm (Quot.mk _ (realizedCircleIntervalChartU.{u} x)) := rfl
  let isCol : IsColimit cofork := by
    let f (c : Cofork (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)))
        (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)))) : C(Set.Icc (0 : ℝ) (0 + 1), c.pt) :=
      c.π.hom.comp (realizedCircleIntervalChartU.{u}.symm : C(_, _))
    have heq (c : Cofork (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)))
        (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)))) (a b : Set.Icc (0 : ℝ) (0 + 1))
        (r : AddCircle.EndpointIdent (1 : ℝ) 0 a b) : f c a = f c b := by
      cases r
      have h := congrArg (fun g : toTop.{u}.obj (Δ[0] : SSet.{u}) ⟶ c.pt ↦ g default) c.condition
      change c.π (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)) default) =
        c.π (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)) default) at h
      change c.π (realizedCircleIntervalChartU.{u}.symm ⟨0, _⟩) =
        c.π (realizedCircleIntervalChartU.{u}.symm ⟨0 + 1, _⟩)
      rw [← hchart0 default, ← hchart1 default, Homeomorph.symm_apply_apply,
        Homeomorph.symm_apply_apply]
      exact h.symm
    let d (c : Cofork (toTop.{u}.map (stdSimplex.δ.{u} (0 : Fin 2)))
        (toTop.{u}.map (stdSimplex.δ.{u} (1 : Fin 2)))) : cofork.pt ⟶ c.pt :=
      TopCat.ofHom ⟨fun y ↦ Quot.lift (f c) (heq c) (e y.down),
        (continuous_quot_lift (heq c) (f c).continuous).comp (e.continuous.comp continuous_uliftDown)⟩
    refine Cofork.IsColimit.mk _ d (fun c ↦ ?_) (fun c g hg ↦ ?_)
    · apply ConcreteCategory.hom_ext
      intro x
      change Quot.lift (f c) (heq c) (e (edgeMap x).down) = c.π x
      rw [hquot x, e.apply_symm_apply]
      change c.π (realizedCircleIntervalChartU.{u}.symm (realizedCircleIntervalChartU.{u} x)) = _
      rw [Homeomorph.symm_apply_apply]
    · apply ConcreteCategory.hom_ext
      intro y
      obtain ⟨a, ha⟩ := Quot.exists_rep (e y.down)
      let x := realizedCircleIntervalChartU.{u}.symm a
      have hx : edgeMap x = y := by
        apply ULift.ext
        rw [hquot x]
        change e.symm (Quot.mk _ (realizedCircleIntervalChartU.{u}
          (realizedCircleIntervalChartU.{u}.symm a))) = y.down
        rw [Homeomorph.apply_symm_apply, ha]
        exact e.symm_apply_apply y.down
      have h := congrArg (fun z : toTop.{u}.obj (Δ[1] : SSet.{u}) ⟶ c.pt ↦ z x) hg
      change g (edgeMap x) = c.π x at h
      rw [hx] at h
      refine h.trans ?_
      change c.π x = Quot.lift (f c) (heq c) (e y.down)
      rw [← ha]
      rfl
  let iso : toTop.{u}.obj simplicialCircleU.{u} ≅ TopCat.of (ULift.{u} (AddCircle (1 : ℝ))) :=
    (isColimitOfHasCoequalizerOfPreservesColimit toTop.{u}
      (stdSimplex.δ.{u} (0 : Fin 2)) (stdSimplex.δ.{u} (1 : Fin 2))).coconePointUniqueUpToIso isCol
  exact (TopCat.homeoOfIso iso).trans Homeomorph.ulift

/-- **No simplicial map `simplicialCircleU ⟶ sd simplicialCircleU` is a Kan–Quillen weak
equivalence** (arbitrary universe `u`). -/
theorem not_weakEquivalence_of_hom_simplicialCircleU_sd
    (f : simplicialCircleU.{u} ⟶ SSet.sd.{u}.obj simplicialCircleU.{u}) :
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    ¬ WeakEquivalence f := by
  intro _ hf
  have hwe : IsWeakHomotopyEquivalence (toTop.{u}.map f).hom := (weakEquivalence_iff f).1 hf
  obtain ⟨g, rfl⟩ := factors_through_delta0_of_hom_simplicialCircleU_sd.{u} f
  have hsub0 : Subsingleton (toTop.{u}.obj (Δ[0] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo ⦋0⦌).toEquiv.subsingleton
  let x₀ : toTop.{u}.obj simplicialCircleU.{u} := realizedCircleHomeoU.{u}.symm 0
  let y₀ : toTop.{u}.obj (SSet.sd.{u}.obj simplicialCircleU.{u}) :=
    (toTop.{u}.map (stdSimplex.isTerminalObj₀.from simplicialCircleU.{u} ≫ g)).hom x₀
  have hconst : ∀ x : toTop.{u}.obj simplicialCircleU.{u},
      (toTop.{u}.map (stdSimplex.isTerminalObj₀.from simplicialCircleU.{u} ≫ g)).hom x = y₀ := by
    intro x
    dsimp only [y₀]
    rw [toTop.map_comp]
    exact congrArg (toTop.{u}.map g).hom (Subsingleton.elim _ _)
  have hpi1_sub : Subsingleton (π_ 1 (toTop.{u}.obj simplicialCircleU.{u}) x₀) :=
    subsingleton_pi1_of_isWeakHomotopyEquivalence_of_eq_const hconst hwe x₀
  exact not_subsingleton_pi1_of_homeomorph realizedCircleHomeoU.{u}
    not_subsingleton_pi1_addCircle hpi1_sub

/-- Direct `u = 0` specialization on the mounted `HigherToposTheory.simplicialCircle` of
`RealizedAdditiveCircle.lean`, using `realizedCircleIso` directly. -/
theorem not_weakEquivalence_of_hom_simplicialCircle_sd
    (f : simplicialCircle ⟶ SSet.sd.{0}.obj simplicialCircle) :
    let _ : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
    ¬ WeakEquivalence f := by
  intro _ hf
  have hwe : IsWeakHomotopyEquivalence (toTop.{0}.map f).hom := (weakEquivalence_iff f).1 hf
  obtain ⟨g, rfl⟩ := factors_through_delta0_of_hom_simplicialCircleU_sd.{0} f
  have hsub0 : Subsingleton (toTop.{0}.obj (Δ[0] : SSet.{0})) :=
    (SimplexCategory.toTopHomeo ⦋0⦌).toEquiv.subsingleton
  let e : toTop.{0}.obj simplicialCircle ≃ₜ AddCircle (1 : ℝ) := TopCat.homeoOfIso realizedCircleIso
  let x₀ : toTop.{0}.obj simplicialCircle := e.symm 0
  let y₀ : toTop.{0}.obj (SSet.sd.{0}.obj simplicialCircle) :=
    (toTop.{0}.map (stdSimplex.isTerminalObj₀.from simplicialCircle ≫ g)).hom x₀
  have hconst : ∀ x : toTop.{0}.obj simplicialCircle,
      (toTop.{0}.map (stdSimplex.isTerminalObj₀.from simplicialCircle ≫ g)).hom x = y₀ := by
    intro x
    dsimp only [y₀]
    rw [toTop.map_comp]
    exact congrArg (toTop.{0}.map g).hom (Subsingleton.elim _ _)
  exact not_subsingleton_pi1_of_homeomorph e not_subsingleton_pi1_addCircle
    (subsingleton_pi1_of_isWeakHomotopyEquivalence_of_eq_const hconst hwe x₀)

/-! ### Section 5: Transport to the pointwise reverse tensor mate and sharp contrasts -/

/-- Canonical isomorphism `sd Δ[0] ⊗ K ≅ K` in `SSet.{u}`. -/
def sdZeroTensorIso (K : SSet.{u}) :
    (selfEnrichedTensors SSet.{u}).tensor (SSet.sd.{u}.obj (Δ[0] : SSet.{u})) K ≅ K :=
  whiskerRightIso sdZeroIsoDeltaZero.{u} K ≪≫ whiskerRightIso deltaZeroIsoUnit.{u} K ≪≫ λ_ K

/-- Canonical isomorphism `sd (Δ[0] ⊗ K) ≅ sd K` in `SSet.{u}`. -/
def sdDeltaZeroTensorIso (K : SSet.{u}) :
    SSet.sd.{u}.obj ((selfEnrichedTensors SSet.{u}).tensor (Δ[0] : SSet.{u}) K) ≅
      SSet.sd.{u}.obj K :=
  SSet.sd.{u}.mapIso (whiskerRightIso deltaZeroIsoUnit.{u} K ≪≫ λ_ K)

/-- **Pointwise reverse-mate obstruction for `SSet.sd ⊣ exEnriched`**: for `X = Δ[0]` and
`K = simplicialCircleU`, **no** morphism
`sd Δ[0] ⊗ simplicialCircleU ⟶ sd (Δ[0] ⊗ simplicialCircleU)` is a Kan–Quillen weak equivalence
(even without naturality, endpoint conditions, or any relation to `exEnriched`). -/
theorem not_exists_sdPointwiseReverseMate_weakEquivalence :
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    let T := selfEnrichedTensors SSet.{u}
    ¬ ∃ r : T.tensor (SSet.sd.{u}.obj (Δ[0] : SSet.{u})) simplicialCircleU.{u} ⟶
        SSet.sd.{u}.obj (T.tensor (Δ[0] : SSet.{u}) simplicialCircleU.{u}),
      WeakEquivalence r := by
  intro _ T
  rintro ⟨r, hr⟩
  let f : simplicialCircleU.{u} ⟶ SSet.sd.{u}.obj simplicialCircleU.{u} :=
    (sdZeroTensorIso.{u} simplicialCircleU.{u}).inv ≫ r ≫
      (sdDeltaZeroTensorIso.{u} simplicialCircleU.{u}).hom
  have : WeakEquivalence (sdZeroTensorIso.{u} simplicialCircleU.{u}).inv := inferInstance
  have : WeakEquivalence (sdDeltaZeroTensorIso.{u} simplicialCircleU.{u}).hom := inferInstance
  have hf : WeakEquivalence f := inferInstance
  exact not_weakEquivalence_of_hom_simplicialCircleU_sd.{u} f hf

/-- **Same-input positive contrast**: on the exact same input pair `(Δ[0], simplicialCircleU)`,
the actual corrected tensor mate
`sd (Δ[0] ⊗ simplicialCircleU) ⟶ sd Δ[0] ⊗ simplicialCircleU` IS a Kan–Quillen weak equivalence. -/
theorem sdEx_tensorMate_weakEquivalence_simplicialCircleU :
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    WeakEquivalence ((selfEnrichedTensors SSet.{u}).tensorMate (selfEnrichedTensors SSet.{u})
      sdExEnrichedAdjunction.{u} (Δ[0] : SSet.{u}) simplicialCircleU.{u}) :=
  sdEx_tensorMate_weakEquivalence.{u} (Δ[0] : SSet.{u}) simplicialCircleU.{u}

private theorem anodyneExtensions_delta1_zero :
    SSet.anodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
  have hhorn : SSet.horn.{u} 1 (1 : Fin 2) = stdSimplex.face {(0 : Fin 2)}ᶜ := by
    apply le_antisymm _ (SSet.face_le_horn (0 : Fin 2) (1 : Fin 2) (by decide))
    rw [SSet.horn_eq_iSup]
    apply iSup_le
    intro k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · exact le_rfl
    · exact (hk rfl).elim
  let e : (stdSimplex.face.{u} {(0 : Fin 2)}ᶜ : SSet.{u}) ≅
      (SSet.horn 1 (1 : Fin 2) : SSet.{u}) :=
    ⟨Subcomplex.homOfLE hhorn.ge, Subcomplex.homOfLE hhorn.le, rfl, rfl⟩
  apply (SSet.anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk ((stdSimplex.faceSingletonComplIso 0) ≪≫ e) (Iso.refl _) ?_)).2
  · exact SSet.anodyneExtensions.horn_ι 1
  · change ((stdSimplex.faceSingletonComplIso 0).hom ≫
      Subcomplex.homOfLE hhorn.ge) ≫ (SSet.horn 1 (1 : Fin 2)).ι =
        stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _
    rw [Category.assoc, Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι,
      Category.comp_id]

/-- **`K = Δ[1]` positive contrast**: unlike `K = simplicialCircleU`, a constant map
`Δ[1] ⟶ sd Δ[1]` IS a Kan–Quillen weak equivalence, because both `Δ[1]` and `sd Δ[1]` are
weakly contractible. -/
theorem weakEquivalence_const_delta1_sd :
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    WeakEquivalence
      (SSet.const ((SSet.sd.map (stdSimplex.δ.{u} (0 : Fin 2))).app (op ⦋0⦌) sdZeroVertex.{u}) :
        (Δ[1] : SSet.{u}) ⟶ SSet.sd.{u}.obj (Δ[1] : SSet.{u})) := by
  intro _
  have hδ : WeakEquivalence (stdSimplex.δ.{u} (0 : Fin 2)) :=
    (weakEquivalence_iff _).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        anodyneExtensions_delta1_zero.{u}).2
  have hp : WeakEquivalence (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
    have hcomp : stdSimplex.δ.{u} (0 : Fin 2) ≫
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have : WeakEquivalence (𝟙 (Δ[0] : SSet.{u})) := inferInstance
    exact weakEquivalence_of_precomp_of_fac hcomp
  have hsdδ : WeakEquivalence (SSet.sd.map (stdSimplex.δ.{u} (0 : Fin 2))) :=
    (weakEquivalence_sd_map_iff _).2 hδ
  have hiso : WeakEquivalence sdZeroIsoDeltaZero.{u}.inv := inferInstance
  have hfac :
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫
          sdZeroIsoDeltaZero.{u}.inv ≫ SSet.sd.map (stdSimplex.δ.{u} (0 : Fin 2)) =
        (SSet.const ((SSet.sd.map (stdSimplex.δ.{u} (0 : Fin 2))).app (op ⦋0⦌) sdZeroVertex.{u}) :
          (Δ[1] : SSet.{u}) ⟶ SSet.sd.{u}.obj (Δ[1] : SSet.{u})) := by
    ext n x
    simp [sdZeroIsoDeltaZero, SSet.const_app]
  rw [← hfac]
  infer_instance

/-- **`K = Δ[1]` pointwise reverse-mate positive contrast**: for `K = Δ[1]`, a pointwise
Kan–Quillen weak equivalence `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])` DOES exist (even though no
such morphism commutes with both endpoint inclusions `δ 1, δ 0 : Δ[0] ⟶ Δ[1]`, by
`not_exists_sdReverseMate_commuting_endpoints`). This witnesses why `simplicialCircle` separates
the pointwise obstruction from the naturality obstruction. -/
theorem exists_sdPointwiseReverseMate_weakEquivalence_delta1 :
    let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    let T := selfEnrichedTensors SSet.{u}
    ∃ r : T.tensor (SSet.sd.{u}.obj (Δ[0] : SSet.{u})) (Δ[1] : SSet.{u}) ⟶
        SSet.sd.{u}.obj (T.tensor (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u})),
      WeakEquivalence r := by
  intro _ T
  refine ⟨(sdZeroTensorIso.{u} (Δ[1] : SSet.{u})).hom ≫
      SSet.const ((SSet.sd.map (stdSimplex.δ.{u} (0 : Fin 2))).app (op ⦋0⦌) sdZeroVertex.{u}) ≫
      (sdDeltaZeroTensorIso.{u} (Δ[1] : SSet.{u})).inv, ?_⟩
  have : WeakEquivalence (sdZeroTensorIso.{u} (Δ[1] : SSet.{u})).hom := inferInstance
  have : WeakEquivalence
      (SSet.const ((SSet.sd.map (stdSimplex.δ.{u} (0 : Fin 2))).app (op ⦋0⦌) sdZeroVertex.{u}) :
        (Δ[1] : SSet.{u}) ⟶ SSet.sd.{u}.obj (Δ[1] : SSet.{u})) :=
    weakEquivalence_const_delta1_sd.{u}
  have : WeakEquivalence (sdDeltaZeroTensorIso.{u} (Δ[1] : SSet.{u})).inv := inferInstance
  infer_instance

end SimplicialPointwiseReverseMateObstruction

/-! ### Section 6: Global pointwise statement and refutation (HTT Remark A.3.1.9) -/

/-- The strictly weaker **pointwise** version of the printed
[HTT Remark A.3.1.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873) reverse tensor-mate
statement: dropping naturality completely, it asks only that for every simplicial Quillen
equivalence `F ⊣ G` with `G` simplicially enriched and every object of `C` cofibrant, and every
cofibrant `X : C` and simplicial set `K : SSet`, there exists *some* weak equivalence
`β : K ⊗ F(X) ⟶ F(K ⊗ X)` (written in the Book's `EnrichedTensors` argument order
`T'.tensor (F.obj X) K ⟶ F.obj (T.tensor X K)`). -/
def PrintedSimplicialPointwiseReverseTensorMateStatement : Prop :=
  ∀ (C : Type (u + 1)) [Category.{u} C] [ModelCategory C] [EnrichedOrdinaryCategory SSet.{u} C]
    (D : Type (u + 1)) [Category.{u} D] [ModelCategory D] [EnrichedOrdinaryCategory SSet.{u} D]
    (_hC : IsSimplicialModelCategory.{u} C) (_hD : IsSimplicialModelCategory.{u} D)
    (F : C ⥤ D) (G : EnrichedFunctor SSet.{u} D C) (adj : F ⊣ enrichedUnderlying G)
    (q : IsQuillenAdjunction adj) (_hq : q.WeakEquivalenceCriterion)
    (_allCof : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors SSet.{u} C) (T' : EnrichedTensors SSet.{u} D)
    (X : C) [IsCofibrant X] (K : SSet.{u}),
      ∃ β : T'.tensor (F.obj X) K ⟶ F.obj (T.tensor X K), WeakEquivalence β

/-- The natural reverse tensor-mate statement implies the pointwise statement. -/
theorem PrintedSimplicialReverseTensorMateStatement.toPointwise :
    PrintedSimplicialReverseTensorMateStatement.{u} →
      PrintedSimplicialPointwiseReverseTensorMateStatement.{u} := by
  intro h C _ _ _ D _ _ _ hC hD F G adj q hq allCof T T' X _ K
  obtain ⟨β, hβ⟩ := h C D hC hD F G adj q hq allCof T T' X
  exact ⟨β.app K, hβ K⟩

/-- **Pointwise refutation of the literal printed tensor-mate direction of HTT Remark A.3.1.9**
(following `@u9lyfish`, Hub `#2938#issuecomment-8114691375`, tracked in Hub `#4901`): for the
simplicial Quillen equivalence `SSet.sd ⊣ exEnriched`, `X = Δ[0]`, and `K = simplicialCircleU`,
no weak equivalence `sd Δ[0] ⊗ K ⟶ sd (Δ[0] ⊗ K)` exists at all, even without naturality. -/
theorem not_printedSimplicialPointwiseReverseTensorMateStatement :
    ¬ PrintedSimplicialPointwiseReverseTensorMateStatement.{u} := fun h ↦ by
  let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have : IsCofibrant (Δ[0] : SSet.{u}) := SimplicialSdExCounterexample.ssetAllCofibrant _
  exact SimplicialPointwiseReverseMateObstruction.not_exists_sdPointwiseReverseMate_weakEquivalence.{u}
    (h SSet.{u} SSet.{u}
      SimplicialSdExCounterexample.isSimplicialModelCategory_sset
      SimplicialSdExCounterexample.isSimplicialModelCategory_sset
      SSet.sd.{u}
      SimplicialSdExCounterexample.exEnriched.{u}
      SimplicialSdExCounterexample.sdExEnrichedAdjunction.{u}
      SimplicialSdExCounterexample.sdExQuillenAdjunction.{u}
      SimplicialSdExCounterexample.sdExQuillenEquivalence.{u}
      SimplicialSdExCounterexample.ssetAllCofibrant
      (selfEnrichedTensors SSet.{u})
      (selfEnrichedTensors SSet.{u})
      (Δ[0] : SSet.{u})
      SimplicialPointwiseReverseMateObstruction.simplicialCircleU.{u})

end HigherToposTheory

end
