module

public import HigherToposTheory.Chapter7.BaseChangeRealization
public import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension
public import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact

import HigherToposTheory.Chapter1.SingularKanComplex
import Mathlib.Topology.Sets.Closeds

/-!
# Nonempty-closed counterexample to HTT Lemma 7.1.5.7 and limit notation for HTT Proposition 7.1.5.8

Formalization of Yonoha's erratum [Hub #3583](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3583)
for **HTT Lemma 7.1.5.7** and the proof-notation correction in **HTT Proposition 7.1.5.8**
(April 9, 2017, [PDF pp. 727–729](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=727),
printed pp. 709–711).

## Main results

1. **Nonempty-closed counterexample to HTT Lemma 7.1.5.7**:
   - Let `Y = X = ULift.{u} Bool` be the discrete two-point space (`twoPointSpace`), `X₀ = {true}`
     the nonempty closed subspace (`twoPointClosedSubspace`), and `D` the three-vertex support datum
     with `U(V₀) = ⊥` when `{0, 2} ⊆ V₀` and `U(V₀) = ⊤` otherwise (`twoPointSupportData`, so
     `F(W) ≅ Λ[2, 1]` on nonempty opens).
   - Placing the unfillable `Λ[2, 1]`-horn of Hub `#3281` on the clopen component `false` and the
     constant vertex `0` on the clopen component `true` yields a commuting lifting problem
     `Λ[2, 1] ⟶ Map⁰_{Top/Y}(X, |F|_Y)` over the constant `2`-simplex
     `Δ[2] ⟶ Map⁰_{Top/Y}(X₀, |F|_Y)` with no diagonal filler
     (`not_hasLiftingProperty_twoPointClosedInclusion`,
     `not_fibration_locallyFiniteMapRestrict_nonempty_closed`,
     `not_fibration_locallyFiniteSliceMappingSpace_nonempty_closed`).
   - By contrast, for any clopen subspace `X₀ ⊆ X` (including this exact two-point example), the
     restriction map on the full mapping spaces `Map_{Top/Y}(X, E) ⟶ Map_{Top/Y}(X₀, E)` *is* a
     Kan fibration (`fibration_sliceMappingPrecomp_of_isClopen`).

2. **Notation correction in the proof of HTT Proposition 7.1.5.8**:
   - In printed HTT p. 711, the proof writes `K = Map⁰_{Top/X}(X, X̃)` and
     `K(n) = Map_{Top/X}(X_n, X̃)`, and asserts via Remark 7.1.5.9 that `K ⟶ lim_n K(n)` is an
     isomorphism of simplicial sets.
   - For the **full** mapping space `K = Map_{Top/X}(X, E)`, Remark 7.1.5.9 genuinely yields a
     strict limit cone and simplicial isomorphism
     `Map_{Top/X}(X, E) ≅ lim_n Map_{Top/X}(X_n, E)` for every sequential direct limit
     `IsSequentialDirectLimit A` (`isLimit_sliceMappingSpaceTowerCone`,
     `sliceMappingSpaceTowerLimitIso`).
   - For the literal printed `K = Map⁰_{Top/X}(X, |F|_X)`, even on the **constant tower**
     `X_n = X` over a point `X = *`, the inclusion `Map⁰ ↪ Map ≅ lim_n K(n)` is strictly proper
     (not an isomorphism of simplicial sets, nor a limit cone)
     (`not_isIso_locallyFiniteMapSubcomplex_ι_constantTower`,
     `not_isLimit_locallyFiniteMapSubcomplex_constantTower`).
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits Opposite Set SSet TopologicalSpace Topology
open HigherToposTheory.BaseChangeRealization
open scoped Simplicial SSet.modelCategoryQuillen unitInterval

universe u

namespace HigherToposTheory.LocallyFiniteSupportRestrictionFailure

noncomputable section

/-! ### Section 1: Shared three-vertex `Λ[2, 1]` support datum and obstruction -/

section SharedObstruction

/-- The three-element linearly ordered vertex set `ULift.{u} (Fin 3)`. -/
abbrev ThreeVert : Type u := ULift.{u} (Fin 3)

instance : LinearOrder ThreeVert.{u} :=
  LinearOrder.lift' ULift.down ULift.down_injective

/-- Vertex `0` of `ThreeVert`. -/
abbrev tv0 : ThreeVert.{u} := ULift.up (0 : Fin 3)

/-- Vertex `1` of `ThreeVert`. -/
abbrev tv1 : ThreeVert.{u} := ULift.up (1 : Fin 3)

/-- Vertex `2` of `ThreeVert`. -/
abbrev tv2 : ThreeVert.{u} := ULift.up (2 : Fin 3)

/-- On any topological space `Y`, the three-vertex support datum with `U(V₀) = ⊥` when
`{0, 2} ⊆ V₀` and `U(V₀) = ⊤` otherwise. -/
@[expose] def threeVertSupportData (Y : TopCat.{u}) :
    OrderedSupportData (paracompactOpens Y) ThreeVert.{u} where
  supportOpen V₀ :=
    if tv0.{u} ∈ V₀ ∧ tv2.{u} ∈ V₀ then ⟨⊥, empty_mem_paracompactOpenBasis⟩
    else ⟨⊤, univ_mem_paracompactOpenBasis⟩
  supportOpen_antitone V₀ V₁ hsub := by
    by_cases h1 : tv0.{u} ∈ V₁ ∧ tv2.{u} ∈ V₁ <;> by_cases h0 : tv0.{u} ∈ V₀ ∧ tv2.{u} ∈ V₀
    · simp only [h1, h0, le_rfl]
    · simp only [h1, h0, ↓reduceIte]; exact show (⊥ : Opens Y) ≤ ⊤ from bot_le
    · exfalso; exact h1 ⟨hsub h0.1, hsub h0.2⟩
    · simp only [h1, h0, ↓reduceIte, le_rfl]
  supportOpen_empty := by simp

private theorem horn21_miss {d : ℕ} (α : (Δ[2] : SSet.{u}) _⦋d⦌)
    (hα : α ∈ Λ[2, 1].obj (op ⦋d⦌)) :
    (∀ j, α j ≠ 0) ∨ (∀ j, α j ≠ 2) := by
  rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hα
  obtain ⟨⟨k, hk⟩, hface⟩ := hα
  rw [stdSimplex.mem_face_iff] at hface
  have hk' : k ≠ 1 := hk
  fin_cases k
  · left; intro j h0
    have := hface j; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this h0
  · exact absurd rfl hk'
  · right; intro j h2
    have := hface j; rw [Finset.mem_compl, Finset.mem_singleton] at this; exact this h2

private abbrev topOpen (Y : TopCat.{u}) : paracompactOpens Y :=
  ⟨⊤, univ_mem_paracompactOpenBasis⟩

private def hornCellSimplex (Y : TopCat.{u}) {m : SimplexCategory}
    (α : (Λ[2, 1] : SSet.{u}).obj (op m)) :
    ((threeVertSupportData Y).presheaf.obj (op (topOpen Y))).obj (op m) :=
  ⟨(orderedSimplexEquiv m).symm
      ⟨fun j ↦ ULift.up ((stdSimplex.objEquiv α.1).toOrderHom j),
        fun _ _ h ↦ (stdSimplex.objEquiv α.1).toOrderHom.monotone h⟩, by
    change topOpen Y ≤ if _ then _ else topOpen Y
    split_ifs with h
    · exfalso
      rcases h with ⟨h0, h2⟩
      simp only [OrderedSupportData.verticesOfSimplex, Finset.mem_image, Finset.mem_univ,
        true_and, Equiv.apply_symm_apply] at h0 h2
      obtain ⟨j0, hj0⟩ := h0
      obtain ⟨j2, hj2⟩ := h2
      rcases horn21_miss α.1 α.2 with hNo0 | hNo2
      · exact hNo0 j0 (congrArg ULift.down hj0)
      · exact hNo2 j2 (congrArg ULift.down hj2)
    · exact le_rfl⟩

private def constV0Simplex (Y : TopCat.{u}) (m : SimplexCategory) :
    ((threeVertSupportData Y).presheaf.obj (op (topOpen Y))).obj (op m) :=
  ⟨(orderedSimplexEquiv m).symm ⟨fun _ ↦ tv0.{u}, fun _ _ _ ↦ le_rfl⟩, by
    change topOpen Y ≤ if _ then _ else topOpen Y
    split_ifs with h
    · exfalso
      rcases h with ⟨_, h2⟩
      simp only [OrderedSupportData.verticesOfSimplex, Finset.mem_image, Finset.mem_univ,
        true_and, Equiv.apply_symm_apply] at h2
      obtain ⟨_, h02⟩ := h2
      have h02' : (0 : Fin 3) = 2 := congrArg ULift.down h02
      exact absurd h02' (by decide)
    · exact le_rfl⟩

private theorem weights_map_zero_of_ne {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (g : Fin (n + 1) → ThreeVert.{u}) (v : ThreeVert.{u}) (h : ∀ j, g j ≠ v) :
    (w.map g).weights v = 0 := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨j, hj⟩
  exact h j hj

private theorem weights_map_fin2_apply (w : StdSimplex ℝ (Fin 2)) (g : Fin 2 → ThreeVert.{u})
    (v : ThreeVert.{u}) :
    (w.map g).weights v =
      (if g 0 = v then w.weights 0 else 0) + (if g 1 = v then w.weights 1 else 0) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp [Finsupp.single_apply]

private theorem weights_map_fin2_fin3 (w : StdSimplex ℝ (Fin 2)) (g : Fin 2 → Fin 3) (i : Fin 3) :
    (w.map g).weights i =
      (if g 0 = i then w.weights 0 else 0) + (if g 1 = i then w.weights 1 else 0) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp [Finsupp.single_apply]

/-- Core geometric contradiction: over any `p : Over Y`, no `2`-simplex `τ` of
`Map⁰_{Top/Y}(p, |threeVertSupportData Y|_Y)` can agree with the `Λ[2, 1]`-horn at any point
`a : p.left`. -/
private theorem no_supported_filler_at_point {Y : TopCat.{u}} {p : Over Y} (a : p.left)
    (τ : SliceMappingSimplex p (threeVertSupportData Y).obj ⦋2⦌)
    (hτ : SatisfiesLocallyFiniteSupport (threeVertSupportData Y) p τ)
    (hFace : ∀ (e : (Λ[2, 1] : SSet.{u}) _⦋1⦌) (w : StdSimplex ℝ (Fin 2)),
      τ.1 (a, w.map (stdSimplex.objEquiv e.1).toOrderHom) =
        RelativeRealization.ι (threeVertSupportData Y).presheaf (topOpen Y) ⦋1⦌
          (hornCellSimplex Y e) (⟨p.hom a, trivial⟩, w)) : False := by
  obtain ⟨O, _, _, hOsupp, hOinter⟩ := hτ
  let e01 : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (2 : Fin 3)), by
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨2, by decide⟩, ?_⟩
      rw [stdSimplex.mem_face_iff]; intro j
      rw [Finset.mem_compl, Finset.mem_singleton]
      fin_cases j <;> decide⟩
  let e12 : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)), by
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
      refine ⟨⟨0, by decide⟩, ?_⟩
      rw [stdSimplex.mem_face_iff]; intro j
      rw [Finset.mem_compl, Finset.mem_singleton]
      fin_cases j <;> decide⟩
  let vtx1 : StdSimplex ℝ (Fin 3) :=
    ⟨Finsupp.single (1 : Fin 3) 1, fun i ↦ by by_cases h : i = 1 <;> simp [h], by simp⟩
  let z1 : p.left × StdSimplex ℝ (Fin 3) := (a, vtx1)
  have hz1_O0 : z1 ∈ O tv0.{u} := by
    apply hOsupp tv0.{u}
    rw [tsupport, mem_closure_iff_nhds]
    intro U_nhds hU_nhds
    let path0 : C(I, p.left × StdSimplex ℝ (Fin 3)) :=
      (ContinuousMap.const _ a).prodMk
        ⟨fun t ↦ (⟨Finsupp.equivFunOnFinite.symm ![((t : ℝ)), 1 - (t : ℝ)],
            fun i ↦ by fin_cases i <;> [exact t.2.1; exact sub_nonneg.2 t.2.2],
            by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp⟩ :
              StdSimplex ℝ (Fin 2)).map (stdSimplex.objEquiv e01.1).toOrderHom,
          (StdSimplex.continuous_map ℝ _).comp (by
            rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
            exact continuous_pi fun i ↦ by
              fin_cases i
              · exact continuous_subtype_val
              · exact continuous_const.sub continuous_subtype_val)⟩
    have hpath0_0 : path0 0 = z1 := by
      apply Prod.ext
      · rfl
      · apply StdSimplex.weights_inj.1; ext i
        change (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)).toOrderHom _).weights i =
          vtx1.weights i
        rw [weights_map_fin2_fin3]
        fin_cases i <;> simp [vtx1, SimplexCategory.δ, Fin.succAbove]
    have hPre : path0 ⁻¹' U_nhds ∈ nhds (0 : I) := by
      have hCont := path0.continuous.continuousAt (x := (0 : I))
      rw [ContinuousAt, hpath0_0] at hCont
      exact hCont hU_nhds
    rw [Metric.mem_nhds_iff] at hPre
    obtain ⟨δ, hδpos, hδsub⟩ := hPre
    let t₀ : I := ⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have ht₀pos : (0 : ℝ) < (t₀ : ℝ) := lt_min (by linarith) zero_lt_one
    have ht₀mem : path0 t₀ ∈ U_nhds := hδsub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change abs ((t₀ : ℝ) - 0) < δ
      rw [sub_zero, abs_of_pos ht₀pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨path0 t₀, ht₀mem, ?_⟩
    change ((threeVertSupportData Y).weights (τ.1 (path0 t₀))).weights tv0.{u} ≠ 0
    rw [show τ.1 (path0 t₀) = RelativeRealization.ι (threeVertSupportData Y).presheaf (topOpen Y)
        ⦋1⦌ (hornCellSimplex Y e01) (⟨p.hom a, trivial⟩, _) from hFace e01 _,
      OrderedSupportData.weights_ι, weights_map_fin2_apply]
    have hc0 : orderedSimplexEquiv ⦋1⦌ (hornCellSimplex Y e01).1 0 = tv0.{u} := rfl
    have hc1 : orderedSimplexEquiv ⦋1⦌ (hornCellSimplex Y e01).1 1 ≠ tv0.{u} := by
      change ULift.up (1 : Fin 3) ≠ ULift.up (0 : Fin 3)
      intro h; exact absurd (congrArg ULift.down h) (by decide)
    simp only [hc0, hc1, ↓reduceIte, add_zero]
    exact ne_of_gt ht₀pos
  have hz1_O2 : z1 ∈ O tv2.{u} := by
    apply hOsupp tv2.{u}
    rw [tsupport, mem_closure_iff_nhds]
    intro U_nhds hU_nhds
    let path2 : C(I, p.left × StdSimplex ℝ (Fin 3)) :=
      (ContinuousMap.const _ a).prodMk
        ⟨fun t ↦ (⟨Finsupp.equivFunOnFinite.symm ![1 - (t : ℝ), ((t : ℝ))],
            fun i ↦ by fin_cases i <;> [exact sub_nonneg.2 t.2.2; exact t.2.1],
            by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]; simp⟩ :
              StdSimplex ℝ (Fin 2)).map (stdSimplex.objEquiv e12.1).toOrderHom,
          (StdSimplex.continuous_map ℝ _).comp (by
            rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff]
            exact continuous_pi fun i ↦ by
              fin_cases i
              · exact continuous_const.sub continuous_subtype_val
              · exact continuous_subtype_val)⟩
    have hpath2_0 : path2 0 = z1 := by
      apply Prod.ext
      · rfl
      · apply StdSimplex.weights_inj.1; ext i
        change (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)).toOrderHom _).weights i =
          vtx1.weights i
        rw [weights_map_fin2_fin3]
        fin_cases i <;> simp [vtx1, SimplexCategory.δ, Fin.succAbove]
    have hPre : path2 ⁻¹' U_nhds ∈ nhds (0 : I) := by
      have hCont := path2.continuous.continuousAt (x := (0 : I))
      rw [ContinuousAt, hpath2_0] at hCont
      exact hCont hU_nhds
    rw [Metric.mem_nhds_iff] at hPre
    obtain ⟨δ, hδpos, hδsub⟩ := hPre
    let t₀ : I := ⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have ht₀pos : (0 : ℝ) < (t₀ : ℝ) := lt_min (by linarith) zero_lt_one
    have ht₀mem : path2 t₀ ∈ U_nhds := hδsub (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change abs ((t₀ : ℝ) - 0) < δ
      rw [sub_zero, abs_of_pos ht₀pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    refine ⟨path2 t₀, ht₀mem, ?_⟩
    change ((threeVertSupportData Y).weights (τ.1 (path2 t₀))).weights tv2.{u} ≠ 0
    rw [show τ.1 (path2 t₀) = RelativeRealization.ι (threeVertSupportData Y).presheaf (topOpen Y)
        ⦋1⦌ (hornCellSimplex Y e12) (⟨p.hom a, trivial⟩, _) from hFace e12 _,
      OrderedSupportData.weights_ι, weights_map_fin2_apply]
    have hc0 : orderedSimplexEquiv ⦋1⦌ (hornCellSimplex Y e12).1 0 ≠ tv2.{u} := by
      change ULift.up (1 : Fin 3) ≠ ULift.up (2 : Fin 3)
      intro h; exact absurd (congrArg ULift.down h) (by decide)
    have hc1 : orderedSimplexEquiv ⦋1⦌ (hornCellSimplex Y e12).1 1 = tv2.{u} := rfl
    simp only [hc0, hc1, ↓reduceIte, zero_add]
    exact ne_of_gt ht₀pos
  have hz1_inter : z1 ∈ ⋂ v ∈ ({tv0.{u}, tv2.{u}} : Finset ThreeVert.{u}), O v := by
    rw [Set.mem_iInter₂]; intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv2
    · exact hz1_O0
    · rw [Finset.mem_singleton.1 hv2]; exact hz1_O2
  have hBotMem := hOinter {tv0.{u}, tv2.{u}} hz1_inter
  have hU02 : (threeVertSupportData Y).supportOpen {tv0.{u}, tv2.{u}} =
      ⟨⊥, empty_mem_paracompactOpenBasis⟩ := by
    dsimp only [threeVertSupportData]
    simp
  rw [hU02] at hBotMem
  exact hBotMem

end SharedObstruction

/-! ### Section 2: Nonempty-closed counterexample to HTT Lemma 7.1.5.7 -/

section Counterexample7157

/-- The discrete two-point space `ULift.{u} Bool` in `TopCat.{u}`. -/
abbrev twoPointSpace : TopCat.{u} := TopCat.of (ULift.{u} Bool)

private theorem discreteTopology_uliftBool : DiscreteTopology (ULift.{u} Bool) :=
  ⟨TopologicalSpace.ext_iff.2 fun U ↦
    ⟨fun _ ↦ trivial, fun _ ↦ isOpen_induced_iff.2 ⟨ULift.down '' U, isOpen_discrete _,
      by ext x; simp⟩⟩⟩

private theorem t2Space_uliftBool : T2Space (ULift.{u} Bool) :=
  Homeomorph.ulift.{u, 0}.isEmbedding.t2Space

private theorem compactSpace_uliftBool : CompactSpace (ULift.{u} Bool) :=
  Homeomorph.ulift.{u, 0}.symm.compactSpace

private theorem paracompactSpace_uliftBool : ParacompactSpace (ULift.{u} Bool) := by
  let : CompactSpace (ULift.{u} Bool) := compactSpace_uliftBool.{u}
  infer_instance

/-- The nonempty closed subspace `{true}` of `twoPointSpace`. -/
@[expose] def twoPointClosedSubspace : Set twoPointSpace.{u} :=
  { x | x = ULift.up true }

theorem isClosed_twoPointClosedSubspace : IsClosed twoPointClosedSubspace.{u} := by
  let : DiscreteTopology (ULift.{u} Bool) := discreteTopology_uliftBool.{u}
  exact isClosed_discrete _

theorem nonempty_twoPointClosedSubspace : twoPointClosedSubspace.{u}.Nonempty :=
  ⟨ULift.up true, rfl⟩

/-- The ambient object `X = Y` in `Over twoPointSpace`. -/
abbrev twoPointOver : Over twoPointSpace.{u} :=
  Over.mk (𝟙 twoPointSpace.{u})

/-- The nonempty closed subspace `X₀ = {true}` in `Over twoPointSpace`. -/
abbrev twoPointClosedOver : Over twoPointSpace.{u} :=
  Over.mk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
    TopCat.of twoPointClosedSubspace.{u} ⟶ twoPointSpace.{u})

/-- The inclusion `X₀ ↪ X` in `Over twoPointSpace`. -/
@[expose] def twoPointClosedInclusion : twoPointClosedOver.{u} ⟶ twoPointOver.{u} :=
  Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (by
    apply TopCat.ext; intro _; rfl)

/-- The three-vertex support datum over `twoPointSpace`. -/
abbrev twoPointSupportData :
    OrderedSupportData (paracompactOpens twoPointSpace.{u}) ThreeVert.{u} :=
  threeVertSupportData twoPointSpace.{u}

private theorem continuous_on_uliftBool_prod {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : ULift.{u} Bool × Y → Z}
    (hf : Continuous fun y ↦ f (ULift.up false, y))
    (ht : Continuous fun y ↦ f (ULift.up true, y)) : Continuous f := by
  let : DiscreteTopology (ULift.{u} Bool) := discreteTopology_uliftBool.{u}
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨b⟩, y⟩
  let S : Set (ULift.{u} Bool × Y) := Prod.fst ⁻¹' {ULift.up b}
  have hOpen : IsOpen S := (isOpen_discrete _).preimage continuous_fst
  have hMem : (ULift.up b, y) ∈ S := rfl
  have hAt : ContinuousAt (fun p : ULift.{u} Bool × Y ↦ f (ULift.up b, p.2)) (ULift.up b, y) := by
    cases b
    · exact (hf.comp continuous_snd).continuousAt
    · exact (ht.comp continuous_snd).continuousAt
  refine hAt.congr ?_
  filter_upwards [hOpen.mem_nhds hMem] with p hp
  have hp' : p.1 = ULift.up b := hp
  exact congrArg f (Prod.ext hp'.symm rfl)

/-- The `Λ[2, 1]`-horn in `Map⁰(X, |F|_Y)` placing the unfillable `01`/`12` horn on `false` and
the constant vertex `0` on `true`. -/
private def twoPointHorn :
    (Λ[2, 1] : SSet.{u}) ⟶ (locallyFiniteMapSubcomplex twoPointSupportData.{u} twoPointOver.{u} :
      SSet.{u}) where
  app d := ↾fun α ↦
    letI := discreteTopology_uliftBool.{u}
    let F := twoPointSupportData.{u}.presheaf
    let sFun : ULift.{u} Bool × StdSimplex ℝ (Fin (d.unop.len + 1)) →
        twoPointSupportData.{u}.Space := fun z ↦
      match z.1.down with
      | false => RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
          (hornCellSimplex twoPointSpace.{u} α) (⟨ULift.up false, trivial⟩, z.2)
      | true => RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
          (constV0Simplex twoPointSpace.{u} d.unop) (⟨ULift.up true, trivial⟩, z.2)
    let sCont : Continuous sFun := continuous_on_uliftBool_prod
      ((RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
          (hornCellSimplex twoPointSpace.{u} α)).continuous.comp
        (continuous_const.prodMk continuous_id))
      ((RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
          (constV0Simplex twoPointSpace.{u} d.unop)).continuous.comp
        (continuous_const.prodMk continuous_id))
    let sOver : ∀ z, twoPointSupportData.{u}.obj.hom (sFun z) = twoPointOver.{u}.hom z.1 := by
      rintro ⟨⟨b⟩, w⟩
      cases b
      · exact RelativeRealization.base_ι F (topOpen twoPointSpace.{u}) d.unop
          (hornCellSimplex twoPointSpace.{u} α) (⟨ULift.up false, trivial⟩, w)
      · exact RelativeRealization.base_ι F (topOpen twoPointSpace.{u}) d.unop
          (constV0Simplex twoPointSpace.{u} d.unop) (⟨ULift.up true, trivial⟩, w)
    ⟨⟨⟨sFun, sCont⟩, sOver⟩, by
      have : Finite ThreeVert.{u} := Finite.of_equiv (Fin 3) Equiv.ulift.symm
      rcases horn21_miss α.1 α.2 with hNo0 | hNo2
      · let O : ThreeVert.{u} → Set (ULift.{u} Bool × StdSimplex ℝ (Fin (d.unop.len + 1))) :=
          fun v ↦
            if v = tv0.{u} then Prod.fst ⁻¹' {ULift.up true}
            else if v = tv2.{u} then Prod.fst ⁻¹' {ULift.up false}
            else Set.univ
        refine ⟨O, fun v ↦ ?_, locallyFinite_of_finite _, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
        · dsimp only [O]
          split_ifs
          · exact (isOpen_discrete _).preimage continuous_fst
          · exact (isOpen_discrete _).preimage continuous_fst
          · exact isOpen_univ
        · dsimp only [O]
          split_ifs with hv0 hv2
          · subst hv0
            refine closure_minimal (fun z hz ↦ ?_) ((isClosed_discrete _).preimage continuous_fst)
            rcases z with ⟨⟨b⟩, w⟩
            cases b
            · exfalso; apply hz
              change (twoPointSupportData.{u}.weights
                (RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
                  (hornCellSimplex twoPointSpace.{u} α)
                  (⟨ULift.up false, trivial⟩, w))).weights tv0.{u} = 0
              rw [OrderedSupportData.weights_ι]
              exact weights_map_zero_of_ne w _ tv0.{u} fun j h ↦
                hNo0 j (congrArg ULift.down h)
            · rfl
          · subst hv2
            refine closure_minimal (fun z hz ↦ ?_) ((isClosed_discrete _).preimage continuous_fst)
            rcases z with ⟨⟨b⟩, w⟩
            cases b
            · rfl
            · exfalso; apply hz
              change (twoPointSupportData.{u}.weights
                (RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
                  (constV0Simplex twoPointSpace.{u} d.unop)
                  (⟨ULift.up true, trivial⟩, w))).weights tv2.{u} = 0
              rw [OrderedSupportData.weights_ι]
              exact weights_map_zero_of_ne w _ tv2.{u} fun _ h ↦ by
                have h02 : (0 : Fin 3) = 2 := congrArg ULift.down h
                exact absurd h02 (by decide)
          · exact Set.subset_univ _
        · dsimp only [twoPointSupportData, threeVertSupportData]
          split_ifs with h02
          · have hMem0 : z ∈ O tv0.{u} := Set.mem_iInter₂.1 hz tv0.{u} h02.1
            have hMem2 : z ∈ O tv2.{u} := Set.mem_iInter₂.1 hz tv2.{u} h02.2
            have hT : z.1 = ULift.up true := by simpa [O] using hMem0
            have hne : (tv2.{u} : ThreeVert.{u}) ≠ tv0.{u} := fun h ↦ by
              have h20 : (2 : Fin 3) = 0 := congrArg ULift.down h
              exact absurd h20 (by decide)
            have hF : z.1 = ULift.up false := by simpa [O, hne] using hMem2
            have hTF : true = false := congrArg ULift.down (hT.symm.trans hF)
            exact absurd hTF (by decide)
          · trivial
      · let O : ThreeVert.{u} → Set (ULift.{u} Bool × StdSimplex ℝ (Fin (d.unop.len + 1))) :=
          fun v ↦ if v = tv2.{u} then ∅ else Set.univ
        refine ⟨O, fun v ↦ ?_, locallyFinite_of_finite _, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
        · dsimp only [O]; split_ifs <;> [exact isOpen_empty; exact isOpen_univ]
        · dsimp only [O]
          split_ifs with hv2
          · subst hv2
            refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
            rcases z with ⟨⟨b⟩, w⟩
            cases b
            · apply hz
              change (twoPointSupportData.{u}.weights
                (RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
                  (hornCellSimplex twoPointSpace.{u} α)
                  (⟨ULift.up false, trivial⟩, w))).weights tv2.{u} = 0
              rw [OrderedSupportData.weights_ι]
              exact weights_map_zero_of_ne w _ tv2.{u} fun j h ↦
                hNo2 j (congrArg ULift.down h)
            · apply hz
              change (twoPointSupportData.{u}.weights
                (RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
                  (constV0Simplex twoPointSpace.{u} d.unop)
                  (⟨ULift.up true, trivial⟩, w))).weights tv2.{u} = 0
              rw [OrderedSupportData.weights_ι]
              exact weights_map_zero_of_ne w _ tv2.{u} fun _ h ↦ by
                have h02 : (0 : Fin 3) = 2 := congrArg ULift.down h
                exact absurd h02 (by decide)
          · exact Set.subset_univ _
        · dsimp only [twoPointSupportData, threeVertSupportData]
          split_ifs with h02
          · have hMem2 : z ∈ O tv2.{u} := Set.mem_iInter₂.1 hz tv2.{u} h02.2
            simp [O] at hMem2
          · trivial⟩
  naturality {d e} k := by
    apply ConcreteCategory.hom_ext; intro α
    apply Subtype.ext; apply Subtype.ext; ext ⟨⟨b⟩, w⟩
    cases b
    · have hSimp : (twoPointSupportData.{u}.presheaf.obj (op (topOpen twoPointSpace.{u}))).map k
          (hornCellSimplex twoPointSpace.{u} α) =
          hornCellSimplex twoPointSpace.{u} ((Λ[2, 1] : SSet.{u}).map k α) := by
        apply Subtype.ext; apply (orderedSimplexEquiv e.unop).injective; ext j; rfl
      change RelativeRealization.ι _ (topOpen twoPointSpace.{u}) e.unop
          (hornCellSimplex twoPointSpace.{u} ((Λ[2, 1] : SSet.{u}).map k α))
          (⟨ULift.up false, trivial⟩, w) =
        RelativeRealization.ι _ (topOpen twoPointSpace.{u}) d.unop
          (hornCellSimplex twoPointSpace.{u} α)
          (⟨ULift.up false, trivial⟩, w.map k.unop.toOrderHom)
      exact (congrArg (fun a ↦ RelativeRealization.ι _ (topOpen twoPointSpace.{u}) e.unop a
        (⟨ULift.up false, trivial⟩, w)) hSimp.symm).trans
        (RelativeRealization.ι_simplex _ (topOpen twoPointSpace.{u}) k.unop
          (hornCellSimplex twoPointSpace.{u} α) ⟨ULift.up false, trivial⟩ w)
    · have hSimp : (twoPointSupportData.{u}.presheaf.obj (op (topOpen twoPointSpace.{u}))).map k
          (constV0Simplex twoPointSpace.{u} d.unop) = constV0Simplex twoPointSpace.{u} e.unop := by
        apply Subtype.ext; apply (orderedSimplexEquiv e.unop).injective; ext j; rfl
      change RelativeRealization.ι _ (topOpen twoPointSpace.{u}) e.unop
          (constV0Simplex twoPointSpace.{u} e.unop) (⟨ULift.up true, trivial⟩, w) =
        RelativeRealization.ι _ (topOpen twoPointSpace.{u}) d.unop
          (constV0Simplex twoPointSpace.{u} d.unop)
          (⟨ULift.up true, trivial⟩, w.map k.unop.toOrderHom)
      exact (congrArg (fun a ↦ RelativeRealization.ι _ (topOpen twoPointSpace.{u}) e.unop a
        (⟨ULift.up true, trivial⟩, w)) hSimp.symm).trans
        (RelativeRealization.ι_simplex _ (topOpen twoPointSpace.{u}) k.unop
          (constV0Simplex twoPointSpace.{u} d.unop) ⟨ULift.up true, trivial⟩ w)

/-- The constant `2`-simplex at vertex `0` in `Map⁰(X₀, |F|_Y)` on the nonempty closed subspace
`X₀ = {true}`. -/
private def twoPointConstBottom :
    (Δ[2] : SSet.{u}) ⟶
      (locallyFiniteMapSubcomplex twoPointSupportData.{u} twoPointClosedOver.{u} : SSet.{u}) where
  app d := ↾fun _ ↦
    let F := twoPointSupportData.{u}.presheaf
    let sFun : twoPointClosedOver.{u}.left × StdSimplex ℝ (Fin (d.unop.len + 1)) →
        twoPointSupportData.{u}.Space := fun z ↦
      RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
        (constV0Simplex twoPointSpace.{u} d.unop) (⟨z.1.1, trivial⟩, z.2)
    let sCont : Continuous sFun :=
      (RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
          (constV0Simplex twoPointSpace.{u} d.unop)).continuous.comp
        (((continuous_subtype_val.comp continuous_fst).subtype_mk (fun _ ↦ trivial)).prodMk
          continuous_snd)
    ⟨⟨⟨sFun, sCont⟩, fun z ↦ RelativeRealization.base_ι F (topOpen twoPointSpace.{u}) d.unop
        (constV0Simplex twoPointSpace.{u} d.unop) (⟨z.1.1, trivial⟩, z.2)⟩, by
      have : Finite ThreeVert.{u} := Finite.of_equiv (Fin 3) Equiv.ulift.symm
      let O : ThreeVert.{u} →
          Set (twoPointClosedOver.{u}.left × StdSimplex ℝ (Fin (d.unop.len + 1))) :=
        fun v ↦ if v = tv2.{u} then ∅ else Set.univ
      refine ⟨O, fun v ↦ ?_, locallyFinite_of_finite _, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
      · dsimp only [O]; split_ifs <;> [exact isOpen_empty; exact isOpen_univ]
      · dsimp only [O]
        split_ifs with hv2
        · subst hv2
          refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
          apply hz
          change (twoPointSupportData.{u}.weights
            (RelativeRealization.ι F (topOpen twoPointSpace.{u}) d.unop
              (constV0Simplex twoPointSpace.{u} d.unop) (⟨z.1.1, trivial⟩, z.2))).weights
              tv2.{u} = 0
          rw [OrderedSupportData.weights_ι]
          exact weights_map_zero_of_ne z.2 _ tv2.{u} fun _ h ↦ by
            have h02 : (0 : Fin 3) = 2 := congrArg ULift.down h
            exact absurd h02 (by decide)
        · exact Set.subset_univ _
      · dsimp only [twoPointSupportData, threeVertSupportData]
        split_ifs with h02
        · have hMem2 : z ∈ O tv2.{u} := Set.mem_iInter₂.1 hz tv2.{u} h02.2
          simp [O] at hMem2
        · trivial⟩
  naturality {d e} k := by
    apply ConcreteCategory.hom_ext; intro _
    apply Subtype.ext; apply Subtype.ext; ext ⟨x, w⟩
    have hSimp : (twoPointSupportData.{u}.presheaf.obj (op (topOpen twoPointSpace.{u}))).map k
        (constV0Simplex twoPointSpace.{u} d.unop) = constV0Simplex twoPointSpace.{u} e.unop := by
      apply Subtype.ext; apply (orderedSimplexEquiv e.unop).injective; ext j; rfl
    change RelativeRealization.ι _ (topOpen twoPointSpace.{u}) e.unop
        (constV0Simplex twoPointSpace.{u} e.unop) (⟨x.1, trivial⟩, w) =
      RelativeRealization.ι _ (topOpen twoPointSpace.{u}) d.unop
        (constV0Simplex twoPointSpace.{u} d.unop) (⟨x.1, trivial⟩, w.map k.unop.toOrderHom)
    rw [← hSimp]
    exact RelativeRealization.ι_simplex _ (topOpen twoPointSpace.{u}) k.unop
      (constV0Simplex twoPointSpace.{u} d.unop) ⟨x.1, trivial⟩ w

private theorem twoPointCommSq :
    CommSq twoPointHorn.{u} Λ[2, 1].ι
      (locallyFiniteMapRestrict twoPointSupportData.{u} twoPointClosedInclusion.{u})
      twoPointConstBottom.{u} where
  w := by
    apply (cancel_mono (locallyFiniteMapSubcomplex twoPointSupportData.{u}
      twoPointClosedOver.{u}).ι).1
    rw [Category.assoc, Category.assoc, locallyFiniteMapRestrict, Subcomplex.lift_ι]
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
    apply Subtype.ext; ext ⟨⟨x, hx⟩, w⟩
    have hx' : x = ULift.up true := hx
    subst hx'
    rfl

/-- **Explicit horn-lifting obstruction for HTT Lemma 7.1.5.7 (nonempty closed subspace).**
The restriction map `Map⁰_{Top/Y}(X, |F|_Y) ⟶ Map⁰_{Top/Y}(X₀, |F|_Y)` from the discrete
two-point space `X = Y = {false, true}` to the nonempty closed subspace `X₀ = {true}` fails the
right lifting property against `Λ[2, 1].ι`. -/
theorem not_hasLiftingProperty_twoPointClosedInclusion :
    ¬ HasLiftingProperty Λ[2, 1].ι
      (locallyFiniteMapRestrict twoPointSupportData.{u} twoPointClosedInclusion.{u}) := by
  intro hLift
  obtain ⟨fill, hfill, _⟩ := hLift.sq_hasLift twoPointCommSq.{u}
  let M0 := locallyFiniteMapSubcomplex twoPointSupportData.{u} twoPointOver.{u}
  let τ : SliceMappingSimplex twoPointOver.{u} twoPointSupportData.{u}.obj ⦋2⦌ :=
    (M0.ι.app (op ⦋2⦌)) (SSet.yonedaEquiv fill)
  refine no_supported_filler_at_point (ULift.up false) τ (SSet.yonedaEquiv fill).2 fun e w ↦ ?_
  have hApp : (M0.ι.app (op ⦋1⦌)) ((Λ[2, 1].ι ≫ fill).app (op ⦋1⦌) e) =
      (M0.ι.app (op ⦋1⦌)) (twoPointHorn.{u}.app (op ⦋1⦌) e) := by rw [hfill]
  have hVal := congrArg (fun s : SliceMappingSimplex twoPointOver.{u}
      twoPointSupportData.{u}.obj ⦋1⦌ ↦ s.1 (ULift.up false, w)) hApp
  have hLhs : ((M0.ι.app (op ⦋1⦌)) ((Λ[2, 1].ι ≫ fill).app (op ⦋1⦌) e)).1
      (ULift.up false, w) =
      τ.1 (ULift.up false, w.map (stdSimplex.objEquiv e.1).toOrderHom) := by
    have hNat := (fill ≫ M0.ι).naturality_apply (stdSimplex.objEquiv e.1).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
    have hArg : (Δ[2] : SSet.{u}).map (stdSimplex.objEquiv e.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = e.1 := by
      apply stdSimplex.objEquiv.injective
      change stdSimplex.objEquiv e.1 ≫ 𝟙 ⦋2⦌ = stdSimplex.objEquiv e.1
      exact Category.comp_id _
    rw [hArg] at hNat
    exact congrArg (fun s : SliceMappingSimplex twoPointOver.{u}
      twoPointSupportData.{u}.obj ⦋1⦌ ↦ s.1 (ULift.up false, w)) hNat
  exact hLhs.symm.trans hVal

/-- **Formal disproof of HTT Lemma 7.1.5.7 for a nonempty closed subspace (`OrderedSupportData`).**
There exist a paracompact Hausdorff space `Y`, a paracompact Hausdorff space `X = p.left` over `Y`,
a **nonempty closed** subspace `X₀ ⊆ X`, a linearly ordered set `V`, and support data
`D : OrderedSupportData (paracompactOpens Y) V` such that the restriction map
`Map⁰_{Top/Y}(X, |F|_Y) ⟶ Map⁰_{Top/Y}(X₀, |F|_Y)` is not a Kan fibration. -/
theorem not_fibration_locallyFiniteMapRestrict_nonempty_closed :
    ∃ (Y : TopCat.{u}) (_ : T2Space Y) (_ : ParacompactSpace Y)
      (p : Over Y) (_ : T2Space p.left) (_ : ParacompactSpace p.left)
      (X₀ : Set p.left) (_ : IsClosed X₀) (_ : X₀.Nonempty)
      (V : Type u) (_ : LinearOrder V)
      (D : OrderedSupportData (paracompactOpens Y) V),
      let p₀ : Over Y :=
        Over.mk (TopCat.ofHom ⟨fun x : X₀ ↦ p.hom x.1, p.hom.hom.continuous.comp continuous_subtype_val⟩)
      let incl : p₀ ⟶ p := Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (by apply TopCat.ext; intro _; rfl)
      ¬ HomotopicalAlgebra.Fibration (locallyFiniteMapRestrict D incl) := by
  refine ⟨twoPointSpace.{u}, t2Space_uliftBool, paracompactSpace_uliftBool,
    twoPointOver.{u}, t2Space_uliftBool, paracompactSpace_uliftBool,
    twoPointClosedSubspace.{u}, isClosed_twoPointClosedSubspace, nonempty_twoPointClosedSubspace,
    ThreeVert.{u}, inferInstance, twoPointSupportData.{u}, ?_⟩
  dsimp only
  intro hFib
  exact not_hasLiftingProperty_twoPointClosedInclusion.{u}
    ((SSet.modelCategoryQuillen.fibration_iff _).1 hFib _
      (SSet.modelCategoryQuillen.horn_ι_mem_J 2 1))

/-- **Formal disproof of HTT Lemma 7.1.5.7 for a nonempty closed subspace
(`locallyFiniteSliceMappingSpace`).** Equivalent formulation directly on
`BaseChangeRealization.locallyFiniteSliceMappingSpace`. -/
theorem not_fibration_locallyFiniteSliceMappingSpace_nonempty_closed :
    ∃ (Y : TopCat.{u}) (_ : T2Space Y) (_ : ParacompactSpace Y)
      (p : Over Y) (_ : T2Space p.left) (_ : ParacompactSpace p.left)
      (X₀ : Set p.left) (_ : IsClosed X₀) (_ : X₀.Nonempty)
      (V : Type u) (_ : LinearOrder V)
      (U : Finset V → paracompactOpens Y)
      (hAnti : ∀ {V₀ V₁ : Finset V}, V₀ ⊆ V₁ → U V₁ ≤ U V₀),
      U ∅ = ⟨⊤, univ_mem_paracompactOpenBasis⟩ ∧
      ∃ (r : (locallyFiniteSliceMappingSpace U hAnti p : SSet.{u}) ⟶
          (locallyFiniteSliceMappingSpace U hAnti
            (Over.mk (TopCat.ofHom ⟨fun x : X₀ ↦ p.hom x.1,
              p.hom.hom.continuous.comp continuous_subtype_val⟩)) : SSet.{u})),
        r ≫ (locallyFiniteSliceMappingSpace U hAnti _).ι =
          (locallyFiniteSliceMappingSpace U hAnti p).ι ≫
            sliceMappingPrecomp _ (Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
              (by apply TopCat.ext; intro _; rfl)) ∧
        ¬ HomotopicalAlgebra.Fibration r := by
  refine ⟨twoPointSpace.{u}, t2Space_uliftBool, paracompactSpace_uliftBool,
    twoPointOver.{u}, t2Space_uliftBool, paracompactSpace_uliftBool,
    twoPointClosedSubspace.{u}, isClosed_twoPointClosedSubspace, nonempty_twoPointClosedSubspace,
    ThreeVert.{u}, inferInstance,
    twoPointSupportData.{u}.supportOpen,
    fun h ↦ twoPointSupportData.{u}.supportOpen_antitone h,
    by apply Subtype.ext; exact twoPointSupportData.{u}.supportOpen_empty, ?_⟩
  let e1 := Subcomplex.eqToIso
    (locallyFiniteSliceMappingSpace_orderedSupportData twoPointSupportData.{u} twoPointOver.{u})
  let e0 := Subcomplex.eqToIso
    (locallyFiniteSliceMappingSpace_orderedSupportData twoPointSupportData.{u}
      twoPointClosedOver.{u})
  let r := e1.hom ≫ locallyFiniteMapRestrict twoPointSupportData.{u} twoPointClosedInclusion.{u} ≫
    e0.inv
  refine ⟨r, ?_, ?_⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    rfl
  · intro hFib
    have hEq : locallyFiniteMapRestrict twoPointSupportData.{u} twoPointClosedInclusion.{u} =
        e1.inv ≫ r ≫ e0.hom := by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      rfl
    have hFib' : HomotopicalAlgebra.Fibration
        (locallyFiniteMapRestrict twoPointSupportData.{u} twoPointClosedInclusion.{u}) := by
      rw [hEq]
      apply (SSet.modelCategoryQuillen.fibration_iff _).2
      exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
        (MorphismProperty.of_isIso _ _)
        (SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
          ((SSet.modelCategoryQuillen.fibration_iff _).1 hFib)
          (MorphismProperty.of_isIso _ _))
    exact not_hasLiftingProperty_twoPointClosedInclusion.{u}
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hFib' _
        (SSet.modelCategoryQuillen.horn_ι_mem_J 2 1))

/-- **Positive contrast for the full mapping spaces.** For any clopen subspace `X₀ ⊆ X` (including
the exact two-point counterexample above), the restriction map on the *full* mapping spaces
`Map_{Top/Y}(X, E) ⟶ Map_{Top/Y}(X₀, E)` *is* a Kan fibration. -/
theorem fibration_sliceMappingPrecomp_of_isClopen {Z : TopCat.{u}} (p E : Over Z)
    {X₀ : Set p.left} (hClopen : IsClopen X₀) :
    let p₀ : Over Z :=
      Over.mk (TopCat.ofHom ⟨fun x : X₀ ↦ p.hom x.1, p.hom.hom.continuous.comp continuous_subtype_val⟩)
    let incl : p₀ ⟶ p :=
      Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (by apply TopCat.ext; intro _; rfl)
    HomotopicalAlgebra.Fibration (sliceMappingPrecomp E incl) := by
  intro p₀ incl
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B g hg
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  obtain ⟨n, ⟨i⟩⟩ := hg
  refine ⟨fun {f g} sq ↦ ?_⟩
  let p₁ : Over Z :=
    Over.mk (TopCat.ofHom ⟨fun x : (X₀ᶜ : Set p.left) ↦ p.hom x.1,
      p.hom.hom.continuous.comp continuous_subtype_val⟩)
  let incl₁ : p₁ ⟶ p :=
    Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (by apply TopCat.ext; intro _; rfl)
  have hKan₁ : (sliceMappingSpace p₁ E).KanComplex := sliceMappingSpace_kanComplex p₁ E
  have hFib₁ : HomotopicalAlgebra.Fibration (terminal.from (sliceMappingSpace p₁ E)) :=
    (isFibrant_iff (sliceMappingSpace p₁ E)).1 hKan₁
  have hLift₁ : HasLiftingProperty (Λ[n + 1, i].ι : (Λ[n + 1, i] : SSet.{u}) ⟶ Δ[n + 1])
      (terminal.from (sliceMappingSpace p₁ E)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 hFib₁ _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  have hSq₁ : CommSq (f ≫ sliceMappingPrecomp E incl₁) Λ[n + 1, i].ι
      (terminal.from (sliceMappingSpace p₁ E)) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨fill₁, hfill₁, _⟩ := hLift₁.sq_hasLift hSq₁
  let s₀ : SliceMappingSimplex p₀ E ⦋n + 1⦌ := SSet.yonedaEquiv g
  let s₁ : SliceMappingSimplex p₁ E ⦋n + 1⦌ := SSet.yonedaEquiv fill₁
  classical
  let glueFun : p.left × StdSimplex ℝ (Fin (n + 2)) → E.left := fun z ↦
    if hx : z.1 ∈ X₀ then s₀.1 (⟨z.1, hx⟩, z.2) else s₁.1 (⟨z.1, hx⟩, z.2)
  have hGlueCont : Continuous glueFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x, t⟩
    by_cases hx : x ∈ X₀
    · let S : Set (p.left × StdSimplex ℝ (Fin (n + 2))) := Prod.fst ⁻¹' X₀
      have hOpen : IsOpen S := hClopen.isOpen.preimage continuous_fst
      have hContOn : ContinuousOn glueFun S := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (s₀.1.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z ↦ z.2)).prodMk
            (continuous_snd.comp continuous_subtype_val))).congr fun z ↦ by
          change s₀.1 (⟨z.1.1, z.2⟩, z.1.2) = glueFun z.1
          have hz : z.1.1 ∈ X₀ := z.2
          simp [glueFun, hz]
      exact hContOn.continuousAt (hOpen.mem_nhds hx)
    · let S : Set (p.left × StdSimplex ℝ (Fin (n + 2))) := Prod.fst ⁻¹' X₀ᶜ
      have hOpen : IsOpen S := hClopen.isClosed.isOpen_compl.preimage continuous_fst
      have hContOn : ContinuousOn glueFun S := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (s₁.1.continuous.comp
          (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z ↦ z.2)).prodMk
            (continuous_snd.comp continuous_subtype_val))).congr fun z ↦ by
          change s₁.1 (⟨z.1.1, z.2⟩, z.1.2) = glueFun z.1
          have hnot : z.1.1 ∉ X₀ := z.2
          simp [glueFun, hnot]
      exact hContOn.continuousAt (hOpen.mem_nhds hx)
  let s : (sliceMappingSpace p E) _⦋n + 1⦌ := ⟨⟨glueFun, hGlueCont⟩, fun z ↦ by
    change E.hom (glueFun z) = p.hom z.1
    dsimp only [glueFun]
    split_ifs with hx
    · exact s₀.2 (⟨z.1, hx⟩, z.2)
    · exact s₁.2 (⟨z.1, hx⟩, z.2)⟩
  refine ⟨⟨SSet.yonedaEquiv.symm s, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro α
    apply Subtype.ext; ext ⟨x, t⟩
    have hLhs : ((Λ[n + 1, i].ι ≫ SSet.yonedaEquiv.symm s).app d α).1 (x, t) =
        s.1 (x, t.map (stdSimplex.objEquiv α.1).toOrderHom) := by
      have hNat := (SSet.yonedaEquiv.symm s).naturality_apply (stdSimplex.objEquiv α.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
      have hArg : (Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv α.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = α.1 := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv α.1 ≫ 𝟙 ⦋n + 1⦌ = stdSimplex.objEquiv α.1
        exact Category.comp_id _
      rw [hArg] at hNat
      have hId : (SSet.yonedaEquiv.symm s).app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
          s := Equiv.apply_symm_apply SSet.yonedaEquiv s
      rw [hId] at hNat
      exact congrArg (fun u : SliceMappingSimplex p E d.unop ↦ u.1 (x, t)) hNat
    rw [hLhs]
    change glueFun (x, t.map (stdSimplex.objEquiv α.1).toOrderHom) = (f.app d α).1 (x, t)
    dsimp only [glueFun]
    split_ifs with hx
    · have hNat0 := g.naturality_apply (stdSimplex.objEquiv α.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
      have hArg : (Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv α.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = α.1 := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv α.1 ≫ 𝟙 ⦋n + 1⦌ = stdSimplex.objEquiv α.1
        exact Category.comp_id _
      rw [hArg] at hNat0
      have hVal0 := congrArg (fun u : SliceMappingSimplex p₀ E d.unop ↦ u.1 (⟨x, hx⟩, t)) hNat0
      have hSqVal := congrArg (fun u : SliceMappingSimplex p₀ E d.unop ↦ u.1 (⟨x, hx⟩, t))
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d) α)
      exact hVal0.symm.trans hSqVal.symm
    · have hNat1 := fill₁.naturality_apply (stdSimplex.objEquiv α.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
      have hArg : (Δ[n + 1] : SSet.{u}).map (stdSimplex.objEquiv α.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) = α.1 := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv α.1 ≫ 𝟙 ⦋n + 1⦌ = stdSimplex.objEquiv α.1
        exact Category.comp_id _
      rw [hArg] at hNat1
      have hVal1 := congrArg (fun u : SliceMappingSimplex p₁ E d.unop ↦ u.1 (⟨x, hx⟩, t)) hNat1
      have hFillVal := congrArg (fun u : SliceMappingSimplex p₁ E d.unop ↦ u.1 (⟨x, hx⟩, t))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfill₁ d) α)
      exact hVal1.symm.trans hFillVal
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply Subtype.ext; ext ⟨⟨x, hx⟩, t⟩
    change glueFun (x, t) = s₀.1 (⟨x, hx⟩, t)
    simp [glueFun, hx]

end Counterexample7157

/-! ### Section 3: Notation correction for HTT Proposition 7.1.5.8 (`K` vs `K⁰`) -/

section TowerNotation7158

variable {X : TopCat.{u}}

/-- The `n`-th stage `A n` as an object of `Over X`. -/
@[expose] def stageOver (A : ℕ → Set X) (n : ℕ) : Over X :=
  Over.mk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (A n) ⟶ X)

/-- The inclusion `A m ↪ A n` in `Over X` for `m ≤ n`. -/
@[expose] def stageOverMap (A : ℕ → Set X) (hA : Monotone A) {m n : ℕ} (h : m ≤ n) :
    stageOver A m ⟶ stageOver A n :=
  Over.homMk (TopCat.ofHom ⟨Set.inclusion (hA h), continuous_inclusion _⟩) (by
    apply TopCat.ext; intro _; rfl)

/-- The inclusion `A n ↪ X` in `Over X`. -/
@[expose] def stageOverIncl (A : ℕ → Set X) (n : ℕ) :
    stageOver A n ⟶ Over.mk (𝟙 X) :=
  Over.homMk (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) (by
    apply TopCat.ext; intro _; rfl)

/-- The inverse tower `n ↦ Map_{Top/X}(A n, E)` of full slice mapping spaces in `SSet.{u}`. -/
@[expose] def sliceMappingSpaceTower (A : ℕ → Set X) (hA : Monotone A) (E : Over X) :
    ℕᵒᵖ ⥤ SSet.{u} where
  obj n := sliceMappingSpace (stageOver A n.unop) E
  map f := sliceMappingPrecomp E (stageOverMap A hA (leOfHom f.unop))
  map_id _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext; ext z; rfl
  map_comp _ _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext; ext z; rfl

/-- The canonical restriction cone `Map_{Top/X}(X, E) ⟶ Map_{Top/X}(A n, E)`. -/
@[expose] def sliceMappingSpaceTowerCone (A : ℕ → Set X) (hA : Monotone A) (E : Over X) :
    Cone (sliceMappingSpaceTower A hA E) where
  pt := sliceMappingSpace (Over.mk (𝟙 X)) E
  π :=
    { app n := sliceMappingPrecomp E (stageOverIncl A n.unop)
      naturality _ _ _ := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
        apply Subtype.ext; ext z; rfl }

/-- **HTT Proposition 7.1.5.8 (corrected `K ≅ lim K(n)` step via Remark 7.1.5.9).**
For any sequential direct limit `A` of subspaces of `X` (hypotheses (1) and (2) of HTT Proposition
7.1.5.8) and any `E : Over X`, the full slice mapping space `K = Map_{Top/X}(X, E)` is the strict
inverse limit in `SSet.{u}` of the tower `K(n) = Map_{Top/X}(A n, E)`. -/
def isLimit_sliceMappingSpaceTowerCone {A : ℕ → Set X} (hA : IsSequentialDirectLimit A)
    (E : Over X) :
    IsLimit (sliceMappingSpaceTowerCone A hA.mono E) where
  lift s :=
    { app d := ↾fun y ↦
        let hCover (x : X) : ∃ n, x ∈ A n :=
          Set.mem_iUnion.1 (hA.iUnion_eq.symm ▸ Set.mem_univ x)
        let stage (x : X) := (hCover x).choose
        let fFun : X × StdSimplex ℝ (Fin (d.unop.len + 1)) → E.left := fun z ↦
          ((s.π.app (op (stage z.1))).app d y).1 (⟨z.1, (hCover z.1).choose_spec⟩, z.2)
        have hAgree (n : ℕ) (x : A n) (t : StdSimplex ℝ (Fin (d.unop.len + 1))) :
            fFun (x.1, t) = ((s.π.app (op n)).app d y).1 (x, t) := by
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (s.w (homOfLE (le_max_left (stage x.1) n)).op) d) y
          have h2 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (s.w (homOfLE (le_max_right (stage x.1) n)).op) d) y
          have hv1 := congrArg
            (fun u : SliceMappingSimplex (stageOver A (stage x.1)) E d.unop ↦
              u.1 (⟨x.1, (hCover x.1).choose_spec⟩, t)) h1
          have hv2 := congrArg
            (fun u : SliceMappingSimplex (stageOver A n) E d.unop ↦ u.1 (x, t)) h2
          exact hv1.symm.trans hv2
        have hfCont : Continuous fFun := by
          rw [(hA.prod_stdSimplex d.unop.len).continuous_iff]
          intro n
          let e : (A n ×ˢ (Set.univ : Set (StdSimplex ℝ (Fin (d.unop.len + 1))))) →
              A n × StdSimplex ℝ (Fin (d.unop.len + 1)) :=
            fun z ↦ (⟨z.1.1, z.2.1⟩, z.1.2)
          have heCont : Continuous e :=
            ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z ↦ z.2.1)).prodMk
              (continuous_snd.comp continuous_subtype_val)
          exact (((s.π.app (op n)).app d y).1.continuous.comp heCont).congr fun z ↦
            (hAgree n ⟨z.1.1, z.2.1⟩ z.1.2).symm
        ⟨⟨fFun, hfCont⟩, fun z ↦ ((s.π.app (op (stage z.1))).app d y).2 _⟩
      naturality {d e} k := by
        apply ConcreteCategory.hom_ext; intro y
        apply Subtype.ext; ext ⟨x, t⟩
        have hCover : ∃ n, x ∈ A n := Set.mem_iUnion.1 (hA.iUnion_eq.symm ▸ Set.mem_univ x)
        let n := hCover.choose
        have hNat := ConcreteCategory.congr_hom ((s.π.app (op n)).naturality k) y
        exact congrArg (fun u : SliceMappingSimplex (stageOver A n) E e.unop ↦
          u.1 (⟨x, hCover.choose_spec⟩, t)) hNat }
  fac s j := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
    apply Subtype.ext; ext ⟨x, t⟩
    let hCover (z : X) : ∃ n, z ∈ A n := Set.mem_iUnion.1 (hA.iUnion_eq.symm ▸ Set.mem_univ z)
    let stage (z : X) := (hCover z).choose
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (s.w (homOfLE (le_max_left (stage x.1) j.unop)).op) d) y
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (s.w (homOfLE (le_max_right (stage x.1) j.unop)).op) d) y
    have hv1 := congrArg
      (fun u : SliceMappingSimplex (stageOver A (stage x.1)) E d.unop ↦
        u.1 (⟨x.1, (hCover x.1).choose_spec⟩, t)) h1
    have hv2 := congrArg
      (fun u : SliceMappingSimplex (stageOver A j.unop) E d.unop ↦ u.1 (x, t)) h2
    exact hv1.symm.trans hv2
  uniq s m hm := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro y
    apply Subtype.ext; ext ⟨x, t⟩
    have hCover : ∃ n, x ∈ A n := Set.mem_iUnion.1 (hA.iUnion_eq.symm ▸ Set.mem_univ x)
    let n := hCover.choose
    exact congrArg (fun u : SliceMappingSimplex (stageOver A n) E d.unop ↦
      u.1 (⟨x, hCover.choose_spec⟩, t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hm (op n)) d) y)

/-- The canonical strict simplicial isomorphism
`Map_{Top/X}(X, E) ≅ lim_n Map_{Top/X}(A n, E)` for any sequential direct limit `A`. -/
@[expose] def sliceMappingSpaceTowerLimitIso {A : ℕ → Set X} (hA : IsSequentialDirectLimit A)
    (E : Over X) :
    sliceMappingSpace (Over.mk (𝟙 X)) E ≅ limit (sliceMappingSpaceTower A hA.mono E) :=
  (isLimit_sliceMappingSpaceTowerCone hA E).conePointUniqueUpToIso (limit.isLimit _)

/-- The canonical cone from `Map⁰_{Top/X}(X, |F|_X)` to the full-mapping-space tower
`n ↦ Map_{Top/X}(A n, |F|_X)`. -/
@[expose] def locallyFiniteMapTowerCone {B : Set (Opens X)} {V : Type u} [LinearOrder V]
    (D : OrderedSupportData B V) (A : ℕ → Set X) (hA : Monotone A) :
    Cone (sliceMappingSpaceTower A hA D.obj) :=
  (sliceMappingSpaceTowerCone A hA D.obj).extend (locallyFiniteMapSubcomplex D (Over.mk (𝟙 X))).ι

/-- **Constant-tower refutation of the literal printed `K = Map⁰` notation in HTT Proposition
7.1.5.8 (Hub `#3583`).** Even for the constant closed tower `X_n = X` on the one-point paracompact
Hausdorff space `X = *`, the inclusion `Map⁰_{Top/X}(X, |F|_X) ↪ Map_{Top/X}(X, |F|_X)` is
strictly proper (not an isomorphism of simplicial sets), and therefore the canonical cone from
`Map⁰_{Top/X}(X, |F|_X)` to the tower `K(n) = Map_{Top/X}(X_n, |F|_X)` is not a limit cone. -/
theorem not_isIso_locallyFiniteMapSubcomplex_ι_constantTower :
    ∃ (X : TopCat.{u}) (_ : T2Space X) (_ : ParacompactSpace X)
      (A : ℕ → Set X) (hA : IsSequentialDirectLimit A) (_ : ∀ n, IsClosed (A n))
      (V : Type u) (_ : LinearOrder V)
      (D : OrderedSupportData (paracompactOpens X) V),
      (∀ n, A n = Set.univ) ∧
      ¬ IsIso (locallyFiniteMapSubcomplex D (Over.mk (𝟙 X))).ι ∧
      ¬ IsIso ((locallyFiniteMapSubcomplex D (Over.mk (𝟙 X))).ι ≫
        (sliceMappingSpaceTowerLimitIso hA D.obj).hom) := by
  let Y : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let A : ℕ → Set Y := fun _ ↦ Set.univ
  have hA : IsSequentialDirectLimit A :=
    { mono := fun _ _ _ ↦ subset_rfl
      iUnion_eq := by ext x; simp [A]
      isOpen_iff := fun U ↦ ⟨fun h _ ↦ h.preimage continuous_subtype_val, fun h ↦ by
        have h0 := h 0
        rw [isOpen_induced_iff] at h0
        obtain ⟨W, hW, hWU⟩ := h0
        have hEq : U = W := by
          ext x
          have hx := Set.ext_iff.1 hWU ⟨x, trivial⟩
          exact hx.symm
        exact hEq ▸ hW⟩ }
  let D := threeVertSupportData Y
  have hNotKanY : ¬ (locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y)) : SSet.{u}).KanComplex := by
    intro hKan
    let M0Y := locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y))
    let hornY : (Λ[2, 1] : SSet.{u}) ⟶ (M0Y : SSet.{u}) :=
      { app d := ↾fun α ↦
          ⟨⟨⟨fun z ↦ RelativeRealization.ι D.presheaf (topOpen Y) d.unop (hornCellSimplex Y α)
                (⟨PUnit.unit, trivial⟩, z.2),
              (RelativeRealization.ι D.presheaf (topOpen Y) d.unop (hornCellSimplex Y α)).continuous.comp
                (continuous_const.prodMk continuous_snd)⟩,
            fun _ ↦ rfl⟩, by
            have : Finite ThreeVert.{u} := Finite.of_equiv (Fin 3) Equiv.ulift.symm
            rcases horn21_miss α.1 α.2 with hNo0 | hNo2
            · refine ⟨fun v ↦ if v = tv0.{u} then ∅ else Set.univ,
                fun v ↦ by dsimp only; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
                locallyFinite_of_finite _, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
              · dsimp only
                split_ifs with hv0
                · subst hv0
                  refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
                  apply hz
                  change (D.weights (RelativeRealization.ι D.presheaf (topOpen Y) d.unop
                    (hornCellSimplex Y α) (⟨PUnit.unit, trivial⟩, z.2))).weights tv0.{u} = 0
                  rw [OrderedSupportData.weights_ι]
                  exact weights_map_zero_of_ne z.2 _ tv0.{u} fun j h ↦
                    hNo0 j (congrArg ULift.down h)
                · exact Set.subset_univ _
              · dsimp only [D, threeVertSupportData]
                split_ifs with h02
                · have hMem0 := Set.mem_iInter₂.1 hz tv0.{u} h02.1
                  simp at hMem0
                · trivial
            · refine ⟨fun v ↦ if v = tv2.{u} then ∅ else Set.univ,
                fun v ↦ by dsimp only; split_ifs <;> [exact isOpen_empty; exact isOpen_univ],
                locallyFinite_of_finite _, fun v ↦ ?_, fun V₀ z hz ↦ ?_⟩
              · dsimp only
                split_ifs with hv2
                · subst hv2
                  refine closure_minimal (fun z hz ↦ ?_) isClosed_empty
                  apply hz
                  change (D.weights (RelativeRealization.ι D.presheaf (topOpen Y) d.unop
                    (hornCellSimplex Y α) (⟨PUnit.unit, trivial⟩, z.2))).weights tv2.{u} = 0
                  rw [OrderedSupportData.weights_ι]
                  exact weights_map_zero_of_ne z.2 _ tv2.{u} fun j h ↦
                    hNo2 j (congrArg ULift.down h)
                · exact Set.subset_univ _
              · dsimp only [D, threeVertSupportData]
                split_ifs with h02
                · have hMem2 := Set.mem_iInter₂.1 hz tv2.{u} h02.2
                  simp at hMem2
                · trivial⟩
        naturality {d e} k := by
          apply ConcreteCategory.hom_ext; intro α
          apply Subtype.ext; apply Subtype.ext; ext ⟨_, w⟩
          have hSimp : (D.presheaf.obj (op (topOpen Y))).map k (hornCellSimplex Y α) =
              hornCellSimplex Y ((Λ[2, 1] : SSet.{u}).map k α) := by
            apply Subtype.ext; apply (orderedSimplexEquiv e.unop).injective; ext j; rfl
          change RelativeRealization.ι _ (topOpen Y) e.unop
              (hornCellSimplex Y ((Λ[2, 1] : SSet.{u}).map k α)) (⟨PUnit.unit, trivial⟩, w) =
            RelativeRealization.ι _ (topOpen Y) d.unop (hornCellSimplex Y α)
              (⟨PUnit.unit, trivial⟩, w.map k.unop.toOrderHom)
          exact (congrArg (fun a ↦ RelativeRealization.ι _ (topOpen Y) e.unop a
            (⟨PUnit.unit, trivial⟩, w)) hSimp.symm).trans
            (RelativeRealization.ι_simplex _ (topOpen Y) k.unop (hornCellSimplex Y α)
              ⟨PUnit.unit, trivial⟩ w) }
    have hFib : HomotopicalAlgebra.Fibration (terminal.from (M0Y : SSet.{u})) :=
      (isFibrant_iff (M0Y : SSet.{u})).1 hKan
    have hLift := (SSet.modelCategoryQuillen.fibration_iff _).1 hFib _
      (SSet.modelCategoryQuillen.horn_ι_mem_J 2 1)
    obtain ⟨fill, hfill, _⟩ := hLift.sq_hasLift
      (⟨terminalIsTerminal.hom_ext _ _⟩ : CommSq hornY Λ[2, 1].ι (terminal.from _) (terminal.from _))
    let τ : SliceMappingSimplex (Over.mk (𝟙 Y)) D.obj ⦋2⦌ :=
      (M0Y.ι.app (op ⦋2⦌)) (SSet.yonedaEquiv fill)
    refine no_supported_filler_at_point PUnit.unit τ (SSet.yonedaEquiv fill).2 fun e w ↦ ?_
    have hApp : (M0Y.ι.app (op ⦋1⦌)) ((Λ[2, 1].ι ≫ fill).app (op ⦋1⦌) e) =
        (M0Y.ι.app (op ⦋1⦌)) (hornY.app (op ⦋1⦌) e) := by rw [hfill]
    have hVal := congrArg (fun s : SliceMappingSimplex (Over.mk (𝟙 Y)) D.obj ⦋1⦌ ↦
      s.1 (PUnit.unit, w)) hApp
    have hLhs : ((M0Y.ι.app (op ⦋1⦌)) ((Λ[2, 1].ι ≫ fill).app (op ⦋1⦌) e)).1 (PUnit.unit, w) =
        τ.1 (PUnit.unit, w.map (stdSimplex.objEquiv e.1).toOrderHom) := by
      have hNat := (fill ≫ M0Y.ι).naturality_apply (stdSimplex.objEquiv e.1).op
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
      have hArg : (Δ[2] : SSet.{u}).map (stdSimplex.objEquiv e.1).op
          (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = e.1 := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv e.1 ≫ 𝟙 ⦋2⦌ = stdSimplex.objEquiv e.1
        exact Category.comp_id _
      rw [hArg] at hNat
      exact congrArg (fun s : SliceMappingSimplex (Over.mk (𝟙 Y)) D.obj ⦋1⦌ ↦
        s.1 (PUnit.unit, w)) hNat
    exact hLhs.symm.trans hVal
  have hNotIso : ¬ IsIso (locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y))).ι := by
    intro hIso
    have hKanMap : (sliceMappingSpace (Over.mk (𝟙 Y)) D.obj).KanComplex :=
      sliceMappingSpace_kanComplex _ _
    have hFibMap : HomotopicalAlgebra.Fibration
        (terminal.from (sliceMappingSpace (Over.mk (𝟙 Y)) D.obj)) :=
      (isFibrant_iff _).1 hKanMap
    have hComp : (locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y))).ι ≫
        terminal.from (sliceMappingSpace (Over.mk (𝟙 Y)) D.obj) =
        terminal.from (locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y)) : SSet.{u}) :=
      terminalIsTerminal.hom_ext _ _
    have : HomotopicalAlgebra.Fibration (locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y))).ι :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isIso _ _)
    have hFib0 : HomotopicalAlgebra.Fibration
        (terminal.from (locallyFiniteMapSubcomplex D (Over.mk (𝟙 Y)) : SSet.{u})) := by
      rw [← hComp]; infer_instance
    exact hNotKanY ((isFibrant_iff _).2 hFib0)
  refine ⟨Y, inferInstance, inferInstance, A, hA, fun _ ↦ isClosed_univ,
    ThreeVert.{u}, inferInstance, D, fun _ ↦ rfl, hNotIso, ?_⟩
  intro hIsoComp
  exact hNotIso (IsIso.of_isIso_comp_right _ (sliceMappingSpaceTowerLimitIso hA D.obj).hom)

/-- Even on the constant tower `X_n = X` over a point, `locallyFiniteMapTowerCone` is not a
limit cone of `sliceMappingSpaceTower`. -/
theorem not_isLimit_locallyFiniteMapSubcomplex_constantTower :
    ∃ (X : TopCat.{u}) (_ : T2Space X) (_ : ParacompactSpace X)
      (A : ℕ → Set X) (hA : IsSequentialDirectLimit A) (_ : ∀ n, IsClosed (A n))
      (V : Type u) (_ : LinearOrder V)
      (D : OrderedSupportData (paracompactOpens X) V),
      (∀ n, A n = Set.univ) ∧
      IsEmpty (IsLimit (locallyFiniteMapTowerCone D A hA.mono)) := by
  obtain ⟨X, hT2, hPara, A, hA, hClosed, V, hLO, D, hConst, hNotIso, _⟩ :=
    not_isIso_locallyFiniteMapSubcomplex_ι_constantTower.{u}
  refine ⟨X, hT2, hPara, A, hA, hClosed, V, hLO, D, hConst, ⟨fun hLim ↦ ?_⟩⟩
  let hIso := hLim.conePointUniqueUpToIso (isLimit_sliceMappingSpaceTowerCone hA D.obj)
  have hHom : hIso.hom = (locallyFiniteMapSubcomplex D (Over.mk (𝟙 X))).ι := by
    apply (isLimit_sliceMappingSpaceTowerCone hA D.obj).hom_ext
    intro j
    change hIso.hom ≫ (sliceMappingSpaceTowerCone A hA.mono D.obj).π.app j =
      (locallyFiniteMapTowerCone D A hA.mono).π.app j
    exact hLim.conePointUniqueUpToIso_hom_comp (isLimit_sliceMappingSpaceTowerCone hA D.obj) j
  exact hNotIso (hHom ▸ inferInstanceAs (IsIso hIso.hom))

end TowerNotation7158

end

end HigherToposTheory.LocallyFiniteSupportRestrictionFailure
