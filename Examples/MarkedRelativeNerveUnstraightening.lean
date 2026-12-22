module

import HigherToposTheory.Chapter3.MarkedRelativeNerveUnstraightening
import HigherToposTheory.Chapter3.RelativeNerveJoinedEdge

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open scoped Simplicial

/-!
# Moving non-Kan example for HTT Corollary 3.2.5.20

Consider the non-constant diagram `F : Fin 2 ⥤ MarkedSSet.{0}` sending
`0 ↦ (Δ[0])^♭` and `1 ↦ (Δ[1])^♭` via the vertex inclusion `δ 1 : Δ[0] ⟶ Δ[1]`.
Because `Δ[1]` is a quasicategory whose nondegenerate edge `0 → 1` is not an
equivalence (so `Δ[1]` is not a Kan complex), `F` is a genuinely non-Kan
projectively fibrant diagram.

We exhibit both a marked (coCartesian) moving edge and an unmarked
(non-coCartesian) moving edge in `markedRelativeNerve F`, verify their marking
status under the comparison into `Un^+_φ(F^{op})`, and apply HTT Corollary 3.2.5.20
to obtain both the marked Cartesian equivalence over `N(Fin 2)^{op}` and the
underlying categorical equivalence of total spaces.
-/

namespace MarkedRelativeNerveUnstraighteningExamples

noncomputable section

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]

private def diagram : Fin 2 ⥤ MarkedSSet.{0} :=
  ComposableArrows.mk₁ (MarkedSSet.flat.map (stdSimplex.δ (1 : Fin 2) : P ⟶ I))

private theorem diagram_obj_quasicategory (i : Fin 2) : (diagram.obj i).obj.Quasicategory := by
  fin_cases i
  · exact inferInstanceAs (Δ[0] : SSet.{0}).Quasicategory
  · exact inferInstanceAs (Δ[1] : SSet.{0}).Quasicategory

private theorem not_invStruct_id_edge :
    ¬ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (𝟙 I))).InvStruct := by
  rintro ⟨inv⟩
  let f : Fin 2 →o Fin 2 := (stdSimplex.objEquiv inv.inv.edge).toOrderHom
  have h0 : f 0 = 1 := congrArg (fun x : I _⦋0⦌ ↦ x 0) inv.inv.src_eq
  have h1 : f 1 = 0 := congrArg (fun x : I _⦋0⦌ ↦ x 0) inv.inv.tgt_eq
  have hmono : f 0 ≤ f 1 := f.monotone (by decide)
  rw [h0, h1] at hmono
  exact absurd hmono (by decide)

private theorem invStruct_of_const {X : SSet.{0}} (x : X _⦋0⦌) :
    Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{0}) ⟶ X))).InvStruct :=
  ⟨(SSet.Edge.InvStruct.invStructId x).ofEq (by
    rw [SSet.Edge.id_edge, SSet.Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const])⟩

private theorem diagram_marked_iff_invStruct (i : Fin 2) (e : (Δ[1] : SSet.{0}) ⟶ (diagram.obj i).obj) :
    e ∈ (diagram.obj i).marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  fin_cases i
  · have hconst : e = SSet.const (SSet.yonedaEquiv (𝟙 P)) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    subst hconst
    exact ⟨fun _ ↦ invStruct_of_const _, fun _ ↦ ⟨_, rfl⟩⟩
  · constructor
    · rintro ⟨x, rfl⟩
      exact invStruct_of_const x
    · intro hinv
      let f : Fin 2 →o Fin 2 := (stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom
      have hfmono : f 0 ≤ f 1 := f.monotone (by decide)
      cases h0 : f 0 using Fin.cases with
      | zero =>
        cases h1 : f 1 using Fin.cases with
        | zero =>
          refine ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : P ⟶ I), ?_⟩
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext
          intro j
          fin_cases j
          · exact h0.symm
          · exact h1.symm
        | succ k =>
          have hk : k = 0 := Fin.eq_zero k
          subst hk
          have hid : e = 𝟙 I := by
            apply SSet.yonedaEquiv.injective
            apply stdSimplex.ext
            intro j
            fin_cases j
            · exact h0
            · exact h1
          subst hid
          exact (not_invStruct_id_edge hinv).elim
      | succ k =>
        have hk : k = 0 := Fin.eq_zero k
        subst hk
        cases h1 : f 1 using Fin.cases with
        | zero =>
          rw [h0, h1] at hfmono
          exact absurd hfmono (by decide)
        | succ m =>
          have hm : m = 0 := Fin.eq_zero m
          subst hm
          refine ⟨SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : P ⟶ I), ?_⟩
          apply SSet.yonedaEquiv.injective
          apply stdSimplex.ext
          intro j
          fin_cases j
          · exact h0.symm
          · exact h1.symm

-- The nondegenerate edge of `Δ[1]` is not an equivalence, so `diagram.obj 1` is non-Kan.
example : (𝟙 I) ∉ (diagram.obj 1).marked := by
  intro h
  exact not_invStruct_id_edge ((diagram_marked_iff_invStruct 1 (𝟙 I)).1 h)

-- Moving unmarked edge over `0 → 1` in `Fin 2`, with terminal value `𝟙 Δ[1]`.
private def unmarkedEdgeValue (j : Fin 2) : (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j) (𝟙 P)
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact 𝟙 I) j

set_option backward.isDefEq.respectTransparency false in
private def movingUnmarkedSimplex : Simplex (diagram ⋙ MarkedSSet.forget) 1 where
  base := 𝟭 (Fin 2)
  value := unmarkedEdgeValue
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hmap : SSet.stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) := stdSimplex.map_id _
      have hF : (diagram ⋙ MarkedSSet.forget).map (𝟙 i) = 𝟙 _ :=
        (diagram ⋙ MarkedSSet.forget).map_id i
      rw [hin, hmap, Category.id_comp, hId, hF]
      exact (Category.comp_id (unmarkedEdgeValue i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := j.isLt
        omega
      subst i
      subst j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫ 𝟙 I = 𝟙 P ≫ stdSimplex.δ 1
      rw [Category.comp_id, Category.id_comp]
      congr 1
      decide

-- Moving marked edge over `0 → 1` in `Fin 2`, constant at vertex `0` of `Δ[1]`.
private def markedEdgeValue (j : Fin 2) : (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j :=
  Fin.cases (motive := fun j ↦ (Δ[j.val] : SSet.{0}) ⟶ (diagram ⋙ MarkedSSet.forget).obj j) (𝟙 P)
    (fun k ↦ by
      have hk : k = 0 := Fin.eq_zero k
      subst k
      exact stdSimplex.isTerminalObj₀.from I ≫ stdSimplex.δ (1 : Fin 2)) j

set_option backward.isDefEq.respectTransparency false in
private def movingMarkedSimplex : Simplex (diagram ⋙ MarkedSSet.forget) 1 where
  base := 𝟭 (Fin 2)
  value := markedEdgeValue
  compatible {i j} h := by
    by_cases hij : i = j
    · subst j
      have hin : prefixInclusion (show i.val ≤ i.val from h) = 𝟙 ⦋i.val⦌ := by
        apply SimplexCategory.Hom.ext _ _
        apply OrderHom.ext
        funext k
        rfl
      have hId : (𝟭 (Fin 2)).map (homOfLE h) = 𝟙 i := Subsingleton.elim _ _
      have hmap : SSet.stdSimplex.map (𝟙 ⦋i.val⦌) = 𝟙 (Δ[i.val] : SSet.{0}) := stdSimplex.map_id _
      have hF : (diagram ⋙ MarkedSSet.forget).map (𝟙 i) = 𝟙 _ :=
        (diagram ⋙ MarkedSSet.forget).map_id i
      rw [hin, hmap, Category.id_comp, hId, hF]
      exact (Category.comp_id (markedEdgeValue i)).symm
    · have hlt := lt_of_le_of_ne h hij
      have hi : i = 0 := by
        apply Fin.ext
        change i.val = 0
        change i.val < j.val at hlt
        have := j.isLt
        omega
      have hj : j = 1 := by
        apply Fin.ext
        change j.val = 1
        change i.val < j.val at hlt
        have := j.isLt
        omega
      subst i
      subst j
      change stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫
          (stdSimplex.isTerminalObj₀.from I ≫ stdSimplex.δ (1 : Fin 2)) =
        𝟙 P ≫ stdSimplex.δ (1 : Fin 2)
      rw [← Category.assoc, Category.id_comp]
      have h0 : stdSimplex.map (prefixInclusion (show 0 ≤ 1 by decide)) ≫
          stdSimplex.isTerminalObj₀.from I = 𝟙 P := stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [h0, Category.id_comp]

-- Both edges move across the base arrow `0 → 1`.
example : movingMarkedSimplex.base.obj 0 ≠ movingMarkedSimplex.base.obj 1 := by decide
example : movingUnmarkedSimplex.base.obj 0 ≠ movingUnmarkedSimplex.base.obj 1 := by decide

set_option backward.isDefEq.respectTransparency false in
private theorem unop_relEdge (x : Simplex (diagram ⋙ MarkedSSet.forget) 1) :
    MarkedSSet.unopEdge (relativeOppositeEdge x) =
      (SSet.yonedaEquiv (X := relativeNerve (diagram ⋙ MarkedSSet.forget)) (n := ⦋1⦌)).symm x := by
  apply SSet.yonedaEquiv.injective
  rw [MarkedSSet.yonedaEquiv_unopEdge, relativeOppositeEdge, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
-- The moving marked edge maps to a marked (Cartesian) edge in `Un^+_φ(diagram^{op})`.
example :
    relativeOppositeEdge movingMarkedSimplex ≫
        (markedRelativeNerveToCoherentUnstraightening diagram).left.hom ∈
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation (Fin 2))
        (ordinaryOppositeMarkedPresheaf diagram)).left.marked := by
  apply (mem_markedRelativeNerve_op_iff_coherentMarkedUnstraightening diagram _).1
  erw [MarkedSSet.mem_op_marked_iff, unop_relEdge, mem_markedRelativeNerve_iff]
  change (SSet.yonedaEquiv ((SSet.yonedaEquiv (X := relativeNerve (diagram ⋙ MarkedSSet.forget))
    (n := ⦋1⦌)).symm movingMarkedSimplex)).value 1 ∈ _
  rw [Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : P ⟶ I), ?_⟩
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  fin_cases j <;> rfl

set_option backward.isDefEq.respectTransparency false in
-- The moving unmarked edge maps to an unmarked (non-Cartesian) edge in `Un^+_φ(diagram^{op})`.
example :
    relativeOppositeEdge movingUnmarkedSimplex ≫
        (markedRelativeNerveToCoherentUnstraightening diagram).left.hom ∉
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation (Fin 2))
        (ordinaryOppositeMarkedPresheaf diagram)).left.marked := by
  intro h
  have h' := (mem_markedRelativeNerve_op_iff_coherentMarkedUnstraightening diagram _).2 h
  erw [MarkedSSet.mem_op_marked_iff, unop_relEdge, mem_markedRelativeNerve_iff] at h'
  change (SSet.yonedaEquiv ((SSet.yonedaEquiv (X := relativeNerve (diagram ⋙ MarkedSSet.forget))
    (n := ⦋1⦌)).symm movingUnmarkedSimplex)).value 1 ∈ _ at h'
  rw [Equiv.apply_symm_apply] at h'
  exact not_invStruct_id_edge ((diagram_marked_iff_invStruct 1 (𝟙 I)).1 h')

-- HTT Corollary 3.2.5.20: the marked comparison is a Cartesian equivalence over `N(Fin 2)^{op}`.
example : MarkedSSet.IsCartesianEquivalence (markedRelativeNerveToCoherentUnstraightening diagram) :=
  isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening diagram
    diagram_obj_quasicategory diagram_marked_iff_invStruct

-- The underlying total-space comparison is a categorical equivalence.
example :
    SimplicialMap.IsCategoricalEquivalence
      (relativeNerveToCoherentUnstraightening (diagram ⋙ MarkedSSet.forget)).left :=
  isCategoricalEquivalence_markedRelativeNerveToCoherentUnstraightening diagram
    diagram_obj_quasicategory diagram_marked_iff_invStruct

end

end MarkedRelativeNerveUnstraighteningExamples
