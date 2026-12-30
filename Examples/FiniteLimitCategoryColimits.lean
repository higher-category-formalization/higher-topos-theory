module

import all HigherToposTheory.Chapter6.CatInfinityLexCocone
import HigherToposTheory.Chapter6.FiniteLimitCategorySmallColimits
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import all HigherToposTheory.Chapter6.ZeroTopoiLocales
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

open CategoryTheory Opposite SSet
open CategoryTheory.EnrichedCategory
open LeanFormalizations.Quasicategories (prefixPointJoinStdIso)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private abbrev A : SSet.{0} := nerve (Fin 1)

private abbrev B : SSet.{0} := nerve (Fin 2)

private def firstVertex : A ⟶ B :=
  nerveMap (show Fin 1 →o Fin 2 from ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩).monotone.functor

private abbrev emptyShape : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})

private def singletonCone : simplicialLeftCone emptyShape ⟶ A :=
  SSet.const (nerveEquiv.symm (0 : Fin 1))

private theorem singletonCone_isLimit : IsLimitDiagram singletonCone := by
  apply (isLimitDiagram_nerve_iff singletonCone).2
  have h (x y : Fin 1) : x ≤ y := (Subsingleton.elim x y).le
  exact ⟨fun x _ ↦ h _ x, fun x _ ↦ h x _⟩

private theorem firstVertex_fails_emptyLimit : ¬ IsLimitDiagram (singletonCone ≫ firstVertex) := by
  intro h
  have hc := (isLimitDiagram_nerve_iff (singletonCone ≫ firstVertex)).1
    h
  have hm : (1 : Fin 2) ∈ lowerBounds
      (Set.range (posetNerveEval (simplicialJoinInr Δ[0] emptyShape ≫ (singletonCone ≫ firstVertex)))) := by
    rintro x ⟨v, rfl⟩
    exact False.elim v.property
  have hn : (1 : Fin 2) ≤ 0 := hc.2 hm
  exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) hn

/-- The empty finite limit relation at a singleton stage detects the functor
selecting the first vertex of the two-element chain. -/
example :
    ∃ a : RelationIndex (fun _ : Unit ↦ A),
      ¬ IsColimitDiagram (oppositeRelation (fun _ ↦ 𝟙 A) a ≫ opFunctor.map firstVertex) := by
  classical
  by_contra h
  push Not at h
  have hPres := (sends_oppositeRelations_iff (fun _ : Unit ↦ 𝟙 A)).1 h ()
  let _ : emptyShape.op.Finite := ⟨Finite.of_injective _ (SSet.N.opEquiv (X := emptyShape)).injective⟩
  have hOpp := (isLimitDiagram_iff_isColimitDiagram_opposite singletonCone).1 singletonCone_isLimit
  have hh := hPres emptyShape.op (oppositeLimitConeDiagram singletonCone) hOpp
  have hq : oppositeLimitConeDiagram (singletonCone ≫ firstVertex) =
      oppositeLimitConeDiagram singletonCone ≫ (opFunctor.map (𝟙 A) ≫ opFunctor.map firstVertex) := by
    unfold oppositeLimitConeDiagram
    have hid : opFunctor.map (𝟙 A) ≫ opFunctor.map firstVertex = opFunctor.map firstVertex :=
      (congrArg (· ≫ opFunctor.map firstVertex) (CategoryTheory.Functor.map_id opFunctor A)).trans
        (Category.id_comp _)
    exact (congrArg ((simplicialLeftConeOpIso emptyShape).inv ≫ ·)
      (CategoryTheory.Functor.map_comp opFunctor singletonCone firstVertex)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) hid.symm))
  exact firstVertex_fails_emptyLimit
    ((isLimitDiagram_iff_isColimitDiagram_opposite _).2
      ((congrArg (IsColimitDiagram (K := emptyShape.op)) hq).mpr hh))

private theorem admitsFiniteLimits_nerve (U : Type) [CompleteLattice U] :
    AdmitsFiniteColimits (nerve U).op := by
  have h := (hasSmallColimits_nerve_iff (U := Uᵒᵈ)).2 (fun s ↦ ⟨sSup s, isLUB_sSup s⟩)
  apply (admitsFiniteColimits_iff_exists_isInfinityColimit _).2
  intro K _ p
  obtain ⟨c, hc, hColim⟩ := h.of_iso (nerveOrderDualIso U).symm K p
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩
  refine ⟨v, (isInfinityColimit_iff_isColimitDiagram p v).2 ?_⟩
  simpa only [v, Equiv.apply_symm_apply] using hColim

private def terminalInclusion : nerve PUnit ⟶ nerve Bool :=
  SSet.const (ComposableArrows.mk₀ true)

private theorem terminalInclusion_preservesFiniteLimits :
    PreservesFiniteLimitDiagrams terminalInclusion := by
  intro K _ c _
  apply (isLimitDiagram_nerve_iff _).2
  have hApex : leftConeApex (c ≫ terminalInclusion) = true := rfl
  rw [hApex]
  refine ⟨?_, fun b _ ↦ show b ≤ (⊤ : Bool) from le_top⟩
  rintro x ⟨k, rfl⟩
  exact le_rfl

set_option backward.isDefEq.respectTransparency false in
/-- The terminal-object inclusion from the one-point category to the
two-element chain gives a diagram with distinct vertices in Cat∞ˡᵉˣ. -/
private theorem exists_movingLexDiagram :
    ∃ p : (Δ[1] : SSet.{1}) ⟶ (catInfinityLex.{0} : SSet.{1}),
      stdSimplex.δ (1 : Fin 2) ≫ p ≠ stdSimplex.δ (0 : Fin 2) ≫ p := by
  let P : SmallQuasicategory.{0} := ⟨nerve PUnit, inferInstance⟩
  let Q : SmallQuasicategory.{0} := ⟨nerve Bool, inferInstance⟩
  let e := ((catInfinity.edgeEquiv P Q).symm terminalInclusion).val
  let b : simplicialRightCone (Δ[0] : SSet.{1}) ⟶ catInfinity.{0} :=
    (prefixPointJoinStdIso 0).hom ≫ e
  have hLeg (j : (Δ[0] : SSet.{1}) ⟶ Δ[0]) : coconeLeg b j = e := by
    rw [show j = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
    unfold coconeLeg b
    rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
  have hP :
      catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConeDiagram.app Δ[0] ≫ b)) = P := by
    have h := CatEdge.edgeSource_edgeEquiv_symm (A := P) (B := Q) terminalInclusion
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _ at h
    rw [← hLeg (𝟙 _), coconeLeg_source, Category.id_comp] at h
    exact h
  have hQ :
      catInfinity.vertexEquiv (SSet.yonedaEquiv (simplicialRightConePoint.app Δ[0] ≫ b)) = Q := by
    have h := CatEdge.edgeTarget_edgeEquiv_symm (A := P) (B := Q) terminalInclusion
    change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _ at h
    rw [← hLeg (𝟙 _), coconeLeg_target] at h
    exact h
  obtain ⟨p, hp⟩ := (factorsThrough_catInfinityLex_iff (simplicialRightConeDiagram.app Δ[0] ≫ b)).2
    ⟨fun v ↦ by
        rw [show v = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, hP]
        exact admitsFiniteLimits_nerve PUnit,
      fun w ↦ by
        rw [show w = stdSimplex.isTerminalObj₀.from _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
        exact CatEdge.preservesFiniteLimitDiagrams_degenerate _⟩
  obtain ⟨q, _, hq⟩ := exists_catInfinityLexCocone p b hp.symm
    (congrArg (fun X : SmallQuasicategory.{0} ↦ AdmitsFiniteColimits X.val.op) hQ |>.mpr
      (admitsFiniteLimits_nerve Bool))
    (fun j ↦ by
      rw [hLeg]
      exact (CatEdge.edgeFunctor_edgeEquiv_iff (fun f ↦ PreservesFiniteLimitDiagrams f)
        (C := P) (D := Q) terminalInclusion).2 terminalInclusion_preservesFiniteLimits)
  let g := (prefixPointJoinStdIso 0).inv ≫ q
  have hg : g ≫ catInfinityLex.{0}.ι = e := by
    rw [show g = (prefixPointJoinStdIso 0).inv ≫ q from rfl, Category.assoc, hq, Iso.inv_hom_id_assoc]
  refine ⟨g, fun h ↦ ?_⟩
  have h₁ := (Category.assoc (stdSimplex.δ (1 : Fin 2)) g catInfinityLex.{0}.ι).trans
    (congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hg)
  have h₀ := (Category.assoc (stdSimplex.δ (0 : Fin 2)) g catInfinityLex.{0}.ι).trans
    (congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hg)
  have h' := h₁.symm.trans ((congrArg (· ≫ catInfinityLex.{0}.ι) h).trans h₀)
  have hPQ : P = Q :=
    (CatEdge.edgeSource_edgeEquiv_symm (A := P) (B := Q) terminalInclusion).symm.trans
      ((congrArg (fun v ↦ catInfinity.vertexEquiv (SSet.yonedaEquiv v)) h').trans
        (CatEdge.edgeTarget_edgeEquiv_symm (A := P) (B := Q) terminalInclusion))
  have hS : Subsingleton ((nerve Bool : SSet.{0}) _⦋0⦌) := by
    change Subsingleton (Q.val _⦋0⦌)
    rw [← hPQ]
    exact ⟨fun a b ↦ nerveEquiv.injective (Subsingleton.elim (nerveEquiv a) (nerveEquiv b))⟩
  have hFalse : false = true := nerveEquiv.symm.injective
    (hS.elim (nerveEquiv.symm false) (nerveEquiv.symm true))
  exact Bool.noConfusion hFalse


set_option maxHeartbeats 700000 in
/-- On the nonconstant terminal inclusion, the same Δ¹-family of cones
restricts to identity at the target and to precomposition by the original
inclusion at the source. -/
example :
    let P : SmallQuasicategory.{0} := ⟨nerve PUnit, inferInstance⟩
    let Q : SmallQuasicategory.{0} := ⟨nerve Bool, inferInstance⟩
    let a := ((catInfinity.edgeEquiv P Q).symm terminalInclusion).val
    let x := catInfinity.vertexEquiv.symm P
    let y := catInfinity.vertexEquiv.symm Q
    let g : (Δ[1] : SSet.{1}) ⟶ (Q ⟶[SSet.{1}] Q) :=
      SSet.const ((catInfinity.homVertexEquiv Q Q).symm (𝟙 Q.val))
    ∃ w : (Δ[1] : SSet.{1}) ⟶ fatUndercategoryFiber a (SSet.const y),
      w ≫ fatFiberRestrict a (edgeEndpoint 0) (edgeEndpoint_zero_catInfinityEdge (C := P) (D := Q) terminalInclusion) y ≫
          (fatPointFiberIsoCylinder x y).hom =
        g ≫ precompCatInfinityHom (C := P) (D := Q) (E := Q) terminalInclusion ≫ catInfinityHomCylinderMap P Q ∧
      w ≫ fatFiberRestrict a (edgeEndpoint 1) (edgeEndpoint_one_catInfinityEdge (C := P) (D := Q) terminalInclusion) y ≫
          (fatPointFiberIsoCylinder y y).hom = g ≫ catInfinityHomCylinderMap Q Q := by
  dsimp only
  exact exists_fatCompletionFiberFamily (C := ⟨nerve PUnit, inferInstance⟩)
    (D := ⟨nerve Bool, inferInstance⟩) (E := ⟨nerve Bool, inferInstance⟩) terminalInclusion _


set_option maxHeartbeats 650000 in
/-- The original cone theorem applies to a moving lex diagram. Its ambient
colimit over Δ¹ is the actual degeneracy at its final vertex. -/
example :
    ∃ p : (Δ[1] : SSet.{1}) ⟶ (catInfinityLex.{0} : SSet.{1}),
      stdSimplex.δ (1 : Fin 2) ≫ p ≠ stdSimplex.δ (0 : Fin 2) ≫ p ∧
      ∃ q : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ (catInfinityLex.{0} : SSet.{1}),
        simplicialRightConeDiagram.app Δ[1] ≫ q = p ∧ IsColimitDiagram q := by
  obtain ⟨p, hp⟩ := exists_movingLexDiagram
  let d := (LocalEquivalences.intervalCocone.{1} ≫ p ≫ catInfinityLex.{0}.ι)
  have hd : simplicialRightConeDiagram.app Δ[1] ≫ d = p ≫ catInfinityLex.{0}.ι := by
    change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{1}) Δ[0] ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫
      stdSimplex.σ (1 : Fin 2) ≫ p ≫ catInfinityLex.{0}.ι = _
    rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
    have hs : stdSimplex.map (AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌) ≫
        stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{1}) := by
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = _
      rw [← SSet.stdSimplex.map_comp, show AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫
        SimplexCategory.σ (1 : Fin 2) = 𝟙 _ by decide]
      exact SSet.stdSimplex.map_id ⦋1⦌
    rw [← Category.assoc, hs, Category.id_comp]
  have hColim : IsColimitDiagram d := LocalEquivalences.intervalCocone_isColimit (p ≫ catInfinityLex.{0}.ι)
  exact ⟨p, hp, exists_colimitDiagram_catInfinityLex_of_completion hasFiniteLimitCompletionsWithRelations ⟨d, hd, hColim⟩⟩

/-- **HTT Lemma 6.3.4.4** on a nonconstant diagram: the edge of `Cat∞ˡᵉˣ` given by the inclusion
of the terminal object of the two-element chain has a colimit in `Cat∞ˡᵉˣ`. -/
example :
    ∃ p : (Δ[1] : SSet.{1}) ⟶ (catInfinityLex.{0} : SSet.{1}),
      stdSimplex.δ (1 : Fin 2) ≫ p ≠ stdSimplex.δ (0 : Fin 2) ≫ p ∧
      ∃ q : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ (catInfinityLex.{0} : SSet.{1}),
        simplicialRightConeDiagram.app Δ[1] ≫ q = p ∧ IsColimitDiagram q := by
  obtain ⟨p, hp⟩ := exists_movingLexDiagram
  have : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := fun _ ↦ Countable.toSmall _
  exact ⟨p, hp, catInfinityLex_admitsSmallColimits p⟩

/-- **HTT Lemma 6.3.4.4**, `Cat∞ˡᵉˣ` admits small colimits, is stated for the subcategory of
HTT Definition 6.3.4.3. -/
example : PresheafAmbient.AdmitsSmallColimits.{0, 1}
    (LeftExactInfinityCategories.catInfinityLex.{0} : SSet.{1}) :=
  catInfinityLex_admitsSmallColimits

end
end HigherToposTheory.FiniteLimitColimit
