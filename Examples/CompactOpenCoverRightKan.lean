module
import HigherToposTheory

/-! The two singletons cover the discrete two-point space. The identity presheaf on the
opposite compact-open nerve restricts from the whole space to each singleton. -/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.CompactOpenCover HigherToposTheory.PointwiseKanExtension
open scoped HigherToposTheory.CompactOpenCover Simplicial CategoryTheory.Prod

namespace CompactOpenCoverExample

noncomputable section

private def singletonOpen (b : Bool) : TopologicalSpace.CompactOpens Bool :=
  ⟨⟨{b}, isCompact_singleton⟩, isOpen_discrete _⟩

private abbrev wholeOpen : TopologicalSpace.CompactOpens Bool := ⊤

private def W : Set (TopologicalSpace.CompactOpens Bool) := Set.range singletonOpen

private abbrev B := (nerve (TopologicalSpace.CompactOpens Bool)).op

private theorem cover (b : Bool) : ∃ U ∈ W, b ∈ (U : Set Bool) :=
  ⟨singletonOpen b, ⟨b, rfl⟩, Set.mem_singleton b⟩

private abbrev P : ObjectProperty B.HomotopyCategory :=
  oppositeObjectProperty (nerveProperty (Subordinate W))

private abbrev point (U : TopologicalSpace.CompactOpens Bool) : B _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex U)

private theorem point_empty_final : LeanFormalizations.Quasicategories.IsFinal B (point ⊥) :=
  (isInitial_nerve_iff_nonempty_isInitial (⊥ : TopologicalSpace.CompactOpens Bool)).2
    ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ homOfLE bot_le) (fun _ _ ↦ Subsingleton.elim _ _)⟩

private theorem isRightKan : IsPointwiseRightKan P (𝟙 B) := by
  let : B.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  apply isPointwiseRightKan_compactOpenCover (𝟙 B) W cover point_empty_final
  intro U V
  rw [Category.comp_id]
  exact isPullbackSquare_oppositeLatticeSquare U V

private theorem whole_not_subordinate : ¬ Subordinate W wholeOpen := by
  rintro ⟨_, ⟨b, rfl⟩, hb⟩
  have h : (!b) ∈ (singletonOpen b : Set Bool) := hb (show (!b) ∈ (wholeOpen : Set Bool) from trivial)
  cases b <;> simp [singletonOpen] at h

private abbrev restrictionSimplex : (nerve (TopologicalSpace.CompactOpens Bool)ᵒᵖ) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show singletonOpen false ≤ wholeOpen from le_top)).op

private def restriction : (Δ[1] : SSet) ⟶ B :=
  SSet.yonedaEquiv.symm restrictionSimplex ≫ (nerveOpIso (TopologicalSpace.CompactOpens Bool)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeNerve_vertex (U : TopologicalSpace.CompactOpens Bool) :
    (nerveOpIso (TopologicalSpace.CompactOpens Bool)).hom.app (op ⦋0⦌)
      (nerveVertex (Opposite.op U)) = point U := by
  apply SSet.opObjEquiv.injective
  apply nerveEquiv.injective
  change (SSet.opObjEquiv ((nerveOpIso (TopologicalSpace.CompactOpens Bool)).hom.app (op ⦋0⦌)
    (nerveVertex (Opposite.op U)))).obj 0 = _
  rw [nerveOpIso_hom_app_obj]
  rfl

private theorem restriction_source :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ restriction = SSet.yonedaEquiv.symm (point wholeOpen) := by
  rw [restriction, ← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [show (nerve (TopologicalSpace.CompactOpens Bool)ᵒᵖ).δ 1 restrictionSimplex =
      nerveVertex (Opposite.op wholeOpen) from ComposableArrows.ext₀ rfl]
  exact oppositeNerve_vertex wholeOpen

private theorem restriction_target :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ restriction =
      SSet.yonedaEquiv.symm (point (singletonOpen false)) := by
  rw [restriction, ← Category.assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [show (nerve (TopologicalSpace.CompactOpens Bool)ᵒᵖ).δ 0 restrictionSimplex =
      nerveVertex (Opposite.op (singletonOpen false)) from ComposableArrows.ext₀ rfl]
  exact oppositeNerve_vertex (singletonOpen false)

private theorem restriction_moves :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ restriction ≠ SSet.stdSimplex.δ (0 : Fin 2) ≫ restriction := by
  intro h
  rw [restriction_source, restriction_target] at h
  have h' := SSet.yonedaEquiv.symm.injective h
  have h'' := nerveEquiv.symm.injective (SSet.opObjEquiv.symm.injective h')
  exact whole_not_subordinate (h''.symm ▸ ⟨singletonOpen false, ⟨false, rfl⟩, le_rfl⟩)

private abbrev apex : (Δ[0] : SSet) ⟶ B := SSet.yonedaEquiv.symm (point wholeOpen)

private def targetInclusion : (Δ[0] : SSet) ⟶ (fullSubcategory B P : SSet) :=
  SSet.Subcomplex.lift (SSet.yonedaEquiv.symm (point (singletonOpen false))) (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : v = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet)) :=
      SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hv, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    exact (oppositeObjectProperty_mk _ _).2
      ((nerveProperty_mk _ _).2 ⟨singletonOpen false, ⟨false, rfl⟩, le_rfl⟩))

private def restrictionJoin : simplicialJoin (Δ[0] : SSet) Δ[0] ⟶ B :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ restriction

private theorem restrictionJoin_inl :
    simplicialJoinInl (Δ[0] : SSet) Δ[0] ≫ restrictionJoin = apex := by
  have h := (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 0 0).trans
    (congrArg SSet.stdSimplex.map (by decide :
      AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2)))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ restriction) h)).trans restriction_source

private theorem restrictionJoin_inr :
    simplicialJoinInr (Δ[0] : SSet) Δ[0] ≫ restrictionJoin =
      targetInclusion ≫ (fullSubcategory B P).ι := by
  have h := (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0).trans
    (congrArg SSet.stdSimplex.map (by decide :
      AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2)))
  rw [targetInclusion, Subcomplex.lift_ι]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ restriction) h)).trans restriction_target

set_option backward.isDefEq.respectTransparency false in
private def commaPoint : (Δ[0] : SSet) ⟶ rightCommaLink P (point wholeOpen) :=
  pullback.lift ((simplicialUndercategoryHomEquiv apex Δ[0]).symm
      ⟨restrictionJoin, restrictionJoin_inl⟩)
    targetInclusion (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact restrictionJoin_inr)

private theorem commaCone_uses_restriction :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet) ×ₘ commaPoint) ≫
      inducedRightCommaCone P (𝟙 B) (point wholeOpen) = restrictionJoin := by
  change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet) ×ₘ commaPoint) ≫
    coLinkEvaluation (fullSubcategory B P).ι apex ≫ 𝟙 B = _
  rw [Category.comp_id, coLinkEvaluation_on_probe, commaPoint, pullback.lift_fst,
    Equiv.apply_symm_apply]

example :
    IsLimitDiagram (inducedRightCommaCone P (𝟙 B) (point wholeOpen)) ∧
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet) ×ₘ commaPoint) ≫
      inducedRightCommaCone P (𝟙 B) (point wholeOpen) = restrictionJoin) ∧
    SSet.stdSimplex.δ (1 : Fin 2) ≫ restriction ≠ SSet.stdSimplex.δ (0 : Fin 2) ≫ restriction :=
  ⟨isRightKan (point wholeOpen), commaCone_uses_restriction, restriction_moves⟩

#print axioms isPointwiseRightKan_compactOpenCover
#print axioms commaCone_uses_restriction

end

end CompactOpenCoverExample
