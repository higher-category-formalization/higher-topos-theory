module

import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.Cofinality
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter2.OppositeColimitDiagrams

open CategoryTheory Opposite SSet HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod
open AugmentedSimplexCategory

namespace HigherToposTheory.Examples.CartesianClassifierLimitSections

noncomputable section

/-- The constant cone at a small quasicategory over the interval. -/
abbrev constCone (C : SmallQuasicategory.{0}) :
    simplicialRightCone (Δ[1] : SSet.{1}) ⟶ catInfinity.{0}.op :=
  SSet.const (opObjEquiv.symm (catInfinity.vertexEquiv.symm C))

-- HTT Corollary 3.3.3.2 for the constant interval diagram with its literal classified
-- fibration: the limit is equivalent to the Cartesian sections over the interval.
example (C : SmallQuasicategory.{0}) :
    ∃ f : catInfinity.lift C ⟶ (MarkedSSet.flatMapOver
        (MarkedSSet.sharpDiagram (𝟙 (Δ[1] : SSet.{1})))
        (cartesianClassifierPullback (simplicialRightConeDiagram.app _ ≫ constCone C)) : SSet.{1}),
      categoricalEquivalences f := by
  let : catInfinity.{0}.op.Quasicategory := quasicategory_op
  have h := exists_categoricalEquivalence_limit_cartesianSections _ _
    (cartesianClassifierPullback_rlp _)
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback
      (simplicialRightConeDiagram.app _ ≫ constCone C)) (constCone C) rfl
    ((isColimitDiagram_iff_isLimitDiagram_opposite _).1
      (isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex _) _))
  have hx : (constCone C).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      opObjEquiv.symm (catInfinity.vertexEquiv.symm C) := by
    have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := Subsingleton.elim _ _
    simp only [constCone, SSet.const_app, h0]
    simp
  have hC := congrArg (fun x ↦ catInfinity.lift (catInfinity.vertexEquiv (opObjEquiv x))) hx
  simp only [Equiv.apply_symm_apply] at hC
  obtain ⟨f, hf⟩ := h
  exact ⟨eqToHom hC.symm ≫ f,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩

/-! ### A moving example: a non-constant limit cone in `Cat∞ᵒᵖ` -/

/-- The interval `Δ[1]` as a small quasicategory. -/
abbrev interval : SmallQuasicategory.{0} := ⟨Δ[1], inferInstance⟩
/-- The point `Δ[0]` as a small quasicategory. -/
abbrev point : SmallQuasicategory.{0} := ⟨Δ[0], inferInstance⟩

/-- The functor `Δ[1] ⟶ Δ[0]`, as an edge of `Cat∞` from the interval to the point. -/
def collapseEdge : CoherentNerveEdge (show catInfinitySimplicial.{0} from interval) point :=
  (catInfinity.edgeEquiv _ _).symm (stdSimplex.isTerminalObj₀.from _)

/-- The same edge read in `Cat∞ᵒᵖ`, from the point to the interval. -/
def opEdge : (Δ[1] : SSet.{1}) ⟶ catInfinity.{0}.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map collapseEdge.val

private theorem tensor_σ :
    tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
  decide

private theorem inr_σ : AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.δ (0 : Fin 2) := by
  decide

private theorem inl_σ : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ ≫ SimplexCategory.σ (1 : Fin 2) =
      𝟙 ⦋1⦌ := by
  decide

/-- The non-constant cone: collapse `Δ[1] ⋆ Δ[0] ≅ Δ[2]` onto `Δ[1]` sending the cone point
to the vertex `1`, then follow `opEdge`. -/
def collapseCone : HigherToposTheory.simplicialJoin (Δ[1] : SSet.{1}) (Δ[0] : SSet.{1}) ⟶ catInfinity.{0}.op :=
  (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ opEdge

/-- The cone restricts to `opEdge` on `Δ[1]`. -/
theorem collapseCone_diagram :
    HigherToposTheory.simplicialJoinInl _ _ ≫ collapseCone = opEdge := by
  rw [collapseCone, reassoc_of% HigherToposTheory.simplicialJoinStdIso_inl, ← Functor.map_comp_assoc, inl_σ,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Along the cofinal vertex `1`, the cone restricts to a constant cone. -/
theorem collapseCone_restrict :
    HigherToposTheory.simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{1})) ≫
      collapseCone = SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ opEdge)) := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{1} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  change HigherToposTheory.simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ
    𝟙 (Δ[0] : SSet.{1})) ≫ collapseCone = _
  rw [collapseCone, reassoc_of% h, ← Functor.map_comp_assoc, tensor_σ]
  have hc : SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 =
      SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by decide
  have hy : stdSimplex.δ (0 : Fin 2) ≫ opEdge =
      SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ opEdge)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  rw [hc, CategoryTheory.Functor.map_comp, Category.assoc]
  change _ ≫ _ ≫ (stdSimplex.δ (0 : Fin 2) ≫ opEdge) = _
  rw [hy]
  simp [SSet.yonedaEquiv_const]

/-- The cone point goes to the vertex `1` of `opEdge`. -/
theorem collapseCone_vertex :
    collapseCone.app (op ⦋0⦌) (simplicialRightConeVertex _) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ opEdge) := by
  change collapseCone.app (op ⦋0⦌) (SSet.yonedaEquiv (HigherToposTheory.simplicialJoinInr _ _)) = _
  rw [← SSet.yonedaEquiv_comp, collapseCone, reassoc_of% HigherToposTheory.simplicialJoinStdIso_inr, ← Functor.map_comp_assoc, inr_σ]
  rfl

private theorem δ0_opIso_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.opIso.{1} ⦋1⦌).inv =
      (stdSimplex.opIso.{1} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro i
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  fin_cases i
  decide

/-- The target of `opEdge` in `Cat∞ᵒᵖ` is the interval. -/
theorem opEdge_target :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ opEdge) =
      opObjEquiv.symm (catInfinity.vertexEquiv.symm interval) := by
  rw [opEdge, reassoc_of% δ0_opIso_inv, ← CategoryTheory.Functor.map_comp,
    LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
  congr 1
  rw [Equiv.eq_symm_apply]
  exact collapseEdge.property.1

/-- The collapsed cone is a colimit cone in `Cat∞ᵒᵖ`: restrict along the cofinal vertex `1`
(`isColimitDiagram_restrict_iff`) to a constant cone over a point. -/
theorem isColimitDiagram_collapseCone : IsColimitDiagram collapseCone := by
  let : catInfinity.{0}.op.Quasicategory := quasicategory_op
  rw [isColimitDiagram_restrict_iff isCofinal_terminalEndpoint, collapseCone_restrict]
  exact isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex _) _

-- HTT Corollary 3.3.3.2 for the non-constant diagram `opEdge : Δ[1] ⟶ Cat∞ᵒᵖ`, whose two
-- vertices are the point and the interval: the limit (the interval) is equivalent to the
-- Cartesian sections of the classified fibration.
example : ∃ f : catInfinity.lift interval ⟶ (MarkedSSet.flatMapOver
      (MarkedSSet.sharpDiagram (𝟙 (Δ[1] : SSet.{1}))) (cartesianClassifierPullback opEdge) : SSet.{1}),
    categoricalEquivalences f := by
  let : catInfinity.{0}.op.Quasicategory := quasicategory_op
  have h := exists_categoricalEquivalence_limit_cartesianSections _ _
    (cartesianClassifierPullback_rlp _)
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback opEdge) collapseCone
    collapseCone_diagram
    ((isColimitDiagram_iff_isLimitDiagram_opposite _).1 isColimitDiagram_collapseCone)
  have hC := congrArg (fun x ↦ catInfinity.lift (catInfinity.vertexEquiv (opObjEquiv x)))
    (collapseCone_vertex.trans opEdge_target)
  simp only [Equiv.apply_symm_apply] at hC
  obtain ⟨f, hf⟩ := h
  exact ⟨eqToHom hC.symm ≫ f,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩

private theorem δ1_opIso_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (stdSimplex.opIso.{1} ⦋1⦌).inv =
      (stdSimplex.opIso.{1} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ (0 : Fin 2)) := by
  apply SSet.yonedaEquiv.injective
  rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply stdSimplex.ext
  intro i
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  fin_cases i
  decide

/-- The source of `opEdge` in `Cat∞ᵒᵖ` is the point. -/
theorem opEdge_source :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ opEdge) =
      opObjEquiv.symm (catInfinity.vertexEquiv.symm point) := by
  rw [opEdge, reassoc_of% δ1_opIso_inv, ← CategoryTheory.Functor.map_comp,
    LeanFormalizations.Quasicategories.yonedaEquiv_map_op]
  congr 1
  rw [Equiv.eq_symm_apply]
  exact collapseEdge.property.2

/-- The point and the interval are different small quasicategories. -/
theorem point_ne_interval : point ≠ interval := by
  intro h
  have h₀ := congrArg (fun X : SmallQuasicategory.{0} ↦ X.1 _⦋0⦌) h
  have := Fintype.card_congr
    (stdSimplex.obj₀Equiv.symm.trans ((Equiv.cast h₀).trans stdSimplex.obj₀Equiv) :
      Fin 1 ≃ Fin 2)
  simp at this

-- The diagram really moves: its two vertices are different objects of `Cat∞ᵒᵖ`.
example : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ opEdge) ≠
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ opEdge) := by
  rw [opEdge_source, opEdge_target]
  intro h
  exact point_ne_interval (catInfinity.vertexEquiv.symm.injective (opObjEquiv.symm.injective h))


/-- The fibration classified by the moving cone lies in the domain of the naturality
statement of HTT Corollary 3.3.3.2. -/
def collapseConeFibration : LimitSectionFibrations (Δ[1] : SSet.{1}) :=
  ⟨cartesianClassifierPullback collapseCone, by
    let : catInfinity.{0}.op.Quasicategory := quasicategory_op
    exact limitSectionCondition_of_isLimitDiagram collapseCone _
      (cartesianClassifierPullback_rlp _)
      (cartesianFibrationClassifiedBy_cartesianClassifierPullback _)
      ((isColimitDiagram_iff_isLimitDiagram_opposite _).1 isColimitDiagram_collapseCone)⟩

-- The natural isomorphism in `hCat∞` at the moving cone: its component is determined by
-- evaluation at the cone point and restriction to `Δ[1]`, and it commutes with every map
-- of fibrations over `Δ[1]▷`.
example : categoricalEquivalences.Q.map
      ((coneVertexEvaluation (Δ[1] : SSet.{1})).app collapseConeFibration) ≫
        (limitSectionsNatIso (Δ[1] : SSet.{1})).hom.app collapseConeFibration =
      categoricalEquivalences.Q.map
        ((coneSectionRestriction (Δ[1] : SSet.{1})).app collapseConeFibration) :=
  limitSectionsNatIso_hom_app _ _

example {Z : LimitSectionFibrations (Δ[1] : SSet.{1})} (φ : collapseConeFibration ⟶ Z) :
    categoricalEquivalences.Q.map ((coneVertexSectionsFunctor _).map φ) ≫
        (limitSectionsNatIso _).hom.app Z =
      (limitSectionsNatIso _).hom.app collapseConeFibration ≫
        categoricalEquivalences.Q.map ((restrictedSectionsFunctor _).map φ) :=
  (limitSectionsNatIso _).hom.naturality φ

-- The moving example with the limit cone read in `Cat∞` itself.
example : ∃ f : catInfinity.lift (catInfinity.vertexEquiv
      (opObjEquiv (collapseCone.app (op ⦋0⦌) (simplicialRightConeVertex _)))) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 (Δ[1] : SSet.{1})))
        (cartesianClassifierPullback opEdge) : SSet.{1}),
    categoricalEquivalences f := by
  let : catInfinity.{0}.op.Quasicategory := quasicategory_op
  exact exists_categoricalEquivalence_limit_cartesianSections_of_catInfinity _ _
    (cartesianClassifierPullback_rlp _)
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback opEdge) collapseCone
    collapseCone_diagram
    ((isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff _).2
      ((isColimitDiagram_iff_isLimitDiagram_opposite _).1 isColimitDiagram_collapseCone))

end

end HigherToposTheory.Examples.CartesianClassifierLimitSections
