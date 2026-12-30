module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
public import LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all HigherToposTheory.Chapter4.WeakExponentialLimit.Comparison
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.RightMappingSpaces
import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction

/-!
# The mapping-space comparison for the original diagrams

The comparison towards the end uses the right mapping space of the actual
functor quasicategory. Collapse the reversed block in its point overcategory
to the tip, pair with the actual twisted indexing simplex, and apply edgewise
subdivision to evaluation. This gives a direct comparison for the end in
[Gepner–Haugseng–Nikolaus, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16).
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K C : SSet.{u}} (Z E : K ⟶ C)

/-- The right mapping space of the two original C-valued diagrams. -/
abbrev RightTransformations :=
  LeanFormalizations.Quasicategories.rightMappingSpace (diagramVertex Z) (diagramVertex E)

private def twistedMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    twistedArrow X ⟶ twistedArrow Y where
  app d := f.app (twistedArrowOrdinal.op.obj d)
  naturality {_ _} g := f.naturality (twistedArrowOrdinal.op.map g)

private def twistedPair (X Y : SSet.{u}) :
    twistedArrow X ⊗ twistedArrow Y ⟶ twistedArrow (X ⊗ Y) where
  app _ := ↾fun z ↦ (z.1, z.2)
  naturality _ _ _ := rfl

private def overcategoryArrows :
    RightTransformations Z E ⟶ twistedArrow ((ihom K).obj C) :=
  Limits.pullback.fst _ _ ≫ pointOvercategoryToTwistedArrow (diagramVertex E)

private theorem overcategoryArrows_source :
    overcategoryArrows Z E ≫ twistedArrowSource ((ihom K).obj C) =
      SSet.const (diagramVertex Z) := by
  rw [overcategoryArrows, Category.assoc, pointOvercategoryToTwistedArrow_source]
  exact (homFiberAtVertexEquiv _ _ (𝟙 (RightTransformations Z E))).property

private theorem overcategoryArrows_target :
    overcategoryArrows Z E ≫ twistedArrowTarget ((ihom K).obj C) =
      SSet.const (SSet.opObjEquiv.symm (diagramVertex E)) := by
  rw [overcategoryArrows, Category.assoc, pointOvercategoryToTwistedArrow_target, SSet.comp_const]

private def overcategoryEndFamily :
    twistedArrow K ⊗ RightTransformations Z E ⟶ twistedArrow C :=
  lift (fst _ _) (snd _ _ ≫ overcategoryArrows Z E) ≫
    twistedPair K _ ≫ twistedMap ((ihom.ev K).app C)

private theorem evaluation_constant_diagram {T : SSet.{u}} (F : K ⟶ C) :
    lift (fst K T) (SSet.const (diagramVertex F) : K ⊗ T ⟶ _) ≫ (ihom.ev K).app C = fst K T ≫ F := by
  have h : (SSet.const (diagramVertex F) : K ⊗ T ⟶ (ihom K).obj C) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ functionSpaceDiagramPoint F := by
    rw [SSet.const_comp]
    congr 1
  rw [h, ← uncurry_functionSpaceDiagramPoint F T, uncurry_eq]
  congr 1

private theorem evaluation_constant_diagram_app {T : SSet.{u}} (F : K ⟶ C)
    (d : SimplexCategoryᵒᵖ) (x : K.obj d) (t : T.obj d) :
    ((ihom.ev K).app C).app d
      (x, (SSet.const (diagramVertex F) : T ⟶ (ihom K).obj C).app d t) =
      F.app d x :=
  congrArg (fun f : K ⊗ T ⟶ C ↦ f.app d (x, t)) (evaluation_constant_diagram F)

private theorem overcategoryEndFamily_source :
    overcategoryEndFamily Z E ≫ twistedArrowSource C =
      fst _ _ ≫ twistedArrowSource K ≫ Z := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  change C.map (AugmentedSimplexCategory.inl' d.unop d.unop).op
    (((ihom.ev K).app C).app _ (z.1, (overcategoryArrows Z E).app d z.2)) = _
  erw [← ((ihom.ev K).app C).naturality_apply]
  change ((ihom.ev K).app C).app d
    ((twistedArrowSource K).app d z.1,
      (overcategoryArrows Z E ≫ twistedArrowSource _).app d z.2) =
    Z.app d ((twistedArrowSource K).app d z.1)
  rw [overcategoryArrows_source]
  exact evaluation_constant_diagram_app Z d _ _

private theorem overcategoryEndFamily_target :
    overcategoryEndFamily Z E ≫ twistedArrowTarget C =
      fst _ _ ≫ twistedArrowTarget K ≫ opFunctor.map E := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv (SSet.opObjEquiv.symm
    (C.map (AugmentedSimplexCategory.inr' d.unop d.unop).op
      (((ihom.ev K).app C).app _ (z.1, (overcategoryArrows Z E).app d z.2)))) =
    SSet.opObjEquiv (SSet.opObjEquiv.symm
      (E.app d (SSet.opObjEquiv ((twistedArrowTarget K).app d z.1))))
  simp only [Equiv.apply_symm_apply]
  erw [← ((ihom.ev K).app C).naturality_apply]
  change ((ihom.ev K).app C).app d
    (SSet.opObjEquiv ((twistedArrowTarget K).app d z.1),
      SSet.opObjEquiv ((overcategoryArrows Z E ≫ twistedArrowTarget _).app d z.2)) = _
  rw [overcategoryArrows_target]
  have h : SSet.opObjEquiv ((SSet.const (SSet.opObjEquiv.symm (diagramVertex E)) :
      RightTransformations Z E ⟶ ((ihom K).obj C).op).app d z.2) =
      (SSet.const (diagramVertex E) : RightTransformations Z E ⟶ (ihom K).obj C).app d z.2 := by
    change SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const
      (SSet.opObjEquiv.symm (diagramVertex E)))) = SSet.yonedaEquiv (SSet.const (diagramVertex E))
    rw [SSet.opObjEquiv_yonedaEquiv_const, Equiv.apply_symm_apply]
  rw [h]
  exact evaluation_constant_diagram_app E d _ _

/-- Compare the original right mapping space to the literal end over the
actual twisted-arrow simplicial set. -/
def rightTransformationsToEnd : RightTransformations Z E ⟶ comparisonEnd Z E :=
  (sectionSpaceHomEquiv (twistedArrowProjection C) _ _).symm
    ⟨overcategoryEndFamily Z E, by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, twistedArrowProjection_fst, overcategoryEndFamily_source,
          Category.assoc, Limits.prod.lift_fst]
      · rw [Category.assoc, twistedArrowProjection_snd, overcategoryEndFamily_target,
          Category.assoc, Limits.prod.lift_snd]⟩

private theorem overcategoryEndFamily_of_test {T : SSet.{u}}
    (s : T ⟶ RightTransformations Z E)
    (a : RightTransformations Z E ⟶ twistedArrow ((ihom K).obj C))
    (ha : a = Limits.pullback.fst _ _ ≫ pointOvercategoryToTwistedArrow (diagramVertex E)) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ T
      (s ≫ rightTransformationsToEnd Z E)).val =
      (twistedArrow K ◁ s) ≫ lift (fst _ _) (snd _ _ ≫ a) ≫
        twistedPair K _ ≫ twistedMap ((ihom.ev K).app C) := by
  rw [ha]
  change uncurry ((s ≫ rightTransformationsToEnd Z E) ≫
    Limits.pullback.fst _ _) = _
  rw [Category.assoc, uncurry_natural_left]
  congr 1
  exact congrArg Subtype.val
    ((sectionSpaceHomEquiv (twistedArrowProjection C) _ _).apply_symm_apply _)

/-- At a vertex of the right mapping space, collapsing the tip block of the
corresponding overcategory simplex recovers its original edge. -/
theorem pointOvercategoryToTwistedArrow_rightVertex {X : SSet.{u}} {x y : X _⦋0⦌}
    (t : (Δ[0] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) :
    t ≫ Limits.pullback.fst _ _ ≫ pointOvercategoryToTwistedArrow y =
      SSet.const (Y := twistedArrow X) (rightMappingSpaceVertexEquiv x y (SSet.yonedaEquiv t)).edge := by
  let p := SSet.const y (X := (Δ[0] : SSet.{u}))
  let π := Limits.pullback.fst (leftJoinExtensionsProjection p) (SSet.const x (X := (Δ[0] : SSet.{u})))
  let e := (simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk p)
  let f := e.symm (t ≫ π)
  have hf := simplicialJoinUnderRight_homEquiv_app_right f (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [show e f = t ≫ π from Equiv.apply_symm_apply _ _, Equiv.symm_apply_apply,
    ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hf
  have hj : (SSet.yonedaEquiv (t ≫ π)).right =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv Δ[0] x y t).val := hf
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  unfold rightMappingSpaceVertexEquiv
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk, Edge.mk_edge]
  change collapseOvercategorySimplex (y := y) ⦋0⦌ (SSet.yonedaEquiv (t ≫ π)) = _
  unfold collapseOvercategorySimplex pointOvercategorySimplexMap
  have hc : collapseTwistedOrdinal.app ⦋0⦌ = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  rw [hj, hc]
  erw [stdSimplex.map_id, Category.id_comp]
  rfl

/-- In every twisted degree, a point of the comparison evaluates the actual
edge of diagrams on the whole indexing simplex, not just on its vertices. -/
theorem rightTransformationsToEnd_point_app (t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E)
    (d : SimplexCategoryᵒᵖ) (z : (twistedArrow K ⊗ (Δ[0] : SSet.{u})).obj d) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0]
      (t ≫ rightTransformationsToEnd Z E)).val.app d z =
      ((ihom.ev K).app C).app (twistedArrowOrdinal.op.obj d)
        (z.1, (SSet.const (Y := twistedArrow ((ihom K).obj C))
          (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge).app d z.2) := by
  rw [overcategoryEndFamily_of_test Z E t (overcategoryArrows Z E) rfl]
  change ((ihom.ev K).app C).app (twistedArrowOrdinal.op.obj d)
    (z.1, (t ≫ overcategoryArrows Z E).app d z.2) = _
  rw [overcategoryArrows, pointOvercategoryToTwistedArrow_rightVertex]

/-- On any original arrow, the comparison evaluates the uncurried edge of
the right mapping space on the original indexing edge. -/
theorem rightTransformationsToEnd_edgeAt
    (s : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E) (b : K _⦋1⦌) :
    MappingEnd.edgeAt (s ≫ rightTransformationsToEnd Z E) b =
      ((ihom.ev K).app C).app (op ⦋1⦌)
        (b, (rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E)
          (SSet.yonedaEquiv s)).edge) := by
  refine (rightTransformationsToEnd_point_app Z E s (op ⦋0⦌)
    (b, stdSimplex.obj₀Equiv.symm 0)).trans ?_
  let e := (rightMappingSpaceVertexEquiv (diagramVertex Z) (diagramVertex E)
    (SSet.yonedaEquiv s)).edge
  change ((ihom.ev K).app C).app (op ⦋1⦌)
    (b, SSet.yonedaEquiv (X := twistedArrow ((ihom K).obj C)) (n := ⦋0⦌) (SSet.const e)) = _
  rw [SSet.yonedaEquiv_const]

end
end HigherToposTheory.WeakExponentialLimit
