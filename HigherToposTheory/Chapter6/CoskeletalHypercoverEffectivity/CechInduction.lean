module

public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.NerveIndex
public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
public import HigherToposTheory.Chapter4.PointwiseKanExtensionProduct
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
public import HigherToposTheory.Chapter4.RelativeColimitConeKan
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Colimit comparison in the Čech induction

The fibers of the augmented Čech family are colimit cones when the
corresponding arrows are effective epimorphisms. The product Kan extension
criterion then compares colimits of the augmented family and its restriction
to the unaugmented index.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The Čech nerve of an effective epimorphism onto a final object is an
actual geometric realization of its underlying simplicial object, with that
same object as its apex. -/
theorem cechRealization_of_effectiveEpimorphism_to_final {X : SSet.{u}} [X.Quasicategory]
    {a b : X _⦋0⦌} {f : X.Edge a b} (hf : IsEffectiveEpimorphism f)
    (hb : SimplicialMap.IsHFinal b) {V : AugmentedSimplicialObjectIn X}
    (hV : IsCechNerveOf V f) :
    IsGeometricRealization V.forget V ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv V.augmentationVertex) := by
  refine ⟨(isSimplicialResolution_iff_isGeometricRealization V).1
    (hf.isSimplicialResolution hV), ?_⟩
  change SimplicialMap.IsHFinal (SSet.yonedaEquiv (SSet.const augmentedEmptyVertex ≫ V))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hV.augmentation]
  exact hb

/-- A supplied colimit cone on the augmented family is colimiting if and
only if its actual restriction to the family of bases is colimiting. -/
theorem isColimitDiagram_iff_restrict_of_colimit_fibers
    {K T X : SSet.{u}} [K.Quasicategory] [T.Quasicategory] [X.Quasicategory]
    (F : simplicialJoin K (Δ[0] : SSet.{u}) ⊗ T ⟶ X)
    (hF : ∀ t : T _⦋0⦌, IsColimitDiagram (parameterFiber t (simplicialJoin K (Δ[0] : SSet.{u})) ≫ F))
    (c : simplicialJoin (simplicialJoin K (Δ[0] : SSet.{u}) ⊗ T) (Δ[0] : SSet.{u}) ⟶ X)
    (hc : simplicialJoinInl _ _ ≫ c = F) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (simplicialJoinBifunctor.map
        ((fullSubcategory _ (productFullProperty (rightConeBaseObjects K) T)).ι ×ₘ
          𝟙 (Δ[0] : SSet.{u})) ≫ c) := by
  let Q := simplicialJoin K (Δ[0] : SSet.{u})
  let P := rightConeBaseObjects K
  let p := terminal.from X
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration X).1 inferInstance
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : (simplicialJoin K (Δ[0] : SSet.{u})).Quasicategory :=
    quasicategory_simplicialJoin K (Δ[0] : SSet.{u})
  let : (simplicialJoin K (Δ[0] : SSet.{u}) ⊗ T).Quasicategory :=
    SSet.quasicategory_of_innerFibration (CartesianMonoidalCategory.snd _ T)
  have hExt := (isPointwiseRelativeLeftKanExtension_product_iff (T := T) P p F).2 (fun t ↦ by
    let Ft := parameterFiber t Q ≫ F
    let Ft₀ := simplicialJoinInl K Δ[0] ≫ Ft
    have he : (rightConeBaseIso K).inv ≫ Ft₀ = (fullSubcategory Q P).ι ≫ Ft := by
      rw [← Category.assoc, rightConeBaseIso_inv_diagram]
    change IsPointwiseRelativeLeftKanExtension P ((fullSubcategory Q P).ι ≫ Ft) p (Ft ≫ p) Ft
    rw [← he]
    exact (isPointwiseRelativeLeftKanExtension_rightCone_iff p Ft₀ (Ft ≫ p) Ft rfl rfl).2
      ((isRelativeColimitDiagram_terminal_iff Ft).2 (hF t)))
  exact (isColimitDiagram_iff_isRelativeColimit_of_isTerminal terminalIsTerminal p c).trans
    ((isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hExt c hc).trans
      (isColimitDiagram_iff_isRelativeColimit_of_isTerminal terminalIsTerminal p _).symm)

private abbrev AugOp := (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ
private abbrev SimplexOp := (AsSmall.{u} SimplexCategory)ᵒᵖ

private def pairCech : AugOp.{u} × SimplexOp.{u} ⥤ (AsSmall.{u} CechIndex)ᵒᵖ where
  obj x := op (AsSmall.up.obj (AsSmall.down.obj x.1.unop, AsSmall.down.obj x.2.unop))
  map f := (AsSmall.up.map (AsSmall.down.map f.1.unop, AsSmall.down.map f.2.unop)).op
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev columnIndex (m : SimplexCategory) : AugmentedSimplexCategory ⥤ CechIndex :=
  (𝟭 _).prod' ((CategoryTheory.Functor.const _).obj m)

/-- Evaluate the augmented family in its actual second-coordinate degree. -/
def cechColumn {X : SSet.{u}} (W : CechNerveIndex.{u} ⟶ X) (m : SimplexCategory) :
    AugmentedSimplicialObjectIn X :=
  nerveMap (liftedOp.{u} (columnIndex m)) ≫ W

/-- View the original augmented bisimplicial object as a family of right
cones in the augmentation direction. -/
def cechConeFamily {X : SSet.{u}} (W : CechNerveIndex.{u} ⟶ X) :
    simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⊗
      SemiSimplexCoskeletal.SimplexIndex.{u} ⟶ X :=
  (simplicialObjectAugmentationIso.hom ▷ _) ≫ nerveProdComparison AugOp.{u} SimplexOp.{u} ≫
    nerveMap pairCech.{u} ≫ W

private theorem cechConeFamily_fiber {X : SSet.{u}} (W : CechNerveIndex.{u} ⟶ X)
    (m : SimplexCategory) :
    parameterFiber (nerveVertex (op (AsSmall.up.obj m))) _ ≫ cechConeFamily W =
      augmentedSimplicialObjectConeEquiv X (cechColumn W m) := by
  rw [augmentedSimplicialObjectConeEquiv_apply, cechColumn]
  rw [cechConeFamily, ← Category.assoc]
  have hp : parameterFiber (nerveVertex (op (AsSmall.up.obj m))) _ ≫
      (simplicialObjectAugmentationIso.hom ▷ _) =
      simplicialObjectAugmentationIso.hom ≫
        parameterFiber (nerveVertex (op (AsSmall.up.obj m))) augmentedSimplicialObjectIndex := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [parameterFiber]
    · simp [parameterFiber, SSet.comp_const]
  rw [hp, Category.assoc]
  congr 1
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveMap_app]
  apply congrArg ((W.app (op ⦋d⦌)) : CechNerveIndex.{u} _⦋d⦌ → X _⦋d⦌)
  let w : (nerve AugOp.{u} ⊗ nerve SimplexOp.{u}) _⦋d⦌ :=
    (parameterFiber (nerveVertex (op (AsSmall.up.obj m))) augmentedSimplicialObjectIndex).app
      (op ⦋d⦌) x
  change ((nerveProdComparison AugOp.{u} SimplexOp.{u}).app (op ⦋d⦌) w) ⋙
    pairCech.{u} = x ⋙ liftedOp.{u} (columnIndex m)
  rw [nerveProdComparison_app]
  change (x.prod' ((CategoryTheory.Functor.const _).obj (op (AsSmall.up.obj m)))) ⋙
    pairCech.{u} = x ⋙ liftedOp.{u} (columnIndex m)
  rfl

/-- Colimits of the original augmented Čech family can be computed on its
unaugmented part once each degree is a Čech nerve of an effective epimorphism. -/
theorem isColimitDiagram_iff_restrict_cechConeFamily {X : SSet.{u}} [X.Quasicategory]
    (W : CechNerveIndex.{u} ⟶ X)
    (h : ∀ m : SimplexCategory, ∃ (a b : X _⦋0⦌) (f : X.Edge a b),
      IsCechNerveOf (cechColumn W m) f ∧ IsEffectiveEpimorphism f)
    (c : simplicialJoin (simplicialJoin (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ⊗
      SemiSimplexCoskeletal.SimplexIndex.{u}) (Δ[0] : SSet.{u}) ⟶ X)
    (hc : simplicialJoinInl _ _ ≫ c = cechConeFamily W) :
    IsColimitDiagram c ↔ IsColimitDiagram
      (simplicialJoinBifunctor.map
        ((fullSubcategory _ (productFullProperty
          (rightConeBaseObjects (simplexCategoryNerve.{u}).op)
          SemiSimplexCoskeletal.SimplexIndex.{u})).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory := quasicategory_op
  apply isColimitDiagram_iff_restrict_of_colimit_fibers (cechConeFamily W) _ c hc
  intro t
  obtain ⟨⟨⟨m⟩⟩, rfl⟩ := nerveVertex_surjective t
  obtain ⟨a, b, f, hW, hf⟩ := h m
  exact (cechConeFamily_fiber W m).symm ▸ hf.isSimplicialResolution hW

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
