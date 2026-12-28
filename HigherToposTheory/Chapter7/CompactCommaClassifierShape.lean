module

public import HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
import all HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
public import HigherToposTheory.Chapter7.RelativeDegreeCoreSiteChange
import all HigherToposTheory.Chapter7.RelativeDegreeCoreSiteChange
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter7.ToposSpaceTensoring

/-! The actual simplicial shape of internal left fibrations is read in the
original degree-core classifier by reversing each degree ordinal. -/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev DegreeIndex := (AsSmall.{u} SimplexCategory)ᵒᵖ

private abbrev reversedDegreeIndex : DegreeIndex.{u} ⥤ DegreeIndex.{u} :=
  ((AsSmall.down (C := SimplexCategory)) ⋙ SimplexCategory.rev ⋙ AsSmall.up).op

/-- The internal diagram shape mapped to the opposite degree index with the
order in each simplex reversed. -/
def compactCommaClassifierDegreeShape : (simplexCategoryNerve.{u}).op ⟶ nerve ((AsSmall.{u} SimplexCategory)ᵒᵖ) :=
  (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap reversedDegreeIndex.{u}

/-- The literal last-vertex edge of the strict degree-core classifier. -/
def compactCommaClassifierLastVertex (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ nerve ((AsSmall.{u} SimplexCategory)ᵒᵖ) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op)

set_option backward.isDefEq.respectTransparency false in
/-- The initial-vertex condition of internal left fibrations is the
last-vertex comparison of the reversed degree-core classifier. -/
theorem initialVertex_comp_compactCommaClassifierDegreeShape (n : ℕ) :
    InternalLeftFibration.initialVertex n ≫ compactCommaClassifierDegreeShape.{u} =
      compactCommaClassifierLastVertex n := by
  let f := AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (0 : Fin (n + 1)))
  let e : (nerve (AsSmall.{u} SimplexCategory)).Edge (nerveVertex (AsSmall.up.obj ⦋0⦌))
      (nerveVertex (AsSmall.up.obj ⦋n⦌)) :=
    Edge.mk (ComposableArrows.mk₁ f) (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have hRev : reverseNerveChain (AsSmall.{u} SimplexCategory) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ f.op :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hf : reversedDegreeIndex.{u}.map f.op =
      (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).op := by
    apply Quiver.Hom.unop_inj
    change AsSmall.up.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) = _
    rfl
  change SSet.yonedaEquiv.symm (opEdge e).edge ≫
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap reversedDegreeIndex.{u}) = _
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  simp only [Equiv.apply_symm_apply, compactCommaClassifierLastVertex]
  change (nerveMap reversedDegreeIndex.{u}).app (op ⦋1⦌)
    ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋1⦌)
      (opObjEquiv.symm (ComposableArrows.mk₁ f))) = _
  rw [nerveOpIso_inv_app, hRev]
  change (ComposableArrows.mk₁ f.op) ⋙ reversedDegreeIndex.{u} = _
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hf

/-- Read the original full arrow over the actual internal diagram shape
and the same walking arrow. -/
def compactCommaClassifierArrowShape :
    (simplexCategoryNerve.{u}).op ⊗ (Δ[1] : SSet.{u}) ⟶
      nerve ((AsSmall.{u} SimplexCategory)ᵒᵖ × Fin 2) :=
  (compactCommaClassifierDegreeShape.{u} ⊗ₘ (stdSimplex.isoNerve.{u} 1).hom) ≫
    nerveProdComparison DegreeIndex.{u} _ ≫ nerveMap ((𝟭 DegreeIndex.{u}).prod intervalDown.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The strict time-one restriction of the actual diagram arrow shape is the
unpointed index after the same reversal of the degree shape. -/
theorem compactCommaClassifierArrowShape_timeOne :
    (ι₁ : (simplexCategoryNerve.{u}).op ⟶ (simplexCategoryNerve.{u}).op ⊗ Δ[1]) ≫
      compactCommaClassifierArrowShape.{u} =
        compactCommaClassifierDegreeShape.{u} ≫ nerveMap (unpointedDegreeCoreIndex.{u}) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let k := compactCommaClassifierDegreeShape.{u}.app (op ⦋n⦌) x
  let t : Fin (n + 1) ⥤ ULift.{u} (Fin 2) := (Functor.const _).obj (ULift.up 1)
  change (k.prod' t) ⋙ ((𝟭 DegreeIndex.{u}).prod intervalDown.{u}) =
    k ⋙ unpointedDegreeCoreIndex.{u}
  exact CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) (fun _ _ _ ↦ by
    apply Prod.hom_ext
    · simp [unpointedDegreeCoreIndex]
    · exact Subsingleton.elim _ _)

/-- Currying the original site and shape presents the whole classifier
as a family of arrows in the actual presheaf diagram category. -/
def parameterizedCompactCommaPresheafDiagramArrow {S X : SSet.{u + 1}}
    (c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}) :
    (Δ[1] : SSet.{u + 1}) ⊗ X ⟶
      functorSimplicialSet (simplexCategoryNerve.{u + 1}).op (functorSimplicialSet S spaces.{u}) :=
  let K := (simplexCategoryNerve.{u + 1}).op
  let T := (Δ[1] : SSet.{u + 1})
  let a := lift (fst S (K ⊗ (T ⊗ X))) (snd S _ ≫ snd K _ ≫ snd T X)
  let b := lift (snd S _ ≫ fst K _) (snd S _ ≫ snd K _ ≫ fst T X)
  curry (curry (lift (a ≫ (opFunctorCompOpFunctorIso.app (S ⊗ X)).inv)
    (b ≫ compactCommaClassifierArrowShape.{u + 1}) ≫ c))


private abbrev DiagramShape := (simplexCategoryNerve.{u}).op

private def presheafDiagramEndpoint {X : SSet.{u}} : X ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
  ι₁ ≫ (β_ X (Δ[1] : SSet.{u})).hom

private def presheafDiagramEndpointMap {S X : SSet.{u}} :
    S ⊗ (DiagramShape.{u} ⊗ X) ⟶
      (S ⊗ X).op.op ⊗ nerve DegreeIndex.{u} :=
  lift ((lift (fst S _) (snd S _ ≫ snd DiagramShape.{u} X)) ≫
      (opFunctorCompOpFunctorIso.app (S ⊗ X)).inv)
    (snd S _ ≫ fst DiagramShape.{u} X ≫ compactCommaClassifierDegreeShape.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem parameterizedCompactCommaPresheafDiagramArrow_endpoint
    {S X : SSet.{u + 1}}
    (c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}) :
    (presheafDiagramEndpoint (X := X)) ≫ parameterizedCompactCommaPresheafDiagramArrow c =
      curry (curry (presheafDiagramEndpointMap ≫
        ((S ⊗ X).op.op ◁ nerveMap (unpointedDegreeCoreIndex.{u + 1})) ≫ c)) := by
  let K := DiagramShape.{u + 1}
  let T := (Δ[1] : SSet.{u + 1})
  let j := presheafDiagramEndpoint (X := X)
  let a := lift (fst S (K ⊗ (T ⊗ X))) (snd S _ ≫ snd K _ ≫ snd T X)
  let b := lift (snd S _ ≫ fst K _) (snd S _ ≫ snd K _ ≫ fst T X)
  change j ≫ curry (curry (lift (a ≫ (opFunctorCompOpFunctorIso.app (S ⊗ X)).inv)
    (b ≫ compactCommaClassifierArrowShape.{u + 1}) ≫ c)) = _
  rw [← curry_natural_left, ← curry_natural_left]
  congr 2

/-- The fixed presheaf-valued coefficient diagram read from the small original
index classifier in the actual internal diagram shape. -/
def compactCommaPresheafClassifierDiagram {S : SSet.{u + 1}}
    (c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}) :
    (simplexCategoryNerve.{u + 1}).op ⟶ functorSimplicialSet S spaces.{u} :=
  curry (((opFunctorCompOpFunctorIso.app S).inv ⊗ₘ compactCommaClassifierDegreeShape.{u + 1}) ≫ c₀)

set_option backward.isDefEq.respectTransparency false in
/-- The family of actual presheaf diagram arrows has constant target up to
natural equivalence, with the same fixed coefficient diagram. -/
theorem areHomotopic_parameterizedCompactCommaPresheafDiagramArrow_target
    {S X : SSet.{u + 1}}
    {c₀ : S.op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ) ⟶ spaces.{u}}
    {c : (S ⊗ X).op.op ⊗ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ × Fin 2) ⟶ spaces.{u}}
    (h : AreHomotopic (((S ⊗ X).op.op ◁ nerveMap (unpointedDegreeCoreIndex.{u + 1})) ≫ c)
      ((opFunctor.map (opFunctor.map (fst S X)) ▷ nerve ((AsSmall.{u + 1} SimplexCategory)ᵒᵖ)) ≫ c₀)) :
    AreHomotopic ((ι₁ ≫ (β_ X (Δ[1] : SSet.{u + 1})).hom) ≫
      parameterizedCompactCommaPresheafDiagramArrow c)
      (SSet.const (functorSimplicialSetVertexEquiv _ _ |>.symm (compactCommaPresheafClassifierDiagram c₀))) := by
  let K := DiagramShape.{u + 1}
  let k := opFunctor.map (opFunctor.map (fst S X))
  let φ := compactCommaClassifierDegreeShape.{u + 1}
  let e := (opFunctorCompOpFunctorIso.app S).inv
  have hMap : presheafDiagramEndpointMap (S := S) (X := X) ≫ (k ▷ nerve DegreeIndex.{u + 1}) =
      (S ◁ fst K X) ≫ (e ⊗ₘ φ) := by
    apply CartesianMonoidalCategory.hom_ext
    · have he : (opFunctorCompOpFunctorIso.app (S ⊗ X)).inv ≫ k = fst S X ≫ e :=
        opFunctorCompOpFunctorIso.inv.naturality (fst S X) |>.symm
      simp only [presheafDiagramEndpointMap, Category.assoc, whiskerRight_fst,
        tensorHom_fst, whiskerLeft_fst_assoc, he, lift_fst_assoc]
      rfl
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro x
      rfl
  change AreHomotopic (presheafDiagramEndpoint ≫ _) _
  rw [parameterizedCompactCommaPresheafDiagramArrow_endpoint]
  let : (functorSimplicialSet S spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have h' := h.comp_left (presheafDiagramEndpointMap (S := S) (X := X))
  simp only [← Category.assoc] at h'
  rw [hMap] at h'
  simp only [Category.assoc] at h'
  have h'' := (areHomotopic_curry_iff _ _).2 h'
  rw [curry_natural_left] at h''
  have h''' := (areHomotopic_curry_iff _ _).2 h''
  let g := compactCommaPresheafClassifierDiagram c₀
  let z := (functorSimplicialSetVertexEquiv _ _).symm g
  let p := stdSimplex.isTerminalObj₀.from X
  have h0 : curry (fst K (Δ[0] : SSet.{u + 1}) ≫ g) = SSet.const z := by
    apply uncurry_injective
    rw [uncurry_curry, ToposSpaceTensoring.uncurry_const_functorVertex]
  have hConst : curry (fst K X ≫ g) = SSet.const z := by
    calc
      _ = p ≫ curry (fst K (Δ[0] : SSet.{u + 1}) ≫ g) := by
        rw [← curry_natural_left, whiskerLeft_fst_assoc]
      _ = _ := by rw [h0, SSet.comp_const]
  change AreHomotopic _ (curry (fst K X ≫ g)) at h'''
  rw [hConst] at h'''
  exact h'''

end
end HigherToposTheory
