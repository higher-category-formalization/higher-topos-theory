module

public import HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment

/-!
# Maps into the enriched Hom of coherent diagrams

Yoneda evaluation identifies maps from any simplicial parameter into the
original enriched Hom with transformations carrying that parameter.
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPresheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {F G : SimplicialPresheaf B}
variable {K : SSet.{u}}

private def simplexUnit (d : SimplexCategoryᵒᵖ) : (stdSimplex.{u}.obj d.unop).obj d :=
  stdSimplex.objEquiv.symm (𝟙 _)

private theorem yonedaEquiv_evalUnit {X : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (k : X.obj d) : (SSet.yonedaEquiv.symm k).app d (simplexUnit d) = k := by
  rw [simplexUnit, yonedaEquiv_symm_app_objEquiv_symm, op_id, X.map_id]
  rfl

private theorem yonedaEquiv_symm_map {X : SSet.{u}} {d e : SimplexCategoryᵒᵖ}
    (f : d ⟶ e) (k : X.obj d) :
    SSet.yonedaEquiv.symm (X.map f k) = SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm k := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (congrArg (X.map f) (Equiv.apply_symm_apply SSet.yonedaEquiv k)).symm.trans
    (SSet.yonedaEquiv_naturality f.unop _)

private theorem simplexUnit_map {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) :
    (stdSimplex.{u}.obj d.unop).map f (simplexUnit d) =
      (stdSimplex.{u}.map f.unop).app e (simplexUnit e) := by
  rw [stdSimplex.map_apply, simplexUnit, Equiv.apply_symm_apply, Category.comp_id]
  exact (SSet.yonedaEquiv_map f.unop).symm

namespace ParameterizedTransformation

private theorem reparameterize_comp {K₀ K₁ K₂ : SSet.{u}} (a : ParameterizedTransformation F G K₂)
    (f : K₀ ⟶ K₁) (g : K₁ ⟶ K₂) :
    (a.reparameterize g).reparameterize f = a.reparameterize (f ≫ g) := by
  apply ParameterizedTransformation.ext
  funext x
  simp only [reparameterize, whiskerLeft_comp, Category.assoc]

private def toMapping (a : ParameterizedTransformation F G K) : K ⟶ enrichedMapping F G where
  app d := ↾(fun k ↦ a.reparameterize (SSet.yonedaEquiv.symm k))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro k
    change a.reparameterize (SSet.yonedaEquiv.symm (K.map f k)) =
      (a.reparameterize (SSet.yonedaEquiv.symm k)).reparameterize (stdSimplex.map f.unop)
    rw [yonedaEquiv_symm_map, reparameterize_comp]

private def readMapping (m : K ⟶ enrichedMapping F G) : ParameterizedTransformation F G K where
  app x :=
    { app d := ↾(fun ⟨v, k⟩ ↦ ((m.app d k).app x).app d ⟨v, simplexUnit d⟩)
      naturality d e f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨v, k⟩
        have h := ConcreteCategory.congr_hom (m.naturality f) k
        change m.app e (K.map f k) = (m.app d k).reparameterize (stdSimplex.map f.unop) at h
        change ((m.app e (K.map f k)).app x).app e ⟨(F.value x).map f v, simplexUnit e⟩ =
          (G.value x).map f (((m.app d k).app x).app d ⟨v, simplexUnit d⟩)
        rw [h]
        change ((m.app d k).app x).app e
          ⟨(F.value x).map f v, (stdSimplex.map f.unop).app e (simplexUnit e)⟩ = _
        rw [← simplexUnit_map]
        exact ConcreteCategory.congr_hom (((m.app d k).app x).naturality f) ⟨v, simplexUnit d⟩ }
  naturality x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v, k⟩
    exact (m.app d k).naturality_app x y d f v (simplexUnit d)

/-- Maps from an arbitrary parameter into the actual enriched Hom are the
parameterized enriched transformations on that parameter. -/
def mappingHomEquiv : ParameterizedTransformation F G K ≃ (K ⟶ enrichedMapping F G) where
  toFun := toMapping
  invFun := readMapping
  left_inv a := by
    apply ParameterizedTransformation.ext
    funext x
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, k⟩
    change (a.app x).app d ⟨v, (SSet.yonedaEquiv.symm k).app d (simplexUnit d)⟩ = _
    rw [yonedaEquiv_evalUnit]
  right_inv m := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro k
    apply ParameterizedTransformation.ext
    funext x
    apply SSet.hom_ext
    intro e
    apply ConcreteCategory.hom_ext
    rintro ⟨v, j⟩
    let f : e.unop ⟶ d.unop := stdSimplex.objEquiv j
    have he : (SSet.yonedaEquiv.symm k).app e j = K.map f.op k := by
      rw [← stdSimplex.objEquiv.symm_apply_apply j, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    have h := ConcreteCategory.congr_hom (m.naturality f.op) k
    change m.app e (K.map f.op k) = (m.app d k).reparameterize (stdSimplex.map f) at h
    change ((m.app e ((SSet.yonedaEquiv.symm k).app e j)).app x).app e ⟨v, simplexUnit e⟩ =
      ((m.app d k).app x).app e ⟨v, j⟩
    rw [he, h]
    change ((m.app d k).app x).app e ⟨v, (stdSimplex.map f).app e (simplexUnit e)⟩ = _
    have hj : (stdSimplex.map f).app e (simplexUnit e) = j :=
      (SSet.yonedaEquiv_map f).trans (stdSimplex.objEquiv.symm_apply_apply j)
    rw [hj]


/-- The representing map evaluates a family on each original simplex. -/
theorem mappingHomEquiv_app (a : ParameterizedTransformation F G K)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) :
    (mappingHomEquiv a).app d k = a.reparameterize (SSet.yonedaEquiv.symm k) := by rfl

/-- Precomposition of parameter maps agrees with restricting the family. -/
theorem mappingHomEquiv_reparameterize {L : SSet.{u}} (a : ParameterizedTransformation F G L) (f : K ⟶ L) :
    mappingHomEquiv (a.reparameterize f) = f ≫ mappingHomEquiv a := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro k
  change (a.reparameterize f).reparameterize (SSet.yonedaEquiv.symm k) =
    a.reparameterize (SSet.yonedaEquiv.symm (f.app d k))
  rw [reparameterize_comp, SSet.yonedaEquiv_symm_comp]


end ParameterizedTransformation

end

end HigherToposTheory.SimplicialPresheaf
