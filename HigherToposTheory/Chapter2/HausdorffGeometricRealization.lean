module

public import HigherToposTheory.Chapter1.CGGeometricRealization
public import HigherToposTheory.Chapter1.RealizationHausdorff

/-!
# Geometric realization and singular complexes in compactly generated Hausdorff spaces

In [HTT Example 2.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=93)
the simplex weight in compactly generated Hausdorff spaces gives the usual realization
and singular complex. Lift the existing realization through the Hausdorff full subcategory
and use the ordinary standard-simplex comparison to identify the weight on all simplex maps.
The ordinary Kan extension then gives the Kan extension in the full subcategory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The Hausdorff objects among the compactly generated weakly Hausdorff spaces. -/
def hausdorffProperty : ObjectProperty (CompactlyGeneratedWeakHausdorff.{u}) :=
  fun X ↦ T2Space (cgForgetToTop.obj X)

/-- Compactly generated Hausdorff spaces with all continuous maps. -/
abbrev CompactlyGeneratedHausdorff := hausdorffProperty.{u}.FullSubcategory

/-- Inclusion into compactly generated weakly Hausdorff spaces. -/
abbrev cghInclusion : CompactlyGeneratedHausdorff.{u} ⥤ CompactlyGeneratedWeakHausdorff.{u} :=
  hausdorffProperty.ι

/-- The underlying spaces and continuous maps. -/
abbrev cghForgetToTop : CompactlyGeneratedHausdorff.{u} ⥤ TopCat.{u} :=
  cghInclusion ⋙ cgForgetToTop

/-- Every continuous map between the underlying spaces is a morphism in the full subcategory. -/
def cghForgetToTopFullyFaithful : cghForgetToTop.{u}.FullyFaithful :=
  hausdorffProperty.fullyFaithfulι.comp cgForgetToTopFullyFaithful

instance (X : CompactlyGeneratedHausdorff.{u}) : T2Space (cghForgetToTop.obj X) := X.property

/-- Ordinary geometric realization with its compactly generated Hausdorff structure. -/
def cghGeometricRealization : SSet.{u} ⥤ CompactlyGeneratedHausdorff.{u} :=
  hausdorffProperty.lift cgGeometricRealization t2Space_realization

/-- The underlying realization agrees with the ordinary realization on spaces and maps. -/
def cghGeometricRealizationForgetIso : cghGeometricRealization.{u} ⋙ cghForgetToTop ≅ SSet.toTop :=
  cgGeometricRealizationForgetIso

/-- The cosimplicial weight of topological simplices, presented by realized representables. -/
abbrev cghSimplex : SimplexCategory ⥤ CompactlyGeneratedHausdorff.{u} :=
  SSet.stdSimplex ⋙ cghGeometricRealization

/-- The weight agrees naturally with the barycentric topological simplices. -/
def cghSimplexForgetIso : cghSimplex.{u} ⋙ cghForgetToTop ≅ SimplexCategory.toTop :=
  SSet.toTopSimplex

instance (n : SimplexCategory) : CompactSpace (cghForgetToTop.obj (cghSimplex.{u}.obj n)) :=
  compactSpace_realization (SSet.stdSimplex.obj n)

private def cghRealizationPointwise :
    (LeftExtension.mk cghGeometricRealization.{u} (𝟙 cghSimplex.{u})).IsPointwiseLeftKanExtension := by
  haveI : SSet.toTop.{u}.IsLeftKanExtension (𝟙 (SSet.stdSimplex.{u} ⋙ SSet.toTop)) := by
    rw [← SSet.toTopSimplex.{u}.hom_inv_id]
    infer_instance
  letI := cghForgetToTopFullyFaithful.{u}.full
  letI := cghForgetToTopFullyFaithful.{u}.faithful
  intro X
  apply isColimitOfReflects cghForgetToTop
  have h := Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension SSet.toTop.{u}
    (𝟙 (SSet.stdSimplex.{u} ⋙ SSet.toTop))
  refine IsColimit.ofIsoColimit (h X) (Cocone.ext (Iso.refl _) ?_)
  intro j
  change (𝟙 _ ≫ SSet.toTop.map j.hom) ≫ 𝟙 _ =
    SSet.toTop.map (𝟙 _ ≫ j.hom)
  simp only [Category.id_comp, Category.comp_id]

/-- The realization is the left Kan extension of the topological weight along the
standard simplicial simplices. Its unit is the identity in the realized presentation. -/
instance cghGeometricRealization_isLeftKanExtension :
    cghGeometricRealization.{u}.IsLeftKanExtension (𝟙 cghSimplex.{u}) :=
  cghRealizationPointwise.isLeftKanExtension

/-- Singular simplices are morphisms out of the topological simplex weight. -/
def cghSingular : CompactlyGeneratedHausdorff.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} cghSimplex

/-- Realization and the actual restricted Yoneda singular functor form an adjunction. -/
@[no_expose]
def cghGeometricRealizationAdjunction : cghGeometricRealization.{u} ⊣ cghSingular.{u} :=
  have : uliftYoneda.{u}.HasPointwiseLeftKanExtension cghSimplex.{u} :=
    cghRealizationPointwise.hasPointwiseLeftKanExtension
  have : cghGeometricRealization.{u}.IsLeftKanExtension (L := uliftYoneda.{u})
      (𝟙 cghSimplex.{u}) := cghGeometricRealization_isLeftKanExtension
  Presheaf.restrictedULiftYonedaAdjunction.{0} (𝟙 cghSimplex.{u})

private def cghSingularEquiv (X : CompactlyGeneratedHausdorff.{u}) (n : SimplexCategoryᵒᵖ) :
    (cghSingular.obj X).obj n ≃ (TopCat.toSSet.obj (cghForgetToTop.obj X)).obj n :=
  Equiv.ulift.trans (cghForgetToTopFullyFaithful.homEquiv.trans
    ((cghSimplexForgetIso.app n.unop).homFromEquiv.trans Equiv.ulift.symm))

/-- The singular complex of a compactly generated Hausdorff space is its ordinary singular set. -/
@[no_expose]
def cghSingularIso : cghSingular.{u} ≅ cghForgetToTop ⋙ TopCat.toSSet :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun n ↦ (cghSingularEquiv X n).toIso) (by
      intro n m f
      apply ConcreteCategory.hom_ext
      intro a
      apply ULift.ext
      change SSet.toTopSimplex.inv.app m.unop ≫
        cghForgetToTop.map (cghSimplex.map f.unop ≫ a.down) =
          SimplexCategory.toTop.map f.unop ≫
            (SSet.toTopSimplex.inv.app n.unop ≫ cghForgetToTop.map a.down)
      rw [Functor.map_comp]
      exact SSet.toTopSimplex.inv.naturality_assoc f.unop (cghForgetToTop.map a.down) |>.symm))
    (by
      intro X Y f
      ext1 n
      apply ConcreteCategory.hom_ext
      intro a
      apply ULift.ext
      change SSet.toTopSimplex.inv.app n.unop ≫ cghForgetToTop.map (a.down ≫ f) =
        (SSet.toTopSimplex.inv.app n.unop ≫ cghForgetToTop.map a.down) ≫ cghForgetToTop.map f
      rw [Functor.map_comp]
      exact (Category.assoc _ _ _).symm)

/-- In each degree the singular comparison forgets the morphism and precomposes with
the canonical map from the barycentric simplex to the realized representable. -/
theorem cghSingularIso_hom_app_app_down (X : CompactlyGeneratedHausdorff.{u})
    (n : SimplexCategoryᵒᵖ) (a : (cghSingular.obj X).obj n) :
    (((cghSingularIso.hom.app X).app n) a).down =
      cghSimplexForgetIso.inv.app n.unop ≫ cghForgetToTop.map a.down := by
  rfl

/-- Under the singular comparison the Hausdorff realization unit is the ordinary unit. -/
theorem cghGeometricRealization_unit_toSSet (X : SSet.{u}) :
    cghGeometricRealizationAdjunction.unit.app X ≫ cghSingularIso.hom.app
      (cghGeometricRealization.obj X) = sSetTopAdj.unit.app X := by
  have : uliftYoneda.{u}.HasPointwiseLeftKanExtension cghSimplex.{u} :=
    cghRealizationPointwise.hasPointwiseLeftKanExtension
  have : cghGeometricRealization.{u}.IsLeftKanExtension (L := uliftYoneda.{u})
      (𝟙 cghSimplex.{u}) := cghGeometricRealization_isLeftKanExtension
  ext1 n
  apply ConcreteCategory.hom_ext
  intro a
  apply ULift.ext
  have h := Presheaf.restrictedULiftYonedaAdjunction_unit_app_app.{0} (𝟙 cghSimplex.{u}) X a
  change (((cghSingularIso.hom.app (cghGeometricRealization.obj X)).app n)
    ((cghGeometricRealizationAdjunction.unit.app X).app n a)).down =
    ((sSetTopAdj.unit.app X).app n a).down
  rw [cghSingularIso_hom_app_app_down, sSetTopAdj_unit_app_app_down]
  calc
    _ = cghSimplexForgetIso.inv.app n.unop ≫ cghForgetToTop.map
        (𝟙 _ ≫ cghGeometricRealization.map (SSet.yonedaEquiv.symm a)) :=
      congrArg (fun x : (cghSingular.obj (cghGeometricRealization.obj X)).obj n ↦
        cghSimplexForgetIso.inv.app n.unop ≫ cghForgetToTop.map x.down) h
    _ = _ := by
      change SSet.toTopSimplex.inv.app n.unop ≫
        SSet.toTop.map (𝟙 _ ≫ SSet.yonedaEquiv.symm a) = _
      rw [Category.id_comp]

end

end HigherToposTheory
