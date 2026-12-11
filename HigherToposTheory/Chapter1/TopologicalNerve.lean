module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import HigherToposTheory.Chapter1.TopologicalCategories
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# The topological nerve

In HTT Definition 1.1.5.5, the topological nerve is the simplicial nerve of
the singular enrichment. Each topological standard simplex is compact
Hausdorff. Its functor of maps into a compactly generated weakly Hausdorff
space is representable in that category and so preserves the chosen
products there. The resulting monoidal singular functor transports the
enriched identities and composition.
-/

@[expose] public section

open CategoryTheory Limits Opposite Convexity
open CategoryTheory.EnrichedCategory
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- The underlying spaces and continuous maps of CG. -/
def cgForgetToTop : CompactlyGeneratedWeakHausdorff.{u} ⥤ TopCat.{u} :=
  (ObjectProperty.ι _ : CompactlyGeneratedWeakHausdorff.{u} ⥤
    CompactlyGenerated.{u, u}) ⋙ CompactlyGenerated.compactlyGeneratedToTop

private def cgForgetToTopFullyFaithful : cgForgetToTop.{u}.FullyFaithful :=
  (fullyFaithfulInducedFunctor _).comp CompactlyGenerated.fullyFaithfulCompactlyGeneratedToTop

private def cgSimplex : SimplexCategory ⥤ CompactlyGeneratedWeakHausdorff.{u} where
  obj n :=
    haveI : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
    haveI : T2Space (SimplexCategory.toTop.{u}.obj n) :=
      inferInstanceAs (T2Space (ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))))
    haveI : UCompactlyGeneratedSpace.{u} (SimplexCategory.toTop.{u}.obj n) :=
      inferInstanceAs
        (UCompactlyGeneratedSpace.{u} (ULift.{u} (StdSimplex ℝ (Fin (n.len + 1)))))
    ⟨⟨SimplexCategory.toTop.{u}.obj n⟩,
      isWeakHausdorff_of_t2 (SimplexCategory.toTop.{u}.obj n)⟩
  map f := ObjectProperty.homMk ⟨SimplexCategory.toTop.{u}.map f⟩
  map_id n := by
    apply cgForgetToTopFullyFaithful.map_injective
    exact SimplexCategory.toTop.{u}.map_id n
  map_comp f g := by
    apply cgForgetToTopFullyFaithful.map_injective
    exact SimplexCategory.toTop.{u}.map_comp f g

/-- The singular functor using the standard topological simplices as CG objects. -/
@[no_expose]
def cgSingular : CompactlyGeneratedWeakHausdorff.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} cgSimplex.{u}

/-- Evaluation of the singular functor in each degree is representable in CG. -/
instance : PreservesLimitsOfSize.{v, w} cgSingular.{u} := by
  apply preservesLimits_of_evaluation
  intro n
  change PreservesLimitsOfSize.{v, w} (coyoneda.obj (op (cgSimplex.obj n.unop)) ⋙ uliftFunctor.{0})
  infer_instance

private def cgSingularEquiv (X : CompactlyGeneratedWeakHausdorff.{u}) (n : SimplexCategoryᵒᵖ) :
    (cgSingular.obj X).obj n ≃ (TopCat.toSSet.obj (cgForgetToTop.obj X)).obj n :=
  Equiv.ulift.trans <| cgForgetToTopFullyFaithful.homEquiv.trans Equiv.ulift.symm

/-- The CG singular functor agrees naturally with the singular set of the underlying space. -/
@[no_expose]
def cgSingularIso : cgSingular.{u} ≅ cgForgetToTop ⋙ TopCat.toSSet :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun n ↦ (cgSingularEquiv X n).toIso) (by intros; rfl))
    (by intros; ext n ⟨f⟩; rfl)

/-- The canonical monoidal structure uses preservation of the chosen finite products. -/
instance : cgSingular.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- Keep the objects of the topological category and take the singular complexes of its homs. -/
abbrev singularEnrichment (C : TopologicalCategory.{u, v}) :=
  TransportEnrichment cgSingular.{u} C

/-- The induced hom objects agree with the ordinary singular sets of the actual topological homs. -/
def singularEnrichmentHomIso (C : TopologicalCategory.{u, v}) (X Y : singularEnrichment C) :
    (X ⟶[SSet.{u}] Y) ≅
      TopCat.toSSet.obj (cgForgetToTop.obj
        ((show C from X) ⟶[CompactlyGeneratedWeakHausdorff.{u}] (show C from Y))) :=
  cgSingularIso.app _

/-- The topological nerve, obtained by taking the simplicial nerve of the singular
enrichment (HTT Definition 1.1.5.5). -/
def topologicalNerve (C : TopologicalCategory.{u, v}) : SSet.{max u v} :=
  CategoryTheory.SimplicialNerve (ForgetEnrichment SSet.{u} (singularEnrichment C))

end

end HigherToposTheory
