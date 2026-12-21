module

public import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
public import HigherToposTheory.Chapter1.TopologicalNerve
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter1.TopologicalNerve
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import HigherToposTheory.Chapter1.GeometricHomotopyEnrichment
import LeanFormalizations.Quasicategories.EnrichedJoinExtension
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Nerves of ordinary categories with discrete enrichment

[HTT Example 1.1.5.8, printed p. 22](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=40)
(April 9, 2017).

For the constant simplicial enrichment of a small category, the Book identifies simplicial
functors out of the thickened simplices with composable chains, and hence the simplicial nerve
with the ordinary nerve (`discreteSimplicialNerveIso`).

For the topological statement, give each hom set the discrete topology. Every singular
simplex of a discrete space is constant, because the topological simplex is connected. So the
simplicial functor that sends an arrow to its constant singular simplices is the identity on
objects and an isomorphism on hom objects. Postcomposition with it is therefore a bijection on
simplices of the simplicial nerves, and the topological nerve of the discrete enrichment is the
ordinary nerve as well.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite Functor.LaxMonoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open TopologicalCategory (discreteTopologicalCategory discreteSpace)

noncomputable section

local notation "S" => cgSingular
local notation "V" => CompactlyGeneratedWeakHausdorff

/-- The lax monoidal laws of the singular functor on composites of points. -/
private theorem singular_comp {A B T : CompactlyGeneratedWeakHausdorff.{u}}
    (p : 𝟙_ V ⟶ A) (q : 𝟙_ V ⟶ B) (m : A ⊗ B ⟶ T) :
    ε S ≫ (S).map ((λ_ (𝟙_ V)).inv ≫ (p ⊗ₘ q) ≫ m) =
      (λ_ (𝟙_ SSet.{u})).inv ≫ ((ε S ≫ (S).map p) ⊗ₘ (ε S ≫ (S).map q)) ≫
        μ S A B ≫ (S).map m := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ε_tensorHom_comp_μ_assoc,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Functor.map_comp]

variable (C : Type u) [SmallCategory C]

/-- Each arrow of `C`, regarded as the vertex of the singular complex of its discrete hom space
at the point given by that arrow. -/
@[expose] def discreteSingularVertexFunctor :
    C ⥤ ForgetEnrichment SSet.{u} (singularEnrichment (discreteTopologicalCategory C)) where
  obj x := ForgetEnrichment.of SSet.{u}
    (show singularEnrichment (discreteTopologicalCategory C) from x)
  map {x y} f := ForgetEnrichment.homOf SSet.{u}
    (X := (show singularEnrichment (discreteTopologicalCategory C) from x))
    (Y := (show singularEnrichment (discreteTopologicalCategory C) from y)) (ε S ≫ (S).map
    (cgHom (X := 𝟙_ V) (Y := (show discreteTopologicalCategory C from x) ⟶[V]
      (show discreteTopologicalCategory C from y)) (ContinuousMap.const _ f)))
  map_id x := ForgetEnrichment.homOf_eId SSet.{u}
    (C := singularEnrichment (discreteTopologicalCategory C)) x
  map_comp {x y z} f g := by
    rw [← ForgetEnrichment.homOf_comp]
    congr 1
    change _ = (λ_ _).inv ≫ (_ ⊗ₘ _) ≫ μ S _ _ ≫ (S).map
      (eComp V (show discreteTopologicalCategory C from x) y z)
    rw [← singular_comp]
    congr 2

/-- The simplicial functor from the constant enrichment to the singular enrichment of the
discrete topological category. It keeps the objects and sends each arrow to its constant
singular simplices. -/
@[expose] def discreteSingularComparison :
    discreteSimplicialCategory (Cat.of C) ⟶
      EnrichedCat.of SSet.{u} (singularEnrichment (discreteTopologicalCategory C)) :=
  ordinaryFunctorEnriched (discreteSingularVertexFunctor C)

/-- The comparison keeps the objects. -/
@[simp]
theorem discreteSingularComparison_obj (x : discreteSimplicialCategory (Cat.of C)) :
    (discreteSingularComparison C).obj x = x :=
  rfl

/-- On a simplex of degree `d` of a constant hom object, the comparison gives the degree `d`
simplex of the vertex at the given arrow. -/
theorem discreteSingularComparison_map_app (x y : discreteSimplicialCategory (Cat.of C))
    (d : SimplexCategoryᵒᵖ) (f : (show C from x) ⟶ (show C from y)) :
    ((discreteSingularComparison C).map x y).app d f =
      (ForgetEnrichment.homTo SSet.{u} ((discreteSingularVertexFunctor C).map f)).app d
        PUnit.unit :=
  rfl

/-- A point of the topological simplex. -/
private def simplexPoint (n : SimplexCategory) : (cgSimplex.{u}.obj n).obj :=
  ULift.up (Convexity.StdSimplex.single 0)

/-- Every singular simplex of a discrete space is constant. -/
private theorem singular_discrete_const {n : SimplexCategory} {X : Type u}
    (σ : cgSimplex.{u}.obj n ⟶ discreteSpace X) (t : (cgSimplex.{u}.obj n).obj) :
    cgContinuousMap σ t = cgContinuousMap σ (simplexPoint n) := by
  obtain ⟨t⟩ := t
  let g : Convexity.StdSimplex ℝ (Fin (n.len + 1)) → TopCat.discrete.obj X :=
    fun s ↦ cgContinuousMap σ (ULift.up s)
  have hg : Continuous g := (cgContinuousMap σ).continuous.comp continuous_uliftUp
  exact (isPreconnected_range hg).subsingleton (Set.mem_range_self t)
    (Set.mem_range_self (Convexity.StdSimplex.single 0))

/-- On hom objects the comparison is an isomorphism of simplicial sets. -/
theorem isIso_discreteSingularComparison_map (x y : discreteSimplicialCategory (Cat.of C)) :
    IsIso ((discreteSingularComparison C).map x y) := by
  change C at x y
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro f g h
    have e := congrArg (fun σ : (cgSingular.obj (discreteSpace (x ⟶ y))).obj d ↦
      cgContinuousMap σ.down (simplexPoint d.unop)) h
    exact e
  · intro σ
    refine ⟨cgContinuousMap σ.down (simplexPoint d.unop), ?_⟩
    apply ULift.ext
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro t
    exact (singular_discrete_const σ.down t).symm

/-- Postcomposition with the comparison is a bijection on simplices of the simplicial nerves.
The target is written as the topological nerve, which is its definition. -/
instance isIso_simplicialNerveFunctor_map_discreteSingularComparison :
    @IsIso SSet.{u} _ (simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C)))
      (topologicalNerve (discreteTopologicalCategory C))
      (simplicialNerveFunctor.map (discreteSingularComparison C)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro g h e
    exact (existsUnique_enrichedFactor (discreteSingularComparison C) (fun _ _ h ↦ h)
      (isIso_discreteSingularComparison_map C) (g.comp SSet.{u} (discreteSingularComparison C))
      (fun z ↦ ⟨g.obj z, rfl⟩)).unique rfl e.symm
  · intro F
    obtain ⟨g, hg, -⟩ := existsUnique_enrichedFactor (discreteSingularComparison C)
      (fun _ _ h ↦ h) (isIso_discreteSingularComparison_map C) F (fun z ↦ ⟨F.obj z, rfl⟩)
    exact ⟨g, hg⟩

/-- **HTT Example 1.1.5.8**, topological case: the topological nerve of a small category with
discrete hom spaces is its ordinary nerve. The isomorphism sends a composable chain to the
simplicial functor whose hom maps are constant at the singular simplices of the composites. -/
def discreteTopologicalNerveIso : nerve C ≅ topologicalNerve (discreteTopologicalCategory C) :=
  discreteSimplicialNerveIso C ≪≫ asIso (simplicialNerveFunctor.map (discreteSingularComparison C))

theorem discreteTopologicalNerveIso_hom :
    (discreteTopologicalNerveIso C).hom =
      nerveToDiscreteSimplicialNerve C ≫
        simplicialNerveFunctor.map (discreteSingularComparison C) := by
  rw [discreteTopologicalNerveIso, Iso.trans_hom, discreteSimplicialNerveIso_hom]
  rfl

end

end HigherToposTheory
