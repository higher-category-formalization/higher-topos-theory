module

public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Ordinal thickening and the simplicial nerve

Mathlib's simplicial thickening uses the nerve of the poset of subsets of
the interval containing both endpoints, with union as composition
(HTT Definitions 1.1.5.1 and 1.1.5.3). We verify the empty downward mapping
object, the endpoint-vertex formula, and the cosimplicial structure in
Remark 1.1.5.4. The natural standard-simplex formula accounts for the
simplicial category case of Definition 1.1.5.5.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open CategoryTheory.EnrichedCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-- Simplicial categories with objects and hom simplices in the same universe. -/
abbrev SmallSimplicialCategory := EnrichedCat.{u, u + 1, u} SSet.{u}

/-- Morphisms are simplicial enriched functors. -/
instance : Category.{u} (SmallSimplicialCategory.{u}) where
  Hom C D := EnrichedFunctor SSet.{u} C D
  id C := EnrichedFunctor.id SSet.{u} C
  comp F G := EnrichedFunctor.comp SSet.{u} F G
  id_comp F := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.comp, EnrichedFunctor.id])
  comp_id F := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.comp, EnrichedFunctor.id])
  assoc F G H := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    simp [EnrichedFunctor.comp, Category.assoc])

/-- The ordinal thickening as a cosimplicial simplicial category (HTT Remark 1.1.5.4). -/
def cosimplicialThickening : SimplexCategory ⥤ SmallSimplicialCategory.{u} where
  obj n := EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.len + 1))))
  map f := SimplicialThickening.functor f.toOrderHom.uliftMap
  map_id _ := SimplicialThickening.functor_id _
  map_comp f g := SimplicialThickening.functor_comp f.toOrderHom.uliftMap g.toOrderHom.uliftMap

/-- The downward mapping simplicial set is empty (HTT Definition 1.1.5.1). -/
def simplicialThickening_isInitial_of_lt
    {J : Type u} [LinearOrder J] (i j : SimplicialThickening J) (h : j.as < i.as) :
    IsInitial (i ⟶[SSet.{u}] j) := by
  change IsInitial (nerve (i ⟶ j))
  apply CategoryTheory.Functor.isInitial
  intro n
  apply Classical.choice
  rw [Types.initial_iff_empty]
  exact ⟨fun f ↦ (not_le_of_gt h)
    (SimplicialThickening.Path.le (show SimplicialThickening.Path i.as j.as from f.obj 0))⟩

/-- The interval subset consisting of just its two endpoints. -/
def thickeningEndpointPath {J : Type u} [LinearOrder J] (i j : J) (h : i ≤ j) :
    SimplicialThickening.Path i j where
  I := {i, j}
  left := by simp
  right := by simp
  left_le k hk := by
    rcases Set.mem_insert_iff.mp hk with rfl | hj
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hj]
      exact h
  le_right k hk := by
    rcases Set.mem_insert_iff.mp hk with rfl | hj
    · exact h
    · rw [Set.mem_singleton_iff.mp hj]

/-- The actual map on hom simplices sends the endpoint vertex to the endpoint vertex
(HTT Remark 1.1.5.4). -/
theorem thickeningFunctor_endpointVertex {J K : Type u} [LinearOrder J] [LinearOrder K]
    (f : J →o K) (i j : J) (h : i ≤ j) :
    ((SimplicialThickening.functor f).map ⟨i⟩ ⟨j⟩).app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm (thickeningEndpointPath i j h)) =
      CategoryTheory.nerveEquiv.symm (thickeningEndpointPath (f i) (f j) (f.monotone h)) := by
  change (nerveMap (SimplicialThickening.functorMap f ⟨i⟩ ⟨j⟩)).app (op ⦋0⦌)
    (ComposableArrows.mk₀ (thickeningEndpointPath i j h)) =
    ComposableArrows.mk₀ (thickeningEndpointPath (f i) (f j) (f.monotone h))
  rw [nerveMap_app_mk₀]
  congr 1
  apply SimplicialThickening.Path.ext
  change f '' ({i, j} : Set J) = {f i, f j}
  rw [Set.image_insert_eq, Set.image_singleton]

/-- The standard-simplex formula for the simplicial nerve of a simplicial category
(HTT Definition 1.1.5.5). The object and hom universes can differ. -/
def simplicialNerveHomSimplexEquiv (C : Type u) [Category.{v} C]
    [SimplicialCategory C] (n : ℕ) :
    ((Δ[n] : SSet.{max u v}) ⟶ CategoryTheory.SimplicialNerve C) ≃
      EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C :=
  SSet.yonedaEquiv

/-- Precomposition with a simplex operator corresponds to precomposition with its
thickening. -/
theorem simplicialNerveHomSimplexEquiv_naturality (C : Type u) [Category.{v} C]
    [SimplicialCategory C] {m n : SimplexCategory} (α : m ⟶ n)
    (f : SSet.stdSimplex.obj n ⟶ CategoryTheory.SimplicialNerve C) :
    simplicialNerveHomSimplexEquiv C m.len (SSet.stdSimplex.map α ≫ f) =
      (SimplicialThickening.functor α.toOrderHom.uliftMap).comp SSet.{v}
        (simplicialNerveHomSimplexEquiv C n.len f) := by
  change SSet.yonedaEquiv (SSet.stdSimplex.map α ≫ f) =
    (CategoryTheory.SimplicialNerve C).map α.op (SSet.yonedaEquiv f)
  exact (SSet.yonedaEquiv_naturality α f).symm

/-- The simplicial nerve of a small simplicial category, functorial in the
enriched category. -/
def simplicialNerveFunctor : SmallSimplicialCategory.{u} ⥤ SSet.{u} :=
  CategoryTheory.yoneda ⋙
    (Functor.whiskeringLeft SimplexCategoryᵒᵖ SmallSimplicialCategory.{u}ᵒᵖ (Type u)).obj
      cosimplicialThickening.op

/-- The functorial construction agrees with the existing Mathlib nerve. -/
def simplicialNerveFunctorIso (C : Type u) [Category.{u} C] [SimplicialCategory C] :
    simplicialNerveFunctor.obj (EnrichedCat.of SSet.{u} C) ≅ CategoryTheory.SimplicialNerve C :=
  Iso.refl _

end

end HigherToposTheory
