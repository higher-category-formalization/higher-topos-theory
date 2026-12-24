module

public import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter1.SpacesComponents

/-!
# Strict simplices of the simplicial nerve

Let `C` be a simplicial category. A chain of `n` composable morphisms of `C` gives an `n`-simplex of
the simplicial nerve of `C` (`ordinaryChainSimplex`). We prove that a simplex `F` of the nerve,
regarded as a simplicial functor on the thickening of `[n]`, comes from such a chain if all its maps
on morphism spaces are constant in every simplicial degree
(`exists_ordinaryChainSimplex_eq`). This makes it possible to recognize strict triangles in the
∞-category of spaces.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : ℕ}

private abbrev thickObj (i : Fin (n + 1)) : SimplicialThickening (ULift.{v} (Fin (n + 1))) := ⟨⟨i⟩⟩

private abbrev thickPath {i j : Fin (n + 1)} (h : i ≤ j) : thickObj.{v} i ⟶ thickObj j :=
  thickeningEndpointPath (ULift.up i) (ULift.up j) (ULift.up_le.2 h)

private theorem thickeningFunctorHom_congr
    {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
    (h : ∀ (i j : SimplicialThickening (ULift.{v} (Fin (n + 1)))) (m)
      (p q : (i ⟶[SSet.{v}] j).obj m), (F.map i j).app m p = (F.map i j).app m q)
    {i j : SimplicialThickening (ULift.{v} (Fin (n + 1)))} (p q : i ⟶ j) :
    thickeningFunctorHom F p = thickeningFunctorHom F q := by
  apply (eHomEquiv SSet.{v}).injective
  rw [eHomEquiv_thickeningFunctorHom, eHomEquiv_thickeningFunctorHom]
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro x
  exact h _ _ _ _ _

private theorem thickeningFunctorHom_id
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
    (i : SimplicialThickening (ULift.{v} (Fin (n + 1)))) :
    thickeningFunctorHom F (𝟙 i) = 𝟙 _ := by
  apply (eHomEquiv SSet.{v}).injective
  rw [eHomEquiv_thickeningFunctorHom, eHomEquiv_id, eHomEquiv_id, F.map_id]

/-- A simplex of the simplicial nerve is the image of a chain of morphisms if its maps of morphism
spaces are constant. -/
theorem exists_ordinaryChainSimplex_eq
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
    (h : ∀ (i j : SimplicialThickening (ULift.{v} (Fin (n + 1)))) (m)
      (p q : (i ⟶[SSet.{v}] j).obj m), (F.map i j).app m p = (F.map i j).app m q) :
    ∃ c : ComposableArrows C n, ordinaryChainSimplex c = F := by
  let c : ComposableArrows C n :=
    { obj i := F.obj (thickObj i)
      map f := thickeningFunctorHom F (thickPath (leOfHom f))
      map_id i := (thickeningFunctorHom_congr h _ _).trans (thickeningFunctorHom_id F _)
      map_comp f g := (thickeningFunctorHom_congr h _ _).trans (thickeningFunctorHom_comp F _ _) }
  have ho (i) : (ordinaryChainSimplex c).obj i = F.obj i := ordinaryChainSimplex_obj c i
  refine ⟨c, EnrichedFunctor.ext SSet.{v} ho fun i j ↦ ?_⟩
  by_cases hij : i.as.down ≤ j.as.down
  · refine (Category.comp_id _).trans ((ordinaryChainSimplex_map c i j hij).trans ?_)
    refine (congrArg (toUnit _ ≫ ·) (eHomEquiv_thickeningFunctorHom F _)).trans ?_
    apply SSet.hom_ext
    intro m
    apply ConcreteCategory.hom_ext
    intro x
    exact h _ _ _ _ _
  · exact (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge hij)).hom_ext _ _

end

end HigherToposTheory
