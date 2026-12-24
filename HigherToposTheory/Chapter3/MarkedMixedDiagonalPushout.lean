module

public import HigherToposTheory.Chapter3.MarkedMixedRealizationFlatDiagonal
public import HigherToposTheory.Chapter3.MarkedPrisms
import all HigherToposTheory.Chapter3.MarkedMixedRealizationFlatDiagonal

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {U X : SimplicialObject SSet.{u}} (j : U ⟶ X)

/-- The diagonal marking is the union of the outer degeneracies and
all edges coming from the original core diagram. -/
def mixedDiagonalMarking : MarkedSSet.{u} where
  obj := markedBarDiagonalFunctor.obj X
  marked := (flatWeightedDiagonal X).marked ∪
    Set.range (fun e : (Δ[1] : SSet.{u}) ⟶ markedBarDiagonalFunctor.obj U ↦
      e ≫ markedBarDiagonalFunctor.map j)
  const_mem a := Or.inl ((flatWeightedDiagonal X).const_mem a)

/-- A map of simplicial spaces preserves the original outer degeneracies. -/
def flatWeightedDiagonalMap : flatWeightedDiagonal U ⟶ flatWeightedDiagonal X where
  hom := markedBarDiagonalFunctor.map j
  map_mem {e} he := by
    obtain ⟨a, ha⟩ := he
    refine ⟨(j.app d₀).app d₁ a, ?_⟩
    rw [SSet.yonedaEquiv_comp]
    change (X.map s₀).app d₁ ((j.app d₀).app d₁ a) =
      (j.app d₁).app d₁ (SSet.yonedaEquiv (X := markedBarDiagonalFunctor.obj U) e)
    rw [← ha]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality s₀) d₁) a).symm

/-- Enlarge the outer-degenerate marking to the sharp diagonal. -/
def flatWeightedDiagonalToSharp (U : SimplicialObject SSet.{u}) :
    flatWeightedDiagonal U ⟶ sharp.obj (markedBarDiagonalFunctor.obj U) :=
  (sharpHomEquiv _ _).symm (𝟙 _)

/-- The sharp diagonal of the original core contributes every one of
its edges to the final marking. -/
def mixedDiagonalCoreChart :
    sharp.obj (markedBarDiagonalFunctor.obj U) ⟶ mixedDiagonalMarking j :=
  ⟨markedBarDiagonalFunctor.map j, fun {e} _ ↦ Or.inr ⟨e, rfl⟩⟩

/-- The flat-weight realization of the full diagram contributes its
outer degeneracies to the final marking. -/
def mixedDiagonalFullChart :
    flatWeightedDiagonal X ⟶ mixedDiagonalMarking j :=
  ⟨𝟙 _, fun {e} h ↦ Or.inl (by simpa only [Category.comp_id] using h)⟩

/-- The two mixed diagonal blocks glue along the actual flat-weight core
block, with the original maps and the exact union of markings. -/
theorem isPushout_mixedDiagonalMarking :
    IsPushout (flatWeightedDiagonalToSharp U) (flatWeightedDiagonalMap j)
      (mixedDiagonalCoreChart j) (mixedDiagonalFullChart j) := by
  apply isPushout_of_isPushout_hom
  · change IsPushout (𝟙 _) (markedBarDiagonalFunctor.map j) (markedBarDiagonalFunctor.map j) (𝟙 _)
    exact IsPushout.of_horiz_isIso ⟨by simp only [Category.id_comp, Category.comp_id]⟩
  · intro e he
    rcases he with he | ⟨a, ha⟩
    · exact Or.inr (Or.inl ⟨e, he, Category.comp_id _⟩)
    · exact Or.inl ⟨a, trivial, ha⟩

end

end HigherToposTheory.MarkedSSet
