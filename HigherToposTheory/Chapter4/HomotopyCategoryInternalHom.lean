module

public import HigherToposTheory.Chapter1.LocalizedKanMaps
public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import HigherToposTheory.Chapter4.PointedYonedaTransport

/-!
# Internal Homs in the homotopy category of spaces

[HTT Definition 4.4.4.4, p. 300](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=318)
applies the notion of a representable enriched functor over a closed monoidal category to the
homotopy category `H` of spaces. For a simplicial set `A` and a Kan complex `Y`, evaluation
`A ⊗ Y ^ A ⟶ Y` is universal in `H`: morphisms into a Kan complex are homotopy classes of
maps, and homotopies can be curried. Every object of `H` is the image of a Kan complex, so
tensoring with any object has a right adjoint.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open MonoidalClosed (curry uncurry)
open Functor.LaxMonoidal Functor.OplaxMonoidal
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory

/-- Evaluation on the function complex, as a morphism of `H`. -/
def geometricEvaluation (A Y : SSet.{u}) : (Q).obj A ⊗ (Q).obj ((ihom A).obj Y) ⟶ (Q).obj Y :=
  μ Q A ((ihom A).obj Y) ≫ (Q).map ((ihom.ev A).app Y)

/-- Precomposing evaluation with the image of a map is the image of its transpose. -/
theorem whiskerLeft_map_geometricEvaluation {A X Y : SSet.{u}} (f : X ⟶ (ihom A).obj Y) :
    (Q).obj A ◁ (Q).map f ≫ geometricEvaluation A Y = μ Q A X ≫ (Q).map (uncurry f) := by
  rw [geometricEvaluation, μ_natural_right_assoc, ← Functor.map_comp, MonoidalClosed.uncurry_eq]

/-- Evaluation is universal for maps into a Kan complex. -/
theorem bijective_whiskerLeft_geometricEvaluation (A Y : SSet.{u}) [Y.KanComplex]
    (X : SimplicialGeometricHomotopyCategory.{u}) :
    Function.Bijective (fun f : X ⟶ (Q).obj ((ihom A).obj Y) ↦
      (Q).obj A ◁ f ≫ geometricEvaluation A Y) := by
  have : (Q).EssSurj := Localization.essSurj Q simplicialGeometricWeakEquivalences
  have : ((ihom A).obj Y).KanComplex := inferInstance
  let T := (Q).objPreimage X
  let e : (Q).obj T ≅ X := (Q).objObjPreimageIso X
  constructor
  · intro f g h
    obtain ⟨f', hf⟩ := surjective_map_into_kan_of_geometric_localization Q (e.hom ≫ f)
    obtain ⟨g', hg⟩ := surjective_map_into_kan_of_geometric_localization Q (e.hom ≫ g)
    have h' : (Q).map (uncurry f') = (Q).map (uncurry g') := by
      apply (cancel_epi (μ Q A T)).1
      rw [← whiskerLeft_map_geometricEvaluation, ← whiskerLeft_map_geometricEvaluation, hf, hg,
        MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        Category.assoc]
      exact congrArg ((Q).obj A ◁ e.hom ≫ ·) h
    obtain ⟨K⟩ := (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).1 h'
    have K' := curryHomotopy K
    rw [MonoidalClosed.curry_uncurry, MonoidalClosed.curry_uncurry] at K'
    apply (cancel_epi e.hom).1
    rw [← hf, ← hg]
    exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 ⟨K'⟩
  · intro k
    obtain ⟨k', hk⟩ := surjective_map_into_kan_of_geometric_localization Q
      (δ Q A T ≫ (Q).obj A ◁ e.hom ≫ k)
    refine ⟨e.inv ≫ (Q).map (curry k'), ?_⟩
    change (Q).obj A ◁ (e.inv ≫ (Q).map (curry k')) ≫ geometricEvaluation A Y = k
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_map_geometricEvaluation,
      MonoidalClosed.uncurry_curry, hk, Functor.Monoidal.μ_δ_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, e.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

/-- Every object of `H` is the image of a Kan complex. -/
private theorem exists_kan_iso (Y : SimplicialGeometricHomotopyCategory.{u}) :
    ∃ K : SSet.{u}, K.KanComplex ∧ Nonempty ((Q).obj K ≅ Y) := by
  have : (Q).EssSurj := Localization.essSurj Q simplicialGeometricWeakEquivalences
  let T := (Q).objPreimage Y
  refine ⟨kanReplacement.obj T, kanComplex_kanReplacement T, ⟨?_⟩⟩
  have hT : simplicialGeometricWeakEquivalences (kanReplacementUnit.app T) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_kanReplacementUnit T)
  exact (Localization.isoOfHom Q simplicialGeometricWeakEquivalences _ hT).symm ≪≫
    (Q).objObjPreimageIso Y

private theorem isLeftAdjoint_tensorLeft_obj (A : SSet.{u}) :
    (tensorLeft ((Q).obj A)).IsLeftAdjoint := by
  have (Y : SimplicialGeometricHomotopyCategory.{u}) :
      HasTerminal (CostructuredArrow (tensorLeft ((Q).obj A)) Y) := by
    obtain ⟨K, hK, ⟨e⟩⟩ := exists_kan_iso Y
    let U : CostructuredArrow (tensorLeft ((Q).obj A)) Y :=
      CostructuredArrow.mk (Y := (Q).obj ((ihom A).obj K)) (geometricEvaluation A K ≫ e.hom)
    refine IsTerminal.hasTerminal (X := U) (IsTerminal.ofUniqueHom (fun Z ↦ ?_) fun Z m ↦ ?_)
    · let h := (bijective_whiskerLeft_geometricEvaluation A K Z.left).2 (Z.hom ≫ e.inv)
      exact CostructuredArrow.homMk h.choose (by
        have h' : (Q).obj A ◁ h.choose ≫ geometricEvaluation A K = Z.hom ≫ e.inv := h.choose_spec
        change (Q).obj A ◁ h.choose ≫ geometricEvaluation A K ≫ e.hom = Z.hom
        rw [← Category.assoc, h', Category.assoc, e.inv_hom_id]
        exact Category.comp_id _)
    · let h := (bijective_whiskerLeft_geometricEvaluation A K Z.left).2 (Z.hom ≫ e.inv)
      apply CostructuredArrow.hom_ext
      apply (bijective_whiskerLeft_geometricEvaluation A K Z.left).1
      refine Eq.trans ?_ h.choose_spec.symm
      have hm : (Q).obj A ◁ m.left ≫ geometricEvaluation A K ≫ e.hom = Z.hom :=
        CostructuredArrow.w m
      rw [← hm]
      simp
  exact isLeftAdjoint_of_costructuredArrowTerminals _

/-- The homotopy category `H` of spaces has internal Homs. -/
instance : MonoidalClosed SimplicialGeometricHomotopyCategory.{u} where
  closed A :=
    have h : (tensorLeft A).IsLeftAdjoint := by
      obtain ⟨K, -, ⟨e⟩⟩ := exists_kan_iso A
      have := isLeftAdjoint_tensorLeft_obj K
      exact Functor.isLeftAdjoint_of_iso ((tensoringLeft _).mapIso e)
    { rightAdj := (tensorLeft A).rightAdjoint
      adj := Adjunction.ofIsLeftAdjoint _ }

end

end HigherToposTheory
