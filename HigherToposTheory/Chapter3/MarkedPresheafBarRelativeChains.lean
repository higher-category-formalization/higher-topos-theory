module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
public import HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFactorization
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (d : SimplexCategoryᵒᵖ) (n : ℕ)

/-- A chain in the smaller label and the original two endpoints of
the evaluated extension, using the unrestricted initial Hom and the
original final marked coefficient. -/
abbrev MarkedBarRelativeChain :=
  Σ a : ComposableArrows (degreeCat B d) n, ((x ⟶[SSet.{u}] i.obj a.left).obj d) ×
    ((F.diagram.presheaf.value (i.obj (a.obj (Fin.last n)))).obj d)

namespace MarkedBarRelativeChain

variable {i F x d n} (a : MarkedBarRelativeChain i F x d n)

/-- Read a relative chain as an original label word in the full category. -/
def toFull : MarkedBarNativeChain F x d n :=
  ⟨a.1 ⋙ degreeFunctor i d, a.2.1, a.2.2⟩

local notation "v" => a.toFull.augmentationValue

private def factorization (r : Fin (n + 1)) :
    MarkedBarRelativeFactorization i F x d v :=
  ⟨a.1.obj r, (a.toFull.factorization r).arrow, (a.toFull.factorization r).value,
    (a.toFull.factorization r).augmentation⟩

private def factorizationMap {r s : Fin (n + 1)} (f : r ⟶ s) :
    a.factorization r ⟶ a.factorization s := by
  let h := leOfHom f
  change MarkedBarRelativeFactorization.Hom (a.factorization r) (a.factorization s)
  refine ⟨a.1.map f, ?_⟩
  rw [show f = homOfLE h from Subsingleton.elim _ _]
  exact (show MarkedBarEvaluationFiber.Hom (a.toFull.factorization r) (a.toFull.factorization s)
    from a.toFull.factorizationMap h).property

/-- The initial connector and final coefficient force all the relative
factorization data at every intermediate vertex of the original word. -/
def toRelativeEvaluation :
    ComposableArrows (MarkedBarRelativeFactorization i F x d v) n where
  obj := a.factorization
  map f := a.factorizationMap f
  map_id r := by
    apply Subtype.ext
    exact a.1.map_id r
  map_comp f g := by
    apply Subtype.ext
    exact a.1.map_comp f g

/-- This relative chain construction agrees with the actual full
evaluated bar chain under the original label map. -/
theorem toRelativeEvaluation_full :
    a.toRelativeEvaluation ⋙ MarkedBarRelativeFactorization.toFullFunctor ⋙
      Sigma.incl a.toFull.augmentationValue = a.toFull.toEvaluation := by
  refine barEvaluationFunctor_ext F x (fun _ ↦ rfl) (fun _ ↦ rfl) (fun r s f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg (a.1 ⋙ degreeFunctor i d).map (Subsingleton.elim f (homOfLE (leOfHom f)))

end MarkedBarRelativeChain

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
