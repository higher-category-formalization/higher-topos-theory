module

public import HigherToposTheory.Chapter7.EventualSingularCubeExtension
public import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter1.GridSimplexComparison
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Contractibility of a filtered singular colimit

The tower of pointed fibers in HTT Warning 7.2.2.31 (April 2017, printed
p. 737) has a separate eventual nullhomotopy for each pointed class.
A finite cube boundary in the filtered colimit already occurs at one
stage. The previous extension result supplies a filler at a later stage,
which gives a strict filler back in the colimit.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

private theorem weaklyContractible_of_cube_fillers {K : SSet.{u}} [K.KanComplex]
    (v : (Δ[0] : SSet.{u}) ⟶ K)
    (fill : ∀ (j : ℕ) (a : (simplicialCubeBoundary (j + 1) : SSet.{u}) ⟶ K),
      ∃ g : simplicialCube (j + 1) ⟶ K, (simplicialCubeBoundary (j + 1)).ι ≫ g = a) :
    IsWeaklyContractible K := by
  suffices IsHomotopyTruncated (-2) K by
    simpa only [IsHomotopyTruncated, ite_eq_left (le_refl _)] using this
  apply (isHomotopyTruncated_iff_exists_simplex_extension (-2)).2
  rintro (_ | j) _ a
  · have hi : IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    exact ⟨v, hi.hom_ext _ _⟩
  let p := stdSimplex.isTerminalObj₀.from K
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration p := (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have hc : HasLiftingProperty (simplicialCubeBoundary (j + 1)).ι p := by
    constructor
    intro f g sq
    obtain ⟨d, hd⟩ := fill j f
    exact ⟨⟨d, hd, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have hl := hasLiftingProperty_of_kanClass_pair (boundary (j + 1)).ι
    (simplicialCubeBoundary (j + 1)).ι p (simplicialCubeBoundaryToSimplexBoundary _)
    (simplicialCubeToSimplex _) (simplicialCubeBoundaryToSimplexBoundary_ι _).symm
    (simplicialCubeBoundaryToSimplexBoundary_isIso_kanClass _)
    (simplicialCubeToSimplex_isIso_kanClass _) hc
  let sq : CommSq a (boundary (j + 1)).ι p (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- In a small filtered diagram of spaces, suppose each point eventually
joins the designated point at a later stage, and each based cubical class
eventually becomes null. The colimit of the actual singular complexes is
weakly contractible. The chosen points need not be compatible. -/
theorem isWeaklyContractible_colimit_singular_of_eventually_null
    {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    (F : J ⥤ TopCat.{u}) (b : ∀ n, F.obj n)
    (h₀ : ∀ (n : J) (x : F.obj n), ∃ (m : J) (e : n ⟶ m), Joined (F.map e x) (b m))
    (hk : ∀ (n : J) (j : ℕ) (a : GenLoop (Fin j) (F.obj n) (b n)),
      ∃ (m : J) (e : n ⟶ m), GenLoop.Homotopic (postcomposeGenLoop (F.map e).hom a) GenLoop.const) :
    IsWeaklyContractible (colimit (F ⋙ TopCat.toSSet)) := by
  let D := F ⋙ TopCat.toSSet
  let : (colimit D).KanComplex := kanComplex_colimit_of_filtered D
    fun n ↦ singularSet_kanComplex (F.obj n)
  obtain ⟨n⟩ := CategoryTheory.IsFiltered.nonempty (C := J)
  let v : (Δ[0] : SSet.{u}) ⟶ D.obj n :=
    (sSetTopAdj.homEquiv _ (F.obj n)) (TopCat.ofHom (ContinuousMap.const _ (b n)))
  refine weaklyContractible_of_cube_fillers (v ≫ colimit.ι D n) ?_
  intro j a
  obtain ⟨i, f, rfl⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit D) a
  obtain ⟨m, e, g, hg⟩ := eventually_exists_singular_cube_extension F b h₀ hk i j f
  refine ⟨g ≫ colimit.ι D m, ?_⟩
  change _ ≫ g ≫ colimit.ι D m = f ≫ colimit.ι D i
  rw [← Category.assoc, hg, Category.assoc]
  exact congrArg (f ≫ ·) (colimit.w D e)

end HigherToposTheory
