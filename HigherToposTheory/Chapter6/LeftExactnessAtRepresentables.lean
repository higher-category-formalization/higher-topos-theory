module

public import HigherToposTheory.Chapter6.CanonicalSheafProducts
public import HigherToposTheory.Chapter6.PreservedPullbackSquares
import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies

/-!
# Left exactness over representable presheaves

Let `C` be a small ∞-category with pullbacks and `F` a functor from presheaves on `C` to an
∞-category `X` with universal small colimits, and suppose that `F` preserves small colimits. If the
composite `C ⟶ X` of `F` with the Yoneda embedding preserves pullbacks, then `F` preserves the
pullback of every cospan `U ⟶ j(c) ⟵ V` over a representable presheaf
(`SiteSheaves.preservesPullbacksOver_of_printedYoneda`).

This is used for clause (1) of
[HTT, Proposition 6.2.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=617), in
`HigherToposTheory.Chapter6.CanonicalTopologyAdjoint`. It is the first step of a proof that `F` is
left exact, compare
[HTT, Proposition 6.1.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=580); a
corner which is not representable is not treated here.

## Route

If `U = j(x)` and `V = j(y)`, the cospan comes from `C`, since the Yoneda embedding is full, and its
pullback comes from `C`, since the Yoneda embedding preserves limits. Every presheaf is a colimit of
representable ones, over its density slice. So `PreservesPullbacksOver.of_isColimitDiagram` first
gives the case of any `V`, and then, by symmetry, the case of any `U`.

Private declarations of `SheavesOnDisjointFamilies` are used for the Yoneda embedding on homotopy
classes and for colimits of presheaves.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SiteSheaves

variable {C : SSet.{u}} [C.Quasicategory] {X : SSet.{u + 1}} [X.Quasicategory]
  {F : presheaves C ⟶ X}

/-- A functor `F` which preserves the images under `j` of the pullback squares of `A` preserves the
pullbacks of the cospans in the image of `j`. -/
private theorem preservesPullbacksOver_map {A D X : SSet.{u}} [A.Quasicategory] [D.Quasicategory]
    [X.Quasicategory] (hA : IsCartesianFibration (arrowEndpoint A 1)) {j : A ⟶ D} {F : D ⟶ X}
    (hj : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A, IsPullbackSquare σ → IsPullbackSquare (σ ≫ j))
    (hF : ∀ σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ A, IsPullbackSquare σ → IsPullbackSquare (σ ≫ j ≫ F))
    {x y c : A _⦋0⦌} (p : A.Edge x c) (q : A.Edge y c)
    {p' : D.Edge (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) c)}
    {q' : D.Edge (j.app (op ⦋0⦌) y) (j.app (op ⦋0⦌) c)}
    (hp : homMk (p.map j) = homMk p') (hq : homMk (q.map j) = homMk q') :
    PreservesPullbacksOver F p' q' := by
  obtain ⟨z, zx, zy, s, hs, h⟩ := exists_isPullbackSquare_isSquareWithSides hA p q
  exact PreservesPullbacksOver.of_isPullbackSquare_of_homMk_eq (hj s hs) (h.comp j)
    (by rw [Category.assoc]; exact hF s hs) hp hq

private theorem isPullbackSquare_comp_printedYonedaEmbedding
    (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (hσ : IsPullbackSquare σ) : IsPullbackSquare (C := presheaves C)
      (σ ≫ printedYonedaEmbedding C) :=
  (congrArg IsLimitDiagram (Category.assoc _ _ _)).mp
    (isLimitDiagram_printedYoneda_of_lifted (horn22LeftConeIsoSquare.hom ≫ σ) hσ)

private theorem preservesPullbacksOver_printedYonedaVertex
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hj : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F)) {x y c : C _⦋0⦌}
    (p : (presheaves C).Edge (printedYonedaVertex x) (printedYonedaVertex c))
    (q : (presheaves C).Edge (printedYonedaVertex y) (printedYonedaVertex c)) :
    PreservesPullbacksOver F p q := by
  have : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 ‹_›
  obtain ⟨p', hp⟩ := exists_homMk_yonedaEdge (homMk p)
  obtain ⟨q', hq⟩ := exists_homMk_yonedaEdge (homMk q)
  exact preservesPullbacksOver_map (isCartesianFibration_arrowEndpoint_lift hC)
    isPullbackSquare_comp_printedYonedaEmbedding hj (uliftEdge p') (uliftEdge q') hp hq

private theorem preservesPullbacksOver_of_eq {D X : SSet.{u}} {F : D ⟶ X} {a b b' c : D _⦋0⦌}
    {p : D.Edge a c} (h : b = b') (H : ∀ g : D.Edge b' c, PreservesPullbacksOver F p g)
    (g : D.Edge b c) : PreservesPullbacksOver F p g := by
  subst h
  exact H g

/-- **Left exactness over representable presheaves.** Let `C` be a small ∞-category with pullbacks,
`X` an ∞-category whose small colimits exist and are universal, and `F` a functor from presheaves on
`C` to `X` which preserves small colimits. If the composite of `F` with the Yoneda embedding
preserves pullbacks, then `F` preserves all pullbacks over a representable presheaf. -/
theorem preservesPullbacksOver_of_printedYoneda (hC : IsCartesianFibration (arrowEndpoint C 1))
    (hUniv : HasSmallUniversalColimits.{u + 1, u} X)
    (hColim : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ X),
      ∃ v, IsInfinityColimit d v)
    (hF : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (t : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ presheaves C),
        IsColimitDiagram t → IsColimitDiagram (t ≫ F))
    (hj : ∀ σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C,
      IsPullbackSquare σ → IsPullbackSquare (σ ≫ printedYonedaEmbedding C ≫ F)) {c : C _⦋0⦌}
    {U V : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge U (printedYonedaVertex c))
    (q : (presheaves C).Edge V (printedYonedaVertex c)) : PreservesPullbacksOver F p q := by
  -- Every presheaf is a colimit of representable ones.
  have key {U V : (presheaves C) _⦋0⦌} (p : (presheaves C).Edge U (printedYonedaVertex c))
      (q : (presheaves C).Edge V (printedYonedaVertex c))
      (h : ∀ (y : C _⦋0⦌) (g : (presheaves C).Edge (printedYonedaVertex y) (printedYonedaVertex c)),
        PreservesPullbacksOver F p g) : PreservesPullbacksOver F p q := by
    have := printedYonedaDensityIndex_degreewiseSmall C V
    refine PreservesPullbacksOver.of_isColimitDiagram (K := printedYonedaDensityIndex C V)
      (presheaves_universal (printedYonedaDensityIndex C V)).1 (presheaves_universal _)
      (fun d ↦ presheaves_exists_colimit d) (hUniv _) (fun d ↦ hColim _ d) (hF _)
      (printedYonedaDensityCone C V) (isColimitDiagram_printedYonedaDensityCone C V)
      (printedYonedaDensityCone_apex C V) fun k g ↦ ?_
    have hk : (simplicialJoinInl _ (Δ[0] : SSet.{u + 1}) ≫ printedYonedaDensityCone C V).app
        (op ⦋0⦌) k = printedYonedaVertex (printedYonedaDensityVertex k) := by
      refine (congrArg (fun m ↦ (ConcreteCategory.hom (m.app (op ⦋0⦌))) k)
        (printedYonedaDensityCone_diagram C V)).trans ?_
      rfl
    exact preservesPullbacksOver_of_eq hk (h _) g
  exact key p q fun y g ↦ (key g p fun x g' ↦
    preservesPullbacksOver_printedYonedaVertex hC hj g g').symm

end SiteSheaves

end

end HigherToposTheory
