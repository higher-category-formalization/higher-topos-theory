module

public import HigherToposTheory.Chapter1.RealizedKanComparison
public import HigherToposTheory.Chapter4.Necklaces
public import HigherToposTheory.Chapter4.WeakExponentialLimit.Evaluation
public import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Right transformations restricted to a spine

For the right-transformation side of
[Gepner–Haugseng–Nikolaus, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16),
precomposition along an inner-anodyne inclusion induces a trivial Kan fibration on the
right mapping spaces of the original diagrams. We use the map with its target vertices
identified with the vertices of the restricted diagrams, as in `rightTransformationsRestrict`.
The all-unit-bead necklace gives the inclusion of the spine.
-/

public section

set_option autoImplicit false

open CategoryTheory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

/-- On the right mapping spaces of the original diagrams, inner-anodyne restriction has
RLP against all monomorphisms. The endpoint identifications are the ones for precomposition. -/
theorem rlp_monomorphisms_rightTransformationPrecomp {A B C : SSet.{u}} [C.Quasicategory]
    {i : A ⟶ B} (hi : innerAnodyneExtensions i) (Z E : B ⟶ C) :
    (monomorphisms SSet.{u}).rlp
      (rightMappingSpaceMapTo ((pre i).app C) (diagramVertex Z) (diagramVertex E)
        (functionSpaceVertexEquiv_pre i Z) (functionSpaceVertexEquiv_pre i E)) := by
  let p := (pre i).app C
  let x := diagramVertex Z
  let y := diagramVertex E
  have hBook := HigherToposTheory.rlp_monomorphisms_rightMappingSpaceMap hi.rlp_pre x y
  let e := HigherToposTheory.rightMappingSpaceIso x y
  let e' := HigherToposTheory.rightMappingSpaceIso (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)
  have hShared : (monomorphisms SSet.{u}).rlp
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap p x y) := by
    apply ((monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso e.hom _).mp
    rw [← HigherToposTheory.rightMappingSpaceIso_naturality p x y]
    exact comp_mem _ _ _ hBook (rlp_of_isIso _ e'.hom)
  unfold rightMappingSpaceMapTo
  exact comp_mem _ _ _ hShared (rlp_of_isIso _ _)

/-- The same restriction map has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_rightTransformationPrecomp
    {A B C : SSet.{u}} [C.Quasicategory] {i : A ⟶ B} (hi : innerAnodyneExtensions i)
    (Z E : B ⟶ C) :
    HasSimplicialHomotopyInverse
      (rightMappingSpaceMapTo ((pre i).app C) (diagramVertex Z) (diagramVertex E)
        (functionSpaceVertexEquiv_pre i Z) (functionSpaceVertexEquiv_pre i E)) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_rightTransformationPrecomp hi Z E)

/-- Restriction along the spine of the standard `n`-simplex is a geometric weak equivalence
on the right mapping spaces. The spine is the necklace with `n` consecutive unit beads,
whose ambient simplex has dimension `(List.replicate n 1).sum = n`. -/
theorem simplicialGeometricWeakEquivalences_rightTransformationPrecomp_spine
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (Z E : (Δ[(List.replicate n 1).sum] : SSet.{u}) ⟶ C) :
    simplicialGeometricWeakEquivalences
      (rightMappingSpaceMapTo ((pre (necklaceSubcomplex (List.replicate n 1)).ι).app C)
        (diagramVertex Z) (diagramVertex E)
        (functionSpaceVertexEquiv_pre (necklaceSubcomplex (List.replicate n 1)).ι Z)
        (functionSpaceVertexEquiv_pre (necklaceSubcomplex (List.replicate n 1)).ι E)) :=
  simplicialGeometricWeakEquivalences_of_homotopyInverse
    (hasSimplicialHomotopyInverse_rightTransformationPrecomp
      (innerAnodyneExtensions_necklaceSubcomplex_ι _) Z E)

end HigherToposTheory.WeakExponentialLimit
