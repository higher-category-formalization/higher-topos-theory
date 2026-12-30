module

public import HigherToposTheory.Chapter1.SingularHomotopyGroupComparison
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Pointed-set homotopy group comparison for realized Kan complexes

For any Kan complex `K`, the CG realization unit `K ⟶ cgSingular.obj (cgGeometricRealization.obj K)`
is a geometric weak equivalence between Kan complexes and therefore induces a group isomorphism
`kanRealizationUnitMulEquiv` on simplicial homotopy groups `π_{n+1}`.

Composing with `singularHomotopyGroupEquiv` yields a pointed-set equivalence
`kanRealizationHomotopyGroupEquiv K n x : SimplicialHomotopyGroup K (n + 1) x ≃ π_ (n + 1) |K| (realizedVertex x)`
preserving the neutral element `1`. This is a pointed-set bijection (`Equiv`), not a `MulEquiv`.
-/

public section

open CategoryTheory Simplicial SSet Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (isIso_toKanHomotopyCategory_map_iff_of_kan
  toKanHomotopyCategory)
open scoped Topology

universe u

namespace HigherToposTheory

noncomputable section

/-- The CG singular complex of any compactly generated weakly Hausdorff space is a Kan complex. -/
theorem kanComplex_cgSingular (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (cgSingular.obj Y).KanComplex := by
  let e := cgSingularIso.app Y
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))

/-- Under the CG realization unit `K ⟶ cgSingular.obj (cgGeometricRealization.obj K)`, a vertex
`x : K _⦋0⦌` maps to the singular vertex corresponding to `realizedVertex x`. -/
theorem singularVertexEquiv_cgUnit (K : SSet.{u}) (x : K _⦋0⦌) :
    TopologicalCategory.singularVertexEquiv (cgGeometricRealization.obj K)
      ((cgGeometricRealizationAdjunction.unit.app K).app (op ⦋0⦌) x) =
      realizedVertex x := by
  have h := singularAdjoint_realizedVertex (cgGeometricRealizationAdjunction.unit.app K) x
  have hid : singularAdjoint (cgGeometricRealizationAdjunction.unit.app K) =
      ContinuousMap.id |K| := by
    change cgContinuousMap ((cgGeometricRealizationAdjunction.homEquiv K
      (cgGeometricRealization.obj K)).symm (cgGeometricRealizationAdjunction.unit.app K)) = _
    rw [Adjunction.homEquiv_symm_unit]
    exact congrArg TopCat.Hom.hom (cgForgetToTop.map_id (cgGeometricRealization.obj K))
  rw [hid] at h
  exact h.symm

/-- For any Kan complex `K`, the CG realization unit
`K ⟶ cgSingular.obj (cgGeometricRealization.obj K)` induces a group isomorphism on
simplicial homotopy groups `π_{n+1}`. -/
def kanRealizationUnitMulEquiv (K : SSet.{u}) [K.KanComplex]
    [(cgSingular.obj (cgGeometricRealization.obj K)).KanComplex]
    (n : ℕ) (x : K _⦋0⦌) :
    SimplicialHomotopyGroup K (n + 1) x ≃*
      SimplicialHomotopyGroup (cgSingular.obj (cgGeometricRealization.obj K)) (n + 1)
        ((cgGeometricRealizationAdjunction.unit.app K).app (op ⦋0⦌) x) := by
  let η : K ⟶ cgSingular.obj (cgGeometricRealization.obj K) :=
    cgGeometricRealizationAdjunction.unit.app K
  have hwe : simplicialGeometricWeakEquivalences η := cgGeometricRealization_unit_weakEquivalence K
  have hiso : IsIso (toKanHomotopyCategory.map η) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map η).mp hwe
  have hinv := (isIso_toKanHomotopyCategory_map_iff_of_kan η).mp hiso
  exact MulEquiv.ofBijective
    (SimplicialHomotopyGroup.mapMonoidHom (n := n) η _ rfl)
    (SimplicialHomotopyGroup.map_bijective_of_hasSimplicialHomotopyInverse hinv _ rfl)

private theorem equivCast_pi_one {n : ℕ} {X : Type*} [TopologicalSpace X] {p q : X}
    (h : p = q) : Equiv.cast (congrArg (fun z => π_ (n + 1) X z) h) 1 = 1 := by
  subst h
  rfl

/-- Pointed-set equivalence between the simplicial homotopy group `π_{n+1}(K, x)` of a Kan
complex `K` and Mathlib's topological homotopy group `π_{n+1}(|K|, realizedVertex x)`.
This is a pointed-set bijection preserving `1`, not a `MulEquiv`. -/
def kanRealizationHomotopyGroupEquiv (K : SSet.{u}) [K.KanComplex] (n : ℕ) (x : K _⦋0⦌) :
    SimplicialHomotopyGroup K (n + 1) x ≃ π_ (n + 1) |K| (realizedVertex x) := by
  letI : (cgSingular.obj (cgGeometricRealization.obj K)).KanComplex :=
    kanComplex_cgSingular (cgGeometricRealization.obj K)
  let e₁ := (kanRealizationUnitMulEquiv K n x).toEquiv
  let e₂ := singularHomotopyGroupEquiv n (cgGeometricRealization.obj K)
    ((cgGeometricRealizationAdjunction.unit.app K).app (op ⦋0⦌) x)
  let e₃ : π_ (n + 1) (cgGeometricRealization.obj K).obj
      (TopologicalCategory.singularVertexEquiv (cgGeometricRealization.obj K)
        ((cgGeometricRealizationAdjunction.unit.app K).app (op ⦋0⦌) x)) ≃
      π_ (n + 1) |K| (realizedVertex x) :=
    Equiv.cast (congrArg (fun z : |K| => π_ (n + 1) |K| z) (singularVertexEquiv_cgUnit K x))
  exact e₁.trans (e₂.trans e₃)

/-- `kanRealizationHomotopyGroupEquiv` preserves the neutral element `1`. -/
theorem kanRealizationHomotopyGroupEquiv_one (K : SSet.{u}) [K.KanComplex] (n : ℕ) (x : K _⦋0⦌) :
    kanRealizationHomotopyGroupEquiv K n x 1 = 1 := by
  let : (cgSingular.obj (cgGeometricRealization.obj K)).KanComplex :=
    kanComplex_cgSingular (cgGeometricRealization.obj K)
  have h1 : (kanRealizationUnitMulEquiv K n x) 1 = 1 := map_one _
  have h2 := singularHomotopyGroupEquiv_one n (cgGeometricRealization.obj K)
    ((cgGeometricRealizationAdjunction.unit.app K).app (op ⦋0⦌) x)
  change Equiv.cast (congrArg (fun z : |K| => π_ (n + 1) |K| z) (singularVertexEquiv_cgUnit K x))
    (singularHomotopyGroupEquiv n (cgGeometricRealization.obj K) _
      ((kanRealizationUnitMulEquiv K n x) 1)) = 1
  rw [h1, h2]
  exact equivCast_pi_one (singularVertexEquiv_cgUnit K x)

end

end HigherToposTheory
