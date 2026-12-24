module

public import HigherToposTheory.Chapter5.TruncatedObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
public import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.InfinityToposPoints
public import HigherToposTheory.Chapter7.PresheafHomotopyDimension
public import HigherToposTheory.Chapter7.SkyscraperSheaves
public import HigherToposTheory.Chapter7.SpacesPointClasses
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import all HigherToposTheory.Chapter7.EilenbergMacLaneObjects
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Cohomology groups and cohomological dimension of an ∞-topos

Formalization of
[HTT Definitions 7.2.2.14 and 7.2.2.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747)
(April 9, 2017, printed pp. 729–730, PDF pp. 747–748), together with the functoriality and
commutative group structure of Remark 7.2.2.16, the homotopy-dimension bound of p. 730 (following
Remark 7.2.2.19), and concrete computations for the `∞`-topos `spaces`.

## Mathematical overview

Let `X` be an `∞`-topos, `t` a final object of `X`, and `n : ℕ`.

1. **Cohomology sets `H^n(X; K) = π₀ Map_X(1_X, K)` (Definition 7.2.2.14, underlying set)**:
   For any object `K` of `X` (in particular the target of an Eilenberg–MacLane object
   `p : 1_X ⟶ K` of degree `n`), `cohomologySet t K := π₀ (rightMappingSpace t K)` is canonically
   equivalent to `HomotopyCategory.mk t ⟶ HomotopyCategory.mk K` (`cohomologySetEquivHom`).
   It is functorial in `K`, invariant under equivalence of `t` and of `K`, and commutes with finite
   products (`cohomologySetProductEquiv`, Remark 7.2.2.16).
2. **Group and abelian group structure (Definition 7.2.2.14 & Remark 7.2.2.16)**:
   The homotopy category `X.HomotopyCategory` and the homotopy category
   `(eilenbergMacLaneObjects X n).HomotopyCategory` of Eilenberg–MacLane objects of degree `n` both
   have finite products, and target evaluation `emTargetFunctor X n` preserves finite products.
   Consequently:
   - Any group object (resp. commutative group object) `K` in `X.HomotopyCategory` equips
     `cohomologySet t K` with a canonical `Group` (resp. `CommGroup`) structure
     (`cohomologyGroup`, `cohomologyCommGroup`), functorial via `MonoidHom` and invariant under
     equivalence of `t` and isomorphism of `K` as a `MulEquiv`.
   - Every commutative group object `K` of `(eilenbergMacLaneObjects X n).HomotopyCategory` maps
     under `emTargetFunctor X n` to a commutative group object of `X.HomotopyCategory`, yielding a
     functor `emCohomologyGroupFunctor : CommGrp (h(EM_n(X))) ⥤ CommGrpCat`.
   - In degree `0`, every abelian group object `A : CommGrp (discreteObjectsCategory X)` is
     unconditionally an Eilenberg–MacLane object of degree `0`
     (`isEilenbergMacLaneObject_zero_of_commGrp`), giving
     `cohomologyZeroFunctor : CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat`.
   - In arbitrary degree `n`, any finite-product-preserving Eilenberg–MacLane functor
     `K : CommGrp (discreteObjectsCategory X) ⥤ (eilenbergMacLaneObjects X n).HomotopyCategory`
     (the output of Proposition 7.2.2.12 + Remark 7.2.2.13) induces a cohomology functor
     `cohomologyGroupFunctorOfEM : CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat`.
3. **Cohomological dimension `≤ n` (Definition 7.2.2.18 & p. 730)**:
   - `HasCohomologicalDimLE X hX t n` (`n : WithBot ℕ`, with `⊥` standing for `-1`) requires that
     for every `k : ℕ` with `n < k` and every abelian Eilenberg–MacLane object
     `K : CommGrp (h(EM_k(X)))`, the cohomology group `H^k(X; K)` is trivial (`Subsingleton`).
   - `HasStrongCohomologicalDimLE X t n` requires vanishing for all Eilenberg–MacLane objects of
     degree `k > n`. This adds nonabelian groups for `k = 1` and pointed objects for `k = 0`. It is
     not the condition of Remark 7.2.2.19, which uses coefficients defined up to inner automorphisms.
   - Every `∞`-topos of homotopy dimension `≤ n` has strong (hence abelian) cohomological dimension
     `≤ n` (`hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE`,
     `hasCohomologicalDimLE_of_hasHomotopyDimensionLE`).
4. **Computations for `spaces`**:
   - For every type `A`, `H^0(spaces; discreteKan A) ≃ A` (`cohomologySet_spaces_discreteKan_equiv`).
   - Every commutative group `A` defines a commutative group object of `h(EM_0(spaces))` with
     target `discreteKan A` (`discreteCommGrpToEMZero`), via the finite-product-preserving functor
     `pointedDiscreteEMZeroFunctor`.
   - `spaces` has strong and abelian cohomological dimension `≤ 0`
     (`hasStrongCohomologicalDimLE_zero_spaces`, `hasCohomologicalDimLE_zero_spaces`),
     and does **not** have cohomological dimension `≤ -1`
     (`not_hasCohomologicalDimLE_bot_spaces`).

## Scope relative to Proposition 7.2.2.12

Proposition 7.2.2.12 (constructing `K(A, n)` from an arbitrary abelian group object
`A : CommGrp (discreteObjectsCategory X)` for `n ≥ 1`) is not yet formalized in the Book.
In degree `0` this construction is unconditional here; in degrees `n ≥ 1`, cohomology with
coefficients in `A` is parametrized either by an abelian Eilenberg–MacLane object
`K : CommGrp (h(EM_n(X)))` or by a finite-product-preserving functor `K(-, n)`. Under Proposition
7.2.2.12 and `EckmannHiltonGroupObjects`, `CommGrp (h(EM_n(X)))` is equivalent to
`CommGrp (discreteObjectsCategory X)` for every `n ≥ 0`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
  cylinderMappingFiber cylinderMappingFiberComponentsEquiv
  exists_edge_of_homotopyCategory_hom
  hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  rightMappingSpaceToCylinderFiber toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonObj

universe u v

namespace HigherToposTheory.ToposCohomologyGroups

noncomputable section

/-! ### Section 1: Cohomology sets `π₀ Map_X(1_X, K)` and comparison with `hX` -/

section CohomologySets

variable {X : SSet.{u}}

/-- **HTT Definition 7.2.2.14 (underlying set).** The set of homotopy classes of morphisms from `t`
(typically a final object `1_X`) to `K`, defined literally as `π₀ Map_X(t, K)` using the right
mapping space. -/
@[expose] def cohomologySet (t K : X _⦋0⦌) : Type u :=
  π₀ (rightMappingSpace t K)

/-- The source vertex of a pointed object `p : 1_X ⟶ K` in `Fun(Δ¹, X)`. -/
abbrev emSource (p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : X _⦋0⦌ :=
  (arrowEndpoint X 0).app (op ⦋0⦌) p

/-- The target vertex `K` of a pointed / Eilenberg–MacLane object `p : 1_X ⟶ K` in `Fun(Δ¹, X)`. -/
abbrev emTarget (p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : X _⦋0⦌ :=
  (arrowEndpoint X 1).app (op ⦋0⦌) p

/-- **HTT Definition 7.2.2.14 (for an Eilenberg–MacLane object).** Given a final object `t` of `X`
and an object `p : 1_X ⟶ K` of `Fun(Δ¹, X)` (in particular an Eilenberg–MacLane object of degree
`n`), the cohomology set `H^n(X; K) = π₀ Map_X(t, K)`. -/
abbrev emCohomologySet (t : X _⦋0⦌)
    (p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) : Type u :=
  cohomologySet t (emTarget p)

variable [X.Quasicategory]

/-- The terminal-object witness in `hX` associated to a final vertex `t` of `X`. -/
def isTerminalOfIsFinal {t : X _⦋0⦌} (ht : IsFinal X t) :
    IsTerminal (HomotopyCategory.mk t) :=
  (((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory).some

/-- Canonical identification `π₀ Map_X(t, K) ≃ (HomotopyCategory.mk t ⟶ HomotopyCategory.mk K)` in
any quasicategory `X`. -/
def cohomologySetEquivHom (t K : X _⦋0⦌) :
    cohomologySet t K ≃ (HomotopyCategory.mk t ⟶ HomotopyCategory.mk K) := by
  let k := (rightMappingSpaceIso t K).hom ≫ rightMappingSpaceToCylinderFiber t K
  have hg : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber t K))
  let hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hg)
  exact (Equiv.ofBijective (mapπ₀ k) hπ).trans (cylinderMappingFiberComponentsEquiv t K)

/-- Version of `cohomologySetEquivHom` indexed by an object `K` of `X.HomotopyCategory`. -/
def cohomologySetEquivHomObj (t : X _⦋0⦌) (K : X.HomotopyCategory) :
    cohomologySet t (HomotopyCategory.objEquiv K) ≃ (HomotopyCategory.mk t ⟶ K) :=
  (cohomologySetEquivHom t (HomotopyCategory.objEquiv K)).trans
    (Equiv.cast (congrArg (HomotopyCategory.mk t ⟶ ·) (HomotopyCategory.objEquiv.symm_apply_apply K)))

/-- The canonical basepoint of `emCohomologySet t p` when `t` and `emSource p` are final objects
(Remark 7.2.2.15). -/
def emCohomologySetBasepoint {t : X _⦋0⦌} (ht : IsFinal X t)
    {p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (hp : IsFinal X (emSource p)) :
    emCohomologySet t p :=
  (cohomologySetEquivHom t (emTarget p)).symm
    (((isTerminalOfIsFinal ht).uniqueUpToIso (isTerminalOfIsFinal hp)).hom ≫
      homMk (arrowVertexEdge p))

/-- Every Eilenberg–MacLane object has a nonempty cohomology set (it has a canonical basepoint). -/
theorem nonempty_emCohomologySet {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ}
    {p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌} (hp : IsEilenbergMacLaneObject n p) :
    Nonempty (emCohomologySet t p) :=
  ⟨emCohomologySetBasepoint ht (isEilenbergMacLaneObject_iff.1 hp).1⟩

/-- **Functoriality of cohomology sets (Remark 7.2.2.16).** A morphism `f : K₁ ⟶ K₂` in `hX`
induces a map `cohomologySet t K₁ → cohomologySet t K₂`. -/
def cohomologySetMap (t : X _⦋0⦌) {K₁ K₂ : X _⦋0⦌}
    (f : HomotopyCategory.mk K₁ ⟶ HomotopyCategory.mk K₂) :
    cohomologySet t K₁ → cohomologySet t K₂ :=
  fun x ↦ (cohomologySetEquivHom t K₂).symm (cohomologySetEquivHom t K₁ x ≫ f)

@[simp]
theorem cohomologySetEquivHom_cohomologySetMap (t : X _⦋0⦌) {K₁ K₂ : X _⦋0⦌}
    (f : HomotopyCategory.mk K₁ ⟶ HomotopyCategory.mk K₂) (x : cohomologySet t K₁) :
    cohomologySetEquivHom t K₂ (cohomologySetMap t f x) = cohomologySetEquivHom t K₁ x ≫ f :=
  (cohomologySetEquivHom t K₂).apply_symm_apply _

@[simp]
theorem cohomologySetMap_id (t K : X _⦋0⦌) (x : cohomologySet t K) :
    cohomologySetMap t (𝟙 (HomotopyCategory.mk K)) x = x := by
  apply (cohomologySetEquivHom t K).injective
  simp

theorem cohomologySetMap_comp (t : X _⦋0⦌) {K₁ K₂ K₃ : X _⦋0⦌}
    (f : HomotopyCategory.mk K₁ ⟶ HomotopyCategory.mk K₂)
    (g : HomotopyCategory.mk K₂ ⟶ HomotopyCategory.mk K₃) (x : cohomologySet t K₁) :
    cohomologySetMap t (f ≫ g) x = cohomologySetMap t g (cohomologySetMap t f x) := by
  apply (cohomologySetEquivHom t K₃).injective
  simp [Category.assoc]

/-- The covariant functor `K ↦ π₀ Map_X(t, K)` on `hX` (Remark 7.2.2.16). -/
@[expose] def cohomologySetFunctor (t : X _⦋0⦌) : X.HomotopyCategory ⥤ Type u where
  obj K := cohomologySet t (HomotopyCategory.objEquiv K)
  map {K₁ K₂} f := ↾cohomologySetMap t (X := X) (K₁ := HomotopyCategory.objEquiv K₁)
    (K₂ := HomotopyCategory.objEquiv K₂) f
  map_id K := by
    ext x
    exact cohomologySetMap_id t (HomotopyCategory.objEquiv K) x
  map_comp f g := by
    ext x
    exact cohomologySetMap_comp t f g x

/-- Natural isomorphism between `cohomologySetFunctor t` and the corepresentable functor
`coyoneda.obj (op (HomotopyCategory.mk t))`. -/
def cohomologySetFunctorIsoCoyoneda (t : X _⦋0⦌) :
    cohomologySetFunctor t ≅ coyoneda.obj (op (HomotopyCategory.mk t)) :=
  NatIso.ofComponents
    (fun K ↦ Equiv.toIso (cohomologySetEquivHom t (HomotopyCategory.objEquiv K)))
    (fun {K₁ K₂} f ↦ by
      ext x
      exact cohomologySetEquivHom_cohomologySetMap t f x)

/-- **Invariance under equivalence of the final object `1_X`.** Any two final objects `t₁, t₂`
of `X` yield canonically equivalent cohomology sets `π₀ Map_X(t₁, K) ≃ π₀ Map_X(t₂, K)`. -/
def cohomologySetEquivOfFinal {t₁ t₂ : X _⦋0⦌} (ht₁ : IsFinal X t₁) (ht₂ : IsFinal X t₂)
    (K : X _⦋0⦌) : cohomologySet t₁ K ≃ cohomologySet t₂ K :=
  let e := (isTerminalOfIsFinal ht₁).uniqueUpToIso (isTerminalOfIsFinal ht₂)
  (cohomologySetEquivHom t₁ K).trans
    ((Equiv.mk (fun f ↦ e.inv ≫ f) (fun g ↦ e.hom ≫ g)
      (fun f ↦ by simp) (fun g ↦ by simp)).trans
      (cohomologySetEquivHom t₂ K).symm)

@[simp]
theorem cohomologySetEquivHom_cohomologySetEquivOfFinal {t₁ t₂ : X _⦋0⦌}
    (ht₁ : IsFinal X t₁) (ht₂ : IsFinal X t₂) (K : X _⦋0⦌) (x : cohomologySet t₁ K) :
    cohomologySetEquivHom t₂ K (cohomologySetEquivOfFinal ht₁ ht₂ K x) =
      ((isTerminalOfIsFinal ht₁).uniqueUpToIso (isTerminalOfIsFinal ht₂)).inv ≫
        cohomologySetEquivHom t₁ K x :=
  (cohomologySetEquivHom t₂ K).apply_symm_apply _

/-- Naturality of `cohomologySetEquivOfFinal` with respect to morphisms `K₁ ⟶ K₂` in `hX`. -/
theorem cohomologySetEquivOfFinal_natural {t₁ t₂ : X _⦋0⦌} (ht₁ : IsFinal X t₁)
    (ht₂ : IsFinal X t₂) {K₁ K₂ : X _⦋0⦌}
    (f : HomotopyCategory.mk K₁ ⟶ HomotopyCategory.mk K₂) (x : cohomologySet t₁ K₁) :
    cohomologySetEquivOfFinal ht₁ ht₂ K₂ (cohomologySetMap t₁ f x) =
      cohomologySetMap t₂ f (cohomologySetEquivOfFinal ht₁ ht₂ K₁ x) := by
  apply (cohomologySetEquivHom t₂ K₂).injective
  simp [Category.assoc]

/-- **Invariance under equivalence of `K`.** An isomorphism `K₁ ≅ K₂` in `hX` induces an
equivalence `cohomologySet t K₁ ≃ cohomologySet t K₂`. -/
def cohomologySetEquivOfIso (t : X _⦋0⦌) {K₁ K₂ : X _⦋0⦌}
    (e : HomotopyCategory.mk K₁ ≅ HomotopyCategory.mk K₂) :
    cohomologySet t K₁ ≃ cohomologySet t K₂ where
  toFun := cohomologySetMap t e.hom
  invFun := cohomologySetMap t e.inv
  left_inv x := by
    rw [← cohomologySetMap_comp, e.hom_inv_id, cohomologySetMap_id]
  right_inv y := by
    rw [← cohomologySetMap_comp, e.inv_hom_id, cohomologySetMap_id]

/-- Target evaluation functor from the homotopy category of degree-`n` Eilenberg–MacLane objects
to `hX`. -/
@[expose] def emTargetFunctor (X : SSet.{u}) (n : ℕ) :
    (eilenbergMacLaneObjects X n : SSet.{u}).HomotopyCategory ⥤ X.HomotopyCategory :=
  mapHomotopyCategory ((eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1)

/-- **Invariance under equivalence of Eilenberg–MacLane objects.** An isomorphism `p₁ ≅ p₂` in
`h(EM_n(X))` induces an equivalence `emCohomologySet t p₁ ≃ emCohomologySet t p₂`. -/
def emCohomologySetEquivOfIso (t : X _⦋0⦌) {n : ℕ}
    {p₁ p₂ : (eilenbergMacLaneObjects X n : SSet.{u}) _⦋0⦌}
    (e : HomotopyCategory.mk p₁ ≅ HomotopyCategory.mk p₂) :
    emCohomologySet t p₁.val ≃ emCohomologySet t p₂.val :=
  cohomologySetEquivOfIso t ((emTargetFunctor X n).mapIso e)

/-- **Product preservation (Remark 7.2.2.16).** For any product diagram `q` in `X`,
`cohomologySet t (limitConeApex q)` is canonically equivalent to the product of the cohomology
sets of the factors. -/
def cohomologySetProductEquiv (t : X _⦋0⦌) {A : Type u}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ X} (hq : IsProductDiagram q) :
    cohomologySet t (limitConeApex q) ≃
      ∀ a : A, cohomologySet t ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) := by
  let hlim := hq.nonempty_isLimit_fan.some
  refine (cohomologySetEquivHom t (limitConeApex q)).trans ?_
  refine (Equiv.mk
    (fun f a ↦ f ≫ homMk (limitConeLeg q (discreteVertex a)))
    (fun g ↦ Fan.IsLimit.lift hlim g)
    (fun f ↦ hq.hom_ext fun a ↦ Fan.IsLimit.fac hlim _ a)
    (fun g ↦ funext fun a ↦ Fan.IsLimit.fac hlim g a)).trans ?_
  exact Equiv.piCongrRight fun a ↦ (cohomologySetEquivHom t _).symm

end CohomologySets

/-! ### Section 2: Finite products and commutative group structure (Remark 7.2.2.16) -/

section FiniteProducts

/-- Helper: a `ULift`-indexed product diagram in `C` gives a limit cone for `F : Discrete (Fin m) ⥤ hC`. -/
private def isLimitOfProductDiagramFin {C : SSet.{u}} [C.Quasicategory] {m : ℕ}
    (F : Discrete (Fin m) ⥤ C.HomotopyCategory)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin m)))) ⟶ C}
    (hq : IsProductDiagram q)
    (hv : ∀ i : ULift.{u} (Fin m),
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex i)) =
        F.obj ⟨i.down⟩) :
    LimitCone F := by
  let hfan := hq.nonempty_isLimit_fan.some
  let cone : Fan (fun j : Fin m ↦ F.obj ⟨j⟩) :=
    Fan.mk (HomotopyCategory.mk (limitConeApex q)) fun j ↦
      homMk (limitConeLeg q (discreteVertex ⟨j⟩)) ≫ eqToHom (hv ⟨j⟩)
  have hcone : IsLimit cone :=
    Fan.IsLimit.mk cone
      (fun s ↦ Fan.IsLimit.lift hfan (fun i ↦ s.proj i.down ≫ eqToHom (hv i).symm))
      (fun s j ↦ by
        have hfac : Fan.IsLimit.lift hfan (fun i ↦ s.proj i.down ≫ eqToHom (hv i).symm) ≫
            homMk (limitConeLeg q (discreteVertex ⟨j⟩)) = s.proj j ≫ eqToHom (hv ⟨j⟩).symm :=
          Fan.IsLimit.fac hfan (fun i ↦ s.proj i.down ≫ eqToHom (hv i).symm) ⟨j⟩
        change Fan.IsLimit.lift hfan _ ≫
          (homMk (limitConeLeg q (discreteVertex ⟨j⟩)) ≫ eqToHom (hv ⟨j⟩)) = s.proj j
        rw [← Category.assoc, hfac, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
      (fun s m' hm ↦ Fan.IsLimit.hom_ext hfan _ _ fun i ↦ by
        have hfac : Fan.IsLimit.lift hfan (fun k ↦ s.proj k.down ≫ eqToHom (hv k).symm) ≫
            homMk (limitConeLeg q (discreteVertex i)) = s.proj i.down ≫ eqToHom (hv i).symm :=
          Fan.IsLimit.fac hfan (fun k ↦ s.proj k.down ≫ eqToHom (hv k).symm) i
        change m' ≫ homMk (limitConeLeg q (discreteVertex i)) =
          Fan.IsLimit.lift hfan _ ≫ homMk (limitConeLeg q (discreteVertex i))
        rw [hfac, ← hm i.down]
        change m' ≫ homMk (limitConeLeg q (discreteVertex i)) =
          (m' ≫ homMk (limitConeLeg q (discreteVertex i)) ≫ eqToHom (hv i)) ≫ eqToHom (hv i).symm
        simp [Category.assoc])
  let e : Discrete.functor (fun j : Fin m ↦ F.obj ⟨j⟩) ≅ F :=
    Discrete.natIso fun _ ↦ Iso.refl _
  exact ⟨(Cone.postcompose e.hom).obj cone, (IsLimit.postcomposeHomEquiv e cone).symm hcone⟩

/-- Any quasicategory with `ConnectivityAmbient` (in particular any `∞`-topos) has finite products
in its homotopy category. -/
theorem hasFiniteProducts_homotopyCategory_of_connectivityAmbient {C : SSet.{u}}
    (hC : ConnectivityAmbient C) : HasFiniteProducts C.HomotopyCategory := by
  let := hC.quasicategory
  refine ⟨fun m ↦ ⟨fun F ↦ ?_⟩⟩
  let f : ULift.{u} (Fin m) → C _⦋0⦌ := fun i ↦ HomotopyCategory.objEquiv (F.obj ⟨i.down⟩)
  obtain ⟨q, hq, hlim⟩ := hC.exists_isProductDiagram f
  refine HasLimit.mk (isLimitOfProductDiagramFin F hlim fun i ↦ ?_)
  rw [hq, discreteDiagram_app_zero]
  rfl

/-- In any `∞`-topos `X`, the homotopy category `hX` has finite products. -/
theorem hasFiniteProducts_homotopyCategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasFiniteProducts X.HomotopyCategory :=
  hasFiniteProducts_homotopyCategory_of_connectivityAmbient hX.connectivityAmbient

/-- `eilenbergMacLaneObjects C n` is a quasicategory whenever `C` is. -/
private theorem quasicategory_eilenbergMacLaneObjects {C : SSet.{u}} [C.Quasicategory] (n : ℕ) :
    (eilenbergMacLaneObjects C n : SSet.{u}).Quasicategory := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  unfold eilenbergMacLaneObjects
  exact fullSubcategory_quasicategory _

/-- In any `∞`-topos `X`, the homotopy category `h(EM_n(X))` of Eilenberg–MacLane objects of degree
`n` has finite products (HTT Remark 7.2.2.3 + `ProductDiagramLegs`). -/
theorem hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) :
    HasFiniteProducts (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory := by
  let := hX.connectivityAmbient.quasicategory
  let := quasicategory_eilenbergMacLaneObjects (C := X) n
  refine ⟨fun m ↦ ⟨fun F ↦ ?_⟩⟩
  let p : ULift.{u + 1} (Fin m) → (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌ :=
    fun i ↦ HomotopyCategory.objEquiv (F.obj ⟨i.down⟩)
  obtain ⟨q, hq, hlim, -⟩ := hX.exists_isProductDiagram_eilenbergMacLaneObjects n p
  refine HasLimit.mk (isLimitOfProductDiagramFin F hlim fun i ↦ ?_)
  rw [hq, discreteDiagram_app_zero]
  rfl

/-- In any `∞`-topos `X`, the target evaluation functor `h(EM_n(X)) ⥤ hX` preserves finite
products (HTT Remark 7.2.2.3 & Remark 7.2.2.16). -/
theorem preservesFiniteProducts_emTargetFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) :
    PreservesFiniteProducts (emTargetFunctor X n) := by
  let := hX.connectivityAmbient.quasicategory
  let := quasicategory_eilenbergMacLaneObjects (C := X) n
  refine ⟨fun m ↦ ⟨fun {F} ↦ ?_⟩⟩
  let p : ULift.{u + 1} (Fin m) → (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌ :=
    fun i ↦ HomotopyCategory.objEquiv (F.obj ⟨i.down⟩)
  obtain ⟨q, hq, hlim, hlimArrow⟩ := hX.exists_isProductDiagram_eilenbergMacLaneObjects n p
  have : (nerve (Discrete (ULift.{u + 1} (Fin m)))).Finite :=
    SSet.finite_of_iso (discreteNerveIsoCoproduct _).symm
  have hlimTarget : IsProductDiagram ((q ≫ (eilenbergMacLaneObjects X n).ι) ≫ arrowEndpoint X 1) :=
    hX.connectivityAmbient.isLimitDiagram_comp_arrowEndpoint hlimArrow 1
  have hv (i : ULift.{u + 1} (Fin m)) :
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex i)) =
        F.obj ⟨i.down⟩ := by
    rw [hq, discreteDiagram_app_zero]
    rfl
  let lc := isLimitOfProductDiagramFin F hlim hv
  refine preservesLimit_of_preserves_limit_cone lc.isLimit ?_
  let G := emTargetFunctor X n
  let qT := q ≫ (eilenbergMacLaneObjects X n).ι ≫ arrowEndpoint X 1
  have hlimTarget' : IsProductDiagram qT := by
    simpa only [qT, Category.assoc] using hlimTarget
  have hvT (i : ULift.{u + 1} (Fin m)) :
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ qT).app (op ⦋0⦌) (discreteVertex i)) =
        (F ⋙ G).obj ⟨i.down⟩ :=
    congrArg G.obj (hv i)
  let lcT := isLimitOfProductDiagramFin (F ⋙ G) hlimTarget' hvT
  refine lcT.isLimit.ofIsoLimit ?_
  refine Cone.ext (Iso.refl _) fun ⟨j⟩ ↦ ?_
  dsimp [lc, lcT, isLimitOfProductDiagramFin, G, emTargetFunctor, qT]
  simp only [Functor.map_comp, ← homMk_limitConeLeg_comp, eqToHom_map, Discrete.natIso_hom_app,
    Iso.refl_hom, Category.comp_id]
  exact (Category.id_comp _).symm

/-- The inclusion functor `Disc(X) = h(τ≤0 X) ⥤ hX`. -/
@[expose] def discreteInclusionFunctor (X : SSet.{u}) :
    discreteObjectsCategory X ⥤ X.HomotopyCategory :=
  mapHomotopyCategory (truncatedObjects 0 X).ι

/-- In any `∞`-topos `X`, `Disc(X) = h(τ≤0 X)` has finite products. -/
theorem hasFiniteProducts_discreteObjectsCategory {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) : HasFiniteProducts (discreteObjectsCategory X) := by
  let := hX.connectivityAmbient.quasicategory
  have := hX.hasLimitsOfSize_homotopyCategory_truncatedObjects_zero
  exact ⟨fun n ↦ hasLimitsOfShape_of_equivalence (Discrete.equivalence (Equiv.ulift.{u} (α := Fin n)))⟩

/-- In any `∞`-topos `X`, the inclusion `Disc(X) ⥤ hX` preserves finite products. -/
theorem preservesFiniteProducts_discreteInclusionFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    PreservesFiniteProducts (discreteInclusionFunctor X) := by
  let := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  refine ⟨fun m ↦ ⟨fun {F} ↦ ?_⟩⟩
  let f : ULift.{u + 1} (Fin m) → X _⦋0⦌ :=
    fun i ↦ (HomotopyCategory.objEquiv (F.obj ⟨i.down⟩)).val
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isProductDiagram f
  have hRange : Subcomplex.range q ≤ truncatedObjects 0 X :=
    hlim.range_le_truncatedObjects fun v ↦ by
      obtain ⟨i, rfl⟩ : ∃ i, discreteVertex i = v :=
        ⟨(nerveEquiv v).as, ComposableArrows.ext₀ rfl⟩
      rw [hq, discreteDiagram_app_zero]
      exact (mem_fullSubcategory_obj_zero _ _).1 (HomotopyCategory.objEquiv (F.obj ⟨i.down⟩)).2
  let q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete (ULift.{u + 1} (Fin m)))) ⟶
      (truncatedObjects 0 X : SSet.{u + 1}) := Subcomplex.lift q hRange
  have hq₀ι : q₀ ≫ (truncatedObjects 0 X).ι = q := Subcomplex.lift_ι q hRange
  have hlim₀ : IsProductDiagram q₀ :=
    IsLimitDiagram.isLimitDiagram_truncatedObjects (by rwa [hq₀ι])
  have hv₀ (i : ULift.{u + 1} (Fin m)) :
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ q₀).app (op ⦋0⦌) (discreteVertex i)) =
        F.obj ⟨i.down⟩ := by
    apply HomotopyCategory.objEquiv.injective
    apply Subtype.ext
    change ((simplicialJoinInr _ _ ≫ q₀ ≫ (truncatedObjects 0 X).ι).app (op ⦋0⦌)
      (discreteVertex i)) = f i
    rw [hq₀ι, hq, discreteDiagram_app_zero]
  let lc₀ := isLimitOfProductDiagramFin F hlim₀ hv₀
  refine preservesLimit_of_preserves_limit_cone lc₀.isLimit ?_
  let I := discreteInclusionFunctor X
  have hlim' : IsProductDiagram (q₀ ≫ (truncatedObjects 0 X).ι) := hq₀ι.symm ▸ hlim
  have hvI (i : ULift.{u + 1} (Fin m)) :
      HomotopyCategory.mk
        ((simplicialJoinInr _ _ ≫ q₀ ≫ (truncatedObjects 0 X).ι).app (op ⦋0⦌) (discreteVertex i)) =
        (F ⋙ I).obj ⟨i.down⟩ :=
    congrArg I.obj (hv₀ i)
  let lcI := isLimitOfProductDiagramFin (F ⋙ I) hlim' hvI
  refine lcI.isLimit.ofIsoLimit ?_
  refine Cone.ext (Iso.refl _) fun ⟨j⟩ ↦ ?_
  dsimp [lc₀, lcI, isLimitOfProductDiagramFin, I, discreteInclusionFunctor]
  simp only [Functor.map_comp, ← homMk_limitConeLeg_comp, eqToHom_map, Discrete.natIso_hom_app,
    Iso.refl_hom, Category.comp_id]
  exact (Category.id_comp _).symm

end FiniteProducts

section CohomologyGroups

variable {X : SSet.{u}} [X.Quasicategory]

/-- **Group structure on `H^n(X; K)` (HTT Remarks 7.2.2.15 & 7.2.2.16).**
Given a Cartesian monoidal structure on `hX` and a group object structure on `K` in `hX`,
the cohomology set `cohomologySet t K = π₀ Map_X(t, K)` inherits a canonical `Group` structure
transported along `cohomologySetEquivHomObj t K`. -/
@[expose, instance_reducible]
def cohomologyGroup [CartesianMonoidalCategory X.HomotopyCategory] (t : X _⦋0⦌)
    (K : X.HomotopyCategory) [GrpObj K] : Group (cohomologySet t (HomotopyCategory.objEquiv K)) :=
  (cohomologySetEquivHomObj t K).group

/-- **Commutative group structure on `H^n(X; K)` (HTT Definition 7.2.2.14 & Remark 7.2.2.16).**
When `K` is a commutative group object in `hX`, `cohomologySet t K = π₀ Map_X(t, K)` inherits a
canonical `CommGroup` structure. -/
@[expose, instance_reducible]
def cohomologyCommGroup [CartesianMonoidalCategory X.HomotopyCategory]
    [BraidedCategory X.HomotopyCategory] (t : X _⦋0⦌) (K : X.HomotopyCategory)
    [GrpObj K] [IsCommMonObj K] : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K)) :=
  haveI : IsMulCommutative (HomotopyCategory.mk t ⟶ K) :=
    (isCommMonObj_iff_isMulCommutative K).1 inferInstance (HomotopyCategory.mk t)
  letI : CommGroup (HomotopyCategory.mk t ⟶ K) :=
    { (inferInstance : Group (HomotopyCategory.mk t ⟶ K)) with
      mul_comm := fun a b ↦ mul_comm a b }
  (cohomologySetEquivHomObj t K).commGroup

/-- `cohomologySetEquivHomObj t K` is a group isomorphism for `cohomologyGroup t K`. -/
def cohomologyGroupEquivHom [CartesianMonoidalCategory X.HomotopyCategory] (t : X _⦋0⦌)
    (K : X.HomotopyCategory) [GrpObj K] :
    letI := cohomologyGroup t K
    cohomologySet t (HomotopyCategory.objEquiv K) ≃* (HomotopyCategory.mk t ⟶ K) :=
  letI := cohomologyGroup t K
  (cohomologySetEquivHomObj t K).mulEquiv

/-- Functoriality of cohomology groups: a monoid morphism `f : K₁ ⟶ K₂` in `hX` induces a group
homomorphism `cohomologySet t K₁ →* cohomologySet t K₂` (Remark 7.2.2.16). -/
def cohomologyGroupMap [CartesianMonoidalCategory X.HomotopyCategory] (t : X _⦋0⦌)
    {K₁ K₂ : X.HomotopyCategory} [GrpObj K₁] [GrpObj K₂]
    (f : K₁ ⟶ K₂) [IsMonHom f] :
    letI := cohomologyGroup t K₁
    letI := cohomologyGroup t K₂
    cohomologySet t (HomotopyCategory.objEquiv K₁) →*
      cohomologySet t (HomotopyCategory.objEquiv K₂) :=
  letI := cohomologyGroup t K₁
  letI := cohomologyGroup t K₂
  { toFun := fun x ↦ (cohomologySetEquivHomObj t K₂).symm (cohomologySetEquivHomObj t K₁ x ≫ f)
    map_one' := by
      apply (cohomologySetEquivHomObj t K₂).injective
      change cohomologySetEquivHomObj t K₂ ((cohomologySetEquivHomObj t K₂).symm
        (cohomologySetEquivHomObj t K₁ ((cohomologySetEquivHomObj t K₁).symm 1) ≫ f)) =
        cohomologySetEquivHomObj t K₂ ((cohomologySetEquivHomObj t K₂).symm 1)
      simp only [Equiv.apply_symm_apply]
      change (toUnit (HomotopyCategory.mk t) ≫ η[K₁]) ≫ f = toUnit (HomotopyCategory.mk t) ≫ η[K₂]
      rw [Category.assoc, IsMonHom.one_hom]
    map_mul' := fun x y ↦ by
      apply (cohomologySetEquivHomObj t K₂).injective
      change cohomologySetEquivHomObj t K₂ ((cohomologySetEquivHomObj t K₂).symm
        (cohomologySetEquivHomObj t K₁ ((cohomologySetEquivHomObj t K₁).symm
          (cohomologySetEquivHomObj t K₁ x * cohomologySetEquivHomObj t K₁ y)) ≫ f)) =
        cohomologySetEquivHomObj t K₂ ((cohomologySetEquivHomObj t K₂).symm
          (cohomologySetEquivHomObj t K₂ ((cohomologySetEquivHomObj t K₂).symm
            (cohomologySetEquivHomObj t K₁ x ≫ f)) *
          cohomologySetEquivHomObj t K₂ ((cohomologySetEquivHomObj t K₂).symm
            (cohomologySetEquivHomObj t K₁ y ≫ f))))
      simp only [Equiv.apply_symm_apply]
      change (lift (cohomologySetEquivHomObj t K₁ x) (cohomologySetEquivHomObj t K₁ y) ≫ μ[K₁]) ≫ f =
        lift (cohomologySetEquivHomObj t K₁ x ≫ f) (cohomologySetEquivHomObj t K₁ y ≫ f) ≫ μ[K₂]
      rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map] }

/-- **Invariance of cohomology groups under equivalence of the final object `1_X`.** -/
def cohomologyGroupEquivOfFinal [CartesianMonoidalCategory X.HomotopyCategory]
    {t₁ t₂ : X _⦋0⦌} (ht₁ : IsFinal X t₁) (ht₂ : IsFinal X t₂) (K : X.HomotopyCategory)
    [GrpObj K] :
    letI := cohomologyGroup t₁ K
    letI := cohomologyGroup t₂ K
    cohomologySet t₁ (HomotopyCategory.objEquiv K) ≃*
      cohomologySet t₂ (HomotopyCategory.objEquiv K) :=
  letI := cohomologyGroup t₁ K
  letI := cohomologyGroup t₂ K
  let e := (isTerminalOfIsFinal ht₁).uniqueUpToIso (isTerminalOfIsFinal ht₂)
  { toFun := fun x ↦ (cohomologySetEquivHomObj t₂ K).symm (e.inv ≫ cohomologySetEquivHomObj t₁ K x)
    invFun := fun y ↦ (cohomologySetEquivHomObj t₁ K).symm (e.hom ≫ cohomologySetEquivHomObj t₂ K y)
    left_inv := fun x ↦ by
      apply (cohomologySetEquivHomObj t₁ K).injective
      simp
    right_inv := fun y ↦ by
      apply (cohomologySetEquivHomObj t₂ K).injective
      simp
    map_mul' := fun x y ↦ by
      apply (cohomologySetEquivHomObj t₂ K).injective
      change cohomologySetEquivHomObj t₂ K ((cohomologySetEquivHomObj t₂ K).symm
        (e.inv ≫ cohomologySetEquivHomObj t₁ K ((cohomologySetEquivHomObj t₁ K).symm
          (cohomologySetEquivHomObj t₁ K x * cohomologySetEquivHomObj t₁ K y)))) =
        cohomologySetEquivHomObj t₂ K ((cohomologySetEquivHomObj t₂ K).symm
          (cohomologySetEquivHomObj t₂ K ((cohomologySetEquivHomObj t₂ K).symm
            (e.inv ≫ cohomologySetEquivHomObj t₁ K x)) *
          cohomologySetEquivHomObj t₂ K ((cohomologySetEquivHomObj t₂ K).symm
            (e.inv ≫ cohomologySetEquivHomObj t₁ K y))))
      simp only [Equiv.apply_symm_apply]
      exact ((yonedaGrpObj K).map e.inv.op).hom.map_mul _ _ }

/-- **Invariance of cohomology groups under isomorphism of group objects in `hX`.** -/
def cohomologyGroupEquivOfIso [CartesianMonoidalCategory X.HomotopyCategory] (t : X _⦋0⦌)
    {K₁ K₂ : X.HomotopyCategory} [GrpObj K₁] [GrpObj K₂]
    (e : K₁ ≅ K₂) [IsMonHom e.hom] :
    letI := cohomologyGroup t K₁
    letI := cohomologyGroup t K₂
    cohomologySet t (HomotopyCategory.objEquiv K₁) ≃*
      cohomologySet t (HomotopyCategory.objEquiv K₂) :=
  letI := cohomologyGroup t K₁
  letI := cohomologyGroup t K₂
  { toFun := cohomologyGroupMap t e.hom
    invFun := fun y ↦ (cohomologySetEquivHomObj t K₁).symm (cohomologySetEquivHomObj t K₂ y ≫ e.inv)
    left_inv := fun x ↦ by
      apply (cohomologySetEquivHomObj t K₁).injective
      simp [cohomologyGroupMap, Category.assoc]
    right_inv := fun y ↦ by
      apply (cohomologySetEquivHomObj t K₂).injective
      simp [cohomologyGroupMap, Category.assoc]
    map_mul' := (cohomologyGroupMap t e.hom).map_mul }

/-- The cohomology functor `CommGrp (hX) ⥤ CommGrpCat` at a vertex `t` (Remark 7.2.2.16). -/
@[expose] def cohomologyCommGrpFunctor [CartesianMonoidalCategory X.HomotopyCategory]
    [BraidedCategory X.HomotopyCategory] (t : X _⦋0⦌) :
    CommGrp X.HomotopyCategory ⥤ CommGrpCat.{u} where
  obj K :=
    letI : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K.X)) :=
      cohomologyCommGroup t K.X
    CommGrpCat.of (cohomologySet t (HomotopyCategory.objEquiv K.X))
  map {K₁ K₂} f :=
    letI : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K₁.X)) :=
      cohomologyCommGroup t K₁.X
    letI : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K₂.X)) :=
      cohomologyCommGroup t K₂.X
    CommGrpCat.ofHom (cohomologyGroupMap t f.hom.hom.hom)
  map_id K := by
    let : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K.X)) :=
      cohomologyCommGroup t K.X
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply (cohomologySetEquivHomObj t K.X).injective
    change cohomologySetEquivHomObj t K.X
      ((cohomologySetEquivHomObj t K.X).symm (cohomologySetEquivHomObj t K.X x ≫ 𝟙 K.X)) =
      cohomologySetEquivHomObj t K.X x
    simp
  map_comp {K₁ K₂ K₃} f g := by
    let : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K₁.X)) :=
      cohomologyCommGroup t K₁.X
    let : CommGroup (cohomologySet t (HomotopyCategory.objEquiv K₃.X)) :=
      cohomologyCommGroup t K₃.X
    apply CommGrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply (cohomologySetEquivHomObj t K₃.X).injective
    change cohomologySetEquivHomObj t K₃.X
      ((cohomologySetEquivHomObj t K₃.X).symm
        (cohomologySetEquivHomObj t K₁.X x ≫ (f.hom.hom.hom ≫ g.hom.hom.hom))) =
      cohomologySetEquivHomObj t K₃.X
        ((cohomologySetEquivHomObj t K₃.X).symm
          (cohomologySetEquivHomObj t K₂.X
            ((cohomologySetEquivHomObj t K₂.X).symm
              (cohomologySetEquivHomObj t K₁.X x ≫ f.hom.hom.hom)) ≫ g.hom.hom.hom))
    simp [Category.assoc]

end CohomologyGroups

section InfinityToposCohomology

variable {X : SSet.{u + 1}}

/-- Every commutative group object `A : CommGrp (Disc X)` in an `∞`-topos `X` has an underlying
pointed `0`-truncated object `p : t ⟶ A` that is unconditionally an Eilenberg–MacLane object of
degree `0` (`IsEilenbergMacLaneObject 0 (arrowVertexOfEdge p)`). -/
theorem isEilenbergMacLaneObject_zero_of_commGrp (hX : IsInfinityTopos.{u, u + 1} X)
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    letI := hX.connectivityAmbient.quasicategory
    letI : HasFiniteProducts (discreteObjectsCategory X) :=
      hasFiniteProducts_discreteObjectsCategory hX
    letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory X) :=
      BraidedCategory.ofCartesianMonoidalCategory
    ∀ A : CommGrp (discreteObjectsCategory X),
      ∃ p : Edge t (HomotopyCategory.objEquiv A.X).val,
        IsEilenbergMacLaneObject 0 (arrowVertexOfEdge p) := by
  let := hX.connectivityAmbient.quasicategory
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let : HasFiniteProducts (discreteObjectsCategory X) :=
    hasFiniteProducts_discreteObjectsCategory hX
  let : CartesianMonoidalCategory (discreteObjectsCategory X) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory X) :=
    BraidedCategory.ofCartesianMonoidalCategory
  intro A
  let I := discreteInclusionFunctor X
  have : PreservesFiniteProducts I := preservesFiniteProducts_discreteInclusionFunctor hX
  let tDisc : discreteObjectsCategory X := 𝟙_ (discreteObjectsCategory X)
  have hT_disc : IsTerminal tDisc := isTerminalTensorUnit
  have hT_I : IsTerminal (I.obj tDisc) := IsTerminal.isTerminalObj I tDisc hT_disc
  obtain ⟨hT⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  let ηX : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val :=
    (hT.uniqueUpToIso hT_I).hom ≫ I.map η[A.X]
  obtain ⟨p, -⟩ := exists_edge_of_homotopyCategory_hom ηX
  refine ⟨p, (isEilenbergMacLaneObject_arrowVertexOfEdge_iff p).2 ⟨ht, ?_, ?_⟩⟩
  · exact (mem_fullSubcategory_obj_zero _ _).1 (HomotopyCategory.objEquiv A.X).2
  · obtain ⟨e, he₁, he₀⟩ := ht.exists_hom (HomotopyCategory.objEquiv A.X).val
    let f : Edge (HomotopyCategory.objEquiv A.X).val t := Edge.mk e he₁ he₀
    refine (isNConnectiveObject_iff ht f).2 ((isNConnective_zero_iff f).2 ?_)
    have hcomp : homMk p ≫ homMk f = homMk (Edge.id t) := by
      rw [HomotopyCategory.homMk_id]
      exact hT.hom_ext _ _
    exact hX.connectivityAmbient.isEffectiveEpimorphism_of_comp hcomp
      ((isNConnective_zero_iff (Edge.id t)).1
        (isNConnective_of_isIso (Edge.id t) (by rw [HomotopyCategory.homMk_id]; infer_instance) 0))

/-- **HTT Definition 7.2.2.14 (abelian Eilenberg–MacLane cohomology functor).**
In an `∞`-topos `X`, target evaluation `h(EM_n(X)) ⥤ hX` preserves finite products, so it maps
commutative group objects of `h(EM_n(X))` to commutative group objects of `hX`, inducing the
cohomology group functor `H^n(X; -) : CommGrp (h(EM_n(X))) ⥤ CommGrpCat`. -/
@[expose] def emCohomologyGroupFunctor (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌) (n : ℕ) :
    letI : HasFiniteProducts (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
      hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX n
    letI : CartesianMonoidalCategory (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    CommGrp (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory ⥤ CommGrpCat.{u + 1} :=
  letI := hX.connectivityAmbient.quasicategory
  letI : HasFiniteProducts X.HomotopyCategory := hasFiniteProducts_homotopyCategory hX
  letI : CartesianMonoidalCategory X.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory X.HomotopyCategory := BraidedCategory.ofCartesianMonoidalCategory
  letI : HasFiniteProducts (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX n
  letI : CartesianMonoidalCategory (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts (emTargetFunctor X n) :=
    preservesFiniteProducts_emTargetFunctor hX n
  letI : (emTargetFunctor X n).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : (emTargetFunctor X n).Braided := Functor.Braided.ofChosenFiniteProducts _
  (emTargetFunctor X n).mapCommGrp ⋙ cohomologyCommGrpFunctor t

/-- **HTT Definition 7.2.2.14 (unconditional degree-`0` cohomology functor).**
For every `∞`-topos `X` and final object `t`, degree-`0` cohomology
`H^0(X; A) = π₀ Map_X(t, A)` is an unconditional functor
`CommGrp (Disc X) ⥤ CommGrpCat`. -/
@[expose] def cohomologyZeroFunctor (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌) :
    letI : HasFiniteProducts (discreteObjectsCategory X) :=
      hasFiniteProducts_discreteObjectsCategory hX
    letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory X) :=
      BraidedCategory.ofCartesianMonoidalCategory
    CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1} :=
  letI := hX.connectivityAmbient.quasicategory
  letI : HasFiniteProducts X.HomotopyCategory := hasFiniteProducts_homotopyCategory hX
  letI : CartesianMonoidalCategory X.HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory X.HomotopyCategory := BraidedCategory.ofCartesianMonoidalCategory
  letI : HasFiniteProducts (discreteObjectsCategory X) :=
    hasFiniteProducts_discreteObjectsCategory hX
  letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (discreteObjectsCategory X) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts (discreteInclusionFunctor X) :=
    preservesFiniteProducts_discreteInclusionFunctor hX
  letI : (discreteInclusionFunctor X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : (discreteInclusionFunctor X).Braided := Functor.Braided.ofChosenFiniteProducts _
  (discreteInclusionFunctor X).mapCommGrp ⋙ cohomologyCommGrpFunctor t

/-- **HTT Definition 7.2.2.14 & Remark 7.2.2.16 (parametrized by an Eilenberg–MacLane functor).**
Given any finite-product-preserving functor
`K : CommGrp (Disc X) ⥤ h(EM_n(X))`, `A ↦ H^n(X; K(A))` is canonically a functor
`CommGrp (Disc X) ⥤ CommGrpCat`. Note that this computes `H^n(X; A)` only if `K` is inverse to
`π_n` (as supplied by Proposition 7.2.2.12 & Remark 7.2.2.13). -/
@[expose] def cohomologyGroupFunctorOfEM (hX : IsInfinityTopos.{u, u + 1} X) (t : X _⦋0⦌) (n : ℕ) :
    letI : HasFiniteProducts (discreteObjectsCategory X) :=
      hasFiniteProducts_discreteObjectsCategory hX
    letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory X) :=
      BraidedCategory.ofCartesianMonoidalCategory
    (K : CommGrp (discreteObjectsCategory X) ⥤
      (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory) →
    [PreservesFiniteProducts K] →
    CommGrp (discreteObjectsCategory X) ⥤ CommGrpCat.{u + 1} :=
  letI : HasFiniteProducts (discreteObjectsCategory X) :=
    hasFiniteProducts_discreteObjectsCategory hX
  letI : CartesianMonoidalCategory (discreteObjectsCategory X) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (discreteObjectsCategory X) :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : HasFiniteProducts (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX n
  letI : CartesianMonoidalCategory (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory (eilenbergMacLaneObjects X n : SSet.{u + 1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : BraidedCategory (CommGrp (discreteObjectsCategory X)) :=
    BraidedCategory.ofCartesianMonoidalCategory
  fun K _ ↦
    letI : K.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI : K.Braided := Functor.Braided.ofChosenFiniteProducts _
    let toCommGrp : CommGrp (discreteObjectsCategory X) ⥤
        CommGrp (CommGrp (discreteObjectsCategory X)) :=
      { obj := fun A ↦
          letI : GrpObj A := commGrpGrpObj A
          letI : IsCommMonObj A := (isCommMonObj_iff_isMulCommutative A).2 fun B ↦
            ⟨⟨fun f g ↦ by
              ext
              change lift f.hom.hom.hom g.hom.hom.hom ≫ μ[A.X] =
                lift g.hom.hom.hom f.hom.hom.hom ≫ μ[A.X]
              have : IsMulCommutative (B.X ⟶ A.X) :=
                (isCommMonObj_iff_isMulCommutative A.X).1 inferInstance B.X
              exact mul_comm f.hom.hom.hom g.hom.hom.hom⟩⟩
          ⟨A⟩
        map := fun {A B} f ↦
          letI : GrpObj A := commGrpGrpObj A
          letI : GrpObj B := commGrpGrpObj B
          letI : IsMonHom f := commGrpGrpObj_isMonHom f
          InducedCategory.homMk (Grp.homMk f)
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    toCommGrp ⋙ K.mapCommGrp ⋙ emCohomologyGroupFunctor hX t n

end InfinityToposCohomology

/-! ### Section 3: Cohomological dimension (HTT Definition 7.2.2.18) and homotopy dimension -/

section CohomologicalDimension

/-- Vanishing for all Eilenberg–MacLane objects of degree `k > n` (`n : WithBot ℕ`, with `⊥`
representing `-1`). This adds nonabelian groups for `k = 1` and pointed objects for `k = 0`.
It is not the condition of Remark 7.2.2.19, which uses coefficients defined up to inner
automorphisms. For every such Eilenberg–MacLane object `p` of degree `k`, the cohomology set
`H^k(X; p) = π₀ Map_X(t, emTarget p)` is trivial (`Subsingleton`, hence `Unique` since `p`
provides a basepoint). -/
@[expose] def HasStrongCohomologicalDimLE (X : SSet.{u}) (t : X _⦋0⦌) (n : WithBot ℕ) : Prop :=
  ∀ (k : ℕ), n < (k : WithBot ℕ) →
    ∀ (p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌),
      IsEilenbergMacLaneObject k p → Subsingleton (emCohomologySet t p)

/-- **HTT Definition 7.2.2.18 (cohomological dimension `≤ n`).**
An `∞`-topos `X` has cohomological dimension `≤ n` (`n : WithBot ℕ`, with `⊥` representing `-1`)
if for every `k > n` and every abelian Eilenberg–MacLane object `K` of degree `k`
(i.e. `K : CommGrp (h(EM_k(X)))`), the cohomology group `H^k(X; K)` vanishes (`Subsingleton`). -/
@[expose] def HasCohomologicalDimLE (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (t : X _⦋0⦌) (n : WithBot ℕ) : Prop :=
  ∀ (k : ℕ), n < (k : WithBot ℕ) →
    letI : HasFiniteProducts (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX k
    letI : CartesianMonoidalCategory (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    ∀ (K : CommGrp (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory),
      Subsingleton (emCohomologySet t (HomotopyCategory.objEquiv K.X).val)

/-- Strong cohomological dimension `≤ n` implies abelian cohomological dimension `≤ n`. -/
theorem HasStrongCohomologicalDimLE.hasCohomologicalDimLE {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} {n : WithBot ℕ}
    (h : HasStrongCohomologicalDimLE X t n) : HasCohomologicalDimLE X hX t n := by
  intro k hk
  let : HasFiniteProducts (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects hX k
  let : CartesianMonoidalCategory (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory (eilenbergMacLaneObjects X k : SSet.{u + 1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  intro K
  exact h k hk (HomotopyCategory.objEquiv K.X).val
    (mem_eilenbergMacLaneObjects_iff.1 (HomotopyCategory.objEquiv K.X).2)

/-- Monotonicity of strong cohomological dimension in `n`. -/
theorem HasStrongCohomologicalDimLE.mono {X : SSet.{u}} {t : X _⦋0⦌} {m n : WithBot ℕ}
    (h : HasStrongCohomologicalDimLE X t m) (hmn : m ≤ n) :
    HasStrongCohomologicalDimLE X t n :=
  fun k hk p hp ↦ h k (lt_of_le_of_lt hmn hk) p hp

/-- Monotonicity of cohomological dimension in `n`. -/
theorem HasCohomologicalDimLE.mono {X : SSet.{u + 1}} {hX : IsInfinityTopos.{u, u + 1} X}
    {t : X _⦋0⦌} {m n : WithBot ℕ} (h : HasCohomologicalDimLE X hX t m) (hmn : m ≤ n) :
    HasCohomologicalDimLE X hX t n :=
  fun k hk K ↦ h k (lt_of_le_of_lt hmn hk) K

/-- Strong cohomological dimension is independent of the choice of final object `t`. -/
theorem hasStrongCohomologicalDimLE_iff_of_isFinal {X : SSet.{u}} [X.Quasicategory]
    {t₁ t₂ : X _⦋0⦌} (ht₁ : IsFinal X t₁) (ht₂ : IsFinal X t₂) (n : WithBot ℕ) :
    HasStrongCohomologicalDimLE X t₁ n ↔ HasStrongCohomologicalDimLE X t₂ n := by
  constructor
  · intro h k hk p hp
    have := h k hk p hp
    exact (cohomologySetEquivOfFinal ht₁ ht₂ (emTarget p)).symm.subsingleton
  · intro h k hk p hp
    have := h k hk p hp
    exact (cohomologySetEquivOfFinal ht₁ ht₂ (emTarget p)).subsingleton

/-- Cohomological dimension is independent of the choice of final object `t`. -/
theorem hasCohomologicalDimLE_iff_of_isFinal {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t₁ t₂ : X _⦋0⦌}
    (ht₁ : IsFinal X t₁) (ht₂ : IsFinal X t₂) (n : WithBot ℕ) :
    HasCohomologicalDimLE X hX t₁ n ↔ HasCohomologicalDimLE X hX t₂ n := by
  let := hX.connectivityAmbient.quasicategory
  constructor
  · intro h k hk K
    have := h k hk K
    exact (cohomologySetEquivOfFinal ht₁ ht₂ _).symm.subsingleton
  · intro h k hk K
    have := h k hk K
    exact (cohomologySetEquivOfFinal ht₁ ht₂ _).subsingleton

/-- Helper: in any `ConnectivityAmbient C` with homotopy dimension `≤ m` (`m : ℕ`), every
`(m + 1)`-connective object `K` has subsingleton `cohomologySet t K`. -/
theorem subsingleton_cohomologySet_of_hasHomotopyDimensionLE_nat {C : SSet.{u}}
    (hC : ConnectivityAmbient C) {t K : C _⦋0⦌} (ht : IsFinal C t) {m : ℕ}
    (hdim : HasHomotopyDimensionLE C t m)
    (hK : IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) K) :
    Subsingleton (cohomologySet t K) := by
  let := hC.quasicategory
  suffices Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk K) from
    (cohomologySetEquivHom t K).subsingleton
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨eK_raw, heK₁, heK₀⟩ := ht.exists_hom K
  let eK : Edge K t := Edge.mk eK_raw heK₁ heK₀
  have heK : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) eK :=
    (isNConnectiveObject_iff ht eK).1 hK
  let π := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory t twoPoints
    (SSet.const (overcategoryVertex eK))
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  -- The diagonal `δ : K ⟶ K ×_t K` is `m`-connective by HTT Proposition 6.5.1.18.
  have hδ : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (hκ.apexEdge.map π) :=
    ((hC.isNConnective_succ_iff hκ hlim m).1 heK).2
  -- Since `t` is final, `π : C_{/t} ⟶ C` is a categorical equivalence, so `q ≫ π` is a binary
  -- product diagram `K × K` in `C`.
  have hπ_cat : SimplicialMap.IsCategoricalEquivalence π := by
    have htriv := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalence_of_rlp_monomorphisms htriv)
  have hlimC : IsLimitDiagram (q ≫ π) :=
    (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hπ_cat q).2 hlim
  -- Reindex `twoPoints` as `nerve (Discrete (ULift.{u} WalkingPair))` to use `IsProductDiagram`.
  let Two := ULift.{u} WalkingPair
  let eTwo : nerve (Discrete Two) ≅ twoPoints :=
    discreteNerveIsoCoproduct Two ≪≫
      (Sigma.whiskerEquiv (f := fun _ ↦ (Δ[0] : SSet.{u})) (g := fun _ ↦ (Δ[0] : SSet.{u}))
        Equiv.ulift fun _ ↦ Iso.refl _) ≪≫
      HasColimit.isoOfNatIso (diagramIsoPair
        (Discrete.functor fun _ : WalkingPair ↦ (Δ[0] : SSet.{u})))
  let qProd : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete Two)) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eTwo.hom) ≫ q ≫ π
  have hqProd : IsProductDiagram qProd := by
    let p := simplicialJoinInr (Δ[0] : SSet.{u}) twoPoints ≫ (q ≫ π)
    let p' := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete Two)) ≫ qProd
    have hp' : eTwo.hom ≫ p = p' := by
      dsimp only [p, p', qProd]
      rw [← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc]
    let φ : simplicialOvercategory p ⟶ simplicialOvercategory p' :=
      simplicialOvercategoryRestrict eTwo.hom hp'
    let ψ : simplicialOvercategory p' ⟶ simplicialOvercategory p :=
      simplicialOvercategoryRestrict eTwo.inv (by rw [← hp', Iso.inv_hom_id_assoc])
    have hφψ : φ ≫ ψ = 𝟙 _ := by
      apply (simplicialOvercategoryHomEquiv p _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp φ,
        simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
      change (simplicialJoinBifunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (eTwo.inv ≫ eTwo.hom)) ≫ _) = _
      rw [Category.id_comp, Iso.inv_hom_id]
      have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ 𝟙 twoPoints) = 𝟙 _ := by
        change simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p, twoPoints)) = 𝟙 _
        exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp]
    have hψφ : ψ ≫ φ = 𝟙 _ := by
      apply (simplicialOvercategoryHomEquiv p' _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp ψ,
        simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
      change (simplicialJoinBifunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (eTwo.hom ≫ eTwo.inv)) ≫ _) = _
      rw [Category.id_comp, Iso.hom_inv_id]
      have hid : simplicialJoinBifunctor.map
          (𝟙 (simplicialOvercategory p') ×ₘ 𝟙 (nerve (Discrete Two))) = 𝟙 _ := by
        change simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p', nerve (Discrete Two))) = 𝟙 _
        exact simplicialJoinBifunctor.map_id _
      rw [hid, Category.id_comp]
    let iso : simplicialOvercategory p ≅ simplicialOvercategory p' := ⟨φ, ψ, hφψ, hψφ⟩
    have hv : iso.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨q ≫ π, rfl⟩) =
        (simplicialOvercategoryVertexEquiv p').symm ⟨qProd, rfl⟩ := by
      apply (simplicialOvercategoryVertexEquiv p').injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val]
      have hy : SSet.yonedaEquiv.symm (iso.hom.app (op ⦋0⦌)
            ((simplicialOvercategoryVertexEquiv p).symm ⟨q ≫ π, rfl⟩)) =
          SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨q ≫ π, rfl⟩) ≫ φ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hy, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
        Equiv.apply_symm_apply]
    change IsInfinityLimit p' _
    rw [← hv]
    exact LeanFormalizations.Quasicategories.IsFinal.map_iso hlimC iso
  have hapex : limitConeApex qProd = π.app (op ⦋0⦌) (limitConeApex q) := by
    change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ eTwo.hom) ≫ q ≫ π) = _
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, ← Category.assoc,
      SSet.yonedaEquiv_comp]
  have hsrc : π.app (op ⦋0⦌) (overcategoryVertex eK) = K :=
    simplicialOvercategoryProjection_overcategoryVertex eK
  have hval (a : Two) :
      (simplicialJoinInr _ _ ≫ qProd).app (op ⦋0⦌) (discreteVertex a) = K := by
    have h1 : simplicialJoinInr _ _ ≫ qProd =
        SSet.const (overcategoryVertex eK) ≫ π := by
      dsimp only [qProd]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
        ← Category.assoc _ q π, hq, ← Category.assoc, SSet.comp_const]
    rw [h1, SSet.const_comp]
    change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (π.app (op ⦋0⦌) (overcategoryVertex eK)) = K
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    exact hsrc
  -- Each leg of `qProd` composes with `δ` to the identity on `K`.
  have hδ_leg (a : Two) :
      homMk (hκ.apexEdge.map π) ≫
        eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
        homMk (limitConeLeg qProd (discreteVertex a)) ≫
        eqToHom (congrArg HomotopyCategory.mk (hval a)) =
      eqToHom (congrArg HomotopyCategory.mk hsrc) := by
    let v : twoPoints _⦋0⦌ := eTwo.hom.app (op ⦋0⦌) (discreteVertex a)
    have hcomp := hκ.comp π
    have hleg_eq :
        SSet.yonedaEquiv.symm (limitConeLeg qProd (discreteVertex a)).edge =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) ≫ (q ≫ π) := by
      rw [limitConeLeg_edge, Equiv.symm_apply_apply]
      dsimp only [qProd]
      rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
      have hpair : (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (X := (Δ[0] : SSet.{u})) (discreteVertex a)) ≫
          (𝟙 (Δ[0] : SSet.{u}) ×ₘ eTwo.hom) =
          𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (X := (Δ[0] : SSet.{u})) v :=
        Prod.ext (Category.id_comp _) (SSet.const_comp (discreteVertex a) eTwo.hom)
      rw [hpair]
    let ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ (q ≫ π)))
        (π.app (op ⦋0⦌) (overcategoryVertex eK)) :=
      (limitConeLeg qProd (discreteVertex a)).ofEq
        (hapex.trans (SSet.yonedaEquiv_comp _ _).symm) ((hval a).trans hsrc.symm)
    have hev : SSet.yonedaEquiv.symm ev.edge =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const v) ≫ (q ≫ π) :=
      hleg_eq
    have hcomp_v : homMk hcomp.apexEdge ≫ homMk ev = 𝟙 _ := hcomp.homMk_apexEdge_comp v hev
    have hApexEdge : hcomp.apexEdge =
        (hκ.apexEdge.map π).ofEq rfl (SSet.yonedaEquiv_comp _ _).symm := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      change SSet.yonedaEquiv.symm hcomp.apexEdge.edge =
        SSet.yonedaEquiv.symm (π.app (op ⦋1⦌) hκ.apexEdge.edge)
      rw [hcomp.yonedaEquiv_symm_apexEdge_edge, ← SSet.yonedaEquiv_symm_comp,
        hκ.yonedaEquiv_symm_apexEdge_edge, Category.assoc]
    have hEqEdge :
        homMk (hκ.apexEdge.map π) ≫
          eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
          homMk (limitConeLeg qProd (discreteVertex a)) ≫
          eqToHom (congrArg HomotopyCategory.mk ((hval a).trans hsrc.symm)) =
        homMk hcomp.apexEdge ≫ homMk ev := by
      rw [hApexEdge]
      dsimp only [ev]
      have helper : ∀ {x y y' y'' z : C _⦋0⦌} (h1 : y' = y) (h2 : y'' = y) (h3 : z = x)
          (dEdge : Edge x y) (leg : Edge y' z),
          homMk dEdge ≫ eqToHom (congrArg HomotopyCategory.mk h1.symm) ≫
            homMk leg ≫ eqToHom (congrArg HomotopyCategory.mk h3) =
          homMk (dEdge.ofEq rfl h2.symm) ≫ homMk (leg.ofEq (h1.trans h2.symm) h3) := by
        intro x y y' y'' z h1 h2 h3 dEdge leg
        subst h1 h2 h3
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg₂ (· ≫ ·) (congrArg homMk (Edge.ext rfl)) (congrArg homMk (Edge.ext rfl))
      exact helper hapex (SSet.yonedaEquiv_comp (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q) π)
        ((hval a).trans hsrc.symm) (hκ.apexEdge.map π) (limitConeLeg qProd (discreteVertex a))
    have hgoal :
        (homMk (hκ.apexEdge.map π) ≫
          eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
          homMk (limitConeLeg qProd (discreteVertex a)) ≫
          eqToHom (congrArg HomotopyCategory.mk ((hval a).trans hsrc.symm))) ≫
          eqToHom (congrArg HomotopyCategory.mk hsrc) =
        eqToHom (congrArg HomotopyCategory.mk hsrc) := by
      rw [hEqEdge, hcomp_v, Category.id_comp]
    simpa only [Category.assoc, eqToHom_trans] using hgoal
  -- Pair `f` and `g` into a morphism `t ⟶ limitConeApex qProd`, then transport to `π (limitConeApex q)`.
  let pick : Two → (HomotopyCategory.mk t ⟶ HomotopyCategory.mk K) := fun a ↦
    WalkingPair.casesOn a.down f g
  let φ : ∀ a : Two, HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ qProd).app (op ⦋0⦌) (discreteVertex a)) :=
    fun a ↦ pick a ≫ eqToHom (congrArg HomotopyCategory.mk (hval a).symm)
  obtain ⟨χ, hχ⟩ := hqProd.exists_comp_leg φ
  let e_hom : HomotopyCategory.mk t ⟶ HomotopyCategory.mk (π.app (op ⦋0⦌) (limitConeApex q)) :=
    χ ≫ eqToHom (congrArg HomotopyCategory.mk hapex)
  obtain ⟨e, he⟩ : ∃ e : Edge t (π.app (op ⦋0⦌) (limitConeApex q)), homMk e = e_hom :=
    exists_edge_of_homotopyCategory_hom e_hom
  -- Pull back the `m`-connective diagonal `δ` along `e`.
  obtain ⟨P⟩ := nonempty_slicePullback hC.isCartesianFibration e
  let δ := hκ.apexEdge.map π
  let vδ := overcategoryVertex δ
  have hvδ : IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (overVertexEdgeStruct _ vδ) :=
    (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex δ) _).2 hδ
  let mEdge := overVertexEdgeStruct t (P.functor.app (op ⦋0⦌) vδ)
  obtain ⟨σ⟩ := hdim _ mEdge (hC.isNConnective_functor P vδ hvδ)
  let r := (P.edge vδ).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex δ)
  have hsq : homMk mEdge ≫ homMk e = homMk r ≫ homMk δ :=
    homMk_comp_eq_of_square (P.yonedaEquiv_symm_overVertexEdgeStruct_functor vδ)
      (P.objectSquare_zero vδ).symm (P.objectSquare_one vδ).symm (by
        rw [← P.yonedaEquiv_symm_overVertexEdgeStruct vδ, overVertexEdgeStruct_overcategoryVertex])
  obtain ⟨hT⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  have hσ : homMk σ ≫ homMk mEdge = 𝟙 _ := hT.hom_ext _ _
  have he_factor : homMk e = (homMk σ ≫ homMk r) ≫ homMk δ := by
    rw [Category.assoc, ← hsq, reassoc_of% hσ]
  have hcommon (a : Two) :
      pick a = (homMk σ ≫ homMk r) ≫ eqToHom (congrArg HomotopyCategory.mk hsrc) := by
    have h1 : φ a ≫ eqToHom (congrArg HomotopyCategory.mk (hval a)) = pick a := by
      simp [φ]
    rw [← h1, ← hχ a, Category.assoc]
    calc
      χ ≫ homMk (limitConeLeg qProd (discreteVertex a)) ≫
          eqToHom (congrArg HomotopyCategory.mk (hval a))
        = (χ ≫ eqToHom (congrArg HomotopyCategory.mk hapex)) ≫
            eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
            homMk (limitConeLeg qProd (discreteVertex a)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hval a)) := by
          simp [Category.assoc]
      _ = homMk e ≫
            eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
            homMk (limitConeLeg qProd (discreteVertex a)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hval a)) := by
          rw [he]
      _ = (homMk σ ≫ homMk r) ≫
            homMk δ ≫
            eqToHom (congrArg HomotopyCategory.mk hapex.symm) ≫
            homMk (limitConeLeg qProd (discreteVertex a)) ≫
            eqToHom (congrArg HomotopyCategory.mk (hval a)) := by
          rw [he_factor, Category.assoc]
      _ = (homMk σ ≫ homMk r) ≫ eqToHom (congrArg HomotopyCategory.mk hsrc) := by
          rw [hδ_leg a]
  exact (hcommon ⟨.left⟩).trans (hcommon ⟨.right⟩).symm

/-- **HTT p. 730 (homotopy dimension bounds strong cohomological dimension).**
If an `∞`-topos `X` has homotopy dimension `≤ n` (`n : WithBot ℕ`), then every `k`-connective
object `K` for `k > n` has trivial `π₀ Map_X(t, K)`; in particular, `X` has strong cohomological
dimension `≤ n`. -/
theorem hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) {n : WithBot ℕ}
    (hdim : HasHomotopyDimensionLE X t n) : HasStrongCohomologicalDimLE X t n := by
  let := hX.connectivityAmbient.quasicategory
  cases n with
  | bot =>
    -- When `n = -1`, `X` is equivalent to `Δ[0]` by HTT Example 7.2.1.2, so every hom-set in `hX`
    -- is a subsingleton.
    have hSmallEmpty : FunctorToTypes.Small.{u} (⊥_ SSet.{u + 1}) := fun d ↦ by
      have : IsEmpty ((⊥_ SSet.{u + 1}).obj d) :=
        ⟨fun x ↦ ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 2})).app d x).elim⟩
      exact ⟨PEmpty.{u + 1}, ⟨Equiv.equivPEmpty _⟩⟩
    have hInitX : ∃ i : X _⦋0⦌, IsInitial X i := by
      obtain ⟨q, hq, hc⟩ := hX.admitsSmallColimits (initial.to X)
      have hcol : IsInfinityColimit (initial.to X)
          ((simplicialUndercategoryVertexEquiv (initial.to X)).symm ⟨q, hq⟩) :=
        (isInfinityColimit_iff_isColimitDiagram (initial.to X) _).2 (by
          rwa [Equiv.apply_symm_apply])
      exact (exists_isInfinityColimit_iff_exists_isInitial_of_isInitial
        (initialIsInitial (C := SSet.{u + 1})) (initial.to X)).1 ⟨_, hcol⟩
    obtain ⟨i, hi⟩ := hInitX
    have hUniv : HasUniversalColimitsOfShape (⊥_ SSet.{u + 1}) X :=
      hX.hasSmallUniversalColimits (⊥_ SSet.{u + 1})
    have hEq : SimplicialMap.IsCategoricalEquivalence (stdSimplex.isTerminalObj₀.from X) :=
      (hasHomotopyDimensionLE_bot_iff_isCategoricalEquivalence hUniv hi ht).1 hdim
    have : (mapHomotopyCategory (stdSimplex.isTerminalObj₀.from X)).IsEquivalence :=
      hEq.isEquivalence_mapHomotopyCategory
    intro k _ p _
    suffices Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk (emTarget p)) from
      (cohomologySetEquivHom t (emTarget p)).subsingleton
    refine ⟨fun f g ↦ ?_⟩
    apply (mapHomotopyCategory (stdSimplex.isTerminalObj₀.from X)).map_injective
    have : Subsingleton ((Δ[0] : SSet.{u + 1}) _⦋1⦌) :=
      ⟨fun a b ↦ stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _⟩
    have : ∀ x y : (Δ[0] : SSet.{u + 1}).HomotopyCategory, Subsingleton (x ⟶ y) := by
      intro x y
      refine ⟨fun u v ↦ ?_⟩
      obtain ⟨e₁, rfl⟩ := exists_edge_of_homotopyCategory_hom u
      obtain ⟨e₂, rfl⟩ := exists_edge_of_homotopyCategory_hom v
      congr 1
      apply Edge.ext
      exact Subsingleton.elim e₁.edge e₂.edge
    exact Subsingleton.elim _ _
  | coe m =>
    intro k hk p hp
    have hmk : m + 1 ≤ k := Nat.succ_le_of_lt (WithBot.coe_lt_coe.1 hk)
    exact subsingleton_cohomologySet_of_hasHomotopyDimensionLE_nat hX.connectivityAmbient ht hdim
      ((isEilenbergMacLaneObject_iff.1 hp).2.2.mono
        (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hmk)))

/-- **HTT p. 730 (homotopy dimension bounds cohomological dimension).**
If an `∞`-topos `X` has homotopy dimension `≤ n`, then `X` has cohomological dimension `≤ n`
in the sense of Definition 7.2.2.18. -/
theorem hasCohomologicalDimLE_of_hasHomotopyDimensionLE {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) {n : WithBot ℕ}
    (hdim : HasHomotopyDimensionLE X t n) : HasCohomologicalDimLE X hX t n :=
  (hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE hX ht hdim).hasCohomologicalDimLE hX

end CohomologicalDimension

/-! ### Section 4: Computations for `spaces` -/

section Spaces

/-- For any type `A : Type u` and any final object `t` of `spaces.{u}`,
`H^0(spaces; discreteKan A) = π₀ Map_{spaces}(t, discreteKan A) ≃ A`. -/
def cohomologySet_spaces_discreteKan_equiv (A : Type u) {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) :
    cohomologySet t (spaces.ofKan (discreteKan A)) ≃ A := by
  refine (cohomologySetEquivOfFinal ht isFinal_onePointSpace _).trans ?_
  refine (cohomologySetEquivHom (spaces.ofKan onePointSpace) (spaces.ofKan (discreteKan A))).trans ?_
  let e₀ : π₀ (discreteKan A).obj ≃ A := π₀DiscreteKanEquiv A
  refine
    { toFun := fun f ↦ e₀ (spacesπ₀.map f (π₀.mk (X := onePointSpace.obj) PUnit.unit))
      invFun := fun a ↦ homMk (spacesEdgeOfHom (pointHom (Y := discreteKan A) a))
      left_inv := fun f ↦ by
        obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom f
        refine homMk_eq_of_π₀_mk_eq _ e ?_
        have h1 : (spacesHom (spacesEdgeOfHom (pointHom (Y := discreteKan A)
            (e₀ (spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.obj) PUnit.unit)))))).hom.app
              (op ⦋0⦌) PUnit.unit =
            e₀ (spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.obj) PUnit.unit)) := by
          rw [spacesHom_spacesEdgeOfHom]
          rfl
        change π₀.mk ((spacesHom (spacesEdgeOfHom (pointHom (Y := discreteKan A)
            (e₀ (spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.obj) PUnit.unit)))))).hom.app
              (op ⦋0⦌) PUnit.unit) = _
        rw [h1]
        apply e₀.injective
        have h2 : spacesπ₀.map (homMk e) (π₀.mk (X := onePointSpace.obj) PUnit.unit) =
            π₀.mk ((spacesHom e).hom.app (op ⦋0⦌) PUnit.unit) :=
          (spacesπ₀_map_homMk e _).trans (mapπ₀_mk _ _)
        rw [h2]
        exact π₀DiscreteKanEquiv_mk _
      right_inv := fun a ↦ by
        change e₀ (spacesπ₀.map (homMk (spacesEdgeOfHom (pointHom (Y := discreteKan A) a)))
            (π₀.mk (X := onePointSpace.obj) PUnit.unit)) = a
        have h1 : spacesπ₀.map (homMk (spacesEdgeOfHom (pointHom (Y := discreteKan A) a)))
            (π₀.mk (X := onePointSpace.obj) PUnit.unit) =
            π₀.mk (X := (discreteKan A).obj) a := by
          refine (spacesπ₀_map_homMk _ _).trans ?_
          rw [spacesHom_spacesEdgeOfHom]
          exact mapπ₀_mk _ _
        rw [h1]
        exact π₀DiscreteKanEquiv_mk a }

/-- `spaces.{u}` has strong cohomological dimension `≤ 0`: for every `k ≥ 1` and every
Eilenberg–MacLane space `p` of degree `k`, `H^k(spaces; p)` is trivial. -/
theorem hasStrongCohomologicalDimLE_zero_spaces {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) : HasStrongCohomologicalDimLE spaces.{u} t 0 :=
  hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE isInfinityTopos_spaces ht
    (hasHomotopyDimensionLE_zero_spaces ht)

/-- `spaces.{u}` has cohomological dimension `≤ 0` (HTT Definition 7.2.2.18). -/
theorem hasCohomologicalDimLE_zero_spaces {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) :
    HasCohomologicalDimLE spaces.{u} isInfinityTopos_spaces t 0 :=
  (hasStrongCohomologicalDimLE_zero_spaces ht).hasCohomologicalDimLE isInfinityTopos_spaces

/-- Internal helper: object function for `pointedDiscreteChain`. -/
private def pointedDiscreteObj {k : ℕ} (α : (Δ[1] : SSet.{u + 1}) _⦋k⦌)
    (c : ComposableArrows CommGrpCat.{u} k) (i : Fin (k + 1)) : KanCat.{u} :=
  if (stdSimplex.objEquiv α).toOrderHom i = 0 then onePointSpace.{u}
  else discreteKan (c.obj i)

/-- Internal helper: the arrow functor `Fin 2 × CommGrpCat.{u} ⥤ KanCat.{u}` on a composable chain
and simplex `α : ⦋k⦌ ⟶ ⦋1⦌`. -/
private def pointedDiscreteChain {k : ℕ} (α : (Δ[1] : SSet.{u + 1}) _⦋k⦌)
    (c : ComposableArrows CommGrpCat.{u} k) : ComposableArrows KanCat.{u} k where
  obj := pointedDiscreteObj α c
  map {i j} hij :=
    if hi : (stdSimplex.objEquiv α).toOrderHom i = 0 then
      if hj : (stdSimplex.objEquiv α).toOrderHom j = 0 then
        eqToHom (by simp only [pointedDiscreteObj, hi, hj, ↓reduceIte])
      else
        eqToHom (by simp only [pointedDiscreteObj, hi, ↓reduceIte]) ≫
          pointHom (Y := discreteKan (c.obj j)) (1 : c.obj j) ≫
          eqToHom (by simp only [pointedDiscreteObj, hj, ↓reduceIte])
    else
      have hj : (stdSimplex.objEquiv α).toOrderHom j ≠ 0 := by
        intro hj0
        have hle := (stdSimplex.objEquiv α).toOrderHom.monotone (leOfHom hij)
        rw [hj0] at hle
        exact hi (le_antisymm hle (Fin.zero_le _))
      eqToHom (by simp only [pointedDiscreteObj, hi, ↓reduceIte]; rfl) ≫
        discreteKanFunctor.map (TypeCat.ofHom (c.map hij).hom) ≫
        eqToHom (by simp only [pointedDiscreteObj, hj, ↓reduceIte]; rfl)
  map_id i := by
    by_cases hi : (stdSimplex.objEquiv α).toOrderHom i = 0
    · simp only [hi, ↓reduceDIte, eqToHom_refl]
    · simp only [hi, ↓reduceDIte]
      have hid : TypeCat.ofHom (c.map (𝟙 i)).hom = 𝟙 (c.obj i : Type u) := by
        rw [c.map_id]
        rfl
      rw [hid, discreteKanFunctor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp {i j l} hij hjl := by
    by_cases hi : (stdSimplex.objEquiv α).toOrderHom i = 0
    · by_cases hj : (stdSimplex.objEquiv α).toOrderHom j = 0
      · by_cases hl : (stdSimplex.objEquiv α).toOrderHom l = 0
        · simp only [hi, hj, hl, ↓reduceDIte, eqToHom_trans]
        · simp only [hi, hj, hl, ↓reduceDIte, eqToHom_trans_assoc]
      · have hl : (stdSimplex.objEquiv α).toOrderHom l ≠ 0 := by
          intro hl0
          have hle := (stdSimplex.objEquiv α).toOrderHom.monotone (leOfHom hjl)
          rw [hl0] at hle
          exact hj (le_antisymm hle (Fin.zero_le _))
        simp only [hi, hj, hl, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc]
        congr 1
        have h1 : pointHom (Y := discreteKan (c.obj j)) (1 : c.obj j) ≫
            discreteKanFunctor.map (TypeCat.ofHom (c.map hjl).hom) =
            pointHom (Y := discreteKan (c.obj l)) (1 : c.obj l) := by
          refine ObjectProperty.hom_ext _ ?_
          ext ⟨m⟩ x
          change (c.map hjl).hom 1 = 1
          exact map_one (c.map hjl).hom
        change pointHom (Y := discreteKan (c.obj l)) (1 : c.obj l) ≫
            eqToHom (show discreteKan (c.obj l) = pointedDiscreteObj α c l by
              simp only [pointedDiscreteObj, hl, ↓reduceIte]) =
          pointHom (Y := discreteKan (c.obj j)) (1 : c.obj j) ≫
            eqToHom (rfl : discreteKan (c.obj j) = discreteKanFunctor.obj (c.obj j)) ≫
            discreteKanFunctor.map (TypeCat.ofHom (c.map hjl).hom) ≫
            eqToHom (show discreteKanFunctor.obj (c.obj l) = pointedDiscreteObj α c l by
              simp only [pointedDiscreteObj, hl, ↓reduceIte]; rfl)
        rw [eqToHom_refl, Category.id_comp]
        exact (congrArg (· ≫ eqToHom (show discreteKan (c.obj l) = pointedDiscreteObj α c l by
            simp only [pointedDiscreteObj, hl, ↓reduceIte])) h1.symm).trans (Category.assoc _ _ _)
    · have hj : (stdSimplex.objEquiv α).toOrderHom j ≠ 0 := by
        intro hj0
        have hle := (stdSimplex.objEquiv α).toOrderHom.monotone (leOfHom hij)
        rw [hj0] at hle
        exact hi (le_antisymm hle (Fin.zero_le _))
      have hl : (stdSimplex.objEquiv α).toOrderHom l ≠ 0 := by
        intro hl0
        have hle := (stdSimplex.objEquiv α).toOrderHom.monotone (leOfHom (hij ≫ hjl))
        rw [hl0] at hle
        exact hi (le_antisymm hle (Fin.zero_le _))
      simp only [hi, hj, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
      have hcomp : TypeCat.ofHom (c.map (hij ≫ hjl)).hom =
          TypeCat.ofHom (c.map hij).hom ≫ TypeCat.ofHom (c.map hjl).hom := by
        rw [c.map_comp]
        rfl
      rw [hcomp, discreteKanFunctor.map_comp, Category.assoc]

/-- Internal helper: `Δ[1] ⊗ nerve (CommGrpCat.{u}) ⟶ nerve (KanCat.{u})` sending `(0, A)` to
`onePointSpace`, `(1, A)` to `discreteKan A`, and `(0 → 1, f)` to `pointHom 1`. -/
private def pointedDiscreteUncurry :
    (Δ[1] : SSet.{u + 1}) ⊗ nerve (CommGrpCat.{u}) ⟶ nerve (KanCat.{u}) where
  app n := TypeCat.ofHom fun p ↦ pointedDiscreteChain p.1 p.2
  naturality {m n} f := by
    ext ⟨α, c⟩
    refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun i j hij ↦ ?_)
    let α' : (Δ[1] : SSet.{u + 1}) _⦋n.unop.len⦌ := (Δ[1] : SSet.{u + 1}).map f α
    let c' : ComposableArrows CommGrpCat.{u} n.unop.len := (nerve CommGrpCat.{u}).map f c
    let c0 : ComposableArrows CommGrpCat.{u} m.unop.len := c
    change (pointedDiscreteChain α' c').map hij =
      (pointedDiscreteChain α c0).map (f.unop.toOrderHom.monotone.functor.map hij)
    dsimp only [pointedDiscreteChain]
    have hval (r : Fin (n.unop.len + 1)) :
        (stdSimplex.objEquiv α').toOrderHom r =
          (stdSimplex.objEquiv α).toOrderHom (f.unop.toOrderHom r) := rfl
    have hobj (r : Fin (n.unop.len + 1)) :
        f.unop.toOrderHom.monotone.functor.obj r = f.unop.toOrderHom r := rfl
    by_cases hi : (stdSimplex.objEquiv α).toOrderHom (f.unop.toOrderHom i) = 0
    · by_cases hj : (stdSimplex.objEquiv α).toOrderHom (f.unop.toOrderHom j) = 0
      · simp only [hval, hobj, hi, hj, ↓reduceDIte]
        rfl
      · simp only [hval, hobj, hi, hj, ↓reduceDIte]
        rfl
    · simp only [hval, hobj, hi, ↓reduceDIte]
      rfl

/-- The simplicial map `nerve (CommGrpCat.{u}) ⟶ (ihom Δ[1]).obj spaces.{u}` sending each
commutative group `A` to `pointHom 1 : onePointSpace ⟶ discreteKan A`. -/
private def pointedDiscreteToArrow :
    nerve (CommGrpCat.{u}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
  MonoidalClosed.curry
    (pointedDiscreteUncurry ≫ ordinaryToSimplicialNerve KanCat.{u})

private theorem pointedDiscreteToArrow_vertex_endpoints (A : CommGrpCat.{u}) :
    emSource (pointedDiscreteToArrow.app (op ⦋0⦌) (nerveEquiv.symm A)) =
      spaces.ofKan onePointSpace.{u} ∧
    emTarget (pointedDiscreteToArrow.app (op ⦋0⦌) (nerveEquiv.symm A)) =
      spaces.ofKan (discreteKan A) := by
  have hEndpoint (k : Fin 2) :
      (arrowEndpoint spaces.{u} k).app (op ⦋0⦌)
        (pointedDiscreteToArrow.app (op ⦋0⦌) (nerveEquiv.symm A)) =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌)
        (pointedDiscreteUncurry.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm k, nerveEquiv.symm A)) := by
    change (pointedDiscreteToArrow ≫ arrowEndpoint spaces.{u} k).app (op ⦋0⦌) (nerveEquiv.symm A) = _
    rw [pointedDiscreteToArrow, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    rfl
  constructor
  · rw [emSource, hEndpoint 0]
    exact spaces.vertexEquiv.injective rfl
  · rw [emTarget, hEndpoint 1]
    exact spaces.vertexEquiv.injective rfl

private theorem isEilenbergMacLaneObject_pointedDiscrete (A : CommGrpCat.{u}) :
    IsEilenbergMacLaneObject 0 (pointedDiscreteToArrow.app (op ⦋0⦌) (nerveEquiv.symm A)) := by
  obtain ⟨hsrc, htgt⟩ := pointedDiscreteToArrow_vertex_endpoints A
  rw [isEilenbergMacLaneObject_iff]
  change IsFinal spaces.{u} (emSource _) ∧ IsTruncatedObject 0 (emTarget _) ∧
    IsNConnectiveObject _ (emTarget _)
  rw [hsrc, htgt]
  refine ⟨isFinal_onePointSpace, isTruncatedObject_ofKan_discreteKan A, ?_⟩
  obtain ⟨e, he₁, he₀⟩ := isFinal_onePointSpace.exists_hom (spaces.ofKan (discreteKan A))
  let f : Edge (spaces.ofKan (discreteKan A)) (spaces.ofKan onePointSpace) := Edge.mk e he₁ he₀
  let pEdge : Edge (spaces.ofKan onePointSpace) (spaces.ofKan (discreteKan A)) :=
    spacesEdgeOfHom (pointHom (Y := discreteKan A) (1 : A))
  refine (isNConnectiveObject_iff isFinal_onePointSpace f).2 ((isNConnective_zero_iff f).2 ?_)
  obtain ⟨hT⟩ := ((isTruncatedObject_neg_two_iff_isHFinal (spaces.ofKan onePointSpace)).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 isFinal_onePointSpace)).isTerminal_homotopyCategory
  exact isInfinityTopos_spaces.connectivityAmbient.isEffectiveEpimorphism_of_comp
    (hT.hom_ext (homMk pEdge ≫ homMk f) (homMk (Edge.id _)))
    ((isNConnective_zero_iff (Edge.id _)).1
      (isNConnective_of_isIso (Edge.id _) (by rw [HomotopyCategory.homMk_id]; infer_instance) 0))

private theorem pointedDiscreteToArrow_range :
    Subcomplex.range (pointedDiscreteToArrow.{u}) ≤ eilenbergMacLaneObjects spaces.{u} 0 := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective v
  exact isEilenbergMacLaneObject_pointedDiscrete A

/-- The simplicial map `nerve (CommGrpCat.{u}) ⟶ eilenbergMacLaneObjects spaces.{u} 0`. -/
private def pointedDiscreteToEMZero :
    nerve (CommGrpCat.{u}) ⟶ (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}) :=
  Subcomplex.lift pointedDiscreteToArrow pointedDiscreteToArrow_range

/-- Canonical functor `C ⥤ (nerve C).HomotopyCategory` for any (possibly large) category `C`. -/
private def toNerveHomotopyCategory (C : Type v) [Category.{u} C] :
    C ⥤ (nerve C).HomotopyCategory where
  obj X := HomotopyCategory.mk (X := nerve C) (nerveEquiv.symm X : (nerve C) _⦋0⦌)
  map f := homMk (nerve.edgeMk f)
  map_id X := by
    have h : nerve.edgeMk (𝟙 X) = SSet.Edge.id (X := nerve C) (nerveEquiv.symm X : (nerve C) _⦋0⦌) := by
      apply Edge.ext
      change ComposableArrows.mk₁ (𝟙 X) = (nerve C).σ 0 (ComposableArrows.mk₀ X)
      exact (nerve.σ₀_mk₀_eq X).symm
    exact (congrArg homMk h).trans
      (HomotopyCategory.homMk_id (X := nerve C) (nerveEquiv.symm X : (nerve C) _⦋0⦌))
  map_comp f g := by
    exact (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (ComposableArrows.mk₂ f g)
        (nerve.δ₂_mk₂_eq f g) (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g))).symm

/-- The functor `CommGrpCat.{u} ⥤ h(EM_0(spaces.{u}))` sending each commutative group `A` to
`1 ⟶ discreteKan A`. -/
def pointedDiscreteEMZeroFunctor :
    CommGrpCat.{u} ⥤ (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
  toNerveHomotopyCategory CommGrpCat.{u} ⋙ mapHomotopyCategory pointedDiscreteToEMZero

/-- The target of `pointedDiscreteEMZeroFunctor.obj A` is `spaces.ofKan (discreteKan A)`. -/
theorem emTarget_pointedDiscreteEMZeroFunctor (A : CommGrpCat.{u}) :
    emTarget (HomotopyCategory.objEquiv (pointedDiscreteEMZeroFunctor.obj A)).val =
      spaces.ofKan (discreteKan A) :=
  (pointedDiscreteToArrow_vertex_endpoints A).2

/-- On morphisms, `pointedDiscreteEMZeroFunctor ⋙ emTargetFunctor` acts as `discreteKanFunctor`. -/
private theorem emTargetFunctor_map_pointedDiscrete {A B : CommGrpCat.{u}} (f : A ⟶ B) :
    (emTargetFunctor spaces.{u} 0).map (pointedDiscreteEMZeroFunctor.map f) =
      eqToHom (congrArg HomotopyCategory.mk (emTarget_pointedDiscreteEMZeroFunctor A)) ≫
        homMk (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom))) ≫
        eqToHom (congrArg HomotopyCategory.mk (emTarget_pointedDiscreteEMZeroFunctor B).symm) := by
  have hEdge :
      ((nerve.edgeMk f).map (pointedDiscreteToEMZero ≫
          (eilenbergMacLaneObjects spaces.{u} 0).ι ≫ arrowEndpoint spaces.{u} 1)).edge =
        (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom))).edge := by
    have hι : pointedDiscreteToEMZero ≫ (eilenbergMacLaneObjects spaces.{u} 0).ι =
        pointedDiscreteToArrow := Subcomplex.lift_ι _ _
    rw [← Category.assoc, hι]
    change (pointedDiscreteToArrow ≫ arrowEndpoint spaces.{u} 1).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f) = _
    rw [pointedDiscreteToArrow, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (discreteKanFunctor.map (TypeCat.ofHom f.hom)))
    congr 1
    refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun i j hij ↦ ?_)
    let fNerve : (nerve CommGrpCat.{u}) _⦋1⦌ := ComposableArrows.mk₁ f
    let α : (Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
      ((LeanFormalizations.Quasicategories.leftCylinderEndpoint 1
        (nerve CommGrpCat.{u})).app (op ⦋1⦌) fNerve).1
    have hconst (r : Fin 2) : (stdSimplex.objEquiv α).toOrderHom r ≠ 0 := by
      have h1 : (stdSimplex.objEquiv α).toOrderHom r = 1 := by
        fin_cases r <;> rfl
      rw [h1]
      decide
    change (pointedDiscreteChain α fNerve).map hij =
      eqToHom _ ≫ (ComposableArrows.mk₁ (discreteKanFunctor.map (TypeCat.ofHom f.hom))).map hij ≫
        eqToHom _
    dsimp only [pointedDiscreteChain]
    rw [dite_eq_right (hconst i)]
    fin_cases i <;> fin_cases j
    · change discreteKanFunctor.map (𝟙 (A : Type u)) = 𝟙 (discreteKan A)
      exact discreteKanFunctor.map_id (A : Type u)
    · rfl
    · exact absurd (leOfHom hij) (by decide)
    · change discreteKanFunctor.map (𝟙 (B : Type u)) = 𝟙 (discreteKan B)
      exact discreteKanFunctor.map_id (B : Type u)
  have hMap : (emTargetFunctor spaces.{u} 0).map (pointedDiscreteEMZeroFunctor.map f) =
      homMk ((nerve.edgeMk f).map (pointedDiscreteToEMZero ≫
        (eilenbergMacLaneObjects spaces.{u} 0).ι ≫ arrowEndpoint spaces.{u} 1)) := rfl
  rw [hMap]
  have helper : ∀ {x y : spaces.{u} _⦋0⦌} (hx : x = spaces.ofKan (discreteKan A))
      (hy : y = spaces.ofKan (discreteKan B)) (e : Edge x y),
      e.edge = (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom))).edge →
      homMk e = eqToHom (congrArg HomotopyCategory.mk hx) ≫
        homMk (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom))) ≫
        eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
    intro x y hx hy e he
    subst hx hy
    simp only [eqToHom_refl, Category.id_comp]
    exact congrArg homMk (Edge.ext he)
  exact helper (emTarget_pointedDiscreteEMZeroFunctor A)
    (emTarget_pointedDiscreteEMZeroFunctor B) _ hEdge

/-- `pointedDiscreteEMZeroFunctor` preserves finite products. -/
theorem preservesFiniteProducts_pointedDiscreteEMZeroFunctor :
    PreservesFiniteProducts pointedDiscreteEMZeroFunctor.{u} := by
  let : HasFiniteProducts (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects isInfinityTopos_spaces 0
  have : PreservesFiniteProducts (emTargetFunctor spaces.{u} 0) :=
    preservesFiniteProducts_emTargetFunctor isInfinityTopos_spaces 0
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let := quasicategory_eilenbergMacLaneObjects (C := spaces.{u}) 0
  refine ⟨fun m ↦ ⟨fun {F} ↦ ?_⟩⟩
  let G := pointedDiscreteEMZeroFunctor.{u}
  let cP : LimitCone F := getLimitCone F
  let cQ : LimitCone (F ⋙ G) := getLimitCone (F ⋙ G)
  refine preservesLimit_of_preserves_limit_cone cP.isLimit ?_
  let φ : G.obj cP.cone.pt ⟶ cQ.cone.pt := cQ.isLimit.lift (G.mapCone cP.cone)
  have hφ_fac (j : Discrete (Fin m)) : φ ≫ cQ.cone.π.app j = G.map (cP.cone.π.app j) :=
    cQ.isLimit.fac (G.mapCone cP.cone) j
  have hIso : IsIso φ := by
    let emIncl := (eilenbergMacLaneObjects spaces.{u} 0).ι
    have hff : Nonempty (mapHomotopyCategory emIncl).FullyFaithful := by
      unfold emIncl eilenbergMacLaneObjects
      exact (isFullyFaithful_fullSubcategory_ι (C := (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u})
        (fun p ↦ IsEilenbergMacLaneObject 0 (HomotopyCategory.objEquiv p))).ordinary
    have : (mapHomotopyCategory emIncl).ReflectsIsomorphisms := hff.some.reflectsIsomorphisms
    have hMapIso : IsIso ((mapHomotopyCategory emIncl).map φ) := by
      refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff
        ((mapHomotopyCategory emIncl).map φ)).2 fun a ↦ ?_
      have ha : a = stdSimplex.obj₀Equiv.symm 0 ∨ a = stdSimplex.obj₀Equiv.symm 1 := by
        have := Fin.eq_zero_or_eq_succ (stdSimplex.obj₀Equiv a)
        rcases this with h0 | ⟨k, hk⟩
        · left; exact stdSimplex.obj₀Equiv.injective (h0.trans (Equiv.apply_symm_apply _ _).symm)
        · right; exact stdSimplex.obj₀Equiv.injective (by
            rw [Equiv.apply_symm_apply, hk]; exact congrArg Fin.succ (Fin.eq_zero k))
      rcases ha with rfl | rfl
      · have hsrc₁ : IsFinal spaces.{u}
            (emSource (HomotopyCategory.objEquiv (G.obj cP.cone.pt)).val) :=
          (isEilenbergMacLaneObject_iff.1
            (mem_eilenbergMacLaneObjects_iff.1 (HomotopyCategory.objEquiv (G.obj cP.cone.pt)).2)).1
        have hsrc₂ : IsFinal spaces.{u}
            (emSource (HomotopyCategory.objEquiv cQ.cone.pt).val) :=
          (isEilenbergMacLaneObject_iff.1
            (mem_eilenbergMacLaneObjects_iff.1 (HomotopyCategory.objEquiv cQ.cone.pt).2)).1
        obtain ⟨hT₁⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hsrc₁)).isTerminal_homotopyCategory
        obtain ⟨hT₂⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hsrc₂)).isTerminal_homotopyCategory
        have heval : LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) spaces.{u} (stdSimplex.obj₀Equiv.symm 0) =
              arrowEndpoint spaces.{u} 0 := rfl
        rw [heval]
        exact ⟨⟨hT₁.from _, hT₁.hom_ext _ _, hT₂.hom_ext _ _⟩⟩
      · have heval : LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
            (Δ[1] : SSet.{u + 1}) spaces.{u} (stdSimplex.obj₀Equiv.symm 1) =
              arrowEndpoint spaces.{u} 1 := rfl
        rw [heval]
        have hcomp : mapHomotopyCategory emIncl ⋙ mapHomotopyCategory (arrowEndpoint spaces.{u} 1) =
            emTargetFunctor spaces.{u} 0 :=
          congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp emIncl (arrowEndpoint spaces.{u} 1)).symm
        suffices IsIso ((emTargetFunctor spaces.{u} 0).map φ) by
          change IsIso ((mapHomotopyCategory emIncl ⋙ mapHomotopyCategory (arrowEndpoint spaces.{u} 1)).map φ)
          rw [Functor.congr_hom hcomp φ]
          infer_instance
        have hLimQ : IsLimit ((emTargetFunctor spaces.{u} 0).mapCone cQ.cone) :=
          isLimitOfPreserves (emTargetFunctor spaces.{u} 0) cQ.isLimit
        have hLimP : IsLimit ((emTargetFunctor spaces.{u} 0).mapCone (G.mapCone cP.cone)) := by
          let T := emTargetFunctor spaces.{u} 0
          let ePoint (B : CommGrpCat.{u}) :
              π₀ (spaces.vertexEquiv (HomotopyCategory.objEquiv (T.obj (G.obj B)))).obj ≃ B :=
            (Equiv.cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj)
              (emTarget_pointedDiscreteEMZeroFunctor B))).trans (π₀DiscreteKanEquiv B)
          let hhom (B : CommGrpCat.{u}) (x : spaces.{u}.HomotopyCategory) :
              (x ⟶ T.obj (G.obj B)) ≃
                (π₀ (spaces.vertexEquiv (HomotopyCategory.objEquiv x)).obj → B) :=
            (Equiv.ofBijective _ (bijective_spacesπ₀_map (emTarget_pointedDiscreteEMZeroFunctor B))).trans
              (Equiv.arrowCongr (Equiv.refl _) (ePoint B))
          let cTypes : IsLimit ((forget CommGrpCat.{u}).mapCone cP.cone) :=
            isLimitOfPreserves (forget CommGrpCat.{u}) cP.isLimit
          let eTypes (S : Type u) :
              (S → (cP.cone.pt : Type u)) ≃ (∀ j : Discrete (Fin m), S → (F.obj j : Type u)) :=
            { toFun := fun ψ j s ↦ (cP.cone.π.app j).hom (ψ s)
              invFun := fun ψ s ↦ (Types.isLimitEquivSections cTypes).symm
                ⟨fun j ↦ ψ j s, fun {j k} f ↦ by
                  have hjk : j = k := Discrete.ext (Discrete.eq_of_hom f)
                  subst hjk
                  have hf : f = 𝟙 j := Subsingleton.elim _ _
                  subst hf
                  simp⟩
              left_inv := fun ψ ↦ funext fun s ↦ by
                apply (Types.isLimitEquivSections cTypes).injective
                ext j
                exact congrArg (fun sec ↦ sec.val j)
                  ((Types.isLimitEquivSections cTypes).apply_symm_apply _)
              right_inv := fun ψ ↦ funext fun j ↦ funext fun s ↦ by
                exact congrArg (fun sec ↦ sec.val j)
                  ((Types.isLimitEquivSections cTypes).apply_symm_apply _) }
          have hhhom_comp (B₁ B₂ : CommGrpCat.{u}) (f : B₁ ⟶ B₂) (x : spaces.{u}.HomotopyCategory)
              (g : x ⟶ T.obj (G.obj B₁))
              (c : π₀ (spaces.vertexEquiv (HomotopyCategory.objEquiv x)).obj) :
              hhom B₂ x (g ≫ T.map (G.map f)) c = f.hom (hhom B₁ x g c) := by
            change π₀DiscreteKanEquiv B₂
                (cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj)
                  (emTarget_pointedDiscreteEMZeroFunctor B₂))
                  (spacesπ₀.map (g ≫ T.map (G.map f)) c)) =
              f.hom (π₀DiscreteKanEquiv B₁
                (cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj)
                  (emTarget_pointedDiscreteEMZeroFunctor B₁))
                  (spacesπ₀.map g c)))
            rw [Functor.map_comp]
            change π₀DiscreteKanEquiv B₂
                (cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj)
                  (emTarget_pointedDiscreteEMZeroFunctor B₂))
                  (spacesπ₀.map (T.map (G.map f)) (spacesπ₀.map g c))) = _
            rw [emTargetFunctor_map_pointedDiscrete f]
            have hStep : ∀ (y₁ y₂ : spaces.{u} _⦋0⦌) (hy₁ : y₁ = spaces.ofKan (discreteKan B₁))
                (hy₂ : y₂ = spaces.ofKan (discreteKan B₂)) (u : π₀ (spaces.vertexEquiv y₁).obj),
                π₀DiscreteKanEquiv B₂ (cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj) hy₂)
                  (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hy₁) ≫
                    homMk (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom))) ≫
                    eqToHom (congrArg HomotopyCategory.mk hy₂.symm)) u)) =
                  f.hom (π₀DiscreteKanEquiv B₁
                    (cast (congrArg (fun y ↦ π₀ (spaces.vertexEquiv y).obj) hy₁) u)) := by
              intro y₁ y₂ hy₁ hy₂ u
              subst hy₁ hy₂
              simp only [eqToHom_refl, Category.id_comp]
              change π₀DiscreteKanEquiv B₂
                (spacesπ₀.map (homMk (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom)))) u) =
                f.hom (π₀DiscreteKanEquiv B₁ u)
              induction u with | _ a =>
              have h1 : spacesπ₀.map
                  (homMk (spacesEdgeOfHom (discreteKanFunctor.map (TypeCat.ofHom f.hom))))
                  (π₀.mk (X := (discreteKan B₁).obj) a) =
                  π₀.mk (X := (discreteKan B₂).obj) (f.hom a) := by
                refine (spacesπ₀_map_homMk _ _).trans ?_
                rw [spacesHom_spacesEdgeOfHom]
                exact mapπ₀_mk _ _
              exact (congrArg (π₀DiscreteKanEquiv B₂) h1).trans
                ((π₀DiscreteKanEquiv_mk (f.hom a)).trans
                  (congrArg f.hom (π₀DiscreteKanEquiv_mk (a : B₁)).symm))
            exact hStep _ _ (emTarget_pointedDiscreteEMZeroFunctor B₁)
              (emTarget_pointedDiscreteEMZeroFunctor B₂) _
          refine
            { lift := fun s ↦ (hhom cP.cone.pt s.pt).symm
                ((eTypes _).symm fun j ↦ hhom (F.obj j) s.pt (s.π.app j))
              fac := fun s j ↦ by
                apply (hhom (F.obj j) s.pt).injective
                ext c
                change hhom (F.obj j) s.pt (_ ≫ T.map (G.map (cP.cone.π.app j))) c = _
                rw [hhhom_comp]
                have h1 := (hhom cP.cone.pt s.pt).apply_symm_apply
                  ((eTypes _).symm fun j ↦ hhom (F.obj j) s.pt (s.π.app j))
                change (cP.cone.π.app j).hom (hhom cP.cone.pt s.pt
                  ((hhom cP.cone.pt s.pt).symm _) c) = _
                rw [h1]
                exact congrFun (congrFun ((eTypes _).apply_symm_apply _) j) c
              uniq := fun s m hm ↦ by
                apply (hhom cP.cone.pt s.pt).injective
                rw [Equiv.apply_symm_apply]
                apply (eTypes _).injective
                rw [Equiv.apply_symm_apply]
                funext j c
                rw [← hm j]
                change (cP.cone.π.app j).hom (hhom cP.cone.pt s.pt m c) =
                  hhom (F.obj j) s.pt (m ≫ T.map (G.map (cP.cone.π.app j))) c
                exact (hhhom_comp _ _ _ _ _ _).symm }
        have hIsoCones : (emTargetFunctor spaces.{u} 0).mapCone (G.mapCone cP.cone) ≅
            (emTargetFunctor spaces.{u} 0).mapCone cQ.cone :=
          IsLimit.uniqueUpToIso hLimP hLimQ
        have hEq : (emTargetFunctor spaces.{u} 0).map φ = hIsoCones.hom.hom := by
          apply hLimQ.hom_ext
          intro j
          change (emTargetFunctor spaces.{u} 0).map φ ≫
              (emTargetFunctor spaces.{u} 0).map (cQ.cone.π.app j) =
            hIsoCones.hom.hom ≫ ((emTargetFunctor spaces.{u} 0).mapCone cQ.cone).π.app j
          rw [← (emTargetFunctor spaces.{u} 0).map_comp, hφ_fac]
          exact (hIsoCones.hom.w j).symm
        rw [hEq]
        exact ⟨⟨hIsoCones.inv.hom, congrArg ConeMorphism.hom hIsoCones.hom_inv_id,
          congrArg ConeMorphism.hom hIsoCones.inv_hom_id⟩⟩
    exact isIso_of_reflects_iso φ (mapHomotopyCategory emIncl)
  refine cQ.isLimit.ofIsoLimit ?_
  exact Cone.ext (asIso φ).symm fun j ↦ by
    dsimp [asIso]
    rw [eq_comm, IsIso.inv_comp_eq]
    exact (hφ_fac j).symm

/-- Every commutative group `A : Type u` yields an abelian Eilenberg–MacLane object of degree `0`
in `spaces.{u}`, i.e. an object of `CommGrp (h(EM_0(spaces.{u})))` with target `discreteKan A`. -/
def discreteCommGrpToEMZero (A : Type u) [CommGroup A] :
    letI : HasFiniteProducts (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
      hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects isInfinityTopos_spaces 0
    letI : CartesianMonoidalCategory
        (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    letI : BraidedCategory
        (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    { K : CommGrp (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory //
      emTarget (HomotopyCategory.objEquiv K.X).val = spaces.ofKan (discreteKan A) } := by
  letI : HasFiniteProducts (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects isInfinityTopos_spaces 0
  letI : CartesianMonoidalCategory
      (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory
      (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : CartesianMonoidalCategory CommGrpCat.{u} := CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory CommGrpCat.{u} := BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts pointedDiscreteEMZeroFunctor.{u} :=
    preservesFiniteProducts_pointedDiscreteEMZeroFunctor
  letI : pointedDiscreteEMZeroFunctor.{u}.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI : pointedDiscreteEMZeroFunctor.{u}.Braided := Functor.Braided.ofChosenFiniteProducts _
  let G : CommGrpCat.{u} := CommGrpCat.of A
  let mulHom : G ⊗ G ⟶ G := CommGrpCat.ofHom
    { toFun := fun z ↦ (fst G G).hom z * (snd G G).hom z
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  let oneHom : 𝟙_ CommGrpCat.{u} ⟶ G := CommGrpCat.ofHom
    { toFun := fun _ ↦ (1 : A)
      map_one' := rfl
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  let invHom : G ⟶ G := CommGrpCat.ofHom
    { toFun := fun a ↦ a⁻¹
      map_one' := inv_one
      map_mul' := fun a b ↦ (mul_inv_rev a b).trans (mul_comm _ _) }
  letI : GrpObj G :=
    { one := oneHom
      mul := mulHom
      inv := invHom
      one_mul := by
        apply CommGrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (fst G G).hom ((oneHom ▷ G).hom x) * (snd G G).hom ((oneHom ▷ G).hom x) =
          (λ_ G).hom.hom x
        have hf : (fst G G).hom ((oneHom ▷ G).hom x) = 1 :=
          congrArg (fun φ : 𝟙_ CommGrpCat.{u} ⊗ G ⟶ G ↦ φ.hom x) (whiskerRight_fst oneHom G)
        have hs : (snd G G).hom ((oneHom ▷ G).hom x) = (λ_ G).hom.hom x := by
          rw [CartesianMonoidalCategory.leftUnitor_hom]
          exact congrArg (fun φ : 𝟙_ CommGrpCat.{u} ⊗ G ⟶ G ↦ φ.hom x) (whiskerRight_snd oneHom G)
        rw [hf, hs, _root_.one_mul]
      mul_one := by
        apply CommGrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (fst G G).hom ((G ◁ oneHom).hom x) * (snd G G).hom ((G ◁ oneHom).hom x) =
          (ρ_ G).hom.hom x
        have hf : (fst G G).hom ((G ◁ oneHom).hom x) = (ρ_ G).hom.hom x := by
          rw [CartesianMonoidalCategory.rightUnitor_hom]
          exact congrArg (fun φ : G ⊗ 𝟙_ CommGrpCat.{u} ⟶ G ↦ φ.hom x) (whiskerLeft_fst G oneHom)
        have hs : (snd G G).hom ((G ◁ oneHom).hom x) = 1 :=
          congrArg (fun φ : G ⊗ 𝟙_ CommGrpCat.{u} ⟶ G ↦ φ.hom x) (whiskerLeft_snd G oneHom)
        rw [hf, hs, _root_.mul_one]
      mul_assoc := by
        apply CommGrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (fst G G).hom ((mulHom ▷ G).hom x) * (snd G G).hom ((mulHom ▷ G).hom x) =
          (fst G G).hom (((α_ G G G).hom ≫ (G ◁ mulHom)).hom x) *
            (snd G G).hom (((α_ G G G).hom ≫ (G ◁ mulHom)).hom x)
        have h1 : (fst G G).hom ((mulHom ▷ G).hom x) =
            (fst G G).hom ((fst (G ⊗ G) G).hom x) * (snd G G).hom ((fst (G ⊗ G) G).hom x) :=
          congrArg (fun φ : (G ⊗ G) ⊗ G ⟶ G ↦ φ.hom x) (whiskerRight_fst mulHom G)
        have h2 : (snd G G).hom ((mulHom ▷ G).hom x) = (snd (G ⊗ G) G).hom x :=
          congrArg (fun φ : (G ⊗ G) ⊗ G ⟶ G ↦ φ.hom x) (whiskerRight_snd mulHom G)
        have h3 : (fst G G).hom (((α_ G G G).hom ≫ (G ◁ mulHom)).hom x) =
            (fst G G).hom ((fst (G ⊗ G) G).hom x) := by
          have h3' : ((α_ G G G).hom ≫ (G ◁ mulHom)) ≫ fst G G =
              fst (G ⊗ G) G ≫ fst G G := by
            rw [Category.assoc, whiskerLeft_fst, associator_hom_fst]
          exact congrArg (fun φ : (G ⊗ G) ⊗ G ⟶ G ↦ φ.hom x) h3'
        have h4 : (snd G G).hom (((α_ G G G).hom ≫ (G ◁ mulHom)).hom x) =
            (snd G G).hom ((fst (G ⊗ G) G).hom x) * (snd (G ⊗ G) G).hom x := by
          have ha : ((α_ G G G).hom ≫ (G ◁ mulHom)) ≫ snd G G =
              (α_ G G G).hom ≫ snd G (G ⊗ G) ≫ mulHom := by
            rw [Category.assoc, whiskerLeft_snd]
          have h4a := congrArg (fun φ : (G ⊗ G) ⊗ G ⟶ G ↦ φ.hom x) ha
          have h4b := congrArg (fun φ : (G ⊗ G) ⊗ G ⟶ G ↦ φ.hom x) (associator_hom_snd_fst G G G)
          have h4c := congrArg (fun φ : (G ⊗ G) ⊗ G ⟶ G ↦ φ.hom x) (associator_hom_snd_snd G G G)
          exact h4a.trans (congrArg₂ (· * ·) h4b h4c)
        rw [h1, h2, h3, h4, _root_.mul_assoc]
      left_inv := by
        apply CommGrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (fst G G).hom ((lift invHom (𝟙 G)).hom x) *
          (snd G G).hom ((lift invHom (𝟙 G)).hom x) = 1
        have hf : (fst G G).hom ((lift invHom (𝟙 G)).hom x) = x⁻¹ :=
          congrArg (fun φ : G ⟶ G ↦ φ.hom x) (lift_fst invHom (𝟙 G))
        have hs : (snd G G).hom ((lift invHom (𝟙 G)).hom x) = x :=
          congrArg (fun φ : G ⟶ G ↦ φ.hom x) (lift_snd invHom (𝟙 G))
        rw [hf, hs, inv_mul_cancel]
      right_inv := by
        apply CommGrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (fst G G).hom ((lift (𝟙 G) invHom).hom x) *
          (snd G G).hom ((lift (𝟙 G) invHom).hom x) = 1
        have hf : (fst G G).hom ((lift (𝟙 G) invHom).hom x) = x :=
          congrArg (fun φ : G ⟶ G ↦ φ.hom x) (lift_fst (𝟙 G) invHom)
        have hs : (snd G G).hom ((lift (𝟙 G) invHom).hom x) = x⁻¹ :=
          congrArg (fun φ : G ⟶ G ↦ φ.hom x) (lift_snd (𝟙 G) invHom)
        rw [hf, hs, mul_inv_cancel] }
  letI : IsCommMonObj G :=
    { mul_comm := by
        apply CommGrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        change (fst G G).hom ((β_ G G).hom.hom x) * (snd G G).hom ((β_ G G).hom.hom x) =
          (fst G G).hom x * (snd G G).hom x
        have hf : (fst G G).hom ((β_ G G).hom.hom x) = (snd G G).hom x :=
          congrArg (fun φ : G ⊗ G ⟶ G ↦ φ.hom x) (braiding_hom_fst G G)
        have hs : (snd G G).hom ((β_ G G).hom.hom x) = (fst G G).hom x :=
          congrArg (fun φ : G ⊗ G ⟶ G ↦ φ.hom x) (braiding_hom_snd G G)
        rw [hf, hs, mul_comm] }
  exact ⟨pointedDiscreteEMZeroFunctor.mapCommGrp.obj ⟨G⟩,
    emTarget_pointedDiscreteEMZeroFunctor G⟩

/-- **Negative witness (HTT Definition 7.2.2.18):** `spaces.{u}` does **not** have cohomological
dimension `≤ -1` (since `H^0(spaces; A) ≃ A` is nontrivial for any nontrivial abelian group `A`,
e.g. `ULift.{u} (Multiplicative ℤ)`). -/
theorem not_hasCohomologicalDimLE_bot_spaces {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) :
    ¬ HasCohomologicalDimLE spaces.{u} isInfinityTopos_spaces t ⊥ := by
  intro h
  let : HasFiniteProducts (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    hasFiniteProducts_homotopyCategory_eilenbergMacLaneObjects isInfinityTopos_spaces 0
  let : CartesianMonoidalCategory
      (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory
      (eilenbergMacLaneObjects spaces.{u} 0 : SSet.{u + 1}).HomotopyCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let A := ULift.{u} (Multiplicative ℤ)
  obtain ⟨K, hK⟩ := discreteCommGrpToEMZero A
  have hSub : Subsingleton (emCohomologySet t (HomotopyCategory.objEquiv K.X).val) :=
    h 0 (WithBot.bot_lt_coe 0) K
  have hSubA : Subsingleton A := by
    have e := (cohomologySet_spaces_discreteKan_equiv A ht).symm
    rw [emCohomologySet, hK] at hSub
    exact e.subsingleton
  have hne : (⟨Multiplicative.ofAdd (0 : ℤ)⟩ : A) ≠ ⟨Multiplicative.ofAdd (1 : ℤ)⟩ := by
    intro heq
    have := congrArg (fun x : A ↦ Multiplicative.toAdd x.down) heq
    exact zero_ne_one this
  exact hne (Subsingleton.elim _ _)

/-- **Negative witness (strong cohomological dimension):** `spaces.{u}` does not have strong
cohomological dimension `≤ -1`. -/
theorem not_hasStrongCohomologicalDimLE_bot_spaces {t : spaces.{u} _⦋0⦌}
    (ht : IsFinal spaces.{u} t) :
    ¬ HasStrongCohomologicalDimLE spaces.{u} t ⊥ :=
  fun h ↦ not_hasCohomologicalDimLE_bot_spaces ht
    (h.hasCohomologicalDimLE isInfinityTopos_spaces)

end Spaces

end

end HigherToposTheory.ToposCohomologyGroups
