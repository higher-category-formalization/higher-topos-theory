module

public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter7.PointedObjects
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Eilenberg-MacLane objects and their finite products

The third part of [HTT Definition 7.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742)
(April 9, 2017, printed pp. 724-725) calls a pointed object `1 ⟶ X` of an `∞`-topos an
*Eilenberg-MacLane object of degree `n`* if `X` is both `n`-truncated and `n`-connective. A pointed
object is an object of `Fun(Δ¹, 𝒳)` whose source is final, as in `pointedObjects`. The other parts
of Definition 7.2.2.1, on pointed objects and group objects, are not treated here.

[HTT Remark 7.2.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=743) (printed p. 725) says
that for every `n ≥ 0` these objects form a full subcategory of `Fun(Δ¹, 𝒳)` which is stable under
finite products. As in HTT, this follows from Corollary 6.5.1.13 for the connectivity and from the
stability of `n`-truncated objects under limits.

## Main definitions and results

- `IsEilenbergMacLaneObject n p`: the definition, for an object `p` of `Fun(Δ¹, 𝒳)`.
- `isEilenbergMacLaneObject_arrowVertexOfEdge_iff`: the definition for a morphism `1 ⟶ X`.
- `eilenbergMacLaneObjects C n`: the full subcategory of `Fun(Δ¹, C)` on these objects. It is
  contained in `pointedObjects C` (`eilenbergMacLaneObjects_le_pointedObjects`).
- `IsInfinityTopos.isEilenbergMacLaneObject_of_isProductDiagram`: the cone point of a finite product
  diagram in `Fun(Δ¹, 𝒳)` whose values are Eilenberg-MacLane objects of degree `n` is one too.
- `IsInfinityTopos.exists_isProductDiagram_eilenbergMacLaneObjects`: every finite family of objects
  of `eilenbergMacLaneObjects 𝒳 n` has a product in this full subcategory, and the inclusion into
  `Fun(Δ¹, 𝒳)` takes it to a product.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge
  arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- **HTT Definition 7.2.2.1, Eilenberg-MacLane objects.** An object `p : s ⟶ x` of `Fun(Δ¹, C)` is
an Eilenberg-MacLane object of degree `n` if `s` is a final object and `x` is both `n`-truncated and
`n`-connective. -/
def IsEilenbergMacLaneObject (n : ℕ) (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) : Prop :=
  IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p) ∧
    IsTruncatedObject (n : ℤ) ((arrowEndpoint C 1).app (op ⦋0⦌) p) ∧
      IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
        ((arrowEndpoint C 1).app (op ⦋0⦌) p)

/-- Defining unfolding of `IsEilenbergMacLaneObject`. -/
theorem isEilenbergMacLaneObject_iff {n : ℕ} {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} :
    IsEilenbergMacLaneObject n p ↔ IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p) ∧
      IsTruncatedObject (n : ℤ) ((arrowEndpoint C 1).app (op ⦋0⦌) p) ∧
        IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ))
          ((arrowEndpoint C 1).app (op ⦋0⦌) p) :=
  Iff.rfl

/-- The definition for the object of `Fun(Δ¹, C)` given by a morphism `p : t ⟶ x`. -/
theorem isEilenbergMacLaneObject_arrowVertexOfEdge_iff {n : ℕ} {t x : C _⦋0⦌} (p : Edge t x) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge p) ↔ IsFinal C t ∧
      IsTruncatedObject (n : ℤ) x ∧
        IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x := by
  rw [isEilenbergMacLaneObject_iff, arrowVertexOfEdge_endpoint_zero,
    arrowVertexOfEdge_endpoint_one]

variable (C) in
/-- The full subcategory of `Fun(Δ¹, C)` on the Eilenberg-MacLane objects of degree `n`. -/
def eilenbergMacLaneObjects (n : ℕ) : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  fullSubcategory _ fun p ↦ IsEilenbergMacLaneObject n (HomotopyCategory.objEquiv p)

/-- The objects of `eilenbergMacLaneObjects C n` are the Eilenberg-MacLane objects. -/
theorem mem_eilenbergMacLaneObjects_iff {n : ℕ} {p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} :
    p ∈ (eilenbergMacLaneObjects C n).obj (op ⦋0⦌) ↔ IsEilenbergMacLaneObject n p :=
  mem_fullSubcategory_obj_zero _ p

/-- Eilenberg-MacLane objects are pointed objects. -/
theorem eilenbergMacLaneObjects_le_pointedObjects (n : ℕ) :
    eilenbergMacLaneObjects C n ≤ pointedObjects C := by
  rw [pointedObjects_eq_fullSubcategory]
  intro d p hp
  rw [eilenbergMacLaneObjects, mem_fullSubcategory_obj] at hp
  rw [mem_fullSubcategory_obj]
  exact fun v ↦ (stronglyFinal_iff_isFinal _).2 (hp v).1

/-! ### Finite products -/

/-- The two evaluations `Fun(Δ¹, C) ⟶ C` take finite limit diagrams to limit diagrams. -/
theorem ConnectivityAmbient.isLimitDiagram_comp_arrowEndpoint (hC : ConnectivityAmbient C)
    {K : SSet.{u}} [K.Finite]
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q) (i : Fin 2) : IsLimitDiagram (q ≫ arrowEndpoint C i) := by
  let := hC.quasicategory
  exact (isLimitDiagram_functor_iff q fun a ↦ hC.exists_isLimitDiagram K _).1 hq
    (stdSimplex.obj₀Equiv.symm i)

/-- **HTT Remark 7.2.2.3**, for the exactness properties used in the proof. The cone point of a
finite product diagram of Eilenberg-MacLane objects of degree `n` is an Eilenberg-MacLane object of
degree `n`. The family may be empty. -/
theorem ConnectivityAmbient.isEilenbergMacLaneObject_of_isProductDiagram
    (hC : ConnectivityAmbient C) {n : ℕ} {A : Type u} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete A)) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsProductDiagram q) (h : ∀ a, IsEilenbergMacLaneObject n
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) :
    IsEilenbergMacLaneObject n (limitConeApex q) := by
  let := hC.quasicategory
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  have h₀ := hC.isLimitDiagram_comp_arrowEndpoint hq 0
  have h₁ := hC.isLimitDiagram_comp_arrowEndpoint hq 1
  have hv (v : (nerve (Discrete A)) _⦋0⦌) : ∃ a, discreteVertex a = v :=
    ⟨(nerveEquiv v).as, ComposableArrows.ext₀ rfl⟩
  refine ⟨(isTruncatedObject_neg_two_iff_isFinal _).1 (h₀.isTruncatedObject fun v ↦ ?_),
    h₁.isTruncatedObject fun v ↦ ?_,
    hC.isNConnectiveObject_of_isProductDiagram h₁ fun a ↦ (h a).2.2⟩
  · obtain ⟨a, rfl⟩ := hv v
    exact (isTruncatedObject_neg_two_iff_isFinal _).2 (h a).1
  · obtain ⟨a, rfl⟩ := hv v
    exact (h a).2.1

section InfinityTopos

variable {X : SSet.{u + 1}}

/-- **HTT Remark 7.2.2.3.** Let `q` be a product diagram in `Fun(Δ¹, X)` of a finite family of
Eilenberg-MacLane objects of degree `n` of an `∞`-topos `X`. Then its cone point is an
Eilenberg-MacLane object of degree `n`. The family may be empty. -/
theorem IsInfinityTopos.isEilenbergMacLaneObject_of_isProductDiagram
    (hX : IsInfinityTopos.{u, u + 1} X) {n : ℕ} {A : Type (u + 1)} [Finite A]
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hq : IsProductDiagram q) (h : ∀ a, IsEilenbergMacLaneObject n
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a))) :
    IsEilenbergMacLaneObject n (limitConeApex q) :=
  hX.connectivityAmbient.isEilenbergMacLaneObject_of_isProductDiagram hq h

/-- **HTT Remark 7.2.2.3, products in the full subcategory.** Every finite family of objects of the
full subcategory of Eilenberg-MacLane objects of degree `n` of an `∞`-topos `X` has a product
diagram in this subcategory, and the inclusion into `Fun(Δ¹, X)` takes it to a product diagram. -/
theorem IsInfinityTopos.exists_isProductDiagram_eilenbergMacLaneObjects
    (hX : IsInfinityTopos.{u, u + 1} X) (n : ℕ) {A : Type (u + 1)} [Finite A]
    (p : A → (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌) :
    ∃ q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
        (eilenbergMacLaneObjects X n : SSet.{u + 1}),
      simplicialJoinInr _ _ ≫ q = discreteDiagram p ∧ IsProductDiagram q ∧
        IsProductDiagram (q ≫ (eilenbergMacLaneObjects X n).ι) := by
  have hC := hX.connectivityAmbient
  let := hC.quasicategory
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  let ι := (eilenbergMacLaneObjects X n).ι
  obtain ⟨q, hq, -, -, hlim⟩ := Chapter5.ArrowLimits.exists_pointwiseLimitDiagram_arrow
    (fun r ↦ hC.exists_isLimitDiagram _ r) (discreteDiagram p ≫ ι)
  change simplicialJoinInr (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ≫ q = _ at hq
  have hval (a : A) : IsEilenbergMacLaneObject n
      ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex a)) := by
    rw [hq]
    exact mem_eilenbergMacLaneObjects_iff.1 ((discreteDiagram p).app (op ⦋0⦌) _).property
  have hapex := hX.isEilenbergMacLaneObject_of_isProductDiagram hlim hval
  have hRange : Subcomplex.range q ≤ eilenbergMacLaneObjects X n := by
    refine simplicialJoin_range_le_fullSubcategory _ q ?_ ?_
    · apply range_le_fullSubcategory_of_vertices
      intro v
      obtain rfl : v = stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      exact hapex
    · apply range_le_fullSubcategory_of_vertices
      intro v
      obtain ⟨a, rfl⟩ : ∃ a, discreteVertex a = v := ⟨(nerveEquiv v).as, ComposableArrows.ext₀ rfl⟩
      exact hval a
  have hι : Subcomplex.lift q hRange ≫ ι = q := Subcomplex.lift_ι q hRange
  refine ⟨Subcomplex.lift q hRange, ?_, ?_, ?_⟩
  · apply (cancel_mono ι).1
    exact (Category.assoc _ _ _).trans ((congrArg (simplicialJoinInr _ _ ≫ ·) hι).trans hq)
  · exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) _
      ((congrArg IsLimitDiagram hι).mpr hlim)
  · exact (congrArg IsLimitDiagram hι).mpr hlim

end InfinityTopos

end

end HigherToposTheory
