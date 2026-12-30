module

public import HigherToposTheory.Chapter6.CompactSubobjectStability.SubobjectBoundedness
public import HigherToposTheory.Chapter6.InfinitySubobjects
public import HigherToposTheory.Chapter6.TopologicalStronglySaturated
import HigherToposTheory.Chapter5.AccKappaSubcategory
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.DiagonalConnectivity

/-!
# Smallness of subobject posets in presentable ∞-categories

Formalization of [HTT Proposition 6.2.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=594)
(April 9, 2017, printed p. 576): if `X` is a presentable ∞-category and `U` is an object of `X`,
then the partially ordered set `Sub(U)` of subobjects of `U` is small.

Both formalizations of `Sub(U)` in the Book are covered:

* `Subobject X U` (HTT §6.2.1), the `(-1)`-truncated objects of `X_{/U}` up to equivalence,
  ordered by the existence of maps in `X_{/U}`: `small_subobject_of_isPresentable`;
* `InfinitySubobject U` (HTT §6.2.3), monomorphisms into `U` ordered by factorization in the
  homotopy category: `InfinitySubobject.small_of_isPresentable`.

The proof uses only accessibility, so both statements hold for every accessible ∞-category
(`small_subobject_of_isAccessible`, `InfinitySubobject.small_of_isAccessible`).

The source argument shows that `τ≤-1 X_{/U}` is presentable (HTT Propositions 5.5.3.10 and
5.5.6.18) and chooses a small set of colimit generators. Here the argument is direct and does not
use HTT Proposition 5.5.6.18. In a `κ`-accessible `X`, the sources of monomorphisms into `U` have a
`u`-small set of representatives up to equivalence (`small_subobjectIsoClasses`), and `X` is locally
`u`-small. Choosing for a monomorphism `m : V → U` an equivalence `φ : rep i ≃ V` with a
representative gives a morphism `φ ≫ m : rep i → U`. Two monomorphisms which give the same
morphism factor through each other, so the subobject is determined by the set of these morphisms,
a subset of the `u`-small type `Σ i, Hom(rep i, U)`.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace InfinitySubobject

/-- **HTT Proposition 6.2.1.3 (accessible form, for `InfinitySubobject`).** In a `κ`-accessible
∞-category `X : SSet.{u + 1}`, the poset of subobjects of every object is `u`-small. -/
theorem small_of_isKappaAccessible {X : SSet.{u + 1}} [X.Quasicategory] {κ : Cardinal.{u}}
    (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) (U : X _⦋0⦌) :
    Small.{u} (InfinitySubobject U) := by
  obtain ⟨I, rep, -, hrep⟩ := small_subobjectIsoClasses hAcc U
  have hLoc := IsKappaAccessibleQuasicategory.isLocallySmall hAcc
  let Probe := Σ i : I, (HomotopyCategory.mk (rep i) ⟶ HomotopyCategory.mk U)
  have : ∀ i : I, Small.{u} (HomotopyCategory.mk (rep i) ⟶ HomotopyCategory.mk U) :=
    fun i ↦ small_hom_of_isEssentiallySmallSpace (hLoc _ _)
  have : Small.{u} (Set Probe) := inferInstance
  let sig (c : InfinitySubobject U) : Set Probe :=
    { p | ∃ m : InfinityMonoOver U, mk m = c ∧
        ∃ φ : HomotopyCategory.mk (rep p.1) ≅ HomotopyCategory.mk m.source,
          p.2 = φ.hom ≫ homMk m.hom }
  refine small_of_injective (f := sig) ?_
  intro c₁ c₂ hsig
  obtain ⟨m₁, rfl⟩ := mk_surjective c₁
  obtain ⟨m₂, rfl⟩ := mk_surjective c₂
  obtain ⟨i, ⟨ψ⟩⟩ := hrep m₁.source m₁.hom m₁.isMonomorphism
  have hmem : (⟨i, ψ.inv ≫ homMk m₁.hom⟩ : Probe) ∈ sig (mk m₁) := ⟨m₁, rfl, ψ.symm, rfl⟩
  rw [hsig] at hmem
  obtain ⟨w, hw, φ, hφ⟩ := hmem
  change ψ.inv ≫ homMk m₁.hom = φ.hom ≫ homMk w.hom at hφ
  rw [← hw, mk_eq_mk]
  refine ⟨⟨ψ.hom ≫ φ.hom, ?_⟩, ⟨φ.inv ≫ ψ.inv, ?_⟩⟩
  · rw [Category.assoc, ← hφ, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, hφ, Iso.inv_hom_id_assoc]

/-- **HTT Proposition 6.2.1.3 (accessible form, for `InfinitySubobject`).** In an accessible
∞-category, the poset of subobjects of every object is small. -/
theorem small_of_isAccessible {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsAccessibleQuasicategory.{u, u + 1} X) (U : X _⦋0⦌) :
    Small.{u} (InfinitySubobject U) :=
  let ⟨_, hAcc⟩ := hX.2
  small_of_isKappaAccessible hAcc U

/-- **HTT Proposition 6.2.1.3 (for `InfinitySubobject`).** In a presentable ∞-category `X`, the
poset of subobjects of every object is small. -/
theorem small_of_isPresentable {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) (U : X _⦋0⦌) :
    Small.{u} (InfinitySubobject U) :=
  small_of_isAccessible hX.1 U

end InfinitySubobject

/-- The structure map of a `SubobjectVertex` is a monomorphism. -/
theorem SubobjectVertex.isMonomorphism_overVertexEdgeStruct {X : SSet.{u}} [X.Quasicategory]
    {U : X _⦋0⦌} (v : SubobjectVertex X U) : IsMonomorphism (overVertexEdgeStruct U v.1) := by
  unfold IsMonomorphism
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    overcategoryVertex_overVertexEdgeStruct]
  exact v.2

/-- The monomorphism into `U` underlying a `SubobjectVertex`. -/
@[expose] def SubobjectVertex.toInfinityMonoOver {X : SSet.{u}} [X.Quasicategory] {U : X _⦋0⦌}
    (v : SubobjectVertex X U) : InfinityMonoOver U where
  source := (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u}) ⟶ X)).app
    (op ⦋0⦌) v.1
  hom := overVertexEdgeStruct U v.1
  isMonomorphism := v.isMonomorphism_overVertexEdgeStruct

/-- A factorization in the homotopy category of `X` of one monomorphism through another gives
the inequality of the corresponding vertices of `X_{/U}`. -/
theorem SubobjectVertex.le_of_toInfinityMonoOver_le {X : SSet.{u}} [X.Quasicategory]
    {U : X _⦋0⦌} {v₁ v₂ : SubobjectVertex X U}
    (h : v₁.toInfinityMonoOver ≤ v₂.toInfinityMonoOver) : v₁ ≤ v₂ := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  obtain ⟨s, -⟩ := exists_edge_overcategoryVertex hφ
  exact ⟨eqToHom (congrArg HomotopyCategory.mk
      (overcategoryVertex_overVertexEdgeStruct U v₁.1).symm) ≫ homMk s ≫
    eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct U v₂.1))⟩

/-- **HTT Proposition 6.2.1.3 (accessible form).** In a `κ`-accessible ∞-category
`X : SSet.{u + 1}`, the poset `Sub(U)` of subobjects of every object `U` is `u`-small. -/
theorem small_subobject_of_isKappaAccessible {X : SSet.{u + 1}} [X.Quasicategory]
    {κ : Cardinal.{u}} (hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ) (U : X _⦋0⦌) :
    Small.{u} (Subobject X U) := by
  have := InfinitySubobject.small_of_isKappaAccessible hAcc U
  have : Small.{u} (Set (InfinitySubobject U)) := inferInstance
  let sig (c : Subobject X U) : Set (InfinitySubobject U) :=
    { d | ∃ v : SubobjectVertex X U, toAntisymmetrization (· ≤ ·) v = c ∧
        InfinitySubobject.mk v.toInfinityMonoOver = d }
  refine small_of_injective (f := sig) ?_
  intro c₁ c₂ hsig
  induction c₁ using Quotient.inductionOn with | h v₁ =>
  induction c₂ using Quotient.inductionOn with | h v₂ =>
  have hmem : InfinitySubobject.mk v₁.toInfinityMonoOver ∈ sig (Quotient.mk _ v₁) :=
    ⟨v₁, rfl, rfl⟩
  rw [hsig] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  rw [InfinitySubobject.mk_eq_mk] at hwv
  refine Eq.trans ?_ hw
  exact Quotient.sound ⟨SubobjectVertex.le_of_toInfinityMonoOver_le hwv.2,
    SubobjectVertex.le_of_toInfinityMonoOver_le hwv.1⟩

/-- **HTT Proposition 6.2.1.3 (accessible form).** In an accessible ∞-category, the poset
`Sub(U)` of subobjects of every object `U` is small. -/
theorem small_subobject_of_isAccessible {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsAccessibleQuasicategory.{u, u + 1} X) (U : X _⦋0⦌) : Small.{u} (Subobject X U) :=
  let ⟨_, hAcc⟩ := hX.2
  small_subobject_of_isKappaAccessible hAcc U

/-- **HTT Proposition 6.2.1.3.** Let `X` be a presentable ∞-category and let `U` be an object of
`X`. Then `Sub(U)` is a (small) partially ordered set. -/
theorem small_subobject_of_isPresentable {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{u, u + 1} X) (U : X _⦋0⦌) : Small.{u} (Subobject X U) :=
  small_subobject_of_isAccessible hX.1 U

end

end HigherToposTheory
