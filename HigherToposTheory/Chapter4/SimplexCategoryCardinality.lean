module

public import HigherToposTheory.Chapter4.CategoryOfSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.SetTheory.Cardinal.HasCardinalLT

/-!
# Cardinality of the category of simplices

For `ℵ₀ < κ`, a bound on the nondegenerate simplices of `K` gives the same bound
on the objects of its category of simplices and on all simplices of its ordinary
nerve. This supplies a cardinality bound for the use of Variant 4.2.3.15 in
[HTT Remark 5.3.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)
when `κ` is uncountable. Degeneracy operators are countable over each
nondegenerate simplex. Each nerve simplex is determined by its finite lists
of objects and consecutive arrows.
-/

public section

open CategoryTheory
open scoped Simplicial Cardinal

universe u v w

namespace HigherToposTheory

private theorem hasCardinalLT_of_countable (T : Type u) [Countable T]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) : HasCardinalLT T κ := by
  unfold HasCardinalLT
  exact (Cardinal.lift_le.mpr Cardinal.mk_le_aleph0).trans_lt (by simpa using hκ)

private theorem hasCardinalLT_list {T : Type u} {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hT : HasCardinalLT T κ) : HasCardinalLT (List T) κ := by
  unfold HasCardinalLT at hT ⊢
  refine (Cardinal.lift_le.mpr (Cardinal.mk_list_le_max T)).trans_lt ?_
  rw [Cardinal.lift_max]
  exact max_lt (by simpa using hκ) hT

private theorem hasCardinalLT_sigma_of_countable {I : Type u} (T : I → Type v)
    [∀ i, Countable (T i)] {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hI : HasCardinalLT I κ) : HasCardinalLT (Σ i, T i) κ := by
  choose f hf using fun i ↦ Countable.exists_injective_nat (T i)
  refine (hasCardinalLT_prod hκ.le hI (hasCardinalLT_of_countable ℕ hκ)).of_injective
    (fun x ↦ (x.1, f x.1 x.2)) ?_
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := congrArg Prod.fst h
  exact congrArg (Sigma.mk i) (hf i (congrArg Prod.snd h))

private theorem hasCardinalLT_arrow_of_countable_homs {C : Type u} [Category.{v} C]
    [∀ a b : C, Countable (a ⟶ b)] {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hC : HasCardinalLT C κ) : HasCardinalLT (Arrow C) κ :=
  (hasCardinalLT_iff_of_equiv ((Arrow.equivSigma C).trans Equiv.sigmaAssocProd.symm) κ).2
    (hasCardinalLT_sigma_of_countable (fun p : C × C ↦ p.1 ⟶ p.2) hκ
      (hasCardinalLT_prod hκ.le hC hC))

/-- For an uncountable `κ`, the nerve of a category with fewer than `κ` arrows has fewer than `κ`
simplices. -/
theorem hasCardinalLT_simplices_nerve_of_arrow {C : Type u} [Category.{v} C] {κ : Cardinal.{w}}
    (hκ : ℵ₀ < κ) (hC : HasCardinalLT (Arrow C) κ) : HasCardinalLT (nerve C).S κ := by
  let encode (s : (nerve C).S) : List C × List (Arrow C) :=
    let chain : ComposableArrows C s.dim := s.simplex
    (List.ofFn chain.obj, List.ofFn (fun i : Fin s.dim ↦
      Arrow.mk (chain.map' i (i + 1) (hjn := Nat.succ_le_of_lt i.isLt))))
  have hObjects : HasCardinalLT C κ :=
    hC.of_injective (fun x ↦ Arrow.mk (𝟙 x)) fun _ _ h ↦ congrArg (fun a : Arrow C ↦ a.left) h
  refine (hasCardinalLT_prod hκ.le (hasCardinalLT_list hκ hObjects)
    (hasCardinalLT_list hκ hC)).of_injective encode ?_
  intro s t h
  obtain ⟨n, F, rfl⟩ := s.mk_surjective
  obtain ⟨m, G, rfl⟩ := t.mk_surjective
  have hn : n + 1 = m + 1 := by
    simpa only [encode, List.length_ofFn] using congrArg (fun p ↦ p.1.length) h
  obtain rfl : n = m := Nat.succ.inj hn
  apply (SSet.S.ext_iff F G).2
  have hObj : F.obj = G.obj := List.ofFn_injective (congrArg Prod.fst h)
  refine ComposableArrows.ext (congrFun hObj) fun i hi ↦ ?_
  have hArrow := congrFun (List.ofFn_injective (congrArg Prod.snd h)) (⟨i, hi⟩ : Fin n)
  obtain ⟨_, _, he⟩ := (Arrow.mk_eq_mk_iff _ _).1 hArrow
  exact he

/-- The total simplices of the ordinary nerve of a `κ`-small category with
countable hom sets are `κ`-small for every uncountable `κ`. -/
theorem hasCardinalLT_simplices_nerve_of_countable_homs {C : Type u} [Category.{v} C]
    [∀ a b : C, Countable (a ⟶ b)] {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hC : HasCardinalLT C κ) : HasCardinalLT (nerve C).S κ :=
  hasCardinalLT_simplices_nerve_of_arrow hκ (hasCardinalLT_arrow_of_countable_homs hκ hC)

namespace CategoryOfSimplices

instance {K : SSet.{u}} (x y : CategoryOfSimplices K) : Finite (x ⟶ y) :=
  Finite.of_injective (fun f ↦ SSet.stdSimplex.fullyFaithful.preimage f.hom.left)
    (fun _ _ h ↦ hom_ext (SSet.stdSimplex.fullyFaithful.homEquiv.symm.injective h))

/-- The objects of the category of simplices are `κ`-small if the set of
nondegenerate simplices is `κ`-small and `κ` is uncountable. -/
theorem hasCardinalLT_obj {K : SSet.{u}} {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hK : HasCardinalLT K.N κ) : HasCardinalLT (CategoryOfSimplices K) κ := by
  let T (s : K.N) := Σ n : ℕ, ⦋n⦌ ⟶ ⦋s.dim⦌
  let cover : (Σ s, T s) → CategoryOfSimplices K :=
    fun ⟨s, n, f⟩ ↦ mk (n := n) (SSet.yonedaEquiv.symm (K.map f.op s.simplex))
  refine (hasCardinalLT_sigma_of_countable T hκ hK).of_surjective cover ?_
  rintro ⟨n, g⟩
  obtain ⟨m, f, _, y, hy⟩ := K.exists_nonDegenerate (SSet.yonedaEquiv g)
  refine ⟨⟨SSet.N.mk y.1 y.2, n, f⟩, ?_⟩
  change mk (n := n) (SSet.yonedaEquiv.symm (K.map f.op y.1)) = mk g
  rw [← hy, Equiv.symm_apply_apply]

/-- The ordinary nerve of the category of simplices preserves the bound on
nondegenerate simplices at every uncountable cardinal. -/
theorem hasCardinalLT_nerve_nonDegenerate {K : SSet.{u}} {κ : Cardinal.{w}}
    (hκ : ℵ₀ < κ) (hK : HasCardinalLT K.N κ) :
    HasCardinalLT (nerve (CategoryOfSimplices K)).N κ :=
  (hasCardinalLT_simplices_nerve_of_countable_homs hκ (hasCardinalLT_obj hκ hK)).of_injective
    SSet.N.toS (fun x y h ↦ (SSet.N.ext_iff x y).2 h)

end CategoryOfSimplices

end HigherToposTheory
