module

public import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
public import HigherToposTheory.Chapter4.FunctorialCofinalPoset
public import HigherToposTheory.Chapter4.SimplexCategoryCardinality

/-!
# Small cofinal poset approximations

[HTT Remark 5.3.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=401)
(April 2017, printed p. 383) needs, for every `κ`-small simplicial set `K`, a
cofinal map `N(A) ⟶ K` from the nerve of a `κ`-small partially ordered set `A`.
For uncountable `κ` the poset is the one chosen in
[HTT Variant 4.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=273).
Each of its iterated constructions keeps the strict bound `κ`: the category of
simplices has finite hom sets and countably many degeneracies over each
nondegenerate simplex, and an ordinary nerve of a `κ`-small category with
countable hom sets has fewer than `κ` simplices. For `κ = ℵ₀` the poset of
Variant 4.2.3.16 is finite.

The bound holds for every infinite cardinal `κ`, in any universe. Regularity
is not needed.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial Cardinal

universe u w

namespace HigherToposTheory

namespace InjectiveSimplexCategory

/-- Maps in the injective simplex category form a finite set. -/
instance finite_hom {K : SSet.{u}} (x y : InjectiveSimplexCategory K) : Finite (x ⟶ y) :=
  Finite.of_injective (fun f : x ⟶ y ↦ f.hom) (fun _ _ h ↦ WideSubcategory.hom_ext _ h)

/-- Maps in the opposite injective simplex category form a countable set. -/
instance countable_hom_op {K : SSet.{u}} (x y : (InjectiveSimplexCategory K)ᵒᵖ) :
    Countable (x ⟶ y) :=
  have : Finite (x ⟶ y) := Finite.of_injective (fun f : x ⟶ y ↦ f.unop)
    (fun _ _ h ↦ Quiver.Hom.unop_inj h)
  inferInstance

/-- For uncountable `κ`, the opposite injective simplex category of a simplicial set
with fewer than `κ` nondegenerate simplices has fewer than `κ` objects. -/
theorem hasCardinalLT_op {K : SSet.{u}} {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hK : HasCardinalLT K.N κ) : HasCardinalLT (InjectiveSimplexCategory K)ᵒᵖ κ :=
  (CategoryOfSimplices.hasCardinalLT_obj hκ hK).of_injective (fun x ↦ x.unop.obj)
    (fun _ _ h ↦ unop_injective (WideSubcategory.ext h))

end InjectiveSimplexCategory

/-- For uncountable `κ`, the poset chosen in HTT Variant 4.2.3.15 has fewer than `κ`
elements whenever the original simplicial set has fewer than `κ` nondegenerate
simplices. -/
theorem hasCardinalLT_cofinalPoset {K : SSet.{u}} {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (hK : HasCardinalLT K.N κ) : HasCardinalLT (cofinalPoset K) κ :=
  (hasCardinalLT_simplices_nerve_of_countable_homs hκ
    (InjectiveSimplexCategory.hasCardinalLT_op hκ
      (CategoryOfSimplices.hasCardinalLT_nerve_nonDegenerate hκ hK))).of_injective
    SSet.N.toS (fun x y h ↦ (SSet.N.ext_iff x y).2 h)

/-- The cofinal approximation used in HTT Remark 5.3.1.12. For every infinite
cardinal `κ`, a simplicial set with fewer than `κ` nondegenerate simplices receives a
cofinal map from the nerve of a partially ordered set with fewer than `κ` elements.
The poset comes from HTT Variant 4.2.3.15 when `κ` is uncountable and from HTT
Variant 4.2.3.16 when `κ = ℵ₀`. -/
theorem exists_isCofinal_nerve_hasCardinalLT {K : SSet.{u}} {κ : Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) (hK : HasCardinalLT K.N κ) :
    ∃ (A : Type u) (_ : PartialOrder A), HasCardinalLT A κ ∧
      ∃ i : nerve A ⟶ K, IsCofinal i := by
  rcases hκ.eq_or_lt with rfl | hκ
  · have : K.Finite := ⟨(hasCardinalLT_aleph0_iff _).1 hK⟩
    obtain ⟨P, hP, hPf, -, f, hf⟩ := exists_isCofinal_nerve_finite_poset K
    exact ⟨P, hP, (hasCardinalLT_aleph0_iff _).2 hPf, f, hf⟩
  · exact ⟨cofinalPoset K, inferInstance, hasCardinalLT_cofinalPoset hκ hK,
      cofinalPosetToSSet K, isCofinal_cofinalPosetToSSet K⟩

end HigherToposTheory
