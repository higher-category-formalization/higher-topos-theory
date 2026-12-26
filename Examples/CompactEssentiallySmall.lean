module

import HigherToposTheory.Chapter5.CompactEssentiallySmall
import HigherToposTheory.Chapter5.SmallQuasicategoryExhaustion
import HigherToposTheory.Chapter5.CompactStrictRectification
import HigherToposTheory.Chapter5.CompactSmallQuasicategories

/-!
# Examples: compactness and essential smallness in `Cat∞`

Examples for `HigherToposTheory.Chapter5.CompactEssentiallySmall`, the implication (5) ⇒ (3)
of HTT Proposition 5.4.1.2 (with (5) ⇒ (2) and (5) ⇒ (4) as corollaries).
The non-discrete quasicategory `Δ²` also exercises the implication (3) ⇒ (5) at `ℵ₁`.

* **A non-compact object at `ℵ₁`.** The discrete quasicategory on `ℵ₁` points is not
  `ℵ₁`-compact in `Cat∞`: otherwise it would be essentially `ℵ₁`-small, but it has `ℵ₁`
  pairwise non-equivalent objects.
* **The same for every uncountable regular `κ`.** The discrete quasicategory on `κ` points is
  never `κ`-compact.
* **Countably many equivalence classes.** An `ℵ₁`-compact object of `Cat∞` has only countably
  many equivalence classes of objects. This is a consequence of (5) ⇒ (3); it is only the
  first half of the `π₀` part of condition (1).
* **A strict filtered colimit.** The constant `ℕ`-indexed diagram at `Δ¹` gives a colimit
  diagram in `Cat∞` through `exists_strictColimitCone_catInfinity`.
* **Finite simplicial sets, `Δ⁰` and `Δ²`.** For a finite quasicategory `C` the stage poset of
  the union cocone at `κ = ℵ₁` has `C` itself as top stage. (For such `C`, conditions (2)–(4)
  hold for every infinite `κ` without any compactness hypothesis, by
  `isEssentiallyKappaSmall_of_finite`; the new theorem matters for infinite quasicategories.)
* **`κ = ℵ₀` is excluded.** The theorem assumes `ℵ₀ < κ`, as in the printed statement.
  At `κ = ℵ₀` conditions (3) and (4) already differ: the nerve of the free monoid on one
  endomorphism has a finite simplicial presentation but is not essentially `ℵ₀`-small.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.EssentiallySmallInfinityCategories
open LeanFormalizations.Quasicategories (IsKappaSmall)
open scoped Simplicial Cardinal

universe u

namespace HigherToposTheory.Examples.CompactEssentiallySmall

/-- For every uncountable regular cardinal `κ`, the discrete quasicategory on `κ` points is not
a `κ`-compact object of `Cat∞`. -/
theorem not_isKappaCompactObject_nerve_discrete_out {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hκ₀ : ℵ₀ < κ) :
    ¬ IsKappaCompactObject.{u + 1, u, u} κ
      (catInfinity.vertexEquiv.symm ⟨nerve (Discrete κ.out), inferInstance⟩) := fun h ↦
  not_isEssentiallyKappaSmall_nerve_discrete_out κ
    (isEssentiallyKappaSmall_of_isKappaCompactObject hκ hκ₀ h)

/-- The discrete quasicategory on `ℵ₁` points is not an `ℵ₁`-compact object of `Cat∞`. -/
example :
    ¬ IsKappaCompactObject.{1, 0, 0} (ℵ₁ : Cardinal.{0})
      (catInfinity.vertexEquiv.symm ⟨nerve (Discrete (ℵ₁ : Cardinal.{0}).out), inferInstance⟩) :=
  not_isKappaCompactObject_nerve_discrete_out Cardinal.isRegular_aleph_one
    Cardinal.aleph0_lt_aleph_one

/-- An `ℵ₁`-compact object of `Cat∞` has countably many equivalence classes of objects. -/
example {C : SSet.{0}} [C.Quasicategory]
    (h : IsKappaCompactObject.{1, 0, 0} (ℵ₁ : Cardinal.{0})
      (catInfinity.vertexEquiv.symm ⟨C, inferInstance⟩)) :
    HasCardinalLT (isomorphismClasses.obj (Cat.of C.HomotopyCategory)) (ℵ₁ : Cardinal.{0}) :=
  hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall
    (isEssentiallyKappaSmall_of_isKappaCompactObject Cardinal.isRegular_aleph_one
      Cardinal.aleph0_lt_aleph_one h)

/-- For a finite quasicategory `C`, such as `Δ⁰` or `Δ[n]`, `C` itself is the top stage of the
union cocone at `κ = ℵ₁`. So the stage poset is nonempty and the colimit is attained. -/
theorem exists_top_stage_of_finite (C : SSet.{0}) [C.Quasicategory] [C.Finite] :
    ∃ B : CompactEssentiallySmall.Stage C (ℵ₁ : Cardinal.{0}), B.1 = ⊤ := by
  have hA : IsKappaSmall (⊤ : C.Subcomplex).toSSet (ℵ₁ : Cardinal.{0}) :=
    LeanFormalizations.Quasicategories.IsKappaSmall.subcomplex
      (hasCardinalLT_of_finite C.N _ Cardinal.aleph0_lt_aleph_one.le) ⊤
  obtain ⟨B, hB, hs, hq⟩ := exists_isKappaSmall_quasicategory_subcomplex
    Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one ⊤ hA
  exact ⟨⟨B, hs, hq⟩, top_le_iff.1 hB⟩

example : ∃ B : CompactEssentiallySmall.Stage (Δ[0] : SSet.{0}) (ℵ₁ : Cardinal.{0}), B.1 = ⊤ :=
  exists_top_stage_of_finite _

example : ∃ B : CompactEssentiallySmall.Stage (Δ[2] : SSet.{0}) (ℵ₁ : Cardinal.{0}), B.1 = ⊤ :=
  exists_top_stage_of_finite _

/-- The constant `ℕ`-indexed diagram at the quasicategory `Δ¹`, with its constant colimit cocone,
meets the hypotheses of `exists_strictColimitCone_catInfinity`: its nerve cocone is a colimit
diagram in `Cat∞` on the lifted nerve of `ℕ`, with apex `Δ¹`. -/
example : ∃ q : simplicialRightCone ((SSet.uliftFunctor.{1, 0}).obj (nerve ℕ)) ⟶ catInfinity.{0},
    IsColimitDiagram q ∧ ∀ n : ℕ, catInfinity.vertexEquiv
      ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm n))) =
        ⟨Δ[1], inferInstance⟩ := by
  obtain ⟨-, q, hq, -, hv⟩ := CompactEssentiallySmall.exists_strictColimitCone_catInfinity
    ((Functor.const ℕ).obj (Δ[1] : SSet.{0}))
    (fun _ ↦ inferInstanceAs (Δ[1] : SSet.{0}).Quasicategory)
    (isColimitConstCocone ℕ (Δ[1] : SSet.{0}))
  exact ⟨q, hq, hv⟩

/-- The strict compactness test at `ℵ₁` for the quasicategory `Δ⁰`, in any model structure on
marked simplicial sets with the marked cofibrations, the absolute Cartesian equivalences and the
naturally marked quasicategories as fibrant objects, makes `Δ⁰` an `ℵ₁`-compact object of
`Cat∞`. -/
example [HomotopicalAlgebra.ModelCategory MarkedSSet.{0}]
    (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{0} = MarkedSSet.cofibrations)
    (hW : HomotopicalAlgebra.weakEquivalences MarkedSSet.{0} =
      MarkedSSet.absoluteCartesianEquivalences)
    (hF : ∀ X : MarkedSSet.{0}, HomotopicalAlgebra.IsFibrant X ↔ X.obj.Quasicategory ∧
      ∀ e : (Δ[1] : SSet.{0}) ⟶ X.obj,
        e ∈ X.marked ↔ Nonempty (SSet.Edge.mk' (SSet.yonedaEquiv e)).InvStruct)
    (h : CompactStrictRectification.StrictFilteredCompactTest hC hF (ℵ₁ : Cardinal.{0})
      ⟨Δ[0], inferInstance⟩) :
    IsKappaCompactObject.{1, 0, 0} (ℵ₁ : Cardinal.{0})
      (catInfinity.vertexEquiv.symm ⟨Δ[0], inferInstance⟩) :=
  CompactStrictRectification.isKappaCompactObject_of_strictFilteredCompactTest hC hW hF
    Cardinal.isRegular_aleph_one _ (by rwa [Equiv.apply_symm_apply])

/-- The quasicategory `Δ²` is an `ℵ₁`-compact object of `Cat∞`. -/
example : IsKappaCompactObject.{1, 0, 0} (ℵ₁ : Cardinal.{0})
    (catInfinity.vertexEquiv.symm ⟨Δ[2], inferInstance⟩) := by
  have h : IsKappaSmall (Δ[2] : SSet.{0}) (ℵ₁ : Cardinal.{0}) :=
    hasCardinalLT_of_finite (Δ[2] : SSet.{0}).N _ Cardinal.aleph0_lt_aleph_one.le
  exact isKappaCompactObject_of_isEssentiallyKappaSmall Cardinal.isRegular_aleph_one
    Cardinal.aleph0_lt_aleph_one (isEssentiallyKappaSmall_of_isKappaSmall h)

end HigherToposTheory.Examples.CompactEssentiallySmall
