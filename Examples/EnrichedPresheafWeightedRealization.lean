module

import HigherToposTheory.Chapter5.EnrichedPresheafWeightedRealization
import HigherToposTheory.Chapter1.EnrichedModelCategories
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
A simplicial category with two objects `0` and `1`, with `Map(0, 1) = Δ[1]`, the point as
the endomorphisms of each object and `Map(1, 0)` empty. The enriched functor
`g = Map(0, -)` sends `0` to the point and `1` to `Δ[1]`, acting on `Map(0, 1)` through the
unitor. For the representable presheaf `Map(-, 1)`, the realization has two generating
summands, `T(g 0, Map(0, 1)) = * ⊗ Δ[1]` and `T(g 1, Map(1, 1)) = Δ[1] ⊗ *`. Both copies of
`Δ[1]` become the identity of `Δ[1]` under `realizationRepresentableIso`, so the coend relation
identifies them. The two vertices of `Δ[1]` stay distinct in the realization and its
nondegenerate edge stays nondegenerate, so the Hom object is not replaced by its vertices.
The self-enrichment of simplicial sets also has the cotensors needed for `enrichedHomIso`.

Adapted from [Yonoha's native non-discrete two-object weighted coend](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4099#issuecomment-8025216274):
the empty object `E`, `vertices_distinct` and the nondegenerate-edge test, now run on the
general construction.
-/

noncomputable section

open CategoryTheory Category Limits MonoidalCategory Opposite
open scoped MonoidalClosed Simplicial
open HigherToposTheory HigherToposTheory.EnrichedPresheafWeightedRealization

namespace EnrichedPresheafWeightedRealizationExamples

private inductive Obj
  | zero
  | one

open Obj

private abbrev E : SSet.{0} := (SimplicialObject.const (Type 0)).obj PEmpty

private def Hom (x y : Obj) : SSet.{0} :=
  match x, y with
  | zero, zero => 𝟙_ SSet
  | one, one => 𝟙_ SSet
  | zero, one => Δ[1]
  | one, zero => E

private def idMap (x : Obj) : 𝟙_ SSet.{0} ⟶ Hom x x :=
  match x with
  | zero => 𝟙 _
  | one => 𝟙 _

private def compMap (x y z : Obj) : Hom x y ⊗ Hom y z ⟶ Hom x z :=
  match x, y, z with
  | zero, zero, zero => (λ_ _).hom
  | zero, zero, one => (λ_ _).hom
  | zero, one, zero => CartesianMonoidalCategory.toUnit _
  | zero, one, one => (ρ_ _).hom
  | one, zero, zero => (ρ_ _).hom
  | one, zero, one => CartesianMonoidalCategory.toUnit _
  | one, one, zero => (λ_ _).hom
  | one, one, one => (λ_ _).hom

private instance : EnrichedCategory SSet.{0} Obj where
  Hom := Hom
  id := idMap
  comp := compMap
  id_comp x y := by
    cases x <;> cases y <;>
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro t
      rfl
  comp_id x y := by
    cases x <;> cases y <;>
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro t
      rfl
  assoc w x y z := by
    cases w <;> cases x <;> cases y <;> cases z <;>
    · apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨a, b, c⟩
      first | rfl | (exact PEmpty.elim a) | (exact PEmpty.elim b)

attribute [local instance high] MonoidalClosed.enrichedCategorySelf
  MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The enriched functor `Map(0, -)`: the point at `0` and `Δ[1]` at `1`. -/
private abbrev g : EnrichedFunctor SSet.{0} Obj SSet.{0} := enrichedHomOutOf zero

private abbrev T : EnrichedTensors SSet.{0} SSet.{0} := selfEnrichedTensors SSet.{0}

/-- The realization of the representable presheaf `Map(-, 1)`. -/
private abbrev L : SSet.{0} := realization T g (representable one)

private theorem selfEnriched_homEquiv_symm {X Y K : SSet.{0}} (f : K ⟶ (ihom X).obj Y) :
    (T.homEquiv X K Y).symm f = MonoidalClosed.uncurry f := by
  apply (T.homEquiv X K Y).symm_apply_eq.mpr
  change f = MonoidalClosed.curry (𝟙 (X ⊗ K)) ≫
    eHomWhiskerLeft SSet.{0} X (MonoidalClosed.uncurry f)
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    ← MonoidalClosed.curry_natural_right, id_comp, MonoidalClosed.curry_uncurry]

private theorem selfEnriched_homEquiv_symm_app {X Y K : SSet.{0}} (f : K ⟶ (ihom X).obj Y)
    (n : SimplexCategoryᵒᵖ) (p : (T.tensor X K).obj n) :
    ((T.homEquiv X K Y).symm f).app n p = (MonoidalClosed.uncurry f).app n p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (selfEnriched_homEquiv_symm f) n) p

/-- The copy of `Δ[1] = Map(0, 1)` in the summand `* ⊗ Map(0, 1)` at `0` is sent to `Δ[1]`
identically. -/
private theorem hom_summand_zero (n : SimplexCategoryᵒᵖ) (x : Δ[1].obj n) :
    (realizationRepresentableIso T g one).hom.app n
      ((summand T g (representable one) zero).app n (PUnit.unit, x)) = x := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (summand_realizationRepresentableIso_hom T g one zero) n) _).trans ((selfEnriched_homEquiv_symm_app _ _ _).trans ?_)
  change (MonoidalClosed.uncurry (MonoidalClosed.curry (compMap zero zero one))).app n
    (PUnit.unit, x) = x
  rw [MonoidalClosed.uncurry_curry]
  rfl

/-- The copy of `Δ[1] = g 1` in the summand `Δ[1] ⊗ Map(1, 1)` at `1` is sent to `Δ[1]`
identically. -/
private theorem hom_summand_one (n : SimplexCategoryᵒᵖ) (x : Δ[1].obj n) :
    (realizationRepresentableIso T g one).hom.app n
      ((summand T g (representable one) one).app n (x, PUnit.unit)) = x := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (summand_realizationRepresentableIso_hom T g one one) n) _).trans ((selfEnriched_homEquiv_symm_app _ _ _).trans ?_)
  change (MonoidalClosed.uncurry (MonoidalClosed.curry (compMap zero one one))).app n
    (x, PUnit.unit) = x
  rw [MonoidalClosed.uncurry_curry]
  rfl

private theorem inv_hom_app (n : SimplexCategoryᵒᵖ) (y : L.obj n) :
    (realizationRepresentableIso T g one).inv.app n
      ((realizationRepresentableIso T g one).hom.app n y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (realizationRepresentableIso T g one).hom_inv_id n) y

/-- The coend relation identifies the two copies of each simplex of `Δ[1]`, in every degree. -/
private theorem summand_zero_eq_summand_one (n : SimplexCategoryᵒᵖ) (x : Δ[1].obj n) :
    (summand T g (representable one) zero).app n (PUnit.unit, x) =
      (summand T g (representable one) one).app n (x, PUnit.unit) := by
  rw [← inv_hom_app n ((summand T g (representable one) zero).app n (PUnit.unit, x)),
    ← inv_hom_app n ((summand T g (representable one) one).app n (x, PUnit.unit)),
    hom_summand_zero, hom_summand_one]

/-- The two vertices of `Δ[1]` stay distinct in the realization. -/
private theorem vertices_distinct :
    (summand T g (representable one) zero).app (op ⦋0⦌)
        (PUnit.unit, SSet.stdSimplex.obj₀Equiv.symm 0) ≠
      (summand T g (representable one) zero).app (op ⦋0⦌)
        (PUnit.unit, SSet.stdSimplex.obj₀Equiv.symm 1) := by
  intro h
  have e := congrArg ((realizationRepresentableIso T g one).hom.app (op ⦋0⦌)) h
  rw [hom_summand_zero, hom_summand_zero] at e
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective e) (by decide)

/-- The nondegenerate edge of `Δ[1]` stays nondegenerate in the realization. -/
private theorem edge_nonDegenerate :
    (summand T g (representable one) zero).app (op ⦋1⦌)
      (PUnit.unit, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ∈ L.nonDegenerate 1 := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate,
    ← SSet.degenerate_iff_of_isIso (realizationRepresentableIso T g one).hom]
  intro hd
  rw [hom_summand_zero] at hd
  exact (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1
    ((SSet.stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono _).2 inferInstance) hd

/-- The enriched form of the adjunction applies to this example: simplicial sets have the
cotensors, products and equalizers it uses. -/
private def enrichedHomIsoAtEdge :
    (ihom L).obj Δ[1] ≅ (representable one ⟶[SSet.{0}] (coefficientFunctor g).obj Δ[1]) :=
  enrichedHomIso T g (selfEnrichedCotensors fun _ ↦ inferInstance) (representable one) Δ[1]

end EnrichedPresheafWeightedRealizationExamples
