module

public import HigherToposTheory.Chapter6.EffectiveGroupoidEfficiency
public import HigherToposTheory.Chapter6.GroupoidObjects
public import HigherToposTheory.Chapter6.OrdinaryEffectiveEpimorphisms
public import HigherToposTheory.Chapter6.OrdinarySimplicialObjects
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import Mathlib.CategoryTheory.EquivalenceRelation

import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.EffectiveGroupoidEfficiency
import all HigherToposTheory.Chapter6.GroupoidObjects
import all HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
import all HigherToposTheory.Chapter6.SimplexFaceDiagrams
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter4.ColimitSectionCriterion
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import all HigherToposTheory.Chapter4.OppositeSectionSpaces
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.IteratedOvercategory
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# `n`-efficient groupoid objects and 1-efficient groupoids as equivalence relations

Formalization of [HTT §6.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=663)
(April 9, 2017 edition, printed p. 645, PDF p. 663):

* **Definition 6.4.3.1** (`IsNEfficientGroupoid`): Let `C` be an ∞-category and `U` a groupoid
  object of `C`. Then `U` is `n`-efficient if the canonical matching morphism `U₁ → U₀ × U₀` is
  `(n - 2)`-truncated. We state this intrinsically without assuming binary products via
  `IsTruncatedObject ((n : ℤ) - 2) (groupoidPairVertex U)` in the overcategory
  `C_{/(U₀, U₀)}`, and prove exact equivalence with:
  1. `IsTruncatedMorphism ((n : ℤ) - 2) f` for the induced map `f : U₁ → P` into any binary
     product limit cone `Q` of `(U₀, U₀)` (`isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone`,
     `isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors`), and
  2. `∀ x, IsTruncatedKanMap ((n : ℤ) - 2) (groupoidMatchingMap U x)` on representable mapping
     spaces (`isNEfficientGroupoid_iff_representable`).
* **Remark 6.4.3.2** (`IsEfficientGroupoid`): Extended `WithTop ℕ` convention in which every
  groupoid object is `∞`-efficient (`isEfficientGroupoid_top`), together with the exact bridge to
  `EffectiveGroupoidsAreNEfficient` and HTT Proposition 6.4.3.4 in
  `HigherToposTheory.Chapter6.EffectiveGroupoidEfficiency`.
* **Example 6.4.3.3**: For an ordinary small category `D`, 1-efficient groupoid objects in
  `nerve D` correspond to objects of `D` equipped with an internal equivalence relation.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Join CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: The two-face span cone, Definition 6.4.3.1, and Remark 6.4.3.2 -/

private abbrev PairPointCat : Type u := ULift.{u} (Fin 1)
private abbrev PairBaseCat : Type u := Discrete (ULift.{u} Bool)
private abbrev PairConeCat : Type u := Join PairPointCat.{u} PairBaseCat.{u}

/-- Canonical isomorphism between `endpointPair` and the nerve of the discrete two-point category. -/
private def endpointPairIsoDiscreteNerve :
    endpointPair.{u} ≅ nerve PairBaseCat.{u} where
  hom :=
    { app := fun _ ↦ ↾fun b ↦ (Functor.const _).obj ⟨b⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun c ↦ (c.obj 0).as
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro c
        exact (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).eq.symm }
  hom_inv_id := rfl
  inv_hom_id := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro c
    exact CategoryTheory.Functor.ext (fun i : Fin (n + 1) ↦
      Discrete.ext (c.map (homOfLE (Fin.zero_le i))).eq)
      (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- The functor `Join PairPointCat PairBaseCat ⥤ (AsSmall SimplexCategory)ᵒᵖ` sending the cone
point to `[1]`, the two discrete vertices to `[0]`, and the two cone edges to `d₁` (`false`) and
`d₀` (`true`). -/
private def pairConeToSimplexOp :
    PairConeCat.{u} ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ where
  obj x :=
    match x with
    | .left _ => op (AsSmall.up.obj ⦋1⦌)
    | .right _ => op (AsSmall.up.obj ⦋0⦌)
  map {x y} f :=
    match x, y, f with
    | .left _, .left _, _ => 𝟙 _
    | .right _, .right _, _ => 𝟙 _
    | .left _, .right b, _ =>
      if b.as.down then
        (AsSmall.up.map (SimplexCategory.δ (0 : Fin 2))).op
      else
        (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2))).op
    | .right _, .left _, f => (f : PEmpty).elim
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x with
    | left _ =>
      cases y with
      | left _ =>
        cases z with
        | left _ => simp
        | right b => simp
      | right by' =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right bz =>
          have h : by' = bz := Discrete.ext
            ((Join.inclRightFullyFaithful (C := PairPointCat.{u}) (D := PairBaseCat.{u})).preimage g).eq
          subst h
          simp
    | right _ =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right _ =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right _ => simp

/-- The canonical indexing map `Δ⁰ ⋆ endpointPair ⟶ N(Δ)ᵒᵖ` selecting `[1]` at the apex, `[0]` at
both base vertices, and the two face maps `d₁, d₀ : [1] → [0]` on the two cone edges. -/
def groupoidPairConeIndex :
    simplicialLeftCone endpointPair.{u} ⟶ (simplexCategoryNerve.{u}).op :=
  simplicialJoinBifunctor.map
      ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
    nerveMap pairConeToSimplexOp.{u} ≫
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom

/-- The two-face span cone `U₁ → (U₀, U₀)` of a simplicial object `U : SimplicialObjectIn C`. -/
@[expose] def groupoidPairCone {C : SSet.{u}} (U : SimplicialObjectIn C) :
    simplicialLeftCone endpointPair.{u} ⟶ C :=
  groupoidPairConeIndex ≫ U

set_option backward.isDefEq.respectTransparency false in
/-- The apex of `groupoidPairCone U` is the degree-1 vertex `U.degree 1`. -/
@[reassoc]
theorem groupoidPairCone_inl {C : SSet.{u}} (U : SimplicialObjectIn C) :
    simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫ groupoidPairCone U = U.degree 1 := by
  dsimp only [groupoidPairCone, groupoidPairConeIndex, SimplicialObjectIn.degree, ordinaryIndexIso]
  have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
      simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
      nerveMap pairConeToSimplexOp.{u} =
      SSet.const (nerveVertex (op (AsSmall.up.obj ⦋1⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) := by
    calc
      _ = (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
            simplicialJoinBifunctor.map
              ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
            nerveMap pairConeToSimplexOp.{u} := by simp only [Category.assoc]
      _ = ((stdSimplex.isoNerve.{u} 0).hom ≫
            simplicialJoinInl (nerve PairPointCat.{u}) (nerve PairBaseCat.{u})) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
            nerveMap pairConeToSimplexOp.{u} := by rw [simplicialJoinInl_naturality]
      _ = (stdSimplex.isoNerve.{u} 0).hom ≫
            (simplicialJoinInl (nerve PairPointCat.{u}) (nerve PairBaseCat.{u}) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv) ≫
            nerveMap pairConeToSimplexOp.{u} := by simp only [Category.assoc]
      _ = (stdSimplex.isoNerve.{u} 0).hom ≫
            nerveMap (Join.inclLeft PairPointCat.{u} PairBaseCat.{u}) ≫
            nerveMap pairConeToSimplexOp.{u} :=
        congrArg ((stdSimplex.isoNerve.{u} 0).hom ≫ · ≫ nerveMap pairConeToSimplexOp.{u})
          (LeanFormalizations.Quasicategories.nerveJoinIso_inl PairPointCat.{u} PairBaseCat.{u})
      _ = SSet.const (nerveVertex (op (AsSmall.up.obj ⦋1⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) := by
        rw [pointNerveIso_hom_eq, ← Category.assoc, SSet.const_comp, SSet.const_comp]
        rfl
  calc
    simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
        (simplicialJoinBifunctor.map
            ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
          nerveMap pairConeToSimplexOp.{u} ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) ≫ U =
        (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
          simplicialJoinBifunctor.map
            ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
          nerveMap pairConeToSimplexOp.{u}) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U := by
      simp only [Category.assoc]
    _ = SSet.const (nerveVertex (op (AsSmall.up.obj ⦋1⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U := by rw [h1]
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The base of `groupoidPairCone U` is the constant diagram at `U₀`. -/
@[reassoc]
theorem groupoidPairCone_inr {C : SSet.{u}} (U : SimplicialObjectIn C) :
    simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ groupoidPairCone U =
      SSet.const (SSet.yonedaEquiv (U.degree 0)) := by
  dsimp only [groupoidPairCone, groupoidPairConeIndex]
  have h1 : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫
      simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
      nerveMap pairConeToSimplexOp.{u} =
      SSet.const (nerveVertex (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) := by
    have hstep : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫
        simplicialJoinBifunctor.map
          ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
        nerveMap pairConeToSimplexOp.{u} =
        endpointPairIsoDiscreteNerve.{u}.hom ≫
          nerveMap (Join.inclRight PairPointCat.{u} PairBaseCat.{u}) ≫
          nerveMap pairConeToSimplexOp.{u} := by
      calc
        _ = (simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫
              simplicialJoinBifunctor.map
                ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom)) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
              nerveMap pairConeToSimplexOp.{u} := by simp only [Category.assoc]
        _ = (endpointPairIsoDiscreteNerve.{u}.hom ≫
              simplicialJoinInr (nerve PairPointCat.{u}) (nerve PairBaseCat.{u})) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
              nerveMap pairConeToSimplexOp.{u} := by rw [simplicialJoinInr_naturality]
        _ = endpointPairIsoDiscreteNerve.{u}.hom ≫
              (simplicialJoinInr (nerve PairPointCat.{u}) (nerve PairBaseCat.{u}) ≫
                (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv) ≫
              nerveMap pairConeToSimplexOp.{u} := by simp only [Category.assoc]
        _ = _ :=
          congrArg (endpointPairIsoDiscreteNerve.{u}.hom ≫ · ≫ nerveMap pairConeToSimplexOp.{u})
            (LeanFormalizations.Quasicategories.nerveJoinIso_inr PairPointCat.{u} PairBaseCat.{u})
    rw [hstep]
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  calc
    simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫
        (simplicialJoinBifunctor.map
            ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
          nerveMap pairConeToSimplexOp.{u} ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) ≫ U =
        (simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫
          simplicialJoinBifunctor.map
            ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
          nerveMap pairConeToSimplexOp.{u}) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U := by
      simp only [Category.assoc]
    _ = SSet.const (nerveVertex (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ)) ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ U := by rw [h1]
    _ = SSet.const (SSet.yonedaEquiv (U.degree 0)) := by
      rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
      rfl

/-- The two-face span cone `U₁ → (U₀, U₀)` regarded as a vertex of the overcategory `C_{/(U₀, U₀)}`. -/
@[expose] def groupoidPairVertex {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (simplicialOvercategory
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv _).symm ⟨groupoidPairCone U, groupoidPairCone_inr U⟩

/-- The projection of `groupoidPairVertex U` to `C` is `U₁`. -/
theorem simplicialOvercategoryProjection_groupoidPairVertex {C : SSet.{u}}
    (U : SimplicialObjectIn C) :
    (simplicialOvercategoryProjection
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)).app (op ⦋0⦌)
      (groupoidPairVertex U) = SSet.yonedaEquiv (U.degree 1) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
  have hv : (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm (groupoidPairVertex U))).val =
      groupoidPairCone U := by
    rw [← simplicialOvercategoryVertexEquiv_apply_val, groupoidPairVertex, Equiv.apply_symm_apply]
  rw [hv, groupoidPairCone_inl, Equiv.symm_apply_apply]

/-- **HTT Definition 6.4.3.1.** A groupoid object `U` of an ∞-category `C` is `n`-efficient if the
natural morphism `U₁ → U₀ × U₀` is `(n - 2)`-truncated. Formulated intrinsically without assuming
binary products in `C` via `(n - 2)`-truncation of `(U₁, d₁, d₀)` in the overcategory
`C_{/(U₀, U₀)}`. -/
@[expose] def IsNEfficientGroupoid {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (U : SimplicialObjectIn C) : Prop :=
  IsGroupoidObject U ∧ IsTruncatedObject ((n : ℤ) - 2) (groupoidPairVertex U)

/-- Every `n`-efficient groupoid object is a groupoid object. -/
theorem IsNEfficientGroupoid.isGroupoidObject {C : SSet.{u}} [C.Quasicategory] {n : ℕ}
    {U : SimplicialObjectIn C} (h : IsNEfficientGroupoid n U) : IsGroupoidObject U :=
  h.1

/-- An `m`-efficient groupoid object is `n`-efficient whenever `m ≤ n`. -/
theorem IsNEfficientGroupoid.mono {C : SSet.{u}} [C.Quasicategory] {m n : ℕ}
    {U : SimplicialObjectIn C} (hmn : m ≤ n) (h : IsNEfficientGroupoid m U) :
    IsNEfficientGroupoid n U := by
  have : (simplicialOvercategory
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact ⟨h.1, h.2.mono (by omega)⟩

/-- **HTT Remark 6.4.3.2.** Extended efficiency convention for `n ∈ ℕ ∪ {∞}` (`WithTop ℕ`): every
groupoid object is `∞`-efficient. -/
@[expose] def IsEfficientGroupoid {C : SSet.{u}} [C.Quasicategory] (n : WithTop ℕ)
    (U : SimplicialObjectIn C) : Prop :=
  WithTop.recTopCoe (IsGroupoidObject U) (fun k ↦ IsNEfficientGroupoid k U) n

/-- For a finite index `n : ℕ`, `IsEfficientGroupoid (n : WithTop ℕ)` is `IsNEfficientGroupoid n`. -/
theorem isEfficientGroupoid_coe {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (U : SimplicialObjectIn C) :
    IsEfficientGroupoid (n : WithTop ℕ) U ↔ IsNEfficientGroupoid n U :=
  Iff.rfl

/-- **HTT Remark 6.4.3.2.** Every groupoid object is `∞`-efficient. -/
theorem isEfficientGroupoid_top {C : SSet.{u}} [C.Quasicategory] (U : SimplicialObjectIn C) :
    IsEfficientGroupoid ⊤ U ↔ IsGroupoidObject U :=
  Iff.rfl

/-- Efficiency is monotone in `n : WithTop ℕ`. -/
theorem IsEfficientGroupoid.mono {C : SSet.{u}} [C.Quasicategory] {m n : WithTop ℕ}
    {U : SimplicialObjectIn C} (hmn : m ≤ n) (h : IsEfficientGroupoid m U) :
    IsEfficientGroupoid n U := by
  cases m using WithTop.recTopCoe with
  | top =>
    have hn : n = ⊤ := top_unique hmn
    subst hn
    exact h
  | coe m =>
    cases n using WithTop.recTopCoe with
    | top => exact h.1
    | coe n =>
      exact IsNEfficientGroupoid.mono (WithTop.coe_le_coe.1 hmn) h

/-! ### Section 2: Binary-product morphism characterization of Definition 6.4.3.1 -/

private theorem isTruncatedMorphism_iff_of_edge_local {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} {x y x' y' : C _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge x' y'}
    (h : f.edge = g.edge) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  obtain rfl : x = x' := by rw [← f.src_eq, ← g.src_eq, h]
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← g.tgt_eq, h]
  obtain rfl := SSet.Edge.ext h
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedMorphism_iff_of_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {k : ℤ} {x y : C _⦋0⦌} {f g : SSet.Edge x y}
    (h : SSet.HomotopyCategory.homMk f = SSet.HomotopyCategory.homMk g) :
    IsTruncatedMorphism k f ↔ IsTruncatedMorphism k g := by
  have : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory,
    isTruncatedMorphism_iff_isTruncatedObject_overcategory]
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := SSet.Edge.id x) (f := g) (g := f)
    (by rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]; exact h.symm)
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
  have hσ (i : Fin 3) : stdSimplex.δ i ≫ σ = SSet.yonedaEquiv.symm (C.δ i t.simplex) := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hjoin : simplicialJoinInr (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ σ = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    have hinr : simplicialJoinInr (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      have hcomp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.map (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) :=
        (stdSimplex.map_comp _ _).symm
      rw [hcomp]
      exact (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 1 0).trans
        (congrArg stdSimplex.map (by decide))
    rw [← Category.assoc, hinr, Category.assoc, hσ 0, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, t.d₀, g.tgt_eq]
  let eMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C) :=
    (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1]).symm
      ⟨(LeanFormalizations.Quasicategories.simplicialJoinStdIso 1 0).hom ≫ σ, hjoin⟩
  have hproj : eMap ≫ simplicialOvercategoryProjection (SSet.const y) =
      SSet.yonedaEquiv.symm (SSet.Edge.id x).edge := by
    rw [simplicialOvercategoryProjection_homEquiv]
    dsimp only [eMap]
    rw [Equiv.apply_symm_apply]
    have hinl : simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom =
        stdSimplex.δ (2 : Fin 3) :=
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl 1 0).trans
        (congrArg stdSimplex.map (by decide))
    rw [← Category.assoc, hinl, hσ 2, t.d₂]
  have hov (u : SSet.Edge x y) :
      (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0]
        (SSet.yonedaEquiv.symm (overcategoryVertex u))).val =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm u.edge := by
    let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const y
    have h1 := simplicialOvercategoryIsoShared_homEquiv p (SSet.yonedaEquiv.symm (overcategoryVertex u))
    have h2 : SSet.yonedaEquiv.symm (overcategoryVertex u) ≫ (simplicialOvercategoryIsoShared p).hom =
        SSet.yonedaEquiv.symm (sharedOvercategoryVertex u) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change ((simplicialOvercategoryIsoShared p).inv ≫
        (simplicialOvercategoryIsoShared p).hom).app (op ⦋0⦌) (sharedOvercategoryVertex u) = _
      rw [(simplicialOvercategoryIsoShared p).inv_hom_id]
      rfl
    have h1' : (simplicialOvercategoryHomEquiv p Δ[0] (SSet.yonedaEquiv.symm (overcategoryVertex u))).val =
        (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction (Δ[0] : SSet.{u})).homEquiv
          Δ[0] (Under.mk p)).symm (SSet.yonedaEquiv.symm (sharedOvercategoryVertex u))).right := by
      have h3 := congrArg (fun z ↦ (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
          (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk p)).symm z).right) h2
      exact h1.symm.trans h3
    dsimp only [p] at h1' ⊢
    exact h1'.trans ((simplicialJoinUnderRight_homEquiv_symm_yonedaEquiv_right (SSet.const y) ⦋0⦌ _).trans
      (sharedOvercategoryVertex_simplexEquiv_val u))
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ eMap = SSet.yonedaEquiv.symm (overcategoryVertex f) := by
    apply (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hov f]
    dsimp only [eMap]
    rw [Equiv.apply_symm_apply]
    have h1 : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hn
      exact hn.trans (congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ ·)
        (congrArg stdSimplex.map (by decide)))
    rw [← Category.assoc, h1, Category.assoc, hσ 1, t.d₁]
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ eMap = SSet.yonedaEquiv.symm (overcategoryVertex g) := by
    apply (simplicialOvercategoryHomEquiv (SSet.const y) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hov g]
    dsimp only [eMap]
    rw [Equiv.apply_symm_apply]
    have h0 : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 1 0).hom =
        (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
      have hn := LeanFormalizations.Quasicategories.simplicialJoinStdIso_naturality.{u}
        (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hn
      exact hn.trans (congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ ·)
        (congrArg stdSimplex.map (by decide)))
    rw [← Category.assoc, h0, Category.assoc, hσ 0, t.d₀]
  let e : SSet.Edge (overcategoryVertex f) (overcategoryVertex g) :=
    SSet.Edge.mk (SSet.yonedaEquiv eMap)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hsrc, Equiv.apply_symm_apply])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, htgt, Equiv.apply_symm_apply])
  have hProjEdge : (e.map (simplicialOvercategoryProjection (SSet.const y))).edge =
      (SSet.Edge.id x).edge := by
    change (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋1⦌) (SSet.yonedaEquiv eMap) = _
    rw [← SSet.yonedaEquiv_comp, hproj, Equiv.apply_symm_apply]
  have hIsoProj : IsIso (SSet.HomotopyCategory.homMk
      (e.map (simplicialOvercategoryProjection (SSet.const y)))) := by
    have hId : IsTruncatedMorphism (-2) (e.map (simplicialOvercategoryProjection (SSet.const y))) :=
      (isTruncatedMorphism_iff_of_edge_local hProjEdge).2
        ((isTruncatedMorphism_neg_two_iff_isIso (SSet.Edge.id x)).2
          (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance))
    exact (isTruncatedMorphism_neg_two_iff_isIso _).1 hId
  have hIso : IsIso (SSet.HomotopyCategory.homMk e) :=
    isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) e hIsoProj
  exact isTruncatedObject_iff_of_iso (asIso (SSet.HomotopyCategory.homMk e)) k

set_option backward.isDefEq.respectTransparency false in
/-- When `(U₀, U₀)` admits a binary product limit cone `Q`, there exists a canonical edge in
`C_{/(U₀, U₀)}` from `groupoidPairVertex U` to the final vertex represented by `Q`. -/
theorem exists_groupoidMatchingEdge_to_productCone {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) (Q : simplicialLeftCone endpointPair.{u} ⟶ C)
    (hQ : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ Q =
      SSet.const (SSet.yonedaEquiv (U.degree 0)))
    (hLim : IsLimitDiagram Q) :
    Nonempty (SSet.Edge (groupoidPairVertex U)
      ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩)) := by
  have : (simplicialOvercategory
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hFin : IsFinal _ ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩) := by
    rw [← IsInfinityLimit, isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hLim
  obtain ⟨e, h₁, h₀⟩ := LeanFormalizations.Quasicategories.IsFinal.exists_hom hFin
    (groupoidPairVertex U)
  exact ⟨SSet.Edge.mk e h₁ h₀⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Definition 6.4.3.1 (binary-product form).** Given any binary product limit cone `Q` of
`(U₀, U₀)` and any cone morphism `f̃` from `(U₁, d₁, d₀)` to `Q` in `C_{/(U₀, U₀)}`, the groupoid
`U` is `n`-efficient if and only if `U` is a groupoid object and the underlying morphism
`U₁ → U₀ × U₀` in `C` is `(n - 2)`-truncated. -/
theorem isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) (U : SimplicialObjectIn C)
    (Q : simplicialLeftCone endpointPair.{u} ⟶ C)
    (hQ : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ Q =
      SSet.const (SSet.yonedaEquiv (U.degree 0)))
    (hLim : IsLimitDiagram Q)
    (f : SSet.Edge (groupoidPairVertex U)
      ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩)) :
    IsNEfficientGroupoid n U ↔
      IsGroupoidObject U ∧
        IsTruncatedMorphism ((n : ℤ) - 2)
          (f.map (simplicialOvercategoryProjection
            (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C))) := by
  have : (simplicialOvercategory
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hFin : IsFinal _ ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩) := by
    rw [← IsInfinityLimit, isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact hLim
  have hTruncQ : IsTruncatedObject ((n : ℤ) - 2)
      ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩) :=
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hFin).mono (by omega)
  have hRF : IsRightFibration (simplicialOvercategoryProjection
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)) :=
    isRightFibration_simplicialOvercategoryProjection _
  constructor
  · rintro ⟨hGpd, hObj⟩
    exact ⟨hGpd, (hRF.isTruncatedMorphism_map_iff ((n : ℤ) - 2) f).1
      ((isTruncatedObject_source_iff_isTruncatedMorphism hTruncQ f).1 hObj)⟩
  · rintro ⟨hGpd, hMap⟩
    exact ⟨hGpd, (isTruncatedObject_source_iff_isTruncatedMorphism hTruncQ f).2
      ((hRF.isTruncatedMorphism_map_iff ((n : ℤ) - 2) f).2 hMap)⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Definition 6.4.3.1 (homotopy-factorization binary-product form).** Given a binary product
limit cone `Q` of `(U₀, U₀)` and *any* morphism `f : U₁ → limitConeApex Q` in `C` whose composites
with the two product projections agree in the homotopy category `hC` with the two face maps of `U`,
`U` is `n`-efficient if and only if `U` is a groupoid object and `f` is `(n - 2)`-truncated. -/
theorem isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) (U : SimplicialObjectIn C)
    (Q : simplicialLeftCone endpointPair.{u} ⟶ C)
    (hQ : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ Q =
      SSet.const (SSet.yonedaEquiv (U.degree 0)))
    (hLim : IsLimitDiagram Q)
    (f : SSet.Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex Q))
    (hf : ∀ b : Bool,
      SSet.HomotopyCategory.homMk f ≫
        SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk
          (by
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hQ (op ⦋0⦌))
              (ULift.up b : endpointPair.{u} _⦋0⦌)
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (groupoidPairCone_inr U) (op ⦋0⦌))
              (ULift.up b : endpointPair.{u} _⦋0⦌)
            exact h1.trans h2.symm)) =
      eqToHom (congrArg SSet.HomotopyCategory.mk
          (by change SSet.yonedaEquiv (U.degree 1) =
                SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
                  groupoidPairCone U)
              rw [groupoidPairCone_inl])) ≫
        SSet.HomotopyCategory.homMk
          (limitConeLeg (groupoidPairCone U) (ULift.up b : endpointPair.{u} _⦋0⦌))) :
    IsNEfficientGroupoid n U ↔ IsGroupoidObject U ∧ IsTruncatedMorphism ((n : ℤ) - 2) f := by
  obtain ⟨fCone⟩ := exists_groupoidMatchingEdge_to_productCone U Q hQ hLim
  rw [isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone n U Q hQ hLim fCone]
  let π := simplicialOvercategoryProjection
    (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)
  let f₀ := fCone.map π
  have hsrc : π.app (op ⦋0⦌) (groupoidPairVertex U) = SSet.yonedaEquiv (U.degree 1) :=
    simplicialOvercategoryProjection_groupoidPairVertex U
  have htgt : π.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩) =
      limitConeApex Q := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryProjection_homEquiv]
    have hv : (simplicialOvercategoryHomEquiv _ Δ[0]
        (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩))).val = Q := by
      rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    change simplicialJoinInl Δ[0] endpointPair ≫
      (simplicialOvercategoryHomEquiv _ Δ[0]
        (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩))).val =
      SSet.yonedaEquiv.symm (limitConeApex Q)
    rw [hv]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  let eDisc : nerve PairBaseCat.{u} ≅ endpointPair.{u} := endpointPairIsoDiscreteNerve.symm
  let Q' : simplicialJoin (Δ[0] : SSet.{u}) (nerve PairBaseCat.{u}) ⟶ C :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ eDisc.hom) ≫ Q
  have hLimQ' : IsProductDiagram Q' := (isLimitDiagram_iff_of_iso eDisc Q).1 hLim
  have hApexQ' : limitConeApex Q' = limitConeApex Q :=
    congrArg SSet.yonedaEquiv (by
      dsimp only [Q']
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      rfl)
  let f₀' : SSet.Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex Q) :=
    SSet.Edge.mk f₀.edge (f₀.src_eq.trans hsrc) (f₀.tgt_eq.trans htgt)
  have hTrEq : IsTruncatedMorphism ((n : ℤ) - 2) f₀ ↔ IsTruncatedMorphism ((n : ℤ) - 2) f₀' :=
    isTruncatedMorphism_iff_of_edge_local rfl
  rw [hTrEq]
  suffices hEq : SSet.HomotopyCategory.homMk f₀' = SSet.HomotopyCategory.homMk f by
    exact and_congr_right fun _ ↦ isTruncatedMorphism_iff_of_homMk_eq hEq
  have hExt := hLimQ'.hom_ext (w := SSet.yonedaEquiv (U.degree 1))
    (χ := SSet.HomotopyCategory.homMk f₀' ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm))
    (χ' := SSet.HomotopyCategory.homMk f ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm))
  suffices hLegs : ∀ b : Bool,
      SSet.HomotopyCategory.homMk f₀' ≫
        SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) =
      SSet.HomotopyCategory.homMk f ≫
        SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) by
    have h' : SSet.HomotopyCategory.homMk f₀' ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm) =
        SSet.HomotopyCategory.homMk f ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm) := by
      apply hExt
      rintro ⟨b⟩
      have hleg : (limitConeLeg Q' (discreteVertex (ULift.up b))).edge =
          (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)).edge := by
        rw [limitConeLeg_edge, limitConeLeg_edge]
        dsimp only [Q']
        congr 1
        rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
          CategoryTheory.prod_comp, Category.id_comp]
        congr 2
      have hcomp : eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm) ≫
          SSet.HomotopyCategory.homMk (limitConeLeg Q' (discreteVertex (ULift.up b))) =
          SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) ≫
            eqToHom (congrArg SSet.HomotopyCategory.mk (by
              have := congrArg (fun e ↦ C.δ (0 : Fin 2) e) hleg
              simpa only [(limitConeLeg Q' _).tgt_eq, (limitConeLeg Q _).tgt_eq] using this.symm)) := by
        have heq_edges : ∀ {x₁ x₂ y₁ y₂ : C _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂), e₁.edge = e₂.edge →
            eqToHom (congrArg SSet.HomotopyCategory.mk hx.symm) ≫ SSet.HomotopyCategory.homMk e₁ =
              SSet.HomotopyCategory.homMk e₂ ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hy.symm) := by
          rintro x₁ _ y₁ _ rfl rfl e₁ e₂ he
          simp [SSet.Edge.ext he]
        exact heq_edges hApexQ'
          (by
            have := congrArg (fun e ↦ C.δ (0 : Fin 2) e) hleg
            simpa only [(limitConeLeg Q' _).tgt_eq, (limitConeLeg Q _).tgt_eq] using this)
          (limitConeLeg Q' (discreteVertex (ULift.up b)))
          (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) hleg
      calc
        (SSet.HomotopyCategory.homMk f₀' ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm)) ≫
            SSet.HomotopyCategory.homMk (limitConeLeg Q' (discreteVertex (ULift.up b))) =
            SSet.HomotopyCategory.homMk f₀' ≫
              (eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm) ≫
                SSet.HomotopyCategory.homMk (limitConeLeg Q' (discreteVertex (ULift.up b)))) :=
          Category.assoc _ _ _
        _ = SSet.HomotopyCategory.homMk f₀' ≫
              (SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) ≫ _) := by
          rw [hcomp]
        _ = (SSet.HomotopyCategory.homMk f₀' ≫
              SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌))) ≫ _ :=
          (Category.assoc _ _ _).symm
        _ = (SSet.HomotopyCategory.homMk f ≫
              SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌))) ≫ _ := by
          rw [hLegs b]
        _ = SSet.HomotopyCategory.homMk f ≫
              (SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) ≫ _) :=
          Category.assoc _ _ _
        _ = SSet.HomotopyCategory.homMk f ≫
              (eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm) ≫
                SSet.HomotopyCategory.homMk (limitConeLeg Q' (discreteVertex (ULift.up b)))) := by
          rw [← hcomp]
        _ = (SSet.HomotopyCategory.homMk f ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm)) ≫
            SSet.HomotopyCategory.homMk (limitConeLeg Q' (discreteVertex (ULift.up b))) :=
          (Category.assoc _ _ _).symm
    exact (cancel_mono (eqToHom (congrArg SSet.HomotopyCategory.mk hApexQ'.symm))).1 h'
  intro b
  have hCone : ∃ σ : (Δ[2] : SSet.{u}) ⟶ C,
      stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f₀'.edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ =
        SSet.yonedaEquiv.symm (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)).edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ =
        SSet.yonedaEquiv.symm
          (limitConeLeg (groupoidPairCone U) (ULift.up b : endpointPair.{u} _⦋0⦌)).edge := by
    let Φ := (simplicialOvercategoryHomEquiv
      (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C) Δ[1]
      (SSet.yonedaEquiv.symm fCone.edge)).val
    refine ⟨(simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[1] : SSet.{u}) ×ₘ SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌)) ≫ Φ, ?_, ?_, ?_⟩
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        exact congrArg stdSimplex.map (by decide)
      rw [← Category.assoc, h2, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      change SSet.yonedaEquiv (simplicialJoinInl Δ[1] endpointPair ≫ Φ) = f₀.edge
      rw [← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rfl
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, limitConeLeg_edge]
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          (simplicialJoinStdIso.{u} 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hn
        exact (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
          (congrArg stdSimplex.map (by decide))).trans hn.symm
      rw [← Category.assoc, h0, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, CategoryTheory.prod_comp, Category.comp_id, Category.id_comp]
      have hfac : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 endpointPair.{u}) ≫ Φ = Q := by
        have ht := simplicialOvercategoryHomEquiv_naturality
          (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)
          (stdSimplex.δ (0 : Fin 2)) (SSet.yonedaEquiv.symm fCone.edge)
        have htgt' : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm fCone.edge =
            SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact fCone.tgt_eq
        rw [htgt'] at ht
        have hqval : (simplicialOvercategoryHomEquiv _ Δ[0]
            (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv _).symm ⟨Q, hQ⟩))).val = Q := by
          rw [← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
        exact ht.symm.trans hqval
      have hsplit : simplicialJoinBifunctor.map
          (stdSimplex.δ (0 : Fin 2) ×ₘ (SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u})) =
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u})) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 endpointPair.{u}) := by
        rw [← Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
      rw [hsplit, Category.assoc, hfac]
    · apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, limitConeLeg_edge]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 1 0).inv =
          (simplicialJoinStdIso.{u} 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hn := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hn
        exact (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
          (congrArg stdSimplex.map (by decide))).trans hn.symm
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _),
        ← Functor.map_comp, CategoryTheory.prod_comp, Category.comp_id, Category.id_comp]
      have hfac : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 endpointPair.{u}) ≫ Φ =
          groupoidPairCone U := by
        have hs := simplicialOvercategoryHomEquiv_naturality
          (SSet.const (SSet.yonedaEquiv (U.degree 0)) : endpointPair.{u} ⟶ C)
          (stdSimplex.δ (1 : Fin 2)) (SSet.yonedaEquiv.symm fCone.edge)
        have hsrc' : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm fCone.edge =
            SSet.yonedaEquiv.symm (groupoidPairVertex U) := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact fCone.src_eq
        rw [hsrc'] at hs
        have hpval : (simplicialOvercategoryHomEquiv _ Δ[0]
            (SSet.yonedaEquiv.symm (groupoidPairVertex U))).val = groupoidPairCone U := by
          rw [← simplicialOvercategoryVertexEquiv_apply_val, groupoidPairVertex, Equiv.apply_symm_apply]
        exact hs.symm.trans hpval
      have hsplit : simplicialJoinBifunctor.map
          (stdSimplex.δ (1 : Fin 2) ×ₘ (SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u})) =
          simplicialJoinBifunctor.map
            (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.const (ULift.up b : endpointPair.{u} _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u})) ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 endpointPair.{u}) := by
        rw [← Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp, Category.comp_id]
      rw [hsplit, Category.assoc, hfac]
  obtain ⟨σ, hσ2, hσ0, hσ1⟩ := hCone
  have hApexPair : limitConeApex (groupoidPairCone U) = SSet.yonedaEquiv (U.degree 1) := by
    change SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
      groupoidPairCone U) = _
    rw [groupoidPairCone_inl]
  have hBasePair :
      (simplicialJoinInr Δ[0] endpointPair.{u} ≫ groupoidPairCone U).app (op ⦋0⦌)
        (ULift.up b : endpointPair.{u} _⦋0⦌) =
      (simplicialJoinInr Δ[0] endpointPair.{u} ≫ Q).app (op ⦋0⦌)
        (ULift.up b : endpointPair.{u} _⦋0⦌) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hQ (op ⦋0⦌))
      (ULift.up b : endpointPair.{u} _⦋0⦌)
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (groupoidPairCone_inr U) (op ⦋0⦌))
      (ULift.up b : endpointPair.{u} _⦋0⦌)
    exact h2.trans h1.symm
  let legCast : SSet.Edge (SSet.yonedaEquiv (U.degree 1))
      ((simplicialJoinInr Δ[0] endpointPair.{u} ≫ Q).app (op ⦋0⦌)
        (ULift.up b : endpointPair.{u} _⦋0⦌)) :=
    SSet.Edge.mk (limitConeLeg (groupoidPairCone U) (ULift.up b : endpointPair.{u} _⦋0⦌)).edge
      ((limitConeLeg (groupoidPairCone U) (ULift.up b : endpointPair.{u} _⦋0⦌)).src_eq.trans hApexPair)
      ((limitConeLeg (groupoidPairCone U) (ULift.up b : endpointPair.{u} _⦋0⦌)).tgt_eq.trans hBasePair)
  have hComp : SSet.Edge.CompStruct f₀'
      (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) legCast := by
    refine ⟨SSet.yonedaEquiv σ, ?_, ?_, ?_⟩
    · change C.δ (2 : Fin 3) (SSet.yonedaEquiv σ) = f₀'.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ2, Equiv.apply_symm_apply]
    · change C.δ (0 : Fin 3) (SSet.yonedaEquiv σ) =
        (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)).edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ0, Equiv.apply_symm_apply]
    · change C.δ (1 : Fin 3) (SSet.yonedaEquiv σ) = legCast.edge
      rw [← stdSimplex.yonedaEquiv_δ_comp, hσ1, Equiv.apply_symm_apply]
      rfl
  have hf0_eq : SSet.HomotopyCategory.homMk f₀' ≫
      SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌)) =
      SSet.HomotopyCategory.homMk legCast := SSet.HomotopyCategory.homMk_comp_homMk hComp
  have hfb := hf b
  have hcast : ∀ {a₁ a₂ b₁ b₂ : C _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂), e₁.edge = e₂.edge →
      SSet.HomotopyCategory.homMk e₂ ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hb.symm) =
        eqToHom (congrArg SSet.HomotopyCategory.mk ha.symm) ≫ SSet.HomotopyCategory.homMk e₁ := by
    rintro a₁ _ b₁ _ rfl rfl e₁ e₂ he
    simp [SSet.Edge.ext he]
  have hgoal := hcast hApexPair hBasePair
    (limitConeLeg (groupoidPairCone U) (ULift.up b : endpointPair.{u} _⦋0⦌)) legCast rfl
  rw [← hfb] at hgoal
  have hcomb : (SSet.HomotopyCategory.homMk f₀' ≫
      SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌))) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hBasePair.symm) =
      (SSet.HomotopyCategory.homMk f ≫
      SSet.HomotopyCategory.homMk (limitConeLeg Q (ULift.up b : endpointPair.{u} _⦋0⦌))) ≫
      eqToHom (congrArg SSet.HomotopyCategory.mk hBasePair.symm) := by
    rw [hf0_eq, Category.assoc]
    exact hgoal
  exact (cancel_mono (eqToHom (congrArg SSet.HomotopyCategory.mk hBasePair.symm))).1 hcomb

/-! ### Section 3: Representable matching map and connection to HTT Proposition 6.4.3.4 -/

set_option backward.isDefEq.respectTransparency false in
/-- The representable degree-1 matching map `Map_C(x, U₁) → Map_C(x, U₀) × Map_C(x, U₀)` for an
arbitrary simplicial object `U : SimplicialObjectIn C`, modelled on strict sections of the
representable left fibration at `x` (cf. `effectiveGroupoidMatchingMap`). -/
def groupoidMatchingMap {C : SSet.{u}} (U : SimplicialObjectIn C) (x : C _⦋0⦌) :
    let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    let c := groupoidPairCone U
    let v₀ := (SSet.const (ULift.up false) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
      simplicialLeftConeDiagram.app endpointPair
    let v₁ := (SSet.const (ULift.up true) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
      simplicialLeftConeDiagram.app endpointPair
    sectionSpace p c ⟶ pullback p (v₀ ≫ c) ⊗ pullback p (v₁ ≫ c) :=
  lift (pointSectionEvaluation _ _ _) (pointSectionEvaluation _ _ _)

private theorem fibration_op {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] :
    Fibration (SSet.opFunctor.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  rw [← Fin.rev_rev i]
  exact (hasLiftingProperty_opHorn_iff p (n + 1) i.rev).2
    ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i.rev))

private theorem isTruncatedKanMap_op_iff {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (k : ℤ) (f : X ⟶ Y) :
    IsTruncatedKanMap k (SSet.opFunctor.map f) ↔ IsTruncatedKanMap k f := by
  let : SSet.opFunctor.{u}.IsEquivalence := inferInstanceAs SSet.opEquivalence.{u}.functor.IsEquivalence
  let : X.op.KanComplex := kanComplex_op
  let : Y.op.KanComplex := kanComplex_op
  obtain ⟨R⟩ := KanFibrationReplacement.nonempty f
  let : R.obj.KanComplex := R.kanComplex_obj
  let : R.obj.op.KanComplex := kanComplex_op
  let : Fibration (SSet.opFunctor.map R.p) := fibration_op R.p
  have hOpInv : HasSimplicialHomotopyInverse (SSet.opFunctor.map R.i) := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    rw [simplicialGeometricWeakEquivalences_opFunctor_map_iff]
    exact simplicialGeometricWeakEquivalences_of_homotopyInverse R.hasSimplicialHomotopyInverse
  let Rop : KanFibrationReplacement (SSet.opFunctor.map f) :=
    { obj := R.obj.op
      i := SSet.opFunctor.map R.i
      p := SSet.opFunctor.map R.p
      fac := by rw [← Functor.map_comp, R.fac]
      fibration := inferInstance
      hasSimplicialHomotopyInverse := hOpInv }
  rw [isTruncatedKanMap_iff_exists k (SSet.opFunctor.map f), isTruncatedKanMap_iff_exists k f]
  have hFiber (y : Y _⦋0⦌) :
      IsHomotopyTruncated k (pullback Rop.p (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ Y.op)) ↔
        IsHomotopyTruncated k (pullback R.p (SSet.const y : Δ[0] ⟶ Y)) := by
    have hpb : IsPullback (SSet.opFunctor.map (pullback.fst R.p (SSet.const y : Δ[0] ⟶ Y)))
        (SSet.opFunctor.map (pullback.snd R.p (SSet.const y : Δ[0] ⟶ Y)))
        Rop.p (SSet.opFunctor.map (SSet.const y : Δ[0] ⟶ Y)) :=
      (IsPullback.of_hasPullback R.p (SSet.const y : Δ[0] ⟶ Y)).map SSet.opFunctor
    have hconst : (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const y : Δ[0] ⟶ Y) =
        SSet.const (opObjEquiv.symm y) := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
    have hpb' : IsPullback (SSet.opFunctor.map (pullback.fst R.p (SSet.const y : Δ[0] ⟶ Y)))
        (SSet.opFunctor.map (pullback.snd R.p (SSet.const y : Δ[0] ⟶ Y)) ≫ (stdSimplex.opIso.{u} ⦋0⦌).hom)
        Rop.p (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ Y.op) :=
      hpb.of_iso (Iso.refl _) (Iso.refl _) (stdSimplex.opIso.{u} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by simp only [Iso.refl_hom, Category.comp_id]; exact (Iso.inv_comp_eq (stdSimplex.opIso.{u} ⦋0⦌)).1 hconst)
    let ePb : (pullback R.p (SSet.const y : Δ[0] ⟶ Y)).op ≅
        pullback Rop.p (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ Y.op) := hpb'.isoPullback
    have : (pullback R.p (SSet.const y : Δ[0] ⟶ Y)).KanComplex := kanComplex_vertexFiber R.p y
    have : (pullback R.p (SSet.const y : Δ[0] ⟶ Y)).op.KanComplex := kanComplex_op
    have : (pullback Rop.p (SSet.const (opObjEquiv.symm y) : Δ[0] ⟶ Y.op)).KanComplex :=
      kanComplex_vertexFiber Rop.p (opObjEquiv.symm y)
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_of_isIso ePb.inv) k).trans (isHomotopyTruncated_op_iff k)
  constructor
  · rintro ⟨R', hR'⟩
    refine ⟨R, fun y ↦ (hFiber y).1 ?_⟩
    exact (isTruncatedKanMap_iff_exists k (SSet.opFunctor.map f)).2 ⟨R', hR'⟩ Rop (opObjEquiv.symm y)
  · rintro ⟨R', hR'⟩
    refine ⟨Rop, fun y ↦ ?_⟩
    obtain ⟨y₀, rfl⟩ := opObjEquiv.symm.surjective y
    exact (hFiber y₀).2 ((isTruncatedKanMap_iff_exists k f).2 ⟨R', hR'⟩ R y₀)

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedKanMap_sectionSpaceRestriction_iff_op {K C : SSet.{u}} [C.Quasicategory]
    (q : simplicialLeftCone K ⟶ C) (x : C _⦋0⦌) (k : ℤ) :
    IsTruncatedKanMap k (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)) q) ↔
      IsTruncatedKanMap k (sectionSpaceRestriction (simplicialRightConeDiagram.app K.op)
        (simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ C.op))
        (oppositeLimitConeDiagram q)) := by
  let O := SSet.opFunctor.{u}
  let p := simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)
  let p' := simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm x) : Δ[0] ⟶ C.op)
  let i := simplicialLeftConeDiagram.app K
  let j := simplicialRightConeDiagram.app K.op
  let q' := oppositeLimitConeDiagram q
  let : C.op.Quasicategory := quasicategory_op
  have hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hp' := (isRightFibration_iff_rightFibrations p').1 (isRightFibration_simplicialOvercategoryProjection _)
  let : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_left hp q
  let : (sectionSpace p (i ≫ q)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p' q').KanComplex := kanComplex_sectionSpace_right hp' q'
  let : (sectionSpace p' (j ≫ q')).KanComplex := kanComplex_sectionSpace_right hp' _
  let : (sectionSpace p q).op.KanComplex := kanComplex_op
  let : (sectionSpace p (i ≫ q)).op.KanComplex := kanComplex_op
  rw [← isTruncatedKanMap_op_iff k (sectionSpaceRestriction i p q)]
  let eOp := oppositePointOvercategoryIso x
  have heOp : eOp.hom ≫ p' = O.map p := oppositePointOvercategoryIso_projection x
  have hBaseEq : O.map (i ≫ q) = j ≫ q' := by
    rw [Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram K, Category.assoc]
    rfl
  let e1 : (sectionSpace p q).op ≅ sectionSpace p' q' :=
    sectionSpaceOpIso p q ≪≫
      sectionSpacePostcomposeIso eOp heOp (O.map q) ≪≫
      sectionSpaceDiagramIso p' (O.map q) (simplicialLeftConeOpIso K).symm
  let e2 : (sectionSpace p (i ≫ q)).op ≅ sectionSpace p' (j ≫ q') :=
    sectionSpaceOpIso p (i ≫ q) ≪≫
      sectionSpacePostcomposeIso eOp heOp (O.map (i ≫ q)) ≪≫
      eqToIso (congrArg (sectionSpace p') hBaseEq)
  have hSq : O.map (sectionSpaceRestriction i p q) ≫ e2.hom =
      e1.hom ≫ sectionSpaceRestriction j p' q' := by
    have h1 := sectionSpaceOpIso_restriction p q i
    have h2 : sectionSpaceRestrictTo (O.map p) (O.map i) (O.map_comp i q).symm ≫
        (sectionSpacePostcomposeIso eOp heOp (O.map (i ≫ q))).hom =
        (sectionSpacePostcomposeIso eOp heOp (O.map q)).hom ≫
          sectionSpaceRestrictTo p' (O.map i) (O.map_comp i q).symm := by
      dsimp only [sectionSpacePostcomposeIso]
      rw [sectionSpaceRestrictTo_eq, sectionSpaceRestrictTo_eq]
      have hpost := sectionSpaceRestriction_postcompose
        (Over.homMk eOp.hom heOp : Over.mk (O.map p) ⟶ Over.mk p') (O.map q) (O.map i)
      have heq (a b : K.op ⟶ C.op) (hab : a = b) :
          eqToHom (congrArg (sectionSpace (O.map p)) hab) ≫
            sectionSpacePostcompose (O.map p) p' eOp.hom heOp b =
          sectionSpacePostcompose (O.map p) p' eOp.hom heOp a ≫
            eqToHom (congrArg (sectionSpace p') hab) := by
        subst hab; simp
      change sectionSpaceRestriction (O.map i) (O.map p) (O.map q) ≫
          eqToHom (congrArg (sectionSpace (O.map p)) (O.map_comp i q).symm) ≫
          sectionSpacePostcompose (O.map p) p' eOp.hom heOp (O.map (i ≫ q)) = _
      rw [heq _ _ (O.map_comp i q).symm, ← Category.assoc]
      exact (congrArg (· ≫ eqToHom _) hpost).trans (Category.assoc _ _ _)
    have h3 : sectionSpaceRestrictTo p' (O.map i) (O.map_comp i q).symm ≫
        eqToHom (congrArg (sectionSpace p') hBaseEq) =
        (sectionSpaceDiagramIso p' (O.map q) (simplicialLeftConeOpIso K).symm).hom ≫
          sectionSpaceRestriction j p' q' := by
      dsimp only [sectionSpaceDiagramIso]
      have hcomp := sectionSpaceRestrictTo_comp p' (simplicialLeftConeOpIso K).inv j
        (rfl : (simplicialLeftConeOpIso K).inv ≫ O.map q = q')
        (rfl : j ≫ q' = j ≫ q')
      have hOi : O.map i ≫ O.map q = j ≫ q' := by
        rw [← simplicialLeftConeOpIso_inv_diagram K, Category.assoc]
        rfl
      rw [sectionSpaceRestrictTo_eq, Category.assoc, eqToHom_trans,
        ← sectionSpaceRestrictTo_eq p' (O.map i) hOi]
      exact (sectionSpaceRestrictTo_congr p' (simplicialLeftConeOpIso_inv_diagram K).symm _ _).trans
        hcomp.symm
    dsimp only [e1, e2, Iso.trans_hom, eqToIso.hom]
    calc
      O.map (sectionSpaceRestriction i p q) ≫ (sectionSpaceOpIso p (i ≫ q)).hom ≫
          (sectionSpacePostcomposeIso eOp heOp (O.map (i ≫ q))).hom ≫
          eqToHom (congrArg (sectionSpace p') hBaseEq) =
          (O.map (sectionSpaceRestriction i p q) ≫ (sectionSpaceOpIso p (i ≫ q)).hom) ≫
            (sectionSpacePostcomposeIso eOp heOp (O.map (i ≫ q))).hom ≫
            eqToHom (congrArg (sectionSpace p') hBaseEq) := by simp only [Category.assoc]
      _ = ((sectionSpaceOpIso p q).hom ≫ sectionSpaceRestrictTo (O.map p) (O.map i) (O.map_comp i q).symm) ≫
            (sectionSpacePostcomposeIso eOp heOp (O.map (i ≫ q))).hom ≫
            eqToHom (congrArg (sectionSpace p') hBaseEq) := by rw [h1]
      _ = (sectionSpaceOpIso p q).hom ≫
            (sectionSpaceRestrictTo (O.map p) (O.map i) (O.map_comp i q).symm ≫
              (sectionSpacePostcomposeIso eOp heOp (O.map (i ≫ q))).hom) ≫
            eqToHom (congrArg (sectionSpace p') hBaseEq) := by simp only [Category.assoc]
      _ = (sectionSpaceOpIso p q).hom ≫
            ((sectionSpacePostcomposeIso eOp heOp (O.map q)).hom ≫
              sectionSpaceRestrictTo p' (O.map i) (O.map_comp i q).symm) ≫
            eqToHom (congrArg (sectionSpace p') hBaseEq) := by rw [h2]
      _ = (sectionSpaceOpIso p q).hom ≫
            (sectionSpacePostcomposeIso eOp heOp (O.map q)).hom ≫
            (sectionSpaceRestrictTo p' (O.map i) (O.map_comp i q).symm ≫
              eqToHom (congrArg (sectionSpace p') hBaseEq)) := by simp only [Category.assoc]
      _ = (sectionSpaceOpIso p q).hom ≫
            (sectionSpacePostcomposeIso eOp heOp (O.map q)).hom ≫
            (sectionSpaceDiagramIso p' (O.map q) (simplicialLeftConeOpIso K).symm).hom ≫
            sectionSpaceRestriction j p' q' := by rw [h3]
      _ = _ := by simp only [Category.assoc]
  exact isTruncatedKanMap_iff_of_homotopySquare
    (hasSimplicialHomotopyInverse_of_isIso e1.hom)
    (hasSimplicialHomotopyInverse_of_isIso e2.hom)
    ⟨hSq ▸ homotopyRefl _⟩ k

set_option backward.isDefEq.respectTransparency false in
private theorem isTruncatedKanMap_coneFiberRestriction_iff_sectionSpaceRestriction
    {K C : SSet.{u}} [C.Quasicategory] (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C)
    (y : C _⦋0⦌) (k : ℤ) :
    IsTruncatedKanMap k (simplicialUndercategoryFiberRestrict q (simplicialJoinInl K Δ[0]) (SSet.const y)) ↔
      IsTruncatedKanMap k (sectionSpaceRestriction (simplicialJoinInl K Δ[0])
        (simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)) q) := by
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let p := (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  let : (simplicialUndercategoryFiber q p).KanComplex := kanComplex_simplicialUndercategoryFiber q p
  let : (simplicialUndercategoryFiber (i ≫ q) p).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (i ≫ q) p
  have hpFat := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection p)
  have hpThin := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection p)
  let : (fatPointSections q y).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpFat q
  let : (fatPointSections (i ≫ q) y).KanComplex := sectionSpace_kanComplex_of_rightFibration _ hpFat (i ≫ q)
  let : (sectionSpace (simplicialOvercategoryProjection p) q).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hpThin q
  let : (sectionSpace (simplicialOvercategoryProjection p) (i ≫ q)).KanComplex :=
    sectionSpace_kanComplex_of_rightFibration _ hpThin (i ≫ q)
  have h1 : IsTruncatedKanMap k (simplicialUndercategoryFiberRestrict q i p) ↔
      IsTruncatedKanMap k (sectionSpaceRestriction i (fatOvercategoryProjection p) q) :=
    isTruncatedKanMap_iff_of_homotopySquare
      (coneFiberToFatPointSections_inverse q y)
      (coneFiberToFatPointSections_inverse (i ≫ q) y)
      ⟨(coneFiberToFatPointSections_restriction q y i) ▸ homotopyRefl _⟩ k
  have hsec := pointOvercategoryComparison_sectionEquivalence y
  let f : Over.mk (simplicialOvercategoryProjection p) ⟶ Over.mk (fatOvercategoryProjection p) :=
    Over.homMk (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p)
  have hsq2 : sectionSpaceRestriction i (simplicialOvercategoryProjection p) q ≫
      sectionSpacePostcompose (simplicialOvercategoryProjection p) (fatOvercategoryProjection p)
        (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) (i ≫ q) =
      sectionSpacePostcompose (simplicialOvercategoryProjection p) (fatOvercategoryProjection p)
        (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) q ≫
      sectionSpaceRestriction i (fatOvercategoryProjection p) q :=
    sectionSpaceRestriction_postcompose f q i
  have h2 : IsTruncatedKanMap k (sectionSpaceRestriction i (simplicialOvercategoryProjection p) q) ↔
      IsTruncatedKanMap k (sectionSpaceRestriction i (fatOvercategoryProjection p) q) :=
    isTruncatedKanMap_iff_of_homotopySquare
      (a := sectionSpacePostcompose _ _ (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) q)
      (b := sectionSpacePostcompose _ _ (fatOvercategoryComparison p) (fatOvercategoryComparison_projection p) (i ≫ q))
      (hsec (Over.mk q)).2.2
      (hsec (Over.mk (i ≫ q))).2.2
      ⟨hsq2 ▸ homotopyRefl _⟩ k
  exact h1.trans h2.symm

set_option backward.isDefEq.respectTransparency false in
/-- A left cone vertex `v` in `C_{/p₀}` is `k`-truncated if and only if for every object `x ∈ C`,
the representable section restriction `sectionSpace (C_{x/} → C) q → sectionSpace (C_{x/} → C) p₀`
is a `k`-truncated map of Kan complexes. -/
private theorem isTruncatedObject_coneVertex_iff_forall_sectionSpaceRestriction
    {K C : SSet.{u}} [C.Quasicategory] (q : simplicialLeftCone K ⟶ C) (k : ℤ) :
    IsTruncatedObject k ((simplicialOvercategoryVertexEquiv (simplicialLeftConeDiagram.app K ≫ q)).symm
        ⟨q, rfl⟩) ↔
      ∀ x : C _⦋0⦌, IsTruncatedKanMap k (sectionSpaceRestriction (simplicialLeftConeDiagram.app K)
        (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)) q) := by
  let : C.op.Quasicategory := quasicategory_op
  let i := simplicialLeftConeDiagram.app K
  let p₀ := i ≫ q
  let v := (simplicialOvercategoryVertexEquiv p₀).symm ⟨q, rfl⟩
  let q' := oppositeLimitConeDiagram q
  let j := simplicialRightConeDiagram.app K.op
  let p₀' := j ≫ q'
  have hRHS : (∀ x : C _⦋0⦌, IsTruncatedKanMap k (sectionSpaceRestriction i
        (simplicialUndercategoryProjection (SSet.const x : Δ[0] ⟶ C)) q)) ↔
      (∀ y : C.op _⦋0⦌, IsTruncatedKanMap k
        (simplicialUndercategoryFiberRestrict q' j (SSet.const y))) := by
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective y
      exact (isTruncatedKanMap_coneFiberRestriction_iff_sectionSpaceRestriction q' (opObjEquiv.symm x) k).2
        ((isTruncatedKanMap_sectionSpaceRestriction_iff_op q x k).1 (h x))
    · intro h x
      exact (isTruncatedKanMap_sectionSpaceRestriction_iff_op q x k).2
        ((isTruncatedKanMap_coneFiberRestriction_iff_sectionSpaceRestriction q' (opObjEquiv.symm x) k).1
          (h (opObjEquiv.symm x)))
  rw [hRHS]
  let r := simplicialUndercategoryChange (r := p₀') q' j (𝟙 C.op) (by rw [Category.comp_id])
  have hStep2 : (∀ y : C.op _⦋0⦌, IsTruncatedKanMap k
        (simplicialUndercategoryFiberRestrict q' j (SSet.const y))) ↔
      (∀ w' : (simplicialUndercategory p₀') _⦋0⦌,
        IsHomotopyTruncated k (pullback r (SSet.const w' : Δ[0] ⟶ simplicialUndercategory p₀'))) := by
    have : Mono j := LeanFormalizations.Quasicategories.mono_inl _ _
    have hFib (y : C.op _⦋0⦌) :
        IsTruncatedKanMap k (simplicialUndercategoryFiberRestrict q' j (SSet.const y)) ↔
          ∀ u : (simplicialUndercategoryFiber p₀' (SSet.const y)) _⦋0⦌,
            IsHomotopyTruncated k (pullback (simplicialUndercategoryFiberRestrict q' j (SSet.const y))
              (SSet.const u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p₀' (SSet.const y))) := by
      let : (simplicialUndercategoryFiber q' (SSet.const y)).KanComplex :=
        kanComplex_simplicialUndercategoryFiber q' (SSet.const y)
      let : (simplicialUndercategoryFiber p₀' (SSet.const y)).KanComplex :=
        kanComplex_simplicialUndercategoryFiber p₀' (SSet.const y)
      let : Fibration (simplicialUndercategoryFiberRestrict q' j (SSet.const y)) :=
        fibration_simplicialUndercategoryFiberRestrict q' j (SSet.const y)
      exact isTruncatedKanMap_iff_of_fibration k _
    have hPaste (y : C.op _⦋0⦌) (u : (simplicialUndercategoryFiber p₀' (SSet.const y)) _⦋0⦌) :
        Nonempty (pullback (simplicialUndercategoryFiberRestrict q' j (SSet.const y))
            (SSet.const u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p₀' (SSet.const y)) ≅
          pullback r (SSet.const ((pullback.fst (simplicialUndercategoryProjection p₀')
            (SSet.const y : Δ[0] ⟶ C.op)).app (op ⦋0⦌) u) :
              (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀')) := by
      let w' := (pullback.fst (simplicialUndercategoryProjection p₀')
        (SSet.const y : Δ[0] ⟶ C.op)).app (op ⦋0⦌) u
      have hconst : (SSet.const u : Δ[0] ⟶ simplicialUndercategoryFiber p₀' (SSet.const y)) ≫
          pullback.fst (simplicialUndercategoryProjection p₀') (SSet.const y) = SSet.const w' :=
        SSet.const_comp u _
      have hpb1 := (isPullback_simplicialUndercategoryFiberRestrict q' j (SSet.const y)).flip
      have hpb2 := IsPullback.of_hasPullback (simplicialUndercategoryFiberRestrict q' j (SSet.const y))
        (SSet.const u : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p₀' (SSet.const y))
      have htot := hpb2.paste_horiz hpb1
      rw [hconst] at htot
      exact ⟨htot.isoPullback⟩
    constructor
    · intro h w'
      let y := (simplicialUndercategoryProjection p₀').app (op ⦋0⦌) w'
      have hw' : (SSet.const w' : Δ[0] ⟶ simplicialUndercategory p₀') ≫
          simplicialUndercategoryProjection p₀' = 𝟙 Δ[0] ≫ SSet.const y := by
        rw [Category.id_comp, SSet.const_comp]
      let uMap : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategoryFiber p₀' (SSet.const y) :=
        pullback.lift (SSet.const w') (𝟙 Δ[0]) hw'
      let u := SSet.yonedaEquiv uMap
      have hu : (pullback.fst (simplicialUndercategoryProjection p₀')
          (SSet.const y : Δ[0] ⟶ C.op)).app (op ⦋0⦌) u = w' := by
        change (pullback.fst (simplicialUndercategoryProjection p₀')
          (SSet.const y : Δ[0] ⟶ C.op)).app (op ⦋0⦌) (SSet.yonedaEquiv uMap) = w'
        rw [← SSet.yonedaEquiv_comp]
        change SSet.yonedaEquiv (pullback.lift (SSet.const w') (𝟙 Δ[0]) hw' ≫
          pullback.fst (simplicialUndercategoryProjection p₀') (SSet.const y : Δ[0] ⟶ C.op)) = w'
        rw [pullback.lift_fst, SSet.yonedaEquiv_const]
      obtain ⟨iso⟩ := hPaste y u
      rw [hu] at iso
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso iso.hom) k).1 ((hFib y).1 (h y) u)
    · intro h y
      rw [hFib y]
      intro u
      obtain ⟨iso⟩ := hPaste y u
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso iso.hom) k).2 (h _)
  rw [hStep2]
  let : (simplicialUndercategory p₀').Quasicategory := quasicategory_simplicialUndercategory p₀'
  have hStep3 (w' : (simplicialUndercategory p₀') _⦋0⦌) :
      IsHomotopyTruncated k (pullback r (SSet.const w' : Δ[0] ⟶ simplicialUndercategory p₀')) ↔
        IsHomotopyTruncated k (HigherToposTheory.rightMappingSpace (opObjEquiv.symm w')
          (opObjEquiv.symm (colimitConeVertex q'))) := by
    let eExt := colimitConeExtensionsIso q'
    have hExt : eExt.hom ≫ r =
        simplicialUndercategoryProjection (SSet.const (colimitConeVertex q') : Δ[0] ⟶ _) :=
      colimitConeExtensionsIso_restriction q'
    let cw' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀' := SSet.const w'
    have hpb : IsPullback (pullback.fst (simplicialUndercategoryProjection
          (SSet.const (colimitConeVertex q') : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀')) cw' ≫ eExt.hom)
        (pullback.snd (simplicialUndercategoryProjection
          (SSet.const (colimitConeVertex q') : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀')) cw')
        r cw' := by
      refine (IsPullback.of_hasPullback (simplicialUndercategoryProjection
          (SSet.const (colimitConeVertex q') : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀')) cw').of_iso
        (Iso.refl _) eExt (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simpa using hExt.symm) (by simp)
    let iso1 : pullback (simplicialUndercategoryProjection
        (SSet.const (colimitConeVertex q') : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory p₀')) cw' ≅
        pullback r cw' := hpb.isoPullback
    let iso2 := simplicialUndercategoryPointFiberIsoLeftMappingSpace (colimitConeVertex q') w'
    let iso3 := leftMappingSpaceOpIso (colimitConeVertex q') w'
    let iso4 := (rightMappingSpaceIso (opObjEquiv.symm w') (opObjEquiv.symm (colimitConeVertex q'))).symm
    let : (simplicialUndercategory (colimitConeDiagram q')).Quasicategory :=
      quasicategory_simplicialUndercategory _
    let : (leftMappingSpace (colimitConeVertex q') w').KanComplex :=
      leftMappingSpace_kanComplex (colimitConeVertex q') w'
    have hA : IsHomotopyTruncated k (pullback r (SSet.const w')) ↔
        IsHomotopyTruncated k (leftMappingSpace (colimitConeVertex q') w') :=
      isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (iso1.inv ≫ iso2.hom)) k
    have hB : IsHomotopyTruncated k (leftMappingSpace (colimitConeVertex q') w') ↔
        IsHomotopyTruncated k (leftMappingSpace (colimitConeVertex q') w').op :=
      (isHomotopyTruncated_op_iff k).symm
    have hC : IsHomotopyTruncated k (leftMappingSpace (colimitConeVertex q') w').op ↔
        IsHomotopyTruncated k (HigherToposTheory.rightMappingSpace (opObjEquiv.symm w')
          (opObjEquiv.symm (colimitConeVertex q'))) :=
      isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (iso3.hom ≫ iso4.hom)) k
    exact hA.trans (hB.trans hC)
  let : (simplicialOvercategory p₀).Quasicategory := quasicategory_simplicialOvercategory p₀
  let : (simplicialUndercategory p₀').op.Quasicategory := quasicategory_op
  have hp₀' : SSet.opFunctor.map p₀ = p₀' := by
    dsimp only [p₀', q', j, p₀, i, oppositeLimitConeDiagram]
    rw [Functor.map_comp, ← simplicialLeftConeOpIso_inv_diagram K, Category.assoc]
  -- Use `simplicialOvercategoryOpIso p₀ : (simplicialOvercategory p₀).op ≅ simplicialUndercategory (O.map p₀)`
  -- exactly as in `OppositeLimitDiagrams.lean`!
  let eOpSlice : (simplicialOvercategory p₀).op ≅ simplicialUndercategory p₀' :=
    simplicialOvercategoryOpIso p₀ ≪≫ eqToIso (congrArg simplicialUndercategory hp₀')
  let eSlice : simplicialOvercategory p₀ ≅ (simplicialUndercategory p₀').op :=
    (SSet.opFunctorCompOpFunctorIso.app (simplicialOvercategory p₀)).symm ≪≫
      SSet.opFunctor.mapIso eOpSlice
  have hvOp : eOpSlice.hom.app (op ⦋0⦌) (opObjEquiv.symm v) = colimitConeVertex q' := by
    let g := (simplicialOvercategoryHomEquiv p₀ Δ[0]).symm ⟨q, rfl⟩
    have hv_eq : v = SSet.yonedaEquiv g := by
      dsimp only [v, g]
      rw [simplicialOvercategoryVertexEquiv_symm_apply]
    let y₀ := (simplicialOvercategoryOpIso p₀).hom.app (op ⦋0⦌) (opObjEquiv.symm v)
    have hy₀ : SSet.yonedaEquiv.symm y₀ =
        (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map g ≫ (simplicialOvercategoryOpIso p₀).hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_map_op, ← hv_eq]
    have hq₀ : (simplicialUndercategoryVertexEquiv (SSet.opFunctor.map p₀) y₀).val = q' := by
      rw [simplicialUndercategoryVertexEquiv_apply_val, hy₀]
      rw [simplicialUndercategoryHomEquiv_naturality, simplicialOvercategoryOpIso_homEquiv]
      dsimp only [g, q', oppositeLimitConeDiagram, simplicialLeftConeOpIso]
      rw [Equiv.apply_symm_apply]
      simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
      rfl
    dsimp only [eOpSlice, Iso.trans_hom, eqToIso.hom]
    change (eqToHom (congrArg simplicialUndercategory hp₀')).app (op ⦋0⦌) y₀ = colimitConeVertex q'
    have hTransport : ∀ {a b : K.op ⟶ C.op} (hab : a = b) (u : (simplicialUndercategory a) _⦋0⦌)
        (hq' : (simplicialUndercategoryVertexEquiv a u).val = q'),
        (eqToHom (congrArg simplicialUndercategory hab)).app (op ⦋0⦌) u =
          (simplicialUndercategoryVertexEquiv b).symm ⟨q', by
            subst hab; rw [← hq']; exact (simplicialUndercategoryVertexEquiv a u).property⟩ := by
      rintro a _ rfl u hq'
      apply (simplicialUndercategoryVertexEquiv a).injective
      apply Subtype.ext
      simp [hq']
    exact (hTransport hp₀' y₀ hq₀).trans (by
      apply (simplicialUndercategoryVertexEquiv p₀').injective
      apply Subtype.ext
      have hL : (simplicialUndercategoryVertexEquiv p₀'
          ((simplicialUndercategoryVertexEquiv p₀').symm ⟨q', by
            rw [← hp₀', ← hq₀]; exact (simplicialUndercategoryVertexEquiv _ y₀).property⟩)).val = q' :=
        congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p₀').apply_symm_apply _)
      have hR : (simplicialUndercategoryVertexEquiv p₀' (colimitConeVertex q')).val = q' := by
        unfold colimitConeVertex
        exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p₀').apply_symm_apply _)
      exact hL.trans hR.symm)
  have hvMap : eSlice.hom.app (op ⦋0⦌) v = opObjEquiv.symm (colimitConeVertex q') := by
    dsimp only [eSlice, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change opObjEquiv.symm (eOpSlice.hom.app (op ⦋0⦌) (opObjEquiv.symm v)) = _
    rw [hvOp]
    rfl
  have hFinal : IsTruncatedObject k v ↔
      IsTruncatedObject k (opObjEquiv.symm (colimitConeVertex q')) := by
    rw [← hvMap]
    exact (isTruncatedObject_iff_of_categoricalEquivalence (k := k)
      (SSet.categoricalEquivalences.of_isIso eSlice.hom) v).symm
  rw [hFinal]
  constructor
  · intro h w'
    exact (hStep3 w').2 (h (opObjEquiv.symm w'))
  · intro h z
    obtain ⟨w', rfl⟩ := opObjEquiv.symm.surjective z
    exact (hStep3 w').1 (h w')

set_option backward.isDefEq.respectTransparency false in
/-- **Representable criterion for `groupoidPairVertex`.** The two-face span cone vertex
`groupoidPairVertex U` is `k`-truncated in `C_{/(U₀, U₀)}` if and only if the representable
matching map `groupoidMatchingMap U x` is a `k`-truncated map of Kan complexes for every `x ∈ C`. -/
theorem isTruncatedObject_groupoidPairVertex_iff_isTruncatedKanMap
    {C : SSet.{u}} [C.Quasicategory] (k : ℤ) (U : SimplicialObjectIn C) :
    IsTruncatedObject k (groupoidPairVertex U) ↔
      ∀ x : C _⦋0⦌, IsTruncatedKanMap k (groupoidMatchingMap U x) := by
  let p₀ : endpointPair.{u} ⟶ C := SSet.const (SSet.yonedaEquiv (U.degree 0))
  have hBase : simplicialLeftConeDiagram.app endpointPair.{u} ≫ groupoidPairCone U = p₀ :=
    groupoidPairCone_inr U
  let v₀ := (simplicialOvercategoryVertexEquiv (simplicialLeftConeDiagram.app endpointPair.{u} ≫
    groupoidPairCone U)).symm ⟨groupoidPairCone U, rfl⟩
  have hV : IsTruncatedObject k (groupoidPairVertex U) ↔ IsTruncatedObject k v₀ := by
    have hTr : ∀ {a b : endpointPair.{u} ⟶ C} (hab : a = b)
        (c : simplicialLeftCone endpointPair.{u} ⟶ C)
        (hc : simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair.{u} ≫ c = a),
        IsTruncatedObject k ((simplicialOvercategoryVertexEquiv a).symm ⟨c, hc⟩) ↔
          IsTruncatedObject k ((simplicialOvercategoryVertexEquiv b).symm ⟨c, hc.trans hab⟩) := by
      rintro a _ rfl c hc
      rfl
    exact (hTr hBase (groupoidPairCone U) rfl).symm
  rw [hV, isTruncatedObject_coneVertex_iff_forall_sectionSpaceRestriction (groupoidPairCone U) k]
  refine forall_congr' fun x ↦ ?_
  let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let c := groupoidPairCone U
  let i := simplicialLeftConeDiagram.app endpointPair.{u}
  let e := endpointSectionsIso p (i ≫ c)
  have hComp : sectionSpaceRestriction i p c ≫ e.hom = groupoidMatchingMap U x := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [e, endpointSectionsIso, groupoidMatchingMap, Category.assoc,
        CartesianMonoidalCategory.lift_fst]
      exact pointSectionEvaluation_restrict p c i (SSet.const (ULift.up false))
    · simp only [e, endpointSectionsIso, groupoidMatchingMap, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      exact pointSectionEvaluation_restrict p c i (SSet.const (ULift.up true))
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace p c).KanComplex := kanComplex_sectionSpace_left hp c
  let : (sectionSpace p (i ≫ c)).KanComplex := kanComplex_sectionSpace_left hp (i ≫ c)
  let : (pullback p (endpointPoint false ≫ i ≫ c)).KanComplex :=
    kanComplex_pullback_of_leftFibrations p hp (endpointPoint false ≫ i ≫ c)
  let : (pullback p (endpointPoint true ≫ i ≫ c)).KanComplex :=
    kanComplex_pullback_of_leftFibrations p hp (endpointPoint true ≫ i ≫ c)
  let : (pullback p (endpointPoint false ≫ i ≫ c) ⊗
      pullback p (endpointPoint true ≫ i ≫ c)).KanComplex :=
    kanComplex_product _ _
  change IsTruncatedKanMap k (sectionSpaceRestriction i p c) ↔
    IsTruncatedKanMap k (groupoidMatchingMap U x)
  rw [← hComp]
  exact isTruncatedKanMap_iff_postcomp_equivalence k (sectionSpaceRestriction i p c) e.hom
    (hasSimplicialHomotopyInverse_of_isIso e.hom)

/-- **HTT Definition 6.4.3.1 (representable form).** A simplicial object `U` is an `n`-efficient
groupoid object if and only if it is a groupoid object whose representable matching map
`groupoidMatchingMap U x` is `(n - 2)`-truncated for every `x ∈ C`. -/
theorem isNEfficientGroupoid_iff_representable {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (U : SimplicialObjectIn C) :
    IsNEfficientGroupoid n U ↔
      IsGroupoidObject U ∧ ∀ x : C _⦋0⦌, IsTruncatedKanMap ((n : ℤ) - 2) (groupoidMatchingMap U x) :=
  and_congr_right fun _ ↦ isTruncatedObject_groupoidPairVertex_iff_isTruncatedKanMap _ U

/-- The inclusion of the two source vertices `endpointPair ⟶ Λ[2, 2]` of the Čech cospan horn,
oriented so `false ↦ ι₁₂(0)` (`WalkingCospan.left`, corresponding to `d₁`) and
`true ↦ ι₀₂(0)` (`WalkingCospan.right`, corresponding to `d₀`). -/
private def cospanSourcesMap : endpointPair.{u} ⟶ (Λ[2, 2] : SSet.{u}) where
  app d := ↾fun b ↦
    if b.down then
      (effectiveGroupoidCospanSource.{u} false).app d (SSet.stdSimplex.isTerminalObj₀.from endpointPair |>.app d b)
    else
      (effectiveGroupoidCospanSource.{u} true).app d (SSet.stdSimplex.isTerminalObj₀.from endpointPair |>.app d b)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    cases b
    · exact ConcreteCategory.congr_hom
        ((SSet.stdSimplex.isTerminalObj₀.from endpointPair ≫ effectiveGroupoidCospanSource.{u} true).naturality f)
        ⟨false⟩
    · exact ConcreteCategory.congr_hom
        ((SSet.stdSimplex.isTerminalObj₀.from endpointPair ≫ effectiveGroupoidCospanSource.{u} false).naturality f)
        ⟨true⟩

private theorem cospanSourcesMap_comp (b : Bool) :
    (SSet.const (ULift.up b) : (Δ[0] : SSet.{u}) ⟶ endpointPair.{u}) ≫ cospanSourcesMap.{u} =
      effectiveGroupoidCospanSource.{u} (!b) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  have hpt : (SSet.stdSimplex.isTerminalObj₀.from endpointPair.{u}).app (op ⦋n⦌) (ULift.up b) = x := by
    apply stdSimplex.ext
    intro i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  cases b
  · change (effectiveGroupoidCospanSource.{u} true).app (op ⦋n⦌)
      ((SSet.stdSimplex.isTerminalObj₀.from endpointPair.{u}).app (op ⦋n⦌) (ULift.up false)) = _
    exact congrArg ((effectiveGroupoidCospanSource true).app (op ⦋n⦌)) hpt
  · change (effectiveGroupoidCospanSource.{u} false).app (op ⦋n⦌)
      ((SSet.stdSimplex.isTerminalObj₀.from endpointPair.{u}).app (op ⦋n⦌) (ULift.up true)) = _
    exact congrArg ((effectiveGroupoidCospanSource false).app (op ⦋n⦌)) hpt

set_option backward.isDefEq.respectTransparency false in
/-- Restricting `effectiveGroupoidCospanCone V` to the two-face span cone gives `groupoidPairCone V.forget`. -/
private theorem cospanSources_comp_effectiveGroupoidCospanCone {C : SSet.{u}}
    (V : AugmentedSimplicialObjectIn C) :
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) :
      simplicialLeftCone endpointPair.{u} ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u})) ≫
      effectiveGroupoidCospanCone V = groupoidPairCone V.forget := by
  dsimp only [effectiveGroupoidCospanCone, groupoidPairCone, augmentationPullbackSquare]
  rw [AugmentedSimplicialObjectIn.forget_eq]
  suffices h : (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) :
        simplicialLeftCone endpointPair.{u} ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫
      augmentationPullbackSquareIndex.{u} =
    groupoidPairConeIndex.{u} ≫ simplicialObjectAugmentationInclusion.{u} by
    simpa only [Category.assoc] using congrArg (· ≫ V) h
  let eL : simplicialJoin (nerve PairPointCat.{u}) (nerve PairBaseCat.{u}) ≅
      simplicialLeftCone endpointPair.{u} :=
    simplicialJoinBifunctor.mapIso ((stdSimplex.isoNerve.{u} 0).symm.prod endpointPairIsoDiscreteNerve.symm)
  apply (cancel_epi eL.hom).1
  apply (cancel_epi (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom).1
  have hRHS : (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫ eL.hom ≫
      groupoidPairConeIndex.{u} ≫ simplicialObjectAugmentationInclusion.{u} =
      nerveMap (pairConeToSimplexOp.{u} ⋙ raisedInclusion.{u}) := by
    dsimp only [groupoidPairConeIndex, simplicialObjectAugmentationInclusion]
    have hCancel : eL.hom ≫ simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) = 𝟙 _ := by
      change simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).inv ×ₘ endpointPairIsoDiscreteNerve.{u}.inv) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) = _
      rw [← Functor.map_comp, CategoryTheory.prod_comp, Iso.inv_hom_id, Iso.inv_hom_id]
      exact simplicialJoinBifunctor.map_id _
    calc
      (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫ eL.hom ≫
          (simplicialJoinBifunctor.map
              ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
            nerveMap pairConeToSimplexOp.{u} ≫
            (nerveOpIso (AsSmall.{u} SimplexCategory)).hom) ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap raisedInclusion.{u} =
          (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫
            (eL.hom ≫ simplicialJoinBifunctor.map
              ((stdSimplex.isoNerve.{u} 0).hom ×ₘ endpointPairIsoDiscreteNerve.{u}.hom)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).inv ≫
            nerveMap pairConeToSimplexOp.{u} ≫
            ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫
              (nerveOpIso (AsSmall.{u} SimplexCategory)).inv) ≫
            nerveMap raisedInclusion.{u} := by simp only [Category.assoc]
      _ = nerveMap pairConeToSimplexOp.{u} ≫ nerveMap raisedInclusion.{u} := by
        rw [hCancel]
        exact (congrArg ((LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫ ·)
          (Category.id_comp _)).trans (by rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.id_comp])
      _ = nerveMap (pairConeToSimplexOp.{u} ⋙ raisedInclusion.{u}) :=
        (nerveFunctor.map_comp pairConeToSimplexOp.{u}.toCatHom raisedInclusion.{u}.toCatHom).symm
  rw [hRHS]
  let baseToCospan : PairBaseCat.{u} ⥤ SimplicialObjectRestriction.FaceCospan.{u} :=
    Discrete.functor fun b ↦
      if b.down then AsSmall.up.obj WalkingCospan.right else AsSmall.up.obj WalkingCospan.left
  have hBaseMap : endpointPairIsoDiscreteNerve.{u}.inv ≫ cospanSourcesMap.{u} ≫
      groupoidCospanIso.{u}.hom = nerveMap baseToCospan := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro c
    have hconst : c = (Functor.const _).obj (c.obj 0) :=
      CategoryTheory.Functor.ext
        (fun i : Fin (n + 1) ↦ Discrete.ext (c.map (homOfLE (Fin.zero_le i))).eq.symm)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    cases h0 : c.obj 0 with
    | mk b =>
      obtain ⟨b⟩ := b
      have hc : c = (SSet.const (discreteVertex (ULift.up b)) : Δ[0] ⟶ nerve PairBaseCat.{u}).app (op ⦋n⦌)
          ((stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) := by
        rw [hconst, h0]
        rfl
      have hpt : (SSet.const (discreteVertex (ULift.up b)) : (Δ[0] : SSet.{u}) ⟶ nerve PairBaseCat.{u}) ≫
          endpointPairIsoDiscreteNerve.{u}.inv ≫ cospanSourcesMap.{u} ≫ groupoidCospanIso.{u}.hom =
          (SSet.const (discreteVertex (ULift.up b)) : (Δ[0] : SSet.{u}) ⟶ nerve PairBaseCat.{u}) ≫
            nerveMap baseToCospan := by
        rw [← Category.assoc, ← Category.assoc]
        have h1 : (SSet.const (discreteVertex (ULift.up b)) : (Δ[0] : SSet.{u}) ⟶ nerve PairBaseCat.{u}) ≫
            endpointPairIsoDiscreteNerve.{u}.inv = SSet.const (ULift.up b) := rfl
        rw [h1, Category.assoc, ← Category.assoc (SSet.const _), cospanSourcesMap_comp]
        apply SSet.yonedaEquiv.injective
        apply ComposableArrows.ext₀
        cases b <;> with_unfolding_all rfl
      have hnat := ConcreteCategory.congr_hom (NatTrans.congr_app hpt (op ⦋n⦌))
        ((stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, ← hc] using hnat
  have hLHS : (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫ eL.hom ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫
      augmentationPullbackSquareIndex.{u} =
      nerveMap (Join.mapPair (𝟭 PairPointCat.{u}) baseToCospan ⋙ faceCospanConeToAug.{u}) := by
    have hMap : eL.hom ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫
        simplicialJoinBifunctor.map
          ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve SimplicialObjectRestriction.FaceCospan.{u})) =
        simplicialJoinBifunctor.map (nerveMap (𝟭 PairPointCat.{u}) ×ₘ nerveMap baseToCospan) := by
      change simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).inv ×ₘ endpointPairIsoDiscreteNerve.{u}.inv) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫
        simplicialJoinBifunctor.map
          ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve SimplicialObjectRestriction.FaceCospan.{u})) = _
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp]
      simp only [CategoryTheory.prod_comp, Category.comp_id, Iso.inv_hom_id,
        Category.assoc, hBaseMap]
      rfl
    calc
      (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫ eL.hom ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫
          augmentationPullbackSquareIndex.{u} =
          (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫
            (eL.hom ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ groupoidCospanIso.{u}.hom) ≫
              simplicialJoinBifunctor.map
                ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve SimplicialObjectRestriction.FaceCospan.{u}))) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
            nerveMap faceCospanConeToAug.{u} := by
        dsimp only [augmentationPullbackSquareIndex, leftConeNerveIso]
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom,
          Category.assoc]
      _ = ((LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫
            simplicialJoinBifunctor.map (nerveMap (𝟭 PairPointCat.{u}) ×ₘ nerveMap baseToCospan)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
            nerveMap faceCospanConeToAug.{u} := by rw [hMap, ← Category.assoc]
      _ = nerveMap (Join.mapPair (𝟭 PairPointCat.{u}) baseToCospan) ≫
            nerveMap faceCospanConeToAug.{u} := by
        have hnat : (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u} PairBaseCat.{u}).hom ≫
            simplicialJoinBifunctor.map (nerveMap (𝟭 PairPointCat.{u}) ×ₘ nerveMap baseToCospan) =
            nerveMap (Join.mapPair (𝟭 PairPointCat.{u}) baseToCospan) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso PairPointCat.{u}
                SimplicialObjectRestriction.FaceCospan.{u}).hom :=
          (LeanFormalizations.Quasicategories.nerveJoinIso_naturality
            (𝟭 PairPointCat.{u}) baseToCospan).symm
        rw [hnat, Category.assoc, Iso.hom_inv_id_assoc]
      _ = nerveMap (Join.mapPair (𝟭 PairPointCat.{u}) baseToCospan ⋙ faceCospanConeToAug.{u}) :=
        (nerveFunctor.map_comp (Join.mapPair (𝟭 PairPointCat.{u}) baseToCospan).toCatHom
          faceCospanConeToAug.{u}.toCatHom).symm
  rw [hLHS]
  congr 1
  refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
  · cases x with
    | left _ => rfl
    | right b =>
      rcases b with ⟨⟨b⟩⟩
      cases b <;> rfl
  · cases x with
    | left px =>
      cases y with
      | left py =>
        have h : px = py := ULift.ext (Subsingleton.elim _ _)
        subst h
        have : Subsingleton ((Join.left px : PairConeCat.{u}) ⟶ Join.left px) :=
          inferInstanceAs (Subsingleton (ULift (px ⟶ px)))
        have hf : f = 𝟙 _ := Subsingleton.elim _ _
        subst hf; simp
      | right b =>
        rcases b with ⟨⟨b⟩⟩
        have hf : f = Join.edge (C := PairPointCat.{u}) (D := PairBaseCat.{u}) px (Discrete.mk ⟨b⟩) :=
          Subsingleton.elim _ _
        subst hf
        cases b
        · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (AsSmall.up.map (WithInitial.incl.map g)).op)
            (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by decide)
        · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          exact congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ ↦ (AsSmall.up.map (WithInitial.incl.map g)).op)
            (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by decide)
    | right bx =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right by' =>
        have h : bx = by' := Discrete.ext (ULift.down f).eq
        subst h
        have hf : f = 𝟙 _ := by
          rcases f with ⟨⟨heq⟩⟩
          rfl
        subst hf; simp

set_option backward.isDefEq.respectTransparency false in
/-- For every augmented simplicial object `V` and every object `x ∈ C`, the Čech matching map
`effectiveGroupoidMatchingMap V x` of `EffectiveGroupoidEfficiency.lean` has the exact same
truncation level as `groupoidMatchingMap V.forget x`. -/
theorem isTruncatedKanMap_effectiveGroupoidMatchingMap_iff {C : SSet.{u}} [C.Quasicategory]
    (k : ℤ) (V : AugmentedSimplicialObjectIn C) (x : C _⦋0⦌) :
    IsTruncatedKanMap k (effectiveGroupoidMatchingMap V x) ↔
      IsTruncatedKanMap k (groupoidMatchingMap V.forget x) := by
  let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let hp := (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let ι : simplicialLeftCone endpointPair.{u} ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u})
  let r := sectionSpaceRestrictTo p ι (cospanSources_comp_effectiveGroupoidCospanCone V)
  have hApex : simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫ ι =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) := by
    change simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) = _
    rw [simplicialJoinInl_naturality, Category.id_comp]
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (sectionSpace p (effectiveGroupoidCospanCone V)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (groupoidPairCone V.forget)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (pullback p (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫ groupoidPairCone V.forget)).KanComplex :=
    kanComplex_pullback_of_leftFibrations p hp _
  let : (pullback p (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ effectiveGroupoidCospanCone V)).KanComplex :=
    kanComplex_pullback_of_leftFibrations p hp _
  have hApexEq : simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}) ≫ effectiveGroupoidCospanCone V =
      simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u} ≫ groupoidPairCone V.forget := by
    rw [← cospanSources_comp_effectiveGroupoidCospanCone V, ← Category.assoc, hApex]
  have hr : HasSimplicialHomotopyInverse r := by
    let e₁ := pointSectionEvaluation p (groupoidPairCone V.forget)
      (simplicialJoinInl (Δ[0] : SSet.{u}) endpointPair.{u})
    let e₂ := pointSectionEvaluation p (effectiveGroupoidCospanCone V)
      (simplicialJoinInl (Δ[0] : SSet.{u}) (Λ[2, 2] : SSet.{u}))
    have he₁ : HasSimplicialHomotopyInverse e₁ :=
      hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp _ _
          (leftAnodyneExtensions_simplicialJoinInl_point endpointPair))
    have he₂ : HasSimplicialHomotopyInverse e₂ :=
      hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp _ _
          (leftAnodyneExtensions_simplicialJoinInl_point (Λ[2, 2] : SSet.{u})))
    have hcomp : r ≫ e₁ = e₂ ≫ eqToHom (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) hApexEq) := by
      dsimp only [r, e₁, e₂]
      rw [sectionSpaceRestrictTo_eq, Category.assoc]
      have hEval : ∀ {b₁ b₂ : simplicialLeftCone endpointPair.{u} ⟶ C} (hb : b₁ = b₂),
          eqToHom (congrArg (sectionSpace p) hb) ≫
            pointSectionEvaluation p b₂ (simplicialJoinInl Δ[0] endpointPair) =
          pointSectionEvaluation p b₁ (simplicialJoinInl Δ[0] endpointPair) ≫
            eqToHom (congrArg (fun b ↦ pullback p (simplicialJoinInl Δ[0] endpointPair ≫ b)) hb) := by
        rintro b₁ _ rfl; simp
      rw [hEval (cospanSources_comp_effectiveGroupoidCospanCone V), ← Category.assoc,
        pointSectionEvaluation_restrict]
      have hVert : ∀ {v₁ v₂ : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u})}
          (hv : v₁ = v₂),
          pointSectionEvaluation p (effectiveGroupoidCospanCone V) v₁ =
            pointSectionEvaluation p (effectiveGroupoidCospanCone V) v₂ ≫
              eqToHom (congrArg (fun v ↦ pullback p (v ≫ effectiveGroupoidCospanCone V)) hv.symm) := by
        rintro v₁ _ rfl; simp
      rw [hVert hApex, Category.assoc, eqToHom_trans]
    have hIsoRight : HasSimplicialHomotopyInverse
        (e₂ ≫ eqToHom (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) hApexEq)) :=
      hasSimplicialHomotopyInverse_comp_of_kan he₂ (hasSimplicialHomotopyInverse_of_isIso _)
    exact hasSimplicialHomotopyInverse_of_comp_right he₁ (hcomp.symm ▸ hIsoRight)
  have hVertBase (b : Bool) :
      ((SSet.const (ULift.up b) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
          simplicialLeftConeDiagram.app endpointPair) ≫ ι =
        effectiveGroupoidCospanSource (!b) ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u}) := by
    change (SSet.const (ULift.up b) ≫ simplicialJoinInr (Δ[0] : SSet.{u}) endpointPair) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanSourcesMap.{u}) = _
    rw [Category.assoc, simplicialJoinInr_naturality, ← Category.assoc, cospanSourcesMap_comp]
    rfl
  have hBaseEq (b : Bool) :
      ((SSet.const (ULift.up b) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
          simplicialLeftConeDiagram.app endpointPair) ≫ groupoidPairCone V.forget =
        (effectiveGroupoidCospanSource (!b) ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) ≫
          effectiveGroupoidCospanCone V := by
    rw [← cospanSources_comp_effectiveGroupoidCospanCone V, ← Category.assoc, hVertBase b]
  let A₀ := pullback p (((SSet.const (ULift.up false) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
      simplicialLeftConeDiagram.app endpointPair) ≫ groupoidPairCone V.forget)
  let A₁ := pullback p (((SSet.const (ULift.up true) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
      simplicialLeftConeDiagram.app endpointPair) ≫ groupoidPairCone V.forget)
  let B₀ := pullback p ((effectiveGroupoidCospanSource false ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) ≫
      effectiveGroupoidCospanCone V)
  let B₁ := pullback p ((effectiveGroupoidCospanSource true ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) ≫
      effectiveGroupoidCospanCone V)
  let eSwap : A₀ ⊗ A₁ ≅ A₁ ⊗ A₀ :=
    { hom := lift (snd A₀ A₁) (fst A₀ A₁)
      inv := lift (snd A₁ A₀) (fst A₁ A₀)
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext <;> simp
      inv_hom_id := by apply CartesianMonoidalCategory.hom_ext <;> simp }
  let eTarget : A₀ ⊗ A₁ ≅ B₀ ⊗ B₁ :=
    eSwap ≪≫
      (eqToIso (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) (hBaseEq true)) ⊗ᵢ
       eqToIso (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) (hBaseEq false)))
  have hFactor (b : Bool) :
      r ≫ pointSectionEvaluation p (groupoidPairCone V.forget)
        ((SSet.const (ULift.up b) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
          simplicialLeftConeDiagram.app endpointPair) ≫
        eqToHom (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) (hBaseEq b)) =
      pointSectionEvaluation p (effectiveGroupoidCospanCone V)
        (effectiveGroupoidCospanSource (!b) ≫ simplicialLeftConeDiagram.app (Λ[2, 2] : SSet.{u})) := by
    let v : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone endpointPair.{u} :=
      (SSet.const (ULift.up b) : (Δ[0] : SSet.{u}) ⟶ endpointPair) ≫
        simplicialLeftConeDiagram.app endpointPair
    have hEval : ∀ {b₁ b₂ : simplicialLeftCone endpointPair.{u} ⟶ C} (hb : b₁ = b₂),
        eqToHom (congrArg (sectionSpace p) hb) ≫ pointSectionEvaluation p b₂ v =
          pointSectionEvaluation p b₁ v ≫
            eqToHom (congrArg (fun b : simplicialLeftCone endpointPair.{u} ⟶ C ↦ pullback p (v ≫ b)) hb) := by
      rintro b₁ _ rfl; simp
    have hV : ∀ {v₁ v₂ : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u})}
        (hv : v₁ = v₂),
        pointSectionEvaluation p (effectiveGroupoidCospanCone V) v₁ ≫
          eqToHom (congrArg (fun v : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) ↦
            pullback p (v ≫ effectiveGroupoidCospanCone V)) hv) =
        pointSectionEvaluation p (effectiveGroupoidCospanCone V) v₂ := by
      rintro v₁ _ rfl; simp
    calc
      r ≫ pointSectionEvaluation p (groupoidPairCone V.forget) v ≫
          eqToHom (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) (hBaseEq b)) =
          sectionSpaceRestriction ι p (effectiveGroupoidCospanCone V) ≫
            (eqToHom (congrArg (sectionSpace p) (cospanSources_comp_effectiveGroupoidCospanCone V)) ≫
              pointSectionEvaluation p (groupoidPairCone V.forget) v) ≫
            eqToHom (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) (hBaseEq b)) := by
        dsimp only [r]
        rw [sectionSpaceRestrictTo_eq]
        simp only [Category.assoc]
      _ = (sectionSpaceRestriction ι p (effectiveGroupoidCospanCone V) ≫
            pointSectionEvaluation p (ι ≫ effectiveGroupoidCospanCone V) v) ≫
            (eqToHom (congrArg (fun b : simplicialLeftCone endpointPair.{u} ⟶ C ↦ pullback p (v ≫ b))
              (cospanSources_comp_effectiveGroupoidCospanCone V)) ≫
              eqToHom (congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ C ↦ pullback p g) (hBaseEq b))) := by
        rw [hEval (cospanSources_comp_effectiveGroupoidCospanCone V)]
        simp only [Category.assoc]
        rfl
      _ = pointSectionEvaluation p (effectiveGroupoidCospanCone V) (v ≫ ι) ≫
            eqToHom (congrArg (fun v' : (Δ[0] : SSet.{u}) ⟶ simplicialLeftCone (Λ[2, 2] : SSet.{u}) ↦
              pullback p (v' ≫ effectiveGroupoidCospanCone V)) (hVertBase b)) := by
        rw [pointSectionEvaluation_restrict, eqToHom_trans]
      _ = _ := hV (hVertBase b)
  have hSq : r ≫ groupoidMatchingMap V.forget x ≫ eTarget.hom = effectiveGroupoidMatchingMap V x := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [groupoidMatchingMap, effectiveGroupoidMatchingMap, eTarget, eSwap, A₀, A₁, B₀, B₁,
        Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom, Category.assoc,
        CartesianMonoidalCategory.tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc]
      exact hFactor true
    · simp only [groupoidMatchingMap, effectiveGroupoidMatchingMap, eTarget, eSwap, A₀, A₁, B₀, B₁,
        Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom, Category.assoc,
        CartesianMonoidalCategory.tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc]
      exact hFactor false
  let : A₀.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : A₁.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : B₀.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : B₁.KanComplex := kanComplex_pullback_of_leftFibrations p hp _
  let : (A₀ ⊗ A₁).KanComplex := kanComplex_product A₀ A₁
  let : (B₀ ⊗ B₁).KanComplex := kanComplex_product B₀ B₁
  rw [← hSq]
  exact (isTruncatedKanMap_iff_precomp_equivalence k r hr _).trans
    (isTruncatedKanMap_iff_postcomp_equivalence k (groupoidMatchingMap V.forget x) eTarget.hom
      (hasSimplicialHomotopyInverse_of_isIso eTarget.hom)).symm

/-- `EffectiveGroupoidsAreNEfficient C n` (used in HTT Proposition 6.4.3.4) holds if and only if
every effective groupoid object of `C` is `n`-efficient (`IsNEfficientGroupoid n`). -/
theorem effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) :
    EffectiveGroupoidsAreNEfficient C n ↔
      ∀ U : SimplicialObjectIn C, IsEffectiveGroupoid U → IsNEfficientGroupoid n U := by
  constructor
  · intro h U hEff
    obtain ⟨V, hReal, hCech⟩ := hEff
    have hGpd : IsGroupoidObject U := IsEffectiveGroupoid.isGroupoidObject ⟨V, hReal, hCech⟩
    rw [isNEfficientGroupoid_iff_representable]
    refine ⟨hGpd, fun x ↦ ?_⟩
    rw [← hReal.1]
    exact (isTruncatedKanMap_effectiveGroupoidMatchingMap_iff _ V x).1
      (h V ⟨rfl, hReal.2⟩ hCech x)
  · intro h V hReal hCech x
    have hEff : IsEffectiveGroupoid V.forget := ⟨V, hReal, hCech⟩
    exact (isTruncatedKanMap_effectiveGroupoidMatchingMap_iff _ V x).2
      (((isNEfficientGroupoid_iff_representable n V.forget).1 (h V.forget hEff)).2 x)

/-- Extended `WithTop ℕ` bridge (HTT Remark 6.4.3.2 & Proposition 6.4.3.4):
`EffectiveGroupoidsAreEfficient C n` holds if and only if every effective groupoid of `C` is
`n`-efficient (`IsEfficientGroupoid n`). -/
theorem effectiveGroupoidsAreEfficient_iff_forall_isEfficientGroupoid
    {C : SSet.{u}} [C.Quasicategory] (n : WithTop ℕ) :
    EffectiveGroupoidsAreEfficient C n ↔
      ∀ U : SimplicialObjectIn C, IsEffectiveGroupoid U → IsEfficientGroupoid n U := by
  cases n using WithTop.recTopCoe with
  | top =>
    simp only [EffectiveGroupoidsAreEfficient, WithTop.recTopCoe_top, isEfficientGroupoid_top,
      true_iff]
    exact fun U hEff ↦ hEff.isGroupoidObject
  | coe n =>
    exact effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid n

/-- **HTT Proposition 6.4.3.4 (expressed via `IsNEfficientGroupoid`).** An ∞-category `C` is
equivalent to an `n`-category if and only if every effective groupoid object of `C` is
`n`-efficient. -/
theorem categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient
    {C : SSet.{u}} [C.Quasicategory] (n : ℕ) :
    (∃ (D : SSet.{u}) (f : D ⟶ C), IsNCategory (n : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ↔
      ∀ U : SimplicialObjectIn C, IsEffectiveGroupoid U → IsNEfficientGroupoid n U :=
  (categoricallyEquivalentToNCategory_iff_effectiveGroupoidsAreNEfficient n).trans
    (effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid n)

end

end HigherToposTheory
