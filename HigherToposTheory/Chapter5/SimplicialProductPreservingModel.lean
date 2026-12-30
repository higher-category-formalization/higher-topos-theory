module

public import HigherToposTheory.Chapter5.ProductExtensionAlpha
public import HigherToposTheory.Chapter5.ProductPreservingDiagramEquivalence
public import HigherToposTheory.Chapter2.CoherentDiagramProjective
public import HigherToposTheory.Chapter2.CoherentDiagramCotensor
public import HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
import all HigherToposTheory.Chapter5.SimplicialPresheafProjectiveModel
import all HigherToposTheory.Chapter5.ProductPreservingDiagramModel
import all HigherToposTheory.Chapter5.ProductPreservingDiagramEquivalence
import all HigherToposTheory.Chapter5.ProductPreservingDiagramSimplicial
import all HigherToposTheory.Chapter5.EnrichedProductExtensionCofibrancy
import all HigherToposTheory.Chapter2.CoherentDiagramProjective
import all HigherToposTheory.Chapter2.CoherentDiagramCotensor
import all HigherToposTheory.Chapter2.CoherentDiagramTensor
import all HigherToposTheory.Chapter2.CoherentDiagramMapping
import all HigherToposTheory.Chapter2.CoherentUnstraighteningEnrichment
import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Finite-product-preserving simplicial diagram model structure

[HTT Remark 5.5.9.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=538),
April 9, 2017, printed p. 520.

Generalizes HTT Propositions 5.5.9.1 and 5.5.9.2 (and Lemma 5.5.9.9) from ordinary small
categories admitting finite products to arbitrary small simplicial categories `C` admitting
finite products (encoded in presheaf variance by `EnrichedProductReflection.Products C`, or
equivalently in covariant variance via `FiniteProducts D` and `FiniteProducts.toOppositeProducts`).

Main results:
- `StrictDiagram P`: the full subcategory of `SimplicialPresheafDiagram C` spanned by strictly
  finite-product-preserving simplicial diagrams, with reflective left adjoint `reflection P`
  (`reflectionAdjunction P`) built from `EnrichedProductReflection.Diagram.LPlus`.
- `modelCategory P`: the transferred model structure on `StrictDiagram P` whose weak
  equivalences are pointwise weak homotopy equivalences (`weakEquivalences_iff`) and whose
  fibrations are pointwise Kan fibrations (`fibrations_iff`).
- `isCombinatorialModelCategory P` and `isSimplicialModelCategory P`: `StrictDiagram P` is a
  combinatorial simplicial model category (generalizing HTT Proposition 5.5.9.1).
- `reflection_isQuillenAdjunction P` and `unit_weakEquivalence P`: the reflection adjunction is
  Quillen for `SimplicialPresheafDiagram.projectiveModelCategory C`, and its unit is a weak
  equivalence at every projectively cofibrant weakly product-preserving simplicial diagram
  without any Kan-complex hypothesis (HTT Lemma 5.5.9.9 for simplicial categories).
- `derivedInclusionFullyFaithful P` and `essImage_derivedInclusion_iff P`: the right derived
  functor of the inclusion `StrictDiagram P ⥤ SimplicialPresheafDiagram C` is fully faithful
  with essential image the homotopy finite-product-preserving simplicial diagrams
  (HTT Remark 5.5.9.10).
- `discreteDiagramEquiv`, `discreteStrictDiagramEquiv`, and
  `discreteStrictDiagramEquiv_isQuillenEquivalence`: compatibility with
  `ProductPreservingDiagramModel` (HTT 5.5.9.1–5.5.9.2) when `C` is a discrete simplicial category.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed BraidedCategory Opposite SSet HomotopicalAlgebra MorphismProperty
open EnrichedCategory
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialProductPreservingModel

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnrichedProductReflection

section Definitions

variable {C : SmallSimplicialCategory.{u}}

/-- The strict finite-product-preservation predicate on simplicial presheaf diagrams. -/
abbrev strictPredicate (P : Products C) : ObjectProperty (SimplicialPresheafDiagram C) :=
  Diagram.PreservesProducts P

/-- The full subcategory of simplicial diagrams that strictly preserve finite products. -/
abbrev StrictDiagram (P : Products C) :=
  (strictPredicate P).FullSubcategory

/-- The full inclusion of strictly product-preserving simplicial diagrams into all simplicial
diagrams. -/
abbrev inclusion (P : Products C) : StrictDiagram P ⥤ SimplicialPresheafDiagram C :=
  (strictPredicate P).ι

/-- Evaluation of a strictly product-preserving simplicial diagram at an object of `C`. -/
abbrev strictEvalAt (P : Products C) (c : C) : StrictDiagram P ⥤ SSet.{u} :=
  inclusion P ⋙ SimplicialPresheafDiagram.valueFunctor c

/-- A choice of enriched finite products in a small simplicial category `D` in covariant
orientation (projections `obj X ⟶[SSet] X.obj i`). Passing to the opposite small simplicial
category yields an `EnrichedProductReflection.Products` structure on `Dᵒᵖ`, whose presheaf
diagrams are covariant simplicial functors `D → SSet`. -/
structure FiniteProducts (D : SmallSimplicialCategory.{u}) where
  /-- The chosen product object of a finite family in `D`. -/
  obj : Family D → D
  /-- The product projections in `D`. -/
  π : ∀ (X : Family D) (i : Fin X.size), (𝟙_ SSet.{u}) ⟶ (obj X ⟶[SSet.{u}] X.obj i)
  /-- Simplicial universal property of the product projections in every degree. -/
  bijective : ∀ (X : Family D) (d : D) (n : SimplexCategoryᵒᵖ),
    Function.Bijective (fun h : H d (obj X) n ↦ fun i ↦ comp h ((π X i).app n PUnit.unit))

/-- Convert a covariant choice of finite simplicial products on `D` into the opposite-variance
`Products` structure on `EnrichedCat.of SSet.{u} Dᵒᵖ`. -/
@[expose] def FiniteProducts.toOppositeProducts {D : SmallSimplicialCategory.{u}}
    (Q : FiniteProducts D) : Products (EnrichedCat.of SSet.{u} Dᵒᵖ) where
  obj X := op (Q.obj ⟨X.size, fun i ↦ (X.obj i).unop⟩)
  ι X i := Q.π ⟨X.size, fun j ↦ (X.obj j).unop⟩ i
  bijective X d n := by
    let X' : Family D := ⟨X.size, fun j ↦ (X.obj j).unop⟩
    have hfun : (fun (h : H (C := EnrichedCat.of SSet.{u} Dᵒᵖ) (op (Q.obj X')) d n)
        (i : Fin X.size) ↦
        comp (C := EnrichedCat.of SSet.{u} Dᵒᵖ) ((Q.π X' i).app n PUnit.unit) h) =
        (fun (h : H d.unop (Q.obj X') n) (i : Fin X'.size) ↦
          comp h ((Q.π X' i).app n PUnit.unit)) := by
      funext h i
      change (eComp SSet.{u} (C := Dᵒᵖ) (X.obj i) (op (Q.obj X')) d).app n
          ⟨(Q.π X' i).app n PUnit.unit, h⟩ =
        (eComp SSet.{u} (C := D) d.unop (Q.obj X') (X'.obj i)).app n
          ⟨h, (Q.π X' i).app n PUnit.unit⟩
      rw [eComp_op_eq]
      rfl
    change Function.Bijective (fun (h : H (C := EnrichedCat.of SSet.{u} Dᵒᵖ) (op (Q.obj X')) d n)
      (i : Fin X.size) ↦
      comp (C := EnrichedCat.of SSet.{u} Dᵒᵖ) ((Q.π X' i).app n PUnit.unit) h)
    rw [hfun]
    exact Q.bijective X' d.unop n

end Definitions

section Reflection

variable {C : SmallSimplicialCategory.{u}}

open EnrichedProductReflection.Diagram (mapping mappingPrecomp mappingPrecomp_evaluate)

private theorem enrichedPrecomp_bijective
    {P Q T : SimplicialPresheafDiagram C} (a : P ⟶ Q)
    [IsIso (mappingPrecomp (G := T) a)] : Function.Bijective (fun f : Q ⟶ T ↦ a ≫ f) := by
  let p := (mappingPrecomp (G := T) a).app (op ⦋0⦌)
  let h : IsIso p := inferInstanceAs (IsIso ((mappingPrecomp (G := T) a).app (op ⦋0⦌)))
  let e := (SimplicialPresheafDiagram.zeroHomEquiv Q T).trans
    ((Equiv.ofBijective p ((isIso_iff_bijective _).1 h)).trans
      (SimplicialPresheafDiagram.zeroHomEquiv P T).symm)
  convert e.bijective using 1
  funext f
  apply (SimplicialPresheafDiagram.zeroHomEquiv P T).injective
  change (SimplicialPresheafDiagram.zeroHomEquiv P T) (a ≫ f) =
    (SimplicialPresheafDiagram.zeroHomEquiv P T)
      ((SimplicialPresheafDiagram.zeroHomEquiv P T).symm
        (p (SimplicialPresheafDiagram.zeroHomEquiv Q T f)))
  rw [Equiv.apply_symm_apply]
  apply EnrichedProductReflection.Diagram.Param.ext
  intro d n k v
  rw [mappingPrecomp_evaluate]
  simp only [SimplicialPresheafDiagram.zeroHomEquiv, Equiv.coe_fn_mk,
    EnrichedProductReflection.Diagram.Param.evaluate,
    SimplicialPresheaf.ParameterizedTransformation.ofTransformation,
    SimplicialPresheafDiagram.component_comp, NatTrans.comp_app]
  rfl

/-- The strictly product-preserving reflection of a simplicial diagram. -/
@[expose] def reflectionObj (P : Products C) (F : SimplicialPresheafDiagram C) :
    StrictDiagram P :=
  ⟨Diagram.LPlus P F, (Diagram.productReflection P F).1⟩

/-- The unit map from a simplicial diagram to its strictly product-preserving reflection. -/
@[expose] def reflectionUnit (P : Products C) (F : SimplicialPresheafDiagram C) :
    F ⟶ (reflectionObj P F).obj :=
  Diagram.unit P F

private theorem reflectionUnit_bijective (P : Products C)
    (F : SimplicialPresheafDiagram C) (G : StrictDiagram P) :
    Function.Bijective (fun g : reflectionObj P F ⟶ G ↦
      reflectionUnit P F ≫ (inclusion P).map g) := by
  let := (Diagram.productReflection P F).2 G.obj G.property
  let e : (reflectionObj P F ⟶ G) ≃ (F ⟶ G.obj) :=
    ((strictPredicate P).fullyFaithfulι.homEquiv).trans
      (Equiv.ofBijective _ (enrichedPrecomp_bijective (T := G.obj) (Diagram.unit P F)))
  exact e.bijective

private def reflectionHomEquiv (P : Products C)
    (F : SimplicialPresheafDiagram C) (G : StrictDiagram P) :
    (reflectionObj P F ⟶ G) ≃ (F ⟶ (inclusion P).obj G) :=
  Equiv.ofBijective _ (reflectionUnit_bijective P F G)

private theorem reflectionHomEquiv_natural (P : Products C)
    (F : SimplicialPresheafDiagram C) (G G' : StrictDiagram P)
    (g : G ⟶ G') (h : reflectionObj P F ⟶ G) :
    reflectionHomEquiv P F G' (h ≫ g) =
      reflectionHomEquiv P F G h ≫ (inclusion P).map g := by
  change reflectionUnit P F ≫ (inclusion P).map (h ≫ g) = _
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
  rfl

/-- The reflector from all simplicial diagrams to strictly product-preserving ones. -/
def reflection (P : Products C) : SimplicialPresheafDiagram C ⥤ StrictDiagram P :=
  Adjunction.leftAdjointOfEquiv (reflectionHomEquiv P) (reflectionHomEquiv_natural P)

/-- The reflection adjunction `reflection P ⊣ inclusion P`. -/
def reflectionAdjunction (P : Products C) : reflection P ⊣ inclusion P :=
  Adjunction.adjunctionOfEquivLeft (reflectionHomEquiv P) (reflectionHomEquiv_natural P)

theorem reflection_obj (P : Products C) (F : SimplicialPresheafDiagram C) :
    (reflection P).obj F = reflectionObj P F := by
  rfl

theorem reflectionAdjunction_unit_app (P : Products C) (F : SimplicialPresheafDiagram C) :
    (reflectionAdjunction P).unit.app F =
      Diagram.unit P F ≫ eqToHom (congrArg ObjectProperty.FullSubcategory.obj
        (reflection_obj P F).symm) := by
  change reflectionUnit P F ≫ (inclusion P).map (𝟙 (reflectionObj P F)) =
    Diagram.unit P F ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

private instance reflectiveInclusion (P : Products C) : Reflective (inclusion P) :=
  ⟨reflection P, reflectionAdjunction P⟩

end Reflection

section Presentability

variable {C : SmallSimplicialCategory.{u}}

private instance ambientHasLimitsOfSize (C : SmallSimplicialCategory.{u}) :
    HasLimitsOfSize.{u, u} (SimplicialPresheafDiagram C) :=
  ⟨fun _ _ ↦ inferInstance⟩

private theorem ambientLocallyPresentable (C : SmallSimplicialCategory.{u}) :
    haveI : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    IsCardinalLocallyPresentable (SimplicialPresheafDiagram C) Cardinal.aleph0.{u} := by
  let : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
    MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}
  let : EnrichedCategory SSet.{u} SSet.{u} :=
    MonoidalClosed.enrichedCategorySelf SSet.{u}
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalLocallyPresentable (EnrichedFunctorCategory SSet.{u} Cᵒᵖ SSet.{u})
      Cardinal.aleph0.{u} :=
    EnrichedFunctorCategory.isCardinalLocallyPresentable Cᵒᵖ
      (selfEnrichedTensors SSet.{u}) Cardinal.aleph0.{u}
      (selfEnrichedCotensors fun _ ↦ inferInstance)
  let e := (SimplicialPresheafDiagram.toEnriched (B := C)).asEquivalence.symm
  have : e.inverse.IsCardinalAccessible Cardinal.aleph0.{u} := ⟨fun _ _ _ ↦ inferInstance⟩
  exact e.toAdjunction.isCardinalLocallyPresentable Cardinal.aleph0.{u}

private theorem component_act {F G : SimplicialPresheafDiagram C} (f : F ⟶ G)
    {x y : C} {n : SimplexCategoryᵒᵖ} (h : H x y n) (v : (F.presheaf.value y).obj n) :
    (SimplicialPresheafDiagram.component f x).app n (Diagram.act F h v) =
      Diagram.act G h ((SimplicialPresheafDiagram.component f y).app n v) := by
  let t : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf Δ[0] :=
    SimplicialPresheafDiagram.zeroHomEquiv F G f
  exact t.naturality_app x y n h v (stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from n.unop))

private theorem filtered_finite_cocone {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {k : ℕ} (m : J) (K : Fin k → J) (F : ∀ i, m ⟶ K i) :
    ∃ (top : J) (fm : m ⟶ top) (g : ∀ i, K i ⟶ top), ∀ i, F i ≫ g i = fm := by
  induction k with
  | zero => exact ⟨m, 𝟙 m, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨t, ft, gtail, htail⟩ := ih (fun i ↦ K i.succ) (fun i ↦ F i.succ)
    let u := CategoryTheory.IsFiltered.max t (K 0)
    let ut : t ⟶ u := CategoryTheory.IsFiltered.leftToMax t (K 0)
    let u0 : K 0 ⟶ u := CategoryTheory.IsFiltered.rightToMax t (K 0)
    let top := CategoryTheory.IsFiltered.coeq (ft ≫ ut) (F 0 ≫ u0)
    let eqH : u ⟶ top := CategoryTheory.IsFiltered.coeqHom (ft ≫ ut) (F 0 ≫ u0)
    refine ⟨top, ft ≫ ut ≫ eqH,
      Fin.cases (u0 ≫ eqH) (fun i ↦ gtail i ≫ ut ≫ eqH), fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cases_zero, ← Category.assoc]
      exact (CategoryTheory.IsFiltered.coeq_condition (ft ≫ ut) (F 0 ≫ u0)).symm
    · simp only [Fin.cases_succ, ← Category.assoc]
      rw [htail j, Category.assoc]

private theorem filtered_finite_upper {J : Type u} [SmallCategory J] [CategoryTheory.IsFiltered J]
    {k : ℕ} (idx : Fin k → J) :
    ∃ (top : J) (_ : ∀ i, idx i ⟶ top), True := by
  induction k with
  | zero =>
    obtain ⟨j₀⟩ := CategoryTheory.IsFiltered.nonempty (C := J)
    exact ⟨j₀, fun i ↦ i.elim0, trivial⟩
  | succ k ih =>
    obtain ⟨t, ftail, _⟩ := ih (fun i ↦ idx i.succ)
    let top := CategoryTheory.IsFiltered.max t (idx 0)
    exact ⟨top, Fin.cases (CategoryTheory.IsFiltered.rightToMax t (idx 0))
      (fun i ↦ ftail i ≫ CategoryTheory.IsFiltered.leftToMax t (idx 0)), trivial⟩

private instance closedUnderFilteredColimits (P : Products C)
    (J : Type u) [SmallCategory J] [CategoryTheory.IsFiltered J] :
    (strictPredicate P).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le F hF := by
    obtain ⟨h⟩ := hF
    rw [strictPredicate, Diagram.preservesProducts_iff]
    intro X n
    let ev (c : C) : SimplicialPresheafDiagram C ⥤ Type u :=
      SimplicialPresheafDiagram.valueFunctor c ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
    have hc (c : C) : IsColimit ((ev c).mapCocone h.cocone) :=
      isColimitOfPreserves (ev c) h.isColimit
    have hdiag (j : J) : Function.Bijective
        (fun v : ((h.diag.obj j).presheaf.value (P.obj X)).obj n ↦
          fun i : Fin X.size ↦ Diagram.act (h.diag.obj j) (P.leg X i n) v) :=
      (Diagram.preservesProducts_iff P (h.diag.obj j)).1 (h.prop_diag_obj j) X n
    constructor
    · intro x y hxy
      obtain ⟨j₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit (hc (P.obj X)) x
      obtain ⟨j₂, y₂, rfl⟩ := Types.jointly_surjective_of_isColimit (hc (P.obj X)) y
      let m := CategoryTheory.IsFiltered.max j₁ j₂
      let x₀ := ((h.diag ⋙ ev (P.obj X)).map (CategoryTheory.IsFiltered.leftToMax j₁ j₂)) x₁
      let y₀ := ((h.diag ⋙ ev (P.obj X)).map (CategoryTheory.IsFiltered.rightToMax j₁ j₂)) y₂
      have hx : ((ev (P.obj X)).mapCocone h.cocone).ι.app j₁ x₁ =
          ((ev (P.obj X)).mapCocone h.cocone).ι.app m x₀ :=
        (congrFun (congrArg (·.hom) ((ev (P.obj X)).mapCocone h.cocone |>.w
          (CategoryTheory.IsFiltered.leftToMax j₁ j₂))) x₁).symm
      have hy : ((ev (P.obj X)).mapCocone h.cocone).ι.app j₂ y₂ =
          ((ev (P.obj X)).mapCocone h.cocone).ι.app m y₀ :=
        (congrFun (congrArg (·.hom) ((ev (P.obj X)).mapCocone h.cocone |>.w
          (CategoryTheory.IsFiltered.rightToMax j₁ j₂))) y₂).symm
      rw [hx, hy] at hxy ⊢
      have heq : ∀ i : Fin X.size, ∃ (k : J) (f : m ⟶ k),
          Diagram.act (h.diag.obj k) (P.leg X i n) (((h.diag ⋙ ev (P.obj X)).map f) x₀) =
          Diagram.act (h.diag.obj k) (P.leg X i n) (((h.diag ⋙ ev (P.obj X)).map f) y₀) := by
        intro i
        have hi := congrFun hxy i
        have hi' : ((ev (X.obj i)).mapCocone h.cocone).ι.app m
              (Diagram.act (h.diag.obj m) (P.leg X i n) x₀) =
            ((ev (X.obj i)).mapCocone h.cocone).ι.app m
              (Diagram.act (h.diag.obj m) (P.leg X i n) y₀) := by
          change (SimplicialPresheafDiagram.component (h.cocone.ι.app m) (X.obj i)).app n
              (Diagram.act (h.diag.obj m) (P.leg X i n) x₀) =
            (SimplicialPresheafDiagram.component (h.cocone.ι.app m) (X.obj i)).app n
              (Diagram.act (h.diag.obj m) (P.leg X i n) y₀)
          rw [component_act, component_act]
          exact hi
        obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ (hc (X.obj i))).1 hi'
        let k' := CategoryTheory.IsFiltered.coeq f g
        let e : k ⟶ k' := CategoryTheory.IsFiltered.coeqHom f g
        refine ⟨k', f ≫ e, ?_⟩
        have h2 : ((h.diag ⋙ ev (X.obj i)).map (f ≫ e))
              (Diagram.act (h.diag.obj m) (P.leg X i n) x₀) =
            ((h.diag ⋙ ev (X.obj i)).map (g ≫ e))
              (Diagram.act (h.diag.obj m) (P.leg X i n) y₀) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          exact congrArg ((h.diag ⋙ ev (X.obj i)).map e) hfg
        rw [← CategoryTheory.IsFiltered.coeq_condition f g] at h2
        change (SimplicialPresheafDiagram.component (h.diag.map (f ≫ e)) (X.obj i)).app n
            (Diagram.act (h.diag.obj m) (P.leg X i n) x₀) =
          (SimplicialPresheafDiagram.component (h.diag.map (f ≫ e)) (X.obj i)).app n
            (Diagram.act (h.diag.obj m) (P.leg X i n) y₀) at h2
        rwa [component_act, component_act] at h2
      choose K F hKF using heq
      obtain ⟨top, fm, gi, hfm⟩ := filtered_finite_cocone m K F
      have hall : ((h.diag ⋙ ev (P.obj X)).map fm) x₀ = ((h.diag ⋙ ev (P.obj X)).map fm) y₀ := by
        apply (hdiag top).injective
        funext i
        rw [← hfm i, CategoryTheory.Functor.map_comp]
        change Diagram.act (h.diag.obj top) (P.leg X i n)
            (((h.diag ⋙ ev (P.obj X)).map (gi i)) (((h.diag ⋙ ev (P.obj X)).map (F i)) x₀)) =
          Diagram.act (h.diag.obj top) (P.leg X i n)
            (((h.diag ⋙ ev (P.obj X)).map (gi i)) (((h.diag ⋙ ev (P.obj X)).map (F i)) y₀))
        have step (z : ((h.diag.obj (K i)).presheaf.value (P.obj X)).obj n) :
            Diagram.act (h.diag.obj top) (P.leg X i n) (((h.diag ⋙ ev (P.obj X)).map (gi i)) z) =
              ((h.diag ⋙ ev (X.obj i)).map (gi i)) (Diagram.act (h.diag.obj (K i)) (P.leg X i n) z) :=
          (component_act (h.diag.map (gi i)) (P.leg X i n) z).symm
        rw [step, step, hKF i]
      calc ((ev (P.obj X)).mapCocone h.cocone).ι.app m x₀
          = ((ev (P.obj X)).mapCocone h.cocone).ι.app top (((h.diag ⋙ ev (P.obj X)).map fm) x₀) :=
            (congrFun (congrArg (·.hom) ((ev (P.obj X)).mapCocone h.cocone |>.w fm)) x₀).symm
        _ = ((ev (P.obj X)).mapCocone h.cocone).ι.app top (((h.diag ⋙ ev (P.obj X)).map fm) y₀) :=
            congrArg _ hall
        _ = ((ev (P.obj X)).mapCocone h.cocone).ι.app m y₀ :=
            congrFun (congrArg (·.hom) ((ev (P.obj X)).mapCocone h.cocone |>.w fm)) y₀
    · intro v
      have hex (i : Fin X.size) : ∃ (j : J) (w : ((h.diag.obj j).presheaf.value (X.obj i)).obj n),
          ((ev (X.obj i)).mapCocone h.cocone).ι.app j w = v i :=
        Types.jointly_surjective_of_isColimit (hc (X.obj i)) (v i)
      choose idx val hval using hex
      obtain ⟨top, fi, _⟩ := filtered_finite_upper idx
      let w : ∀ i : Fin X.size, ((h.diag.obj top).presheaf.value (X.obj i)).obj n :=
        fun i ↦ ((h.diag ⋙ ev (X.obj i)).map (fi i)) (val i)
      obtain ⟨u, hu⟩ := (hdiag top).surjective w
      refine ⟨((ev (P.obj X)).mapCocone h.cocone).ι.app top u, funext fun i ↦ ?_⟩
      change Diagram.act (((Functor.const J).obj h.cocone.pt).obj top) (P.leg X i n)
          ((SimplicialPresheafDiagram.component (h.cocone.ι.app top) (P.obj X)).app n u) = v i
      rw [← component_act (h.cocone.ι.app top) (P.leg X i n) u]
      have hui : Diagram.act (h.diag.obj top) (P.leg X i n) u = w i := congrFun hu i
      rw [hui]
      change ((ev (X.obj i)).mapCocone h.cocone).ι.app top
          (((h.diag ⋙ ev (X.obj i)).map (fi i)) (val i)) = v i
      have hcomp := congrFun (congrArg (·.hom) ((ev (X.obj i)).mapCocone h.cocone |>.w (fi i)))
        (val i)
      exact hcomp.trans (hval i)

private instance inclusionPreservesFiltered (P : Products C)
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (inclusion P).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    infer_instance

private instance strictDiagramLimits (P : Products C) :
    HasLimitsOfSize.{u, u} (StrictDiagram P) :=
  hasLimits_of_reflective (inclusion P)

private instance strictDiagramColimits (P : Products C) :
    HasColimitsOfSize.{u, u} (StrictDiagram P) :=
  hasColimits_of_reflective (inclusion P)

/-- The category of strictly finite-product-preserving simplicial diagrams is locally
presentable. -/
theorem isLocallyPresentable (P : Products C) :
    IsLocallyPresentable.{u} (StrictDiagram P) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsCardinalLocallyPresentable (SimplicialPresheafDiagram C) Cardinal.aleph0.{u} :=
    ambientLocallyPresentable C
  exact ⟨Cardinal.aleph0, inferInstance,
    (reflectionAdjunction P).isCardinalLocallyPresentable Cardinal.aleph0.{u}⟩

private instance strictDiagramLocallyPresentable (P : Products C) :
    IsLocallyPresentable.{u} (StrictDiagram P) :=
  isLocallyPresentable P

end Presentability

section CotensorAndSquare

variable {C : SmallSimplicialCategory.{u}}

private theorem cotensorObject_preservesProducts (P : Products C) (K : SSet.{u})
    (F : SimplicialPresheafDiagram C) (hF : Diagram.PreservesProducts P F) :
    Diagram.PreservesProducts P (SimplicialPresheafDiagram.cotensorObject K F) := by
  intro Y
  have hcomp_i (i : Fin Y.size) :
      Diagram.productComparison P (SimplicialPresheafDiagram.cotensorObject K F) Y ≫
        tupleProjection (fun j ↦ (ihom K).obj (F.presheaf.value (Y.obj j))) i =
      (ihom K).map (Diagram.productComparison P F Y ≫
        tupleProjection (fun j ↦ F.presheaf.value (Y.obj j)) i) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_eq, uncurry_eq]
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨k, v⟩
    change ((ihom.ev K).app (F.presheaf.value (Y.obj i))).app n
        ⟨k, ((SimplicialPresheafDiagram.cotensorObject K F).presheaf.action (Y.obj i)
          (P.obj Y)).app n ⟨P.leg Y i n, v⟩⟩ =
      ((ihom.ev K).app (F.presheaf.value (Y.obj i))).app n
        ⟨k, ((ihom K).map (Diagram.productComparison P F Y ≫
          tupleProjection (fun j ↦ F.presheaf.value (Y.obj j)) i)).app n v⟩
    have hrhs : ((ihom.ev K).app (F.presheaf.value (Y.obj i))).app n
        ⟨k, ((ihom K).map (Diagram.productComparison P F Y ≫
          tupleProjection (fun j ↦ F.presheaf.value (Y.obj j)) i)).app n v⟩ =
        (F.presheaf.action (Y.obj i) (P.obj Y)).app n
          ⟨P.leg Y i n, ((ihom.ev K).app (F.presheaf.value (P.obj Y))).app n ⟨k, v⟩⟩ :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        ((ihom.ev K).naturality (Diagram.productComparison P F Y ≫
          tupleProjection (fun j ↦ F.presheaf.value (Y.obj j)) i)) n) ⟨k, v⟩
    rw [hrhs, SimplicialPresheafDiagram.cotensorObject_action]
    exact SimplicialPresheafDiagram.powerAction_eval K F (Y.obj i) (P.obj Y) n k (P.leg Y i n) v
  let hlim₁ : IsLimit ((ihom K).mapCone (Fan.mk (tuple fun i ↦ F.presheaf.value (Y.obj i))
      (tupleProjection fun i ↦ F.presheaf.value (Y.obj i)))) :=
    isLimitOfPreserves (ihom K) (tupleIsLimit fun i ↦ F.presheaf.value (Y.obj i))
  let hlim₁' := (isLimitMapConeFanMkEquiv (ihom K) (fun i ↦ F.presheaf.value (Y.obj i))
      (tupleProjection fun i ↦ F.presheaf.value (Y.obj i))).1 hlim₁
  let hlim₂ := tupleIsLimit (fun i ↦ (ihom K).obj (F.presheaf.value (Y.obj i)))
  let e : (ihom K).obj (tuple fun i ↦ F.presheaf.value (Y.obj i)) ≅
      tuple (fun i ↦ (ihom K).obj (F.presheaf.value (Y.obj i))) :=
    hlim₁'.conePointUniqueUpToIso hlim₂
  have hfac : Diagram.productComparison P (SimplicialPresheafDiagram.cotensorObject K F) Y =
      (ihom K).map (Diagram.productComparison P F Y) ≫ e.hom := by
    apply hlim₂.hom_ext
    rintro ⟨i⟩
    have he : e.hom ≫ tupleProjection (fun j ↦ (ihom K).obj (F.presheaf.value (Y.obj j))) i =
        (ihom K).map (tupleProjection (fun j ↦ F.presheaf.value (Y.obj j)) i) :=
      hlim₁'.conePointUniqueUpToIso_hom_comp hlim₂ ⟨i⟩
    change Diagram.productComparison P (SimplicialPresheafDiagram.cotensorObject K F) Y ≫
        tupleProjection (fun j ↦ (ihom K).obj (F.presheaf.value (Y.obj j))) i =
      ((ihom K).map (Diagram.productComparison P F Y) ≫ e.hom) ≫
        tupleProjection (fun j ↦ (ihom K).obj (F.presheaf.value (Y.obj j))) i
    rw [Category.assoc, he, ← CategoryTheory.Functor.map_comp]
    exact hcomp_i i
  have : IsIso (Diagram.productComparison P F Y) := hF Y
  rw [hfac]
  infer_instance

/-- Pointwise simplicial cotensor of strictly product-preserving simplicial diagrams, obtained
by restricting `SimplicialPresheafDiagram.cotensorBifunctor C`. -/
def cotensor (P : Products C) : SSet.{u}ᵒᵖ ⥤ StrictDiagram P ⥤ StrictDiagram P where
  obj K := (strictPredicate P).lift
    (inclusion P ⋙ (SimplicialPresheafDiagram.cotensorBifunctor C).obj K)
    (fun X ↦ cotensorObject_preservesProducts P K.unop X.obj X.property)
  map φ :=
    { app Y := ObjectProperty.homMk
        (((SimplicialPresheafDiagram.cotensorBifunctor C).map φ).app Y.obj)
      naturality Y Z g := by
        apply ObjectProperty.hom_ext
        exact ((SimplicialPresheafDiagram.cotensorBifunctor C).map φ).naturality g.hom }
  map_id K := by
    apply NatTrans.ext
    funext Y
    apply ObjectProperty.hom_ext
    exact congrArg (fun τ ↦ τ.app Y.obj)
      ((SimplicialPresheafDiagram.cotensorBifunctor C).map_id K)
  map_comp φ ψ := by
    apply NatTrans.ext
    funext Y
    apply ObjectProperty.hom_ext
    exact congrArg (fun τ ↦ τ.app Y.obj)
      ((SimplicialPresheafDiagram.cotensorBifunctor C).map_comp φ ψ)

/-- Reflected simplicial tensor of strictly product-preserving simplicial diagrams. -/
def tensor (P : Products C) : StrictDiagram P ⥤ SSet.{u} ⥤ StrictDiagram P where
  obj X := ((Functor.curry.obj (SimplicialPresheafDiagram.tensorBifunctor C)).obj X.obj) ⋙
    reflection P
  map f := whiskerRight
    ((Functor.curry.obj (SimplicialPresheafDiagram.tensorBifunctor C)).map f.hom) (reflection P)
  map_id X := by
    apply NatTrans.ext
    funext K
    change (reflection P).map (SimplicialPresheafDiagram.tensorMap (𝟙 X.obj) (𝟙 K)) = 𝟙 _
    have h : SimplicialPresheafDiagram.tensorMap (𝟙 X.obj) (𝟙 K) = 𝟙 _ := by
      apply SimplicialPresheafDiagram.hom_ext
      intro c
      rw [SimplicialPresheafDiagram.tensorMap_component, SimplicialPresheafDiagram.component_id,
        SimplicialPresheafDiagram.component_id, tensorHom_id]
      rfl
    rw [h, (reflection P).map_id]
  map_comp f g := by
    apply NatTrans.ext
    funext K
    change (reflection P).map (SimplicialPresheafDiagram.tensorMap (f.hom ≫ g.hom) (𝟙 K)) = _
    have h : SimplicialPresheafDiagram.tensorMap (f.hom ≫ g.hom) (𝟙 K) =
        SimplicialPresheafDiagram.tensorMap f.hom (𝟙 K) ≫
          SimplicialPresheafDiagram.tensorMap g.hom (𝟙 K) := by
      apply SimplicialPresheafDiagram.hom_ext
      intro c
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.tensorMap_component,
        SimplicialPresheafDiagram.tensorMap_component,
        SimplicialPresheafDiagram.tensorMap_component, SimplicialPresheafDiagram.component_comp,
        tensorHom_comp_tensorHom, Category.comp_id]
    rw [h, (reflection P).map_comp]
    rfl

private def squareObj (X : SimplicialPresheafDiagram C) : SimplicialPresheafDiagram C :=
  ⟨SimplicialPresheaf.ofAction (fun c ↦ X.presheaf.value c ⊗ X.presheaf.value c)
    (fun x y ↦
      CartesianMonoidalCategory.lift
        (((x ⟶[SSet.{u}] y) ◁ fst _ _) ≫ X.presheaf.action x y)
        (((x ⟶[SSet.{u}] y) ◁ snd _ _) ≫ X.presheaf.action x y))
    (fun x ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨v₁, v₂⟩
      exact Prod.ext (Diagram.act_id X x v₁) (Diagram.act_id X x v₂))
    (fun x y z ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b, v₁, v₂⟩
      exact Prod.ext (Diagram.act_comp X a b v₁) (Diagram.act_comp X a b v₂))⟩

private theorem squareObj_preservesProducts (P : Products C)
    (X : SimplicialPresheafDiagram C) (hX : Diagram.PreservesProducts P X) :
    Diagram.PreservesProducts P (squareObj X) := by
  rw [Diagram.preservesProducts_iff] at hX ⊢
  intro Y n
  let h1 := Equiv.ofBijective _ (hX Y n)
  let e : ((X.presheaf.value (P.obj Y)).obj n × (X.presheaf.value (P.obj Y)).obj n) ≃
      (∀ i : Fin Y.size, (X.presheaf.value (Y.obj i)).obj n × (X.presheaf.value (Y.obj i)).obj n) :=
    (Equiv.prodCongr h1 h1).trans
      { toFun p i := (p.1 i, p.2 i)
        invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
        left_inv _ := rfl
        right_inv _ := rfl }
  have heq : (fun v : ((squareObj X).presheaf.value (P.obj Y)).obj n ↦
      fun i : Fin Y.size ↦ Diagram.act (squareObj X) (P.leg Y i n) v) = e := by
    funext p i
    unfold Diagram.act squareObj
    rw [SimplicialPresheaf.ofAction_action]
    rfl
  rw [heq]
  exact e.bijective

private def squareStrictObj (P : Products C) (X : StrictDiagram P) : StrictDiagram P :=
  ⟨squareObj X.obj, squareObj_preservesProducts P X.obj X.property⟩

end CotensorAndSquare

section Transfer

variable {C : SmallSimplicialCategory.{u}}

open scoped SSet.modelCategoryQuillen

/-- The pointwise geometric weak equivalences on strictly product-preserving simplicial
diagrams. -/
@[expose] def weakEquivalenceClass (P : Products C) : MorphismProperty (StrictDiagram P) :=
  (SimplicialPresheafDiagram.projectiveWeakEquivalences C).inverseImage (inclusion P)

/-- The pointwise Kan fibrations on strictly product-preserving simplicial diagrams. -/
@[expose] def fibrationClass (P : Products C) : MorphismProperty (StrictDiagram P) :=
  (SimplicialPresheafDiagram.projectiveFibrations C).inverseImage (inclusion P)

private instance weakEquivalenceClass_twoOfThree (P : Products C) :
    (weakEquivalenceClass P).HasTwoOutOfThreeProperty := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  change ((weakEquivalences (SimplicialPresheafDiagram C)).inverseImage
    (inclusion P)).HasTwoOutOfThreeProperty
  infer_instance

/-- Reflected free generating morphisms of `StrictDiagram P` from a class of simplicial set
maps. -/
def reflectedGenerators (P : Products C) (G : MorphismProperty SSet.{u}) :
    MorphismProperty (StrictDiagram P) :=
  ofHoms (fun a : C × G.toSet ↦
    (reflection P).map ((SimplicialPresheafDiagram.free a.1).map (G.homFamily a.2)))

private instance reflectedGenerators_small (P : Products C)
    (G : MorphismProperty SSet.{u}) [IsSmall.{u} G] :
    IsSmall.{u} (reflectedGenerators P G) := by
  unfold reflectedGenerators
  infer_instance

private theorem reflectedGenerators_rlp (P : Products C) (G : MorphismProperty SSet.{u}) :
    (reflectedGenerators P G).rlp =
      fun _ _ p ↦ ∀ c : C, G.rlp (SimplicialPresheafDiagram.component p.hom c) := by
  ext X Y p
  constructor
  · intro hp c A B i hi
    let adj := (SimplicialPresheafDiagram.freeAdjunction c).comp (reflectionAdjunction P)
    exact (adj.hasLiftingProperty_iff i p).1
      (hp _ (ofHoms.mk ((c, ⟨Arrow.mk i, hi⟩) : C × G.toSet)))
  · intro hp A B i hi
    obtain ⟨⟨c, g⟩⟩ := hi
    let adj := (SimplicialPresheafDiagram.freeAdjunction c).comp (reflectionAdjunction P)
    exact (adj.hasLiftingProperty_iff (G.homFamily g) p).2 (hp c _ g.property)

private theorem reflectedHorns_rlp (P : Products C) :
    (reflectedGenerators P modelCategoryQuillen.J).rlp = fibrationClass P :=
  reflectedGenerators_rlp P modelCategoryQuillen.J

private local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem reflectedBoundaries_rlp (P : Products C) :
    (reflectedGenerators P modelCategoryQuillen.I).rlp =
      fibrationClass P ⊓ weakEquivalenceClass P := by
  have hi : modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  rw [reflectedGenerators_rlp, hi]
  ext X Y f
  exact forall_and

private theorem generatedWfs (P : Products C) (G : MorphismProperty (StrictDiagram P))
    [IsSmall.{u} G] :
    IsWeakFactorizationSystem G.rlp.llp G.rlp := by
  have := hasFunctorialFactorization_smallObject G
  refine ⟨rlp_llp_rlp _, rfl, ?_⟩
  rw [← weakSaturation_eq_llp_rlp_of_isLocallyPresentable]
  infer_instance

@[instance_reducible]
private def transferredModel (P : Products C)
    (acyclic : (fibrationClass P).llp ≤ weakEquivalenceClass P) :
    ModelCategory (StrictDiagram P) := by
  let : CategoryWithFibrations (StrictDiagram P) := ⟨fibrationClass P⟩
  let : CategoryWithWeakEquivalences (StrictDiagram P) := ⟨weakEquivalenceClass P⟩
  let : CategoryWithCofibrations (StrictDiagram P) :=
    ⟨(fibrationClass P ⊓ weakEquivalenceClass P).llp⟩
  have htriv : (fibrationClass P).llp = trivialCofibrations (StrictDiagram P) := by
    apply le_antisymm
    · exact le_inf (antitone_llp inf_le_left) acyclic
    · intro X Y f hf
      let G := reflectedGenerators P modelCategoryQuillen.J
      let := generatedWfs P G
      let d := factorizationData G.rlp.llp G.rlp f
      have hi : (fibrationClass P).llp d.i := by
        rw [← reflectedHorns_rlp]
        exact d.hi
      have hp : fibrationClass P d.p := by
        rw [← reflectedHorns_rlp]
        exact d.hp
      have hw : weakEquivalenceClass P d.p := (weakEquivalenceClass P).of_precomp d.i d.p
        (acyclic _ hi) (by rw [d.fac]; exact hf.2)
      have : HasLiftingProperty f d.p := hf.1 _ ⟨hp, hw⟩
      exact (fibrationClass P).llp.of_retract (RetractArrow.ofLeftLiftingProperty d.fac) hi
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let : IsWeakFactorizationSystem (cofibrations (StrictDiagram P))
      (trivialFibrations (StrictDiagram P)) := by
    change IsWeakFactorizationSystem (fibrationClass P ⊓ weakEquivalenceClass P).llp
      (fibrationClass P ⊓ weakEquivalenceClass P : MorphismProperty (StrictDiagram P))
    rw [← reflectedBoundaries_rlp]
    exact generatedWfs P _
  let : IsWeakFactorizationSystem (trivialCofibrations (StrictDiagram P))
      (fibrations (StrictDiagram P)) := by
    change IsWeakFactorizationSystem (trivialCofibrations (StrictDiagram P)) (fibrationClass P)
    rw [← htriv, ← reflectedHorns_rlp]
    exact generatedWfs P _
  let : (weakEquivalences (StrictDiagram P)).HasTwoOutOfThreeProperty :=
    weakEquivalenceClass_twoOfThree P
  exact ModelCategory.mk' _

/-! ### Pointwise `Ex∞` fibrant replacement on `StrictDiagram P` -/

section ExInfinityPostcompose

open LeanFormalizations.Quasicategories

private abbrev ExF : SSet.{u} ⥤ SSet.{u} := exInfinity
private abbrev exη : 𝟭 SSet.{u} ⟶ ExF.{u} := exInfinityUnit

private def exProdComp (A B : SSet.{u}) : ExF.obj (A ⊗ B) ⟶ ExF.obj A ⊗ ExF.obj B :=
  CartesianMonoidalCategory.lift (ExF.map (fst A B)) (ExF.map (snd A B))

private instance exProdComp_isIso (A B : SSet.{u}) : IsIso (exProdComp A B) := by
  have h1 : IsLimit (BinaryFan.mk (ExF.map (fst A B)) (ExF.map (snd A B))) :=
    (isLimitMapConeBinaryFanEquiv ExF (fst A B) (snd A B)).1
      (isLimitOfPreserves ExF (tensorProductIsBinaryProduct A B))
  let h2 := tensorProductIsBinaryProduct (ExF.obj A) (ExF.obj B)
  have heq : exProdComp A B = (h1.conePointUniqueUpToIso h2).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [exProdComp, lift_fst]
      exact (h1.conePointUniqueUpToIso_hom_comp h2 ⟨WalkingPair.left⟩).symm
    · simp only [exProdComp, lift_snd]
      exact (h1.conePointUniqueUpToIso_hom_comp h2 ⟨WalkingPair.right⟩).symm
  rw [heq]
  infer_instance

private def exProdIso (A B : SSet.{u}) : ExF.obj A ⊗ ExF.obj B ≅ ExF.obj (A ⊗ B) :=
  (asIso (exProdComp A B)).symm

@[reassoc]
private theorem exProdIso_hom_map_fst (A B : SSet.{u}) :
    (exProdIso A B).hom ≫ ExF.map (fst A B) = fst (ExF.obj A) (ExF.obj B) := by
  have h : (exProdIso A B).hom ≫ exProdComp A B = 𝟙 _ := (exProdIso A B).hom_inv_id
  simpa only [Category.assoc, exProdComp, lift_fst, Category.id_comp] using
    congrArg (· ≫ fst (ExF.obj A) (ExF.obj B)) h

@[reassoc]
private theorem exProdIso_hom_map_snd (A B : SSet.{u}) :
    (exProdIso A B).hom ≫ ExF.map (snd A B) = snd (ExF.obj A) (ExF.obj B) := by
  have h : (exProdIso A B).hom ≫ exProdComp A B = 𝟙 _ := (exProdIso A B).hom_inv_id
  simpa only [Category.assoc, exProdComp, lift_snd, Category.id_comp] using
    congrArg (· ≫ snd (ExF.obj A) (ExF.obj B)) h

private theorem exProdComp_natural {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    ExF.map (f ⊗ₘ g) ≫ exProdComp A' B' = exProdComp A B ≫ (ExF.map f ⊗ₘ ExF.map g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [exProdComp, Category.assoc, lift_fst, tensorHom_fst, ← ExF.map_comp,
      lift_fst_assoc]
  · simp only [exProdComp, Category.assoc, lift_snd, tensorHom_snd, ← ExF.map_comp,
      lift_snd_assoc]

@[reassoc]
private theorem exProdIso_hom_natural {A A' B B' : SSet.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    (ExF.map f ⊗ₘ ExF.map g) ≫ (exProdIso A' B').hom =
      (exProdIso A B).hom ≫ ExF.map (f ⊗ₘ g) := by
  rw [← cancel_mono (exProdComp A' B')]
  have h1 : (exProdIso A' B').hom ≫ exProdComp A' B' = 𝟙 _ := (exProdIso A' B').hom_inv_id
  have h2 : (exProdIso A B).hom ≫ exProdComp A B = 𝟙 _ := (exProdIso A B).hom_inv_id
  rw [Category.assoc, h1, Category.comp_id, Category.assoc, exProdComp_natural,
    ← Category.assoc, h2, Category.id_comp]

private theorem exEta_prod (A B : SSet.{u}) :
    exη.app (A ⊗ B) ≫ exProdComp A B = exη.app A ⊗ₘ exη.app B := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [exProdComp, Category.assoc, lift_fst, tensorHom_fst]
    exact (exη.naturality (fst A B)).symm
  · simp only [exProdComp, Category.assoc, lift_snd, tensorHom_snd]
    exact (exη.naturality (snd A B)).symm

@[reassoc]
private theorem exEta_tensor_prodIso (A B : SSet.{u}) :
    (exη.app A ⊗ₘ exη.app B) ≫ (exProdIso A B).hom = exη.app (A ⊗ B) := by
  rw [← exEta_prod A B, Category.assoc]
  have h : exProdComp A B ≫ (exProdIso A B).hom = 𝟙 _ := (exProdIso A B).inv_hom_id
  rw [h, Category.comp_id]

private def exTerminalUnit : IsTerminal (ExF.obj (𝟙_ SSet.{u})) :=
  isTerminalTensorUnit.isTerminalObj ExF

@[reassoc]
private theorem exProdIso_leftUnitor (A : SSet.{u}) :
    (λ_ (ExF.obj A)).inv ≫ (exη.app (𝟙_ SSet.{u}) ▷ ExF.obj A) ≫ (exProdIso (𝟙_ SSet.{u}) A).hom =
      ExF.map (λ_ A).inv := by
  rw [← cancel_mono (exProdComp (𝟙_ SSet.{u}) A)]
  have h : (exProdIso (𝟙_ SSet.{u}) A).hom ≫ exProdComp (𝟙_ SSet.{u}) A = 𝟙 _ :=
    (exProdIso (𝟙_ SSet.{u}) A).hom_inv_id
  rw [Category.assoc, Category.assoc, h, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · exact exTerminalUnit.hom_ext _ _
  · simp only [exProdComp, Category.assoc, lift_snd, whiskerRight_snd, ← ExF.map_comp]
    have h1 : (λ_ A).inv ≫ snd (𝟙_ SSet.{u}) A = 𝟙 A := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x; rfl
    have h2 : (λ_ (ExF.obj A)).inv ≫ snd (𝟙_ SSet.{u}) (ExF.obj A) = 𝟙 (ExF.obj A) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x; rfl
    change (λ_ (ExF.obj A)).inv ≫ snd (𝟙_ SSet.{u}) (ExF.obj A) = ExF.map ((λ_ A).inv ≫ snd _ A)
    rw [h1, h2, ExF.map_id]

@[reassoc]
private theorem exProdIso_assoc (A B D : SSet.{u}) :
    (α_ (ExF.obj A) (ExF.obj B) (ExF.obj D)).inv ≫
        ((exProdIso A B).hom ▷ ExF.obj D) ≫ (exProdIso (A ⊗ B) D).hom =
      (ExF.obj A ◁ (exProdIso B D).hom) ≫ (exProdIso A (B ⊗ D)).hom ≫
        ExF.map (α_ A B D).inv := by
  rw [← cancel_mono (exProdComp (A ⊗ B) D)]
  have htop : (exProdIso (A ⊗ B) D).hom ≫ exProdComp (A ⊗ B) D = 𝟙 _ :=
    (exProdIso (A ⊗ B) D).hom_inv_id
  rw [Category.assoc, Category.assoc, htop, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [exProdComp, Category.assoc, lift_fst]
    rw [← cancel_mono (exProdComp A B)]
    have hab : (exProdIso A B).hom ≫ exProdComp A B = 𝟙 _ := (exProdIso A B).hom_inv_id
    simp only [Category.assoc, whiskerRight_fst_assoc]
    rw [hab, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [exProdComp, Category.assoc, lift_fst, ← ExF.map_comp]
      have hL : (α_ (ExF.obj A) (ExF.obj B) (ExF.obj D)).inv ≫
          fst (ExF.obj A ⊗ ExF.obj B) (ExF.obj D) ≫ fst (ExF.obj A) (ExF.obj B) =
          fst (ExF.obj A) (ExF.obj B ⊗ ExF.obj D) := by simp
      have hR : (α_ A B D).inv ≫ fst (A ⊗ B) D ≫ fst A B = fst A (B ⊗ D) := by simp
      rw [hL, hR, exProdIso_hom_map_fst, whiskerLeft_fst]
    · simp only [exProdComp, Category.assoc, lift_snd, ← ExF.map_comp]
      have hL : (α_ (ExF.obj A) (ExF.obj B) (ExF.obj D)).inv ≫
          fst (ExF.obj A ⊗ ExF.obj B) (ExF.obj D) ≫ snd (ExF.obj A) (ExF.obj B) =
          snd (ExF.obj A) (ExF.obj B ⊗ ExF.obj D) ≫ fst (ExF.obj B) (ExF.obj D) := by simp
      have hR : (α_ A B D).inv ≫ fst (A ⊗ B) D ≫ snd A B = snd A (B ⊗ D) ≫ fst B D := by simp
      rw [hL, hR, ExF.map_comp, exProdIso_hom_map_snd_assoc, whiskerLeft_snd_assoc,
        exProdIso_hom_map_fst]
  · simp only [exProdComp, Category.assoc, lift_snd, whiskerRight_snd, ← ExF.map_comp]
    have hL : (α_ (ExF.obj A) (ExF.obj B) (ExF.obj D)).inv ≫
        snd (ExF.obj A ⊗ ExF.obj B) (ExF.obj D) =
        snd (ExF.obj A) (ExF.obj B ⊗ ExF.obj D) ≫ snd (ExF.obj B) (ExF.obj D) := by simp
    have hR : (α_ A B D).inv ≫ snd (A ⊗ B) D = snd A (B ⊗ D) ≫ snd B D := by simp
    rw [hL, hR, ExF.map_comp, exProdIso_hom_map_snd_assoc, whiskerLeft_snd_assoc,
      exProdIso_hom_map_snd]

private def exAction (X : SimplicialPresheafDiagram C) (x y : C) :
    (x ⟶[SSet.{u}] y) ⊗ ExF.obj (X.presheaf.value y) ⟶ ExF.obj (X.presheaf.value x) :=
  (exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y)) ≫
    (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
    ExF.map (X.presheaf.action x y)

private def exObj (X : SimplicialPresheafDiagram C) : SimplicialPresheafDiagram C :=
  ⟨SimplicialPresheaf.ofAction (fun c ↦ ExF.obj (X.presheaf.value c))
    (exAction X)
    (fun x ↦ by
      unfold exAction
      have hnat : eId SSet.{u} x ≫ exη.app (x ⟶[SSet.{u}] x) =
          exη.app (𝟙_ SSet.{u}) ≫ ExF.map (eId SSet.{u} x) :=
        exη.naturality (eId SSet.{u} x)
      have h1 : (ExF.map (eId SSet.{u} x) ▷ ExF.obj (X.presheaf.value x)) ≫
          (exProdIso (x ⟶[SSet.{u}] x) (X.presheaf.value x)).hom =
          (exProdIso (𝟙_ SSet.{u}) (X.presheaf.value x)).hom ≫
            ExF.map (eId SSet.{u} x ▷ X.presheaf.value x) := by
        simpa only [ExF.map_id, tensorHom_id] using
          exProdIso_hom_natural (eId SSet.{u} x) (𝟙 (X.presheaf.value x))
      calc (λ_ (ExF.obj (X.presheaf.value x))).inv ≫
            eId SSet.{u} x ▷ ExF.obj (X.presheaf.value x) ≫
            exη.app (x ⟶[SSet.{u}] x) ▷ ExF.obj (X.presheaf.value x) ≫
            (exProdIso (x ⟶[SSet.{u}] x) (X.presheaf.value x)).hom ≫
            ExF.map (X.presheaf.action x x)
          = ((λ_ (ExF.obj (X.presheaf.value x))).inv ≫
            exη.app (𝟙_ SSet.{u}) ▷ ExF.obj (X.presheaf.value x) ≫
            (exProdIso (𝟙_ SSet.{u}) (X.presheaf.value x)).hom) ≫
            ExF.map (eId SSet.{u} x ▷ X.presheaf.value x) ≫ ExF.map (X.presheaf.action x x) := by
              rw [← comp_whiskerRight_assoc, hnat, comp_whiskerRight_assoc]
              simp only [Category.assoc]
              congr 2
              rw [← Category.assoc (ExF.map _ ▷ _), h1, Category.assoc]
        _ = ExF.map ((λ_ (X.presheaf.value x)).inv ≫
            eId SSet.{u} x ▷ X.presheaf.value x ≫ X.presheaf.action x x) := by
              rw [exProdIso_leftUnitor, ← ExF.map_comp, ← ExF.map_comp]
        _ = 𝟙 _ := by rw [X.presheaf.action_id x, ExF.map_id])
    (fun x y z ↦ by
      unfold exAction
      have hcomp : eComp SSet.{u} x y z ≫ exη.app (x ⟶[SSet.{u}] z) =
          exη.app ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) ≫ ExF.map (eComp SSet.{u} x y z) :=
        exη.naturality (eComp SSet.{u} x y z)
      have hnat_comp : (ExF.map (eComp SSet.{u} x y z) ▷ ExF.obj (X.presheaf.value z)) ≫
          (exProdIso (x ⟶[SSet.{u}] z) (X.presheaf.value z)).hom =
          (exProdIso ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) (X.presheaf.value z)).hom ≫
            ExF.map (eComp SSet.{u} x y z ▷ X.presheaf.value z) := by
        simpa only [ExF.map_id, tensorHom_id] using
          exProdIso_hom_natural (eComp SSet.{u} x y z) (𝟙 (X.presheaf.value z))
      have hnat_act : (ExF.obj (x ⟶[SSet.{u}] y) ◁ ExF.map (X.presheaf.action y z)) ≫
          (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom =
          (exProdIso (x ⟶[SSet.{u}] y) ((y ⟶[SSet.{u}] z) ⊗ X.presheaf.value z)).hom ≫
            ExF.map ((x ⟶[SSet.{u}] y) ◁ X.presheaf.action y z) := by
        simpa only [ExF.map_id, id_tensorHom] using
          exProdIso_hom_natural (𝟙 (x ⟶[SSet.{u}] y)) (X.presheaf.action y z)
      have step1 : (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (ExF.obj (X.presheaf.value z))).inv ≫
          ((exη.app (x ⟶[SSet.{u}] y) ⊗ₘ exη.app (y ⟶[SSet.{u}] z)) ▷
            ExF.obj (X.presheaf.value z)) =
          (exη.app (x ⟶[SSet.{u}] y) ⊗ₘ
            (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
            (α_ (ExF.obj (x ⟶[SSet.{u}] y)) (ExF.obj (y ⟶[SSet.{u}] z))
              (ExF.obj (X.presheaf.value z))).inv := by
        have h := (associator_inv_naturality (exη.app (x ⟶[SSet.{u}] y))
          (exη.app (y ⟶[SSet.{u}] z)) (𝟙 (ExF.obj (X.presheaf.value z)))).symm
        simpa only [Functor.id_obj, tensorHom_id] using h
      have hact : (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (X.presheaf.value z)).inv ≫
          (eComp SSet.{u} x y z ▷ X.presheaf.value z) ≫ X.presheaf.action x z =
          ((x ⟶[SSet.{u}] y) ◁ X.presheaf.action y z) ≫ X.presheaf.action x y :=
        X.presheaf.action_comp x y z
      have mid : (α_ (ExF.obj (x ⟶[SSet.{u}] y)) (ExF.obj (y ⟶[SSet.{u}] z))
            (ExF.obj (X.presheaf.value z))).inv ≫
          ((exProdIso (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ▷ ExF.obj (X.presheaf.value z)) ≫
          (exProdIso ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) (X.presheaf.value z)).hom ≫
          ExF.map ((eComp SSet.{u} x y z ▷ X.presheaf.value z) ≫ X.presheaf.action x z) =
          (ExF.obj (x ⟶[SSet.{u}] y) ◁
            (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
          (exProdIso (x ⟶[SSet.{u}] y) ((y ⟶[SSet.{u}] z) ⊗ X.presheaf.value z)).hom ≫
          ExF.map (((x ⟶[SSet.{u}] y) ◁ X.presheaf.action y z) ≫ X.presheaf.action x y) := by
        rw [exProdIso_assoc_assoc, ← ExF.map_comp, hact]
      have htail : (exη.app (x ⟶[SSet.{u}] y) ⊗ₘ
              (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
            (ExF.obj (x ⟶[SSet.{u}] y) ◁
              (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
            (ExF.obj (x ⟶[SSet.{u}] y) ◁ ExF.map (X.presheaf.action y z)) =
            ((x ⟶[SSet.{u}] y) ◁ (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z) ≫
              (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom ≫
              ExF.map (X.presheaf.action y z))) ≫
            exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y) := by
        calc (exη.app (x ⟶[SSet.{u}] y) ⊗ₘ
                (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
              (ExF.obj (x ⟶[SSet.{u}] y) ◁
                (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
              (ExF.obj (x ⟶[SSet.{u}] y) ◁ ExF.map (X.presheaf.action y z))
            = ((x ⟶[SSet.{u}] y) ◁ (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
              (exη.app (x ⟶[SSet.{u}] y) ▷ _) ≫
              (ExF.obj (x ⟶[SSet.{u}] y) ◁
                (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
              (ExF.obj (x ⟶[SSet.{u}] y) ◁ ExF.map (X.presheaf.action y z)) := by
                rw [tensorHom_def']
                simp only [Category.assoc]
                rfl
          _ = ((x ⟶[SSet.{u}] y) ◁ (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
              ((x ⟶[SSet.{u}] y) ◁ (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
              (exη.app (x ⟶[SSet.{u}] y) ▷ _) ≫
              (ExF.obj (x ⟶[SSet.{u}] y) ◁ ExF.map (X.presheaf.action y z)) := by
                rw [← whisker_exchange_assoc]
                rfl
          _ = ((x ⟶[SSet.{u}] y) ◁ (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
              ((x ⟶[SSet.{u}] y) ◁ (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
              ((x ⟶[SSet.{u}] y) ◁ ExF.map (X.presheaf.action y z)) ≫
              (exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y)) := by
                rw [← whisker_exchange]
                rfl
          _ = _ := by
                simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      calc (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (ExF.obj (X.presheaf.value z))).inv ≫
            eComp SSet.{u} x y z ▷ ExF.obj (X.presheaf.value z) ≫
            exη.app (x ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z) ≫
            (exProdIso (x ⟶[SSet.{u}] z) (X.presheaf.value z)).hom ≫
            ExF.map (X.presheaf.action x z)
          = ((α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (ExF.obj (X.presheaf.value z))).inv ≫
            ((exη.app (x ⟶[SSet.{u}] y) ⊗ₘ exη.app (y ⟶[SSet.{u}] z)) ▷
              ExF.obj (X.presheaf.value z))) ≫
            ((exProdIso (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ▷ ExF.obj (X.presheaf.value z)) ≫
            (exProdIso ((x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) (X.presheaf.value z)).hom ≫
            ExF.map ((eComp SSet.{u} x y z ▷ X.presheaf.value z) ≫ X.presheaf.action x z) := by
              rw [← comp_whiskerRight_assoc, hcomp, ← exEta_tensor_prodIso,
                comp_whiskerRight_assoc, comp_whiskerRight_assoc, Category.assoc]
              congr 3
              rw [← Category.assoc (ExF.map _ ▷ _), hnat_comp, Category.assoc, ← ExF.map_comp]
        _ = (exη.app (x ⟶[SSet.{u}] y) ⊗ₘ
              (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z))) ≫
            (ExF.obj (x ⟶[SSet.{u}] y) ◁
              (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom) ≫
            (exProdIso (x ⟶[SSet.{u}] y) ((y ⟶[SSet.{u}] z) ⊗ X.presheaf.value z)).hom ≫
            ExF.map (((x ⟶[SSet.{u}] y) ◁ X.presheaf.action y z) ≫ X.presheaf.action x y) := by
              rw [step1, Category.assoc, mid]
        _ = ((x ⟶[SSet.{u}] y) ◁ (exη.app (y ⟶[SSet.{u}] z) ▷ ExF.obj (X.presheaf.value z) ≫
              (exProdIso (y ⟶[SSet.{u}] z) (X.presheaf.value z)).hom ≫
              ExF.map (X.presheaf.action y z))) ≫
            exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y) ≫
            (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
            ExF.map (X.presheaf.action x y) := by
              rw [ExF.map_comp, ← Category.assoc _ (ExF.map ((x ⟶[SSet.{u}] y) ◁ _)), ← hnat_act]
              simpa only [Category.assoc] using
                congrArg (· ≫ (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
                  ExF.map (X.presheaf.action x y)) htail)⟩

private def exMap {X Y : SimplicialPresheafDiagram C} (f : X ⟶ Y) : exObj X ⟶ exObj Y :=
  SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ ExF.map (SimplicialPresheafDiagram.component f c)) (fun x y ↦ by
      unfold exObj
      rw [SimplicialPresheaf.ofAction_action, SimplicialPresheaf.ofAction_action]
      unfold exAction
      have hnat : (ExF.obj (x ⟶[SSet.{u}] y) ◁ ExF.map (SimplicialPresheafDiagram.component f y)) ≫
          (exProdIso (x ⟶[SSet.{u}] y) (Y.presheaf.value y)).hom =
          (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
            ExF.map ((x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component f y) := by
        simpa only [ExF.map_id, id_tensorHom] using
          exProdIso_hom_natural (𝟙 (x ⟶[SSet.{u}] y)) (SimplicialPresheafDiagram.component f y)
      have hact : X.presheaf.action x y ≫ SimplicialPresheafDiagram.component f x =
          ((x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component f y) ≫ Y.presheaf.action x y := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨h, v⟩
        exact component_act f h v
      calc (exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y) ≫
              (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
              ExF.map (X.presheaf.action x y)) ≫
            ExF.map (SimplicialPresheafDiagram.component f x)
          = exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y) ≫
            (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
            ExF.map ((x ⟶[SSet.{u}] y) ◁ SimplicialPresheafDiagram.component f y ≫
              Y.presheaf.action x y) := by
              simp only [Category.assoc, ← ExF.map_comp, hact]
        _ = ((x ⟶[SSet.{u}] y) ◁ ExF.map (SimplicialPresheafDiagram.component f y)) ≫
            exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (Y.presheaf.value y) ≫
            (exProdIso (x ⟶[SSet.{u}] y) (Y.presheaf.value y)).hom ≫
            ExF.map (Y.presheaf.action x y) := by
              rw [ExF.map_comp, ← Category.assoc _ (ExF.map ((x ⟶[SSet.{u}] y) ◁ _)), ← hnat,
                ← Category.assoc, ← Category.assoc, ← whisker_exchange,
                Category.assoc, Category.assoc]
              rfl)

private theorem exMap_component {X Y : SimplicialPresheafDiagram C} (f : X ⟶ Y) (c : C) :
    SimplicialPresheafDiagram.component (exMap f) c =
      ExF.map (SimplicialPresheafDiagram.component f c) := by
  unfold exMap
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c

private def exUnit (X : SimplicialPresheafDiagram C) : X ⟶ exObj X :=
  SimplicialPresheaf.Transformation.ofAction (fun c ↦ exη.app (X.presheaf.value c)) (fun x y ↦ by
    unfold exObj
    rw [SimplicialPresheaf.ofAction_action]
    unfold exAction
    calc X.presheaf.action x y ≫ exη.app (X.presheaf.value x)
        = exη.app ((x ⟶[SSet.{u}] y) ⊗ X.presheaf.value y) ≫ ExF.map (X.presheaf.action x y) :=
          exη.naturality (X.presheaf.action x y)
      _ = (exη.app (x ⟶[SSet.{u}] y) ⊗ₘ exη.app (X.presheaf.value y)) ≫
            (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
            ExF.map (X.presheaf.action x y) :=
          (exEta_tensor_prodIso_assoc (x ⟶[SSet.{u}] y) (X.presheaf.value y)
            (ExF.map (X.presheaf.action x y))).symm
      _ = ((x ⟶[SSet.{u}] y) ◁ exη.app (X.presheaf.value y)) ≫
            exη.app (x ⟶[SSet.{u}] y) ▷ ExF.obj (X.presheaf.value y) ≫
            (exProdIso (x ⟶[SSet.{u}] y) (X.presheaf.value y)).hom ≫
            ExF.map (X.presheaf.action x y) := by
          rw [tensorHom_def', Category.assoc]
          rfl)

private theorem exUnit_component (X : SimplicialPresheafDiagram C) (c : C) :
    SimplicialPresheafDiagram.component (exUnit X) c = exη.app (X.presheaf.value c) := by
  unfold exUnit
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c

private theorem exObj_preservesProducts (P : Products C)
    (X : SimplicialPresheafDiagram C) (hX : Diagram.PreservesProducts P X) :
    Diagram.PreservesProducts P (exObj X) := by
  intro Y
  have hcomp_i (i : Fin Y.size) :
      Diagram.productComparison P (exObj X) Y ≫
        tupleProjection (fun j ↦ ExF.obj (X.presheaf.value (Y.obj j))) i =
      ExF.map (Diagram.productComparison P X Y ≫
        tupleProjection (fun j ↦ X.presheaf.value (Y.obj j)) i) := by
    have hX_i : Diagram.productComparison P X Y ≫
        tupleProjection (fun j ↦ X.presheaf.value (Y.obj j)) i =
        (λ_ (X.presheaf.value (P.obj Y))).inv ≫
          (P.ι Y i ▷ X.presheaf.value (P.obj Y)) ≫
          X.presheaf.action (Y.obj i) (P.obj Y) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro v; rfl
    have hFX_i : Diagram.productComparison P (exObj X) Y ≫
        tupleProjection (fun j ↦ ExF.obj (X.presheaf.value (Y.obj j))) i =
        (λ_ (ExF.obj (X.presheaf.value (P.obj Y)))).inv ≫
          (P.ι Y i ▷ ExF.obj (X.presheaf.value (P.obj Y))) ≫
          exAction X (Y.obj i) (P.obj Y) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro v
      change ((exObj X).presheaf.action (Y.obj i) (P.obj Y)).app n ⟨(P.ι Y i).app n PUnit.unit, v⟩ = _
      unfold exObj
      rw [SimplicialPresheaf.ofAction_action]
      rfl
    rw [hFX_i, hX_i]
    unfold exAction
    have hnat_ι : P.ι Y i ≫ exη.app (Y.obj i ⟶[SSet.{u}] P.obj Y) =
        exη.app (𝟙_ SSet.{u}) ≫ ExF.map (P.ι Y i) := exη.naturality (P.ι Y i)
    have hnat : (ExF.map (P.ι Y i) ▷ ExF.obj (X.presheaf.value (P.obj Y))) ≫
        (exProdIso (Y.obj i ⟶[SSet.{u}] P.obj Y) (X.presheaf.value (P.obj Y))).hom =
        (exProdIso (𝟙_ SSet.{u}) (X.presheaf.value (P.obj Y))).hom ≫
          ExF.map (P.ι Y i ▷ X.presheaf.value (P.obj Y)) := by
      simpa only [ExF.map_id, tensorHom_id] using
        exProdIso_hom_natural (P.ι Y i) (𝟙 (X.presheaf.value (P.obj Y)))
    calc (λ_ (ExF.obj (X.presheaf.value (P.obj Y)))).inv ≫
          P.ι Y i ▷ ExF.obj (X.presheaf.value (P.obj Y)) ≫
          exη.app (Y.obj i ⟶[SSet.{u}] P.obj Y) ▷ ExF.obj (X.presheaf.value (P.obj Y)) ≫
          (exProdIso (Y.obj i ⟶[SSet.{u}] P.obj Y) (X.presheaf.value (P.obj Y))).hom ≫
          ExF.map (X.presheaf.action (Y.obj i) (P.obj Y))
        = ((λ_ (ExF.obj (X.presheaf.value (P.obj Y)))).inv ≫
          exη.app (𝟙_ SSet.{u}) ▷ ExF.obj (X.presheaf.value (P.obj Y)) ≫
          (exProdIso (𝟙_ SSet.{u}) (X.presheaf.value (P.obj Y))).hom) ≫
          ExF.map (P.ι Y i ▷ X.presheaf.value (P.obj Y)) ≫
          ExF.map (X.presheaf.action (Y.obj i) (P.obj Y)) := by
            rw [← comp_whiskerRight_assoc, hnat_ι, comp_whiskerRight_assoc]
            simp only [Category.assoc]
            congr 2
            rw [← Category.assoc (ExF.map _ ▷ _), hnat, Category.assoc]
      _ = ExF.map ((λ_ (X.presheaf.value (P.obj Y))).inv ≫
          P.ι Y i ▷ X.presheaf.value (P.obj Y) ≫ X.presheaf.action (Y.obj i) (P.obj Y)) := by
            rw [exProdIso_leftUnitor, ← ExF.map_comp, ← ExF.map_comp]
  let hlim₁ : IsLimit (ExF.mapCone (Fan.mk (tuple fun i ↦ X.presheaf.value (Y.obj i))
      (tupleProjection fun i ↦ X.presheaf.value (Y.obj i)))) :=
    isLimitOfPreserves ExF (tupleIsLimit fun i ↦ X.presheaf.value (Y.obj i))
  let hlim₁' := (isLimitMapConeFanMkEquiv ExF (fun i ↦ X.presheaf.value (Y.obj i))
      (tupleProjection fun i ↦ X.presheaf.value (Y.obj i))).1 hlim₁
  let hlim₂ := tupleIsLimit (fun i ↦ ExF.obj (X.presheaf.value (Y.obj i)))
  let e : ExF.obj (tuple fun i ↦ X.presheaf.value (Y.obj i)) ≅
      tuple (fun i ↦ ExF.obj (X.presheaf.value (Y.obj i))) :=
    hlim₁'.conePointUniqueUpToIso hlim₂
  have hfac : Diagram.productComparison P (exObj X) Y =
      ExF.map (Diagram.productComparison P X Y) ≫ e.hom := by
    apply hlim₂.hom_ext
    rintro ⟨i⟩
    have he : e.hom ≫ tupleProjection (fun j ↦ ExF.obj (X.presheaf.value (Y.obj j))) i =
        ExF.map (tupleProjection (fun j ↦ X.presheaf.value (Y.obj j)) i) :=
      hlim₁'.conePointUniqueUpToIso_hom_comp hlim₂ ⟨i⟩
    change Diagram.productComparison P (exObj X) Y ≫
        tupleProjection (fun j ↦ ExF.obj (X.presheaf.value (Y.obj j))) i =
      (ExF.map (Diagram.productComparison P X Y) ≫ e.hom) ≫
        tupleProjection (fun j ↦ ExF.obj (X.presheaf.value (Y.obj j))) i
    rw [Category.assoc, he, ← ExF.map_comp]
    exact hcomp_i i
  have : IsIso (Diagram.productComparison P X Y) := hX Y
  rw [hfac]
  infer_instance

end ExInfinityPostcompose

open LeanFormalizations.Quasicategories

private def terminalStrictDiagram (P : Products C) : StrictDiagram P :=
  ⟨⟨SimplicialPresheaf.ofAction (fun _ ↦ ⊤_ SSet.{u})
      (fun _ _ ↦ terminalIsTerminal.from _)
      (fun _ ↦ terminalIsTerminal.hom_ext _ _)
      (fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _)⟩,
    fun X ↦ by
      have ht : IsTerminal (tuple (fun _ : Fin X.size ↦ ⊤_ SSet.{u})) :=
        IsTerminal.ofUniqueHom (fun S ↦ tupleLift fun _ ↦ terminalIsTerminal.from S)
          (fun S f ↦ (tupleIsLimit _).hom_ext fun ⟨i⟩ ↦ terminalIsTerminal.hom_ext _ _)
      have e : (⊤_ SSet.{u}) ≅ tuple (fun _ : Fin X.size ↦ ⊤_ SSet.{u}) :=
        terminalIsTerminal.uniqueUpToIso ht
      have h : Diagram.productComparison P
          ⟨SimplicialPresheaf.ofAction (fun _ ↦ ⊤_ SSet.{u})
            (fun _ _ ↦ terminalIsTerminal.from _)
            (fun _ ↦ terminalIsTerminal.hom_ext _ _)
            (fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _)⟩ X = e.hom :=
        ht.hom_ext _ _
      rw [h]
      infer_instance⟩

private def toTerminalStrict (P : Products C) (X : StrictDiagram P) :
    X ⟶ terminalStrictDiagram P :=
  ObjectProperty.homMk
    (SimplicialPresheaf.Transformation.ofAction (fun _ ↦ terminalIsTerminal.from _)
      (fun _ _ ↦ terminalIsTerminal.hom_ext _ _))

private theorem toTerminalStrict_hom_ext (P : Products C) {X : StrictDiagram P}
    (f g : X ⟶ terminalStrictDiagram P) : f = g := by
  apply ObjectProperty.hom_ext
  apply SimplicialPresheafDiagram.hom_ext
  intro c
  exact terminalIsTerminal.hom_ext _ _

private def replaceStrictObj (P : Products C) (X : StrictDiagram P) : StrictDiagram P :=
  ⟨exObj X.obj, exObj_preservesProducts P X.obj X.property⟩

private def replaceStrictMap (P : Products C) {X Y : StrictDiagram P} (f : X ⟶ Y) :
    replaceStrictObj P X ⟶ replaceStrictObj P Y :=
  ObjectProperty.homMk (exMap f.hom)

private def replaceStrictUnit (P : Products C) (X : StrictDiagram P) :
    X ⟶ replaceStrictObj P X :=
  ObjectProperty.homMk (exUnit X.obj)

private def pathStrictObj (P : Products C) (X : StrictDiagram P) : StrictDiagram P :=
  ((cotensor P).obj (op (Δ[1] : SSet.{u}))).obj X

private def constantPathDiag (X : SimplicialPresheafDiagram C) :
    X ⟶ SimplicialPresheafDiagram.cotensorObject Δ[1] X :=
  SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ SimplicialMappingPath.constantPath (X.presheaf.value c)) (fun x y ↦ by
      change X.presheaf.action x y ≫ SimplicialMappingPath.constantPath _ =
        ((x ⟶[SSet.{u}] y) ◁ SimplicialMappingPath.constantPath _) ≫
          (SimplicialPresheafDiagram.cotensorObject Δ[1] X).presheaf.action x y
      rw [SimplicialPresheafDiagram.cotensorObject_action]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨k, h, v⟩
      change ((ihom.ev Δ[1]).app (X.presheaf.value x)).app n
          ⟨k, (SimplicialMappingPath.constantPath _).app n ((X.presheaf.action x y).app n ⟨h, v⟩)⟩ =
        ((ihom.ev Δ[1]).app (X.presheaf.value x)).app n
          ⟨k, (SimplicialPresheafDiagram.powerAction Δ[1] X x y).app n
            ⟨h, (SimplicialMappingPath.constantPath _).app n v⟩⟩
      rw [SimplicialPresheafDiagram.powerAction_eval]
      have hconst (A : SSet.{u}) (a : A.obj n) :
          ((ihom.ev Δ[1]).app A).app n ⟨k, (SimplicialMappingPath.constantPath A).app n a⟩ = a := by
        have h := NatTrans.congr_app
          (MonoidalClosed.whiskerLeft_curry_ihom_ev_app (Δ[1] : SSet.{u}) A (snd Δ[1] A)) n
        exact ConcreteCategory.congr_hom h ⟨k, a⟩
      rw [hconst, hconst])

private theorem constantPathDiag_component (X : SimplicialPresheafDiagram C) (c : C) :
    SimplicialPresheafDiagram.component (constantPathDiag X) c =
      SimplicialMappingPath.constantPath (X.presheaf.value c) := by
  unfold constantPathDiag
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c

private def endpointsDiag (X : SimplicialPresheafDiagram C) :
    SimplicialPresheafDiagram.cotensorObject Δ[1] X ⟶ squareObj X :=
  SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ arrowEndpoints (X.presheaf.value c)) (fun x y ↦ by
      change (SimplicialPresheafDiagram.cotensorObject Δ[1] X).presheaf.action x y ≫
          arrowEndpoints _ =
        ((x ⟶[SSet.{u}] y) ◁ arrowEndpoints _) ≫ (squareObj X).presheaf.action x y
      rw [SimplicialPresheafDiagram.cotensorObject_action]
      unfold squareObj
      rw [SimplicialPresheaf.ofAction_action]
      have hep (i : Fin 2) :
          SimplicialPresheafDiagram.powerAction Δ[1] X x y ≫
            arrowEndpoint (X.presheaf.value x) i =
          ((x ⟶[SSet.{u}] y) ◁ arrowEndpoint (X.presheaf.value y) i) ≫
            X.presheaf.action x y := by
        rw [SimplicialPresheafDiagram.powerAction, curry_arrowEndpoint i]
        unfold SimplicialPresheafDiagram.powerActionTranspose
        rw [← Category.assoc]
        congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [arrowEndpoints, Category.assoc, lift_fst]
        exact hep 0
      · simp only [arrowEndpoints, Category.assoc, lift_snd]
        exact hep 1)

private theorem endpointsDiag_component (X : SimplicialPresheafDiagram C) (c : C) :
    SimplicialPresheafDiagram.component (endpointsDiag X) c =
      arrowEndpoints (X.presheaf.value c) := by
  unfold endpointsDiag
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c

private def pairDiag {X Y : SimplicialPresheafDiagram C} (l r : X ⟶ Y) :
    X ⟶ squareObj Y :=
  SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ CartesianMonoidalCategory.lift
      (SimplicialPresheafDiagram.component l c)
      (SimplicialPresheafDiagram.component r c))
    (fun x y ↦ by
      unfold squareObj
      rw [SimplicialPresheaf.ofAction_action]
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨h, v⟩
      exact Prod.ext (component_act l h v) (component_act r h v))

private theorem pairDiag_component {X Y : SimplicialPresheafDiagram C} (l r : X ⟶ Y) (c : C) :
    SimplicialPresheafDiagram.component (pairDiag l r) c =
      CartesianMonoidalCategory.lift
        (SimplicialPresheafDiagram.component l c)
        (SimplicialPresheafDiagram.component r c) := by
  unfold pairDiag
  exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ c

private def constantPathStrict (P : Products C) (X : StrictDiagram P) :
    X ⟶ pathStrictObj P X :=
  ObjectProperty.homMk (constantPathDiag X.obj)

private def endpointsStrict (P : Products C) (X : StrictDiagram P) :
    pathStrictObj P X ⟶ squareStrictObj P X :=
  ObjectProperty.homMk (endpointsDiag X.obj)

private def pairStrict (P : Products C) {X Y : StrictDiagram P} (l r : X ⟶ Y) :
    X ⟶ squareStrictObj P Y :=
  ObjectProperty.homMk (pairDiag l.hom r.hom)

private theorem replaceStrictMap_component (P : Products C) {X Y : StrictDiagram P}
    (f : X ⟶ Y) (c : C) :
    SimplicialPresheafDiagram.component (replaceStrictMap P f).hom c =
      exInfinity.map (SimplicialPresheafDiagram.component f.hom c) :=
  exMap_component f.hom c

private theorem replaceStrictUnit_component (P : Products C) (X : StrictDiagram P) (c : C) :
    SimplicialPresheafDiagram.component (replaceStrictUnit P X).hom c =
      exInfinityUnit.app (X.obj.presheaf.value c) :=
  exUnit_component X.obj c

private theorem constantPathStrict_component (P : Products C) (X : StrictDiagram P) (c : C) :
    SimplicialPresheafDiagram.component (constantPathStrict P X).hom c =
      SimplicialMappingPath.constantPath (X.obj.presheaf.value c) :=
  constantPathDiag_component X.obj c

private theorem endpointsStrict_component (P : Products C) (X : StrictDiagram P) (c : C) :
    SimplicialPresheafDiagram.component (endpointsStrict P X).hom c =
      arrowEndpoints (X.obj.presheaf.value c) :=
  endpointsDiag_component X.obj c

private theorem pairStrict_component (P : Products C) {X Y : StrictDiagram P}
    (l r : X ⟶ Y) (c : C) :
    SimplicialPresheafDiagram.component (pairStrict P l r).hom c =
      CartesianMonoidalCategory.lift
        (SimplicialPresheafDiagram.component l.hom c)
        (SimplicialPresheafDiagram.component r.hom c) :=
  pairDiag_component l.hom r.hom c

/-- A map of strictly product-preserving simplicial diagrams with the LLP against all pointwise
Kan fibrations is a pointwise geometric weak equivalence. -/
private theorem transferAcyclic (P : Products C) :
    (fibrationClass P).llp ≤ weakEquivalenceClass P := by
  intro X Y i hi
  have hterminal : fibrationClass P (toTerminalStrict P (replaceStrictObj P X)) := by
    intro c
    let := kanComplex_exInfinity (X.obj.presheaf.value c)
    change modelCategoryQuillen.J.rlp
      (SimplicialPresheafDiagram.component (toTerminalStrict P (replaceStrictObj P X)).hom c)
    have hcomp : SimplicialPresheafDiagram.component
        (toTerminalStrict P (replaceStrictObj P X)).hom c =
        terminalIsTerminal.from (exInfinity.obj (X.obj.presheaf.value c)) :=
      terminalIsTerminal.hom_ext _ _
    rw [hcomp]
    apply (modelCategoryQuillen.fibration_iff _).1
    change Fibration (terminal.from (exInfinity.obj (X.obj.presheaf.value c)))
    infer_instance
  let first : CommSq (replaceStrictUnit P X) i
      (toTerminalStrict P (replaceStrictObj P X)) (toTerminalStrict P Y) :=
    ⟨toTerminalStrict_hom_ext P _ _⟩
  obtain ⟨fill⟩ := ((hi _ hterminal).sq_hasLift first).exists_lift
  let r := fill.l
  have hr : i ≫ r = replaceStrictUnit P X := fill.fac_left
  let l := r ≫ replaceStrictMap P i
  let g := replaceStrictUnit P Y
  have hr_comp (c : C) :
      SimplicialPresheafDiagram.component i.hom c ≫
        SimplicialPresheafDiagram.component r.hom c =
        exInfinityUnit.app (X.obj.presheaf.value c) := by
    have h := congrArg (fun f : X ⟶ replaceStrictObj P X ↦
      SimplicialPresheafDiagram.component f.hom c) hr
    change SimplicialPresheafDiagram.component (i.hom ≫ r.hom) c =
      SimplicialPresheafDiagram.component (replaceStrictUnit P X).hom c at h
    rw [SimplicialPresheafDiagram.component_comp, replaceStrictUnit_component] at h
    exact h
  have l_comp (c : C) :
      SimplicialPresheafDiagram.component l.hom c =
        SimplicialPresheafDiagram.component r.hom c ≫
          exInfinity.map (SimplicialPresheafDiagram.component i.hom c) := by
    change SimplicialPresheafDiagram.component (r.hom ≫ (replaceStrictMap P i).hom) c = _
    rw [SimplicialPresheafDiagram.component_comp, replaceStrictMap_component]
  have g_comp (c : C) :
      SimplicialPresheafDiagram.component g.hom c =
        exInfinityUnit.app (Y.obj.presheaf.value c) :=
    replaceStrictUnit_component P Y c
  have agree (c : C) :
      SimplicialPresheafDiagram.component i.hom c ≫ SimplicialPresheafDiagram.component l.hom c =
      SimplicialPresheafDiagram.component i.hom c ≫ SimplicialPresheafDiagram.component g.hom c := by
    rw [l_comp c, g_comp c, ← Category.assoc, hr_comp c]
    exact (exInfinityUnit.naturality (SimplicialPresheafDiagram.component i.hom c)).symm
  let second : CommSq (i ≫ g ≫ constantPathStrict P (replaceStrictObj P Y))
      i (endpointsStrict P (replaceStrictObj P Y)) (pairStrict P l g) :=
    ⟨by
      apply ObjectProperty.hom_ext
      apply SimplicialPresheafDiagram.hom_ext
      intro c
      change SimplicialPresheafDiagram.component
          ((i.hom ≫ g.hom ≫ (constantPathStrict P (replaceStrictObj P Y)).hom) ≫
            (endpointsStrict P (replaceStrictObj P Y)).hom) c =
        SimplicialPresheafDiagram.component (i.hom ≫ (pairStrict P l g).hom) c
      rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
        SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
        constantPathStrict_component, endpointsStrict_component, pairStrict_component]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, arrowEndpoints, lift_fst,
          SimplicialMappingPath.constantPath_endpoint, Category.comp_id]
        exact (agree c).symm
      · simp only [Category.assoc, arrowEndpoints, lift_snd,
          SimplicialMappingPath.constantPath_endpoint, Category.comp_id]⟩
  have hendpoints : fibrationClass P (endpointsStrict P (replaceStrictObj P Y)) := by
    intro c
    let := kanComplex_exInfinity (Y.obj.presheaf.value c)
    change modelCategoryQuillen.J.rlp
      (SimplicialPresheafDiagram.component (endpointsStrict P (replaceStrictObj P Y)).hom c)
    rw [endpointsStrict_component]
    exact (modelCategoryQuillen.fibration_iff _).1
      (fibration_arrowEndpoints (exInfinity.obj (Y.obj.presheaf.value c)))
  obtain ⟨liftedPath⟩ := ((hi _ hendpoints).sq_hasLift second).exists_lift
  intro c
  let h : Y.obj.presheaf.value c ⟶
      SimplicialMappingPath.paths (exInfinity.obj (Y.obj.presheaf.value c)) :=
    SimplicialPresheafDiagram.component liftedPath.l.hom c
  let f₀ : Y.obj.presheaf.value c ⟶ exInfinity.obj (Y.obj.presheaf.value c) :=
    SimplicialPresheafDiagram.component l.hom c
  let f₁ : Y.obj.presheaf.value c ⟶ exInfinity.obj (Y.obj.presheaf.value c) :=
    SimplicialPresheafDiagram.component g.hom c
  have hpair : h ≫ arrowEndpoints (exInfinity.obj (Y.obj.presheaf.value c)) =
      CartesianMonoidalCategory.lift f₀ f₁ := by
    have hp := congrArg (fun f : Y ⟶ squareStrictObj P (replaceStrictObj P Y) ↦
      SimplicialPresheafDiagram.component f.hom c) liftedPath.fac_right
    change SimplicialPresheafDiagram.component
        (liftedPath.l.hom ≫ (endpointsStrict P (replaceStrictObj P Y)).hom) c =
      SimplicialPresheafDiagram.component (pairStrict P l g).hom c at hp
    rw [SimplicialPresheafDiagram.component_comp, endpointsStrict_component,
      pairStrict_component] at hp
    exact hp
  have h₀ : h ≫ arrowEndpoint _ 0 = f₀ := by
    simpa only [Category.assoc, arrowEndpoints, lift_fst]
      using congrArg (· ≫ fst _ _) hpair
  have h₁ : h ≫ arrowEndpoint _ 1 = f₁ := by
    simpa only [Category.assoc, arrowEndpoints, lift_snd]
      using congrArg (· ≫ snd _ _) hpair
  refine ProductPreservingDiagramModel.geom_of_extension_and_homotopy
    (SimplicialPresheafDiagram.component i.hom c)
    (SimplicialPresheafDiagram.component r.hom c)
    (hr_comp c) ?_
  have hf₀ : f₀ = SimplicialPresheafDiagram.component r.hom c ≫
      exInfinity.map (SimplicialPresheafDiagram.component i.hom c) := l_comp c
  have hf₁ : f₁ = exInfinityUnit.app (Y.obj.presheaf.value c) := g_comp c
  rw [← hf₀, ← hf₁]
  refine simplicialHomotopyOfCylinder
    ((β_ (Y.obj.presheaf.value c) (Δ[1] : SSet.{u})).hom ≫ uncurry h) ?_ ?_
  · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact h₀
  · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    exact h₁

/-- The transferred model structure on strictly finite-product-preserving simplicial diagrams,
generalizing HTT Proposition 5.5.9.1 to small simplicial categories. -/
@[instance_reducible] def modelCategory (P : Products C) : ModelCategory (StrictDiagram P) :=
  transferredModel P (transferAcyclic P)

/-- The weak equivalences of `StrictDiagram P` are the pointwise geometric weak equivalences. -/
theorem weakEquivalences_eq (P : Products C) :
    letI := modelCategory P
    weakEquivalences (StrictDiagram P) = weakEquivalenceClass P := by
  rfl

/-- The fibrations of `StrictDiagram P` are the pointwise Kan fibrations. -/
theorem fibrations_eq (P : Products C) :
    letI := modelCategory P
    fibrations (StrictDiagram P) = fibrationClass P := by
  rfl

/-- A morphism of strictly product-preserving simplicial diagrams is a weak equivalence iff each
component is a weak homotopy equivalence of simplicial sets. -/
theorem weakEquivalences_iff (P : Products C) {X Y : StrictDiagram P} (p : X ⟶ Y) :
    letI := modelCategory P
    weakEquivalences (StrictDiagram P) p ↔
      ∀ c : C, simplicialGeometricWeakEquivalences (SimplicialPresheafDiagram.component p.hom c) :=
  Iff.of_eq (congrArg (fun Q : MorphismProperty (StrictDiagram P) ↦ Q p) (weakEquivalences_eq P))

/-- A morphism of strictly product-preserving simplicial diagrams is a fibration iff each
component is a Kan fibration of simplicial sets. -/
theorem fibrations_iff (P : Products C) {X Y : StrictDiagram P} (p : X ⟶ Y) :
    letI := modelCategory P
    fibrations (StrictDiagram P) p ↔
      ∀ c : C, modelCategoryQuillen.J.rlp (SimplicialPresheafDiagram.component p.hom c) :=
  Iff.of_eq (congrArg (fun Q : MorphismProperty (StrictDiagram P) ↦ Q p) (fibrations_eq P))

/-- The transferred model structure on `StrictDiagram P` is combinatorial. -/
theorem isCombinatorialModelCategory (P : Products C) :
    letI := modelCategory P
    IsCombinatorialModelCategory.{u} (StrictDiagram P) := by
  let := modelCategory P
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  have hI : (reflectedGenerators P modelCategoryQuillen.I).rlp =
      trivialFibrations (StrictDiagram P) := by
    rw [trivialFibrations, fibrations_eq, weakEquivalences_eq]
    exact reflectedBoundaries_rlp P
  have hJ : (reflectedGenerators P modelCategoryQuillen.J).rlp =
      fibrations (StrictDiagram P) := by
    rw [fibrations_eq]
    exact reflectedHorns_rlp P
  exact IsCombinatorialModelCategory.of_rlp hI hJ

end Transfer

section SimplicialStructure

variable {C : SmallSimplicialCategory.{u}}

attribute [local instance] SimplicialPresheafDiagram.simplicialEnrichment

/-- `SimplicialPresheafDiagram C` as a simplicially enriched ordinary category, extending
`SimplicialPresheafDiagram.simplicialEnrichment C` with `enrichedUnitHomEquiv`. -/
@[expose, instance_reducible] def diagramEnrichedOrdinaryCategory
    (C : SmallSimplicialCategory.{u}) :
    EnrichedOrdinaryCategory SSet.{u} (SimplicialPresheafDiagram C) where
  toEnrichedCategory := SimplicialPresheafDiagram.simplicialEnrichment C
  homEquiv {F G} := SimplicialPresheafDiagram.enrichedUnitHomEquiv F G
  homEquiv_id F := by
    apply (globalSimplexEquiv _).injective
    have h1 : globalSimplexEquiv _ (SimplicialPresheafDiagram.enrichedUnitHomEquiv F F (𝟙 F)) =
        SimplicialPresheafDiagram.zeroHomEquiv F F (𝟙 F) :=
      Equiv.apply_symm_apply _ _
    rw [h1]
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    change fst (F.presheaf.value x) Δ[0] ≫ SimplicialPresheafDiagram.component (𝟙 F) x = _
    rw [SimplicialPresheafDiagram.component_id, Category.comp_id]
    rfl
  homEquiv_comp {F G H} f g := by
    apply (globalSimplexEquiv _).injective
    have h1 : globalSimplexEquiv _
        (SimplicialPresheafDiagram.enrichedUnitHomEquiv F H (f ≫ g)) =
        SimplicialPresheafDiagram.zeroHomEquiv F H (f ≫ g) :=
      Equiv.apply_symm_apply _ _
    rw [h1]
    have hpair : globalSimplexEquiv _ ((λ_ (𝟙_ SSet.{u})).inv ≫
        (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f ⊗ₘ
          SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g)) =
        (SimplicialPresheafDiagram.zeroHomEquiv F G f,
          SimplicialPresheafDiagram.zeroHomEquiv G H g) := by
      apply Prod.ext
      · have hf := globalSimplexEquiv_comp ((λ_ (𝟙_ SSet.{u})).inv ≫
            (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f ⊗ₘ
              SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g)) (fst _ _)
        have hfst : (λ_ (𝟙_ SSet.{u})).inv ≫
            (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f ⊗ₘ
              SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g) ≫ fst _ _ =
            SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f := by
          rw [tensorHom_fst, ← Category.assoc]
          have : (λ_ (𝟙_ SSet.{u})).inv ≫ fst (𝟙_ SSet.{u}) (𝟙_ SSet.{u}) = 𝟙 _ :=
            isTerminalTensorUnit.hom_ext _ _
          rw [this, Category.id_comp]
        rw [Category.assoc, hfst] at hf
        exact hf.symm.trans (Equiv.apply_symm_apply _ _)
      · have hg := globalSimplexEquiv_comp ((λ_ (𝟙_ SSet.{u})).inv ≫
            (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f ⊗ₘ
              SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g)) (snd _ _)
        have hsnd : (λ_ (𝟙_ SSet.{u})).inv ≫
            (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f ⊗ₘ
              SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g) ≫ snd _ _ =
            SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g := by
          rw [tensorHom_snd, ← Category.assoc]
          have : (λ_ (𝟙_ SSet.{u})).inv ≫ snd (𝟙_ SSet.{u}) (𝟙_ SSet.{u}) = 𝟙 _ :=
            isTerminalTensorUnit.hom_ext _ _
          rw [this, Category.id_comp]
        rw [Category.assoc, hsnd] at hg
        exact hg.symm.trans (Equiv.apply_symm_apply _ _)
    have hcomp : globalSimplexEquiv _ ((λ_ (𝟙_ SSet.{u})).inv ≫
        (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f ⊗ₘ
          SimplicialPresheafDiagram.enrichedUnitHomEquiv G H g) ≫
          eComp SSet.{u} F G H) =
        (SimplicialPresheafDiagram.zeroHomEquiv F G f).comp
          (SimplicialPresheafDiagram.zeroHomEquiv G H g) := by
      rw [← Category.assoc, globalSimplexEquiv_comp, hpair]
      rfl
    rw [hcomp]
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    change fst (F.presheaf.value x) Δ[0] ≫ SimplicialPresheafDiagram.component (f ≫ g) x =
      CartesianMonoidalCategory.lift
        (fst (F.presheaf.value x) Δ[0] ≫ SimplicialPresheafDiagram.component f x) (snd _ _) ≫
        fst (G.presheaf.value x) Δ[0] ≫ SimplicialPresheafDiagram.component g x
    rw [SimplicialPresheafDiagram.component_comp, lift_fst_assoc, Category.assoc]

attribute [local instance 1200] diagramEnrichedOrdinaryCategory

/-- The inherited simplicial enrichment on the full subcategory `StrictDiagram P`. -/
@[expose, instance_reducible] def strictDiagramEnrichment (P : Products C) :
    EnrichedOrdinaryCategory SSet.{u} (StrictDiagram P) :=
  inferInstance

attribute [instance 1100] strictDiagramEnrichment

private def tensorCotensor (P : Products C) : (tensor P).flip ⊣₂ cotensor P := by
  let amb := SimplicialPresheafDiagram.tensorCotensorAdjunction C
  let fiber (K : SSet.{u}) :
      ((tensor P).flip.obj K) ⊣ ((cotensor P).obj (op K)) :=
    Adjunction.mkOfHomEquiv
      { homEquiv X Y :=
          (((reflectionAdjunction P).homEquiv
            (SimplicialPresheafDiagram.tensorObject X.obj K) Y).trans
            ((amb.adj K).homEquiv X.obj Y.obj)).trans
            ((strictPredicate P).fullyFaithfulι.homEquiv (X := X)
              (Y := ((cotensor P).obj (op K)).obj Y)).symm
        homEquiv_naturality_left_symm := by
          intro X X' Y f g
          change ((reflectionAdjunction P).homEquiv
              (SimplicialPresheafDiagram.tensorObject X.obj K) Y).symm
              (((amb.adj K).homEquiv X.obj Y.obj).symm (f.hom ≫ g.hom)) =
            (reflection P).map (SimplicialPresheafDiagram.tensorMap f.hom (𝟙 K)) ≫
              ((reflectionAdjunction P).homEquiv
                (SimplicialPresheafDiagram.tensorObject X'.obj K) Y).symm
                (((amb.adj K).homEquiv X'.obj Y.obj).symm g.hom)
          rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm]
          rfl
        homEquiv_naturality_right := by
          intro X Y Y' f g
          apply (strictPredicate P).fullyFaithfulι.map_injective
          change ((amb.adj K).homEquiv X.obj Y'.obj)
              ((reflectionAdjunction P).homEquiv
                (SimplicialPresheafDiagram.tensorObject X.obj K) Y' (f ≫ g)) =
            ((amb.adj K).homEquiv X.obj Y.obj)
              ((reflectionAdjunction P).homEquiv
                (SimplicialPresheafDiagram.tensorObject X.obj K) Y f) ≫
              SimplicialPresheafDiagram.cotensorMap (𝟙 K) g.hom
          rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
          rfl }
  refine ParametrizedAdjunction.mk' fiber ?_
  intro K L φ X Y g
  apply (strictPredicate P).fullyFaithfulι.map_injective
  simp only [fiber, Adjunction.mkOfHomEquiv_homEquiv]
  change ((amb.adj K).homEquiv X.obj Y.obj)
      ((reflectionAdjunction P).homEquiv
        (SimplicialPresheafDiagram.tensorObject X.obj K) Y
        ((reflection P).map (SimplicialPresheafDiagram.tensorMap (𝟙 X.obj) φ) ≫ g)) =
    ((amb.adj L).homEquiv X.obj Y.obj)
      ((reflectionAdjunction P).homEquiv
        (SimplicialPresheafDiagram.tensorObject X.obj L) Y g) ≫
      SimplicialPresheafDiagram.cotensorMap φ (𝟙 Y.obj)
  rw [Adjunction.homEquiv_naturality_left]
  exact amb.homEquiv_naturality_one φ
    ((reflectionAdjunction P).homEquiv (SimplicialPresheafDiagram.tensorObject X.obj L) Y g)

private theorem tensorMappingHomEquiv_symm_app {F G : SimplicialPresheafDiagram C} {K : SSet.{u}}
    (f : K ⟶ (F ⟶[SSet.{u}] G)) (c : C) (n : SimplexCategoryᵒᵖ)
    (v : (F.presheaf.value c).obj n) (k : K.obj n) :
    (SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.tensorMappingHomEquiv F G K).symm f) c).app n ⟨v, k⟩ =
      ((f.app n k).app c).app n ⟨v, stdSimplex.objEquiv.symm (𝟙 n.unop)⟩ := by
  let a := SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv.symm f
  have hcomp : SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.tensorMappingHomEquiv F G K).symm f) c = a.app c :=
    congrFun (congrArg SimplicialPresheaf.ParameterizedTransformation.app
      ((SimplicialPresheafDiagram.tensorHomParameterizedEquiv F G K).apply_symm_apply a)) c
  rw [hcomp]
  rfl

private theorem tensorMappingHomEquiv_symm_comp {F G H : SimplicialPresheafDiagram C}
    {K L : SSet.{u}} (f : K ⟶ (F ⟶[SSet.{u}] G)) (g : L ⟶ (G ⟶[SSet.{u}] H))
    (c : C) (n : SimplexCategoryᵒᵖ) (v : (F.presheaf.value c).obj n)
    (k : K.obj n) (l : L.obj n) :
    (SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.tensorMappingHomEquiv F H (K ⊗ L)).symm
        ((f ⊗ₘ g) ≫ eComp SSet.{u} F G H)) c).app n ⟨v, ⟨k, l⟩⟩ =
      (SimplicialPresheafDiagram.component
        ((SimplicialPresheafDiagram.tensorMappingHomEquiv G H L).symm g) c).app n
        ⟨(SimplicialPresheafDiagram.component
          ((SimplicialPresheafDiagram.tensorMappingHomEquiv F G K).symm f) c).app n ⟨v, k⟩, l⟩ := by
  rw [tensorMappingHomEquiv_symm_app, tensorMappingHomEquiv_symm_app,
    tensorMappingHomEquiv_symm_app]
  rfl

private theorem tensorMappingHomEquiv_symm_unitHom {F G : SimplicialPresheafDiagram C}
    (f : F ⟶ G) (c : C) (n : SimplexCategoryᵒᵖ) (v : (F.presheaf.value c).obj n) :
    (SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.tensorMappingHomEquiv F G (𝟙_ SSet.{u})).symm
        (SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f)) c).app n ⟨v, PUnit.unit⟩ =
      (SimplicialPresheafDiagram.component f c).app n v := by
  rw [tensorMappingHomEquiv_symm_app]
  let u : (𝟙_ SSet.{u}) ⟶ (F ⟶[SSet.{u}] G) := SimplicialPresheafDiagram.enrichedUnitHomEquiv F G f
  have hnat := ConcreteCategory.congr_hom
    (u.naturality (SimplexCategory.isTerminalZero.from n.unop).op) PUnit.unit
  have hval : u.app (op ⦋0⦌) PUnit.unit = SimplicialPresheafDiagram.zeroHomEquiv F G f :=
    Equiv.apply_symm_apply (globalSimplexEquiv (F ⟶[SSet.{u}] G))
      (SimplicialPresheafDiagram.zeroHomEquiv F G f)
  have h0 : u.app n PUnit.unit =
      (SimplicialPresheafDiagram.zeroHomEquiv F G f).reparameterize
        (stdSimplex.map (SimplexCategory.isTerminalZero.from n.unop)) := by
    change u.app n PUnit.unit =
      ((F ⟶[SSet.{u}] G).map (SimplexCategory.isTerminalZero.from n.unop).op)
        (SimplicialPresheafDiagram.zeroHomEquiv F G f)
    rw [← hval]
    exact hnat.symm
  change ((u.app n PUnit.unit).app c).app n ⟨v, stdSimplex.objEquiv.symm (𝟙 n.unop)⟩ = _
  rw [h0]
  rfl

private def tensorAssocIso (F : SimplicialPresheafDiagram C) (K L : SSet.{u}) :
    SimplicialPresheafDiagram.tensorObject F (K ⊗ L) ≅
      SimplicialPresheafDiagram.tensorObject (SimplicialPresheafDiagram.tensorObject F K) L where
  hom := SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ (α_ (F.presheaf.value c) K L).inv) (fun x y ↦ by
      rw [SimplicialPresheafDiagram.tensorObject_action,
        SimplicialPresheafDiagram.tensorObject_action]
      unfold SimplicialPresheafDiagram.tensorAction
      rw [SimplicialPresheafDiagram.tensorObject_action]
      rfl)
  inv := SimplicialPresheaf.Transformation.ofAction
    (fun c ↦ (α_ (F.presheaf.value c) K L).hom) (fun x y ↦ by
      rw [SimplicialPresheafDiagram.tensorObject_action,
        SimplicialPresheafDiagram.tensorObject_action]
      unfold SimplicialPresheafDiagram.tensorAction
      rw [SimplicialPresheafDiagram.tensorObject_action]
      rfl)
  hom_inv_id := by
    apply SimplicialPresheafDiagram.hom_ext
    intro c
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.inv_hom_id]
  inv_hom_id := by
    apply SimplicialPresheafDiagram.hom_ext
    intro c
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    simp only [SimplicialPresheafDiagram.component,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.hom_inv_id]

private def strictEnrichedTensors (P : Products C) :
    EnrichedTensors SSet.{u} (StrictDiagram P) where
  tensor X K := ((tensor P).obj X).obj K
  unit X K := SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj (((tensor P).obj X).obj K).obj K
    ((reflectionAdjunction P).unit.app (SimplicialPresheafDiagram.tensorObject X.obj K))
  represents X Y K L := by
    let amb := SimplicialPresheafDiagram.tensorCotensorAdjunction C
    let TX := ((tensor P).obj X).obj K
    let e₁ : (L ⟶ (TX ⟶[SSet.{u}] Y)) ≃
        (SimplicialPresheafDiagram.tensorObject TX.obj L ⟶ Y.obj) :=
      (SimplicialPresheafDiagram.tensorMappingHomEquiv TX.obj Y.obj L).symm
    let e₂ : (SimplicialPresheafDiagram.tensorObject TX.obj L ⟶ Y.obj) ≃
        (TX ⟶ ((cotensor P).obj (op L)).obj Y) :=
      ((amb.adj L).homEquiv TX.obj Y.obj).trans
        ((strictPredicate P).fullyFaithfulι.homEquiv (X := TX)
          (Y := ((cotensor P).obj (op L)).obj Y)).symm
    let e₃ : (TX ⟶ ((cotensor P).obj (op L)).obj Y) ≃
        (SimplicialPresheafDiagram.tensorObject X.obj K ⟶
          SimplicialPresheafDiagram.cotensorObject L Y.obj) :=
      (reflectionAdjunction P).homEquiv _ _
    let e₄ : (SimplicialPresheafDiagram.tensorObject X.obj K ⟶
          SimplicialPresheafDiagram.cotensorObject L Y.obj) ≃
        (SimplicialPresheafDiagram.tensorObject
          (SimplicialPresheafDiagram.tensorObject X.obj K) L ⟶ Y.obj) :=
      ((amb.adj L).homEquiv (SimplicialPresheafDiagram.tensorObject X.obj K) Y.obj).symm
    let e₅ : (SimplicialPresheafDiagram.tensorObject
          (SimplicialPresheafDiagram.tensorObject X.obj K) L ⟶ Y.obj) ≃
        (SimplicialPresheafDiagram.tensorObject X.obj (K ⊗ L) ⟶ Y.obj) :=
      (tensorAssocIso X.obj K L).homFromEquiv.symm
    let e₆ : (SimplicialPresheafDiagram.tensorObject X.obj (K ⊗ L) ⟶ Y.obj) ≃
        (K ⊗ L ⟶ (X ⟶[SSet.{u}] Y)) :=
      SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (K ⊗ L)
    let e : (L ⟶ (TX ⟶[SSet.{u}] Y)) ≃ (K ⊗ L ⟶ (X ⟶[SSet.{u}] Y)) :=
      ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅).trans e₆
    convert e.bijective using 1
    funext g
    apply (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (K ⊗ L)).symm.injective
    apply SimplicialPresheafDiagram.hom_ext
    intro c
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨v, ⟨k, l⟩⟩
    change (SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (K ⊗ L)).symm
        ((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj TX.obj K
          ((reflectionAdjunction P).unit.app (SimplicialPresheafDiagram.tensorObject X.obj K)) ⊗ₘ g) ≫
          eComp SSet.{u} X.obj TX.obj Y.obj)) c).app n ⟨v, ⟨k, l⟩⟩ = _
    rw [tensorMappingHomEquiv_symm_comp]
    have hunit : (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj TX.obj K).symm
        (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj TX.obj K
          ((reflectionAdjunction P).unit.app (SimplicialPresheafDiagram.tensorObject X.obj K))) =
        (reflectionAdjunction P).unit.app (SimplicialPresheafDiagram.tensorObject X.obj K) :=
      Equiv.symm_apply_apply _ _
    rw [hunit]
    have he : (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (K ⊗ L)).symm (e g) =
        (tensorAssocIso X.obj K L).hom ≫
          SimplicialPresheafDiagram.tensorMap
            ((reflectionAdjunction P).unit.app (SimplicialPresheafDiagram.tensorObject X.obj K))
            (𝟙 L) ≫
          (SimplicialPresheafDiagram.tensorMappingHomEquiv TX.obj Y.obj L).symm g := by
      change (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (K ⊗ L)).symm
        (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (K ⊗ L) _) = _
      rw [Equiv.symm_apply_apply]
      change (tensorAssocIso X.obj K L).hom ≫ ((amb.adj L).homEquiv _ _).symm
        ((reflectionAdjunction P).unit.app _ ≫
          ((amb.adj L).homEquiv _ _)
            ((SimplicialPresheafDiagram.tensorMappingHomEquiv TX.obj Y.obj L).symm g)) = _
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      rfl
    rw [he, SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.tensorMap_component]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorAssocIso,
      SimplicialPresheafDiagram.component, SimplicialPresheaf.Transformation.mapValue_ofAction]
    rfl

private def strictEnrichedCotensors (P : Products C) :
    EnrichedCotensors SSet.{u} (StrictDiagram P) where
  cotensor Y K := ((cotensor P).obj (op K)).obj Y
  counit Y K := SimplicialPresheafDiagram.tensorMappingHomEquiv
    (((cotensor P).obj (op K)).obj Y).obj Y.obj K
    ((((SimplicialPresheafDiagram.tensorCotensorAdjunction C).adj K).homEquiv _ _).symm
      (𝟙 (((cotensor P).obj (op K)).obj Y).obj))
  represents Y X K L := by
    let amb := SimplicialPresheafDiagram.tensorCotensorAdjunction C
    let CY := ((cotensor P).obj (op K)).obj Y
    let e₁ : (L ⟶ (X ⟶[SSet.{u}] CY)) ≃
        (SimplicialPresheafDiagram.tensorObject X.obj L ⟶ CY.obj) :=
      (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj CY.obj L).symm
    let e₂ := ((amb.adj K).homEquiv (SimplicialPresheafDiagram.tensorObject X.obj L) Y.obj).symm
    let e₃ : (SimplicialPresheafDiagram.tensorObject
          (SimplicialPresheafDiagram.tensorObject X.obj L) K ⟶ Y.obj) ≃
        (SimplicialPresheafDiagram.tensorObject X.obj (L ⊗ K) ⟶ Y.obj) :=
      (tensorAssocIso X.obj L K).homFromEquiv.symm
    let e₄ : (SimplicialPresheafDiagram.tensorObject X.obj (L ⊗ K) ⟶ Y.obj) ≃
        (L ⊗ K ⟶ (X ⟶[SSet.{u}] Y)) :=
      SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (L ⊗ K)
    let e : (L ⟶ (X ⟶[SSet.{u}] CY)) ≃ (L ⊗ K ⟶ (X ⟶[SSet.{u}] Y)) :=
      ((e₁.trans e₂).trans e₃).trans e₄
    convert e.bijective using 1
    funext g
    apply (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (L ⊗ K)).symm.injective
    apply SimplicialPresheafDiagram.hom_ext
    intro c
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨v, ⟨l, k⟩⟩
    change (SimplicialPresheafDiagram.component
      ((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (L ⊗ K)).symm
        ((g ⊗ₘ SimplicialPresheafDiagram.tensorMappingHomEquiv CY.obj Y.obj K
          (((amb.adj K).homEquiv _ _).symm (𝟙 CY.obj))) ≫
          eComp SSet.{u} X.obj CY.obj Y.obj)) c).app n ⟨v, ⟨l, k⟩⟩ = _
    rw [tensorMappingHomEquiv_symm_comp]
    have hcounit : (SimplicialPresheafDiagram.tensorMappingHomEquiv CY.obj Y.obj K).symm
        (SimplicialPresheafDiagram.tensorMappingHomEquiv CY.obj Y.obj K
          (((amb.adj K).homEquiv _ _).symm (𝟙 CY.obj))) =
        ((amb.adj K).homEquiv _ _).symm (𝟙 CY.obj) :=
      Equiv.symm_apply_apply _ _
    rw [hcounit]
    have he : (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (L ⊗ K)).symm (e g) =
        (tensorAssocIso X.obj L K).hom ≫
          SimplicialPresheafDiagram.tensorMap
            ((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj CY.obj L).symm g) (𝟙 K) ≫
          ((amb.adj K).homEquiv _ _).symm (𝟙 CY.obj) := by
      change (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (L ⊗ K)).symm
        (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj (L ⊗ K) _) = _
      rw [Equiv.symm_apply_apply]
      change (tensorAssocIso X.obj L K).hom ≫ ((amb.adj K).homEquiv _ _).symm
        (((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj CY.obj L).symm g) ≫ 𝟙 CY.obj) = _
      rw [Adjunction.homEquiv_naturality_left_symm]
      rfl
    rw [he, SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.tensorMap_component]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, tensorAssocIso,
      SimplicialPresheafDiagram.component, SimplicialPresheaf.Transformation.mapValue_ofAction]
    rfl

private def tensorHomAdj (P : Products C) (X : StrictDiagram P) :
    (tensor P).obj X ⊣ (eHomFunctor SSet.{u} (StrictDiagram P)).obj (op X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv K Y := ((reflectionAdjunction P).homEquiv _ Y).trans
        (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj K)
      homEquiv_naturality_left_symm := by
        intro K L Y φ g
        change ((reflectionAdjunction P).homEquiv _ _).symm
            ((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj K).symm (φ ≫ g)) =
          (reflection P).map (SimplicialPresheafDiagram.tensorMap (𝟙 X.obj) φ) ≫
            ((reflectionAdjunction P).homEquiv _ _).symm
              ((SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj L).symm g)
        rw [← Adjunction.homEquiv_naturality_left_symm]
        congr 1
      homEquiv_naturality_right := by
        intro K Y Z f g
        let f' : (reflection P).obj (SimplicialPresheafDiagram.tensorObject X.obj K) ⟶ Y := f
        apply (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K).symm.injective
        change (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K).symm
            (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K
              ((reflectionAdjunction P).homEquiv
                (SimplicialPresheafDiagram.tensorObject X.obj K) Z (f' ≫ g))) =
          (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K).symm
            (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj K
              ((reflectionAdjunction P).homEquiv
                (SimplicialPresheafDiagram.tensorObject X.obj K) Y f') ≫
              eHomWhiskerLeft SSet.{u} X g)
        rw [Equiv.symm_apply_apply]
        apply SimplicialPresheafDiagram.hom_ext
        intro c
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        rintro ⟨v, k⟩
        rw [Adjunction.homEquiv_naturality_right, SimplicialPresheafDiagram.component_comp]
        let fk : K ⟶ (X.obj ⟶[SSet.{u}] Y.obj) :=
          SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj K
            ((reflectionAdjunction P).homEquiv
              (SimplicialPresheafDiagram.tensorObject X.obj K) Y f')
        have hcomp := tensorMappingHomEquiv_symm_comp fk
          (SimplicialPresheafDiagram.enrichedUnitHomEquiv Y.obj Z.obj g.hom) c n v k PUnit.unit
        have hlhs : (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj
              (K ⊗ 𝟙_ SSet.{u})).symm
            ((fk ⊗ₘ SimplicialPresheafDiagram.enrichedUnitHomEquiv Y.obj Z.obj g.hom) ≫
              eComp SSet.{u} X.obj Y.obj Z.obj) =
            SimplicialPresheafDiagram.tensorMap (𝟙 X.obj) (ρ_ K).hom ≫
              (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K).symm
                (fk ≫ eHomWhiskerLeft SSet.{u} X g) := by
          apply SimplicialPresheafDiagram.hom_ext
          intro d
          apply NatTrans.ext
          funext m
          apply ConcreteCategory.hom_ext
          rintro ⟨w, ⟨a, ⟨⟩⟩⟩
          rw [tensorMappingHomEquiv_symm_app, SimplicialPresheafDiagram.component_comp,
            SimplicialPresheafDiagram.tensorMap_component]
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
            SimplicialPresheafDiagram.component_id]
          rfl
        have h2 := congrArg (fun t : SimplicialPresheafDiagram.tensorObject X.obj
            (K ⊗ 𝟙_ SSet.{u}) ⟶ Z.obj ↦
          (SimplicialPresheafDiagram.component t c).app n ⟨v, ⟨k, PUnit.unit⟩⟩) hlhs
        rw [hcomp, tensorMappingHomEquiv_symm_unitHom g.hom c n, Equiv.symm_apply_apply] at h2
        rw [SimplicialPresheafDiagram.component_comp,
          SimplicialPresheafDiagram.tensorMap_component] at h2
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
          SimplicialPresheafDiagram.component_id] at h2
        exact h2 }

private theorem tensorHomAdj_homEquiv (P : Products C) (X : StrictDiagram P)
    (K : SSet.{u}) (Y : StrictDiagram P)
    (f : (reflection P).obj (SimplicialPresheafDiagram.tensorObject X.obj K) ⟶ Y) :
    (tensorHomAdj P X).homEquiv K Y f =
      SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Y.obj K
        ((reflectionAdjunction P).homEquiv (SimplicialPresheafDiagram.tensorObject X.obj K) Y f) :=
  rfl

private def tensorHom (P : Products C) :
    tensor P ⊣₂ eHomFunctor SSet.{u} (StrictDiagram P) := by
  refine ParametrizedAdjunction.mk' (tensorHomAdj P) ?_
  intro X Y f K Z g
  let g' : (reflection P).obj (SimplicialPresheafDiagram.tensorObject Y.obj K) ⟶ Z := g
  have h1 : (tensorHomAdj P X).homEquiv K Z (((tensor P).map f).app K ≫ g) =
      SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K
        ((reflectionAdjunction P).homEquiv (SimplicialPresheafDiagram.tensorObject X.obj K) Z
          ((reflection P).map (SimplicialPresheafDiagram.tensorMap f.hom (𝟙 K)) ≫ g')) :=
    tensorHomAdj_homEquiv P X K Z _
  have h2g : (tensorHomAdj P Y).homEquiv K Z g =
      SimplicialPresheafDiagram.tensorMappingHomEquiv Y.obj Z.obj K
        ((reflectionAdjunction P).homEquiv (SimplicialPresheafDiagram.tensorObject Y.obj K) Z g') :=
    tensorHomAdj_homEquiv P Y K Z g'
  rw [h1, h2g]
  apply (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K).symm.injective
  rw [Equiv.symm_apply_apply]
  apply SimplicialPresheafDiagram.hom_ext
  intro c
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨v, k⟩
  rw [Adjunction.homEquiv_naturality_left, SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.tensorMap_component]
  let gk : K ⟶ (Y.obj ⟶[SSet.{u}] Z.obj) :=
    SimplicialPresheafDiagram.tensorMappingHomEquiv Y.obj Z.obj K
      ((reflectionAdjunction P).homEquiv (SimplicialPresheafDiagram.tensorObject Y.obj K) Z g')
  have hcomp := tensorMappingHomEquiv_symm_comp
    (SimplicialPresheafDiagram.enrichedUnitHomEquiv X.obj Y.obj f.hom) gk c n v PUnit.unit k
  have hlhs : (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj (𝟙_ SSet.{u} ⊗ K)).symm
      ((SimplicialPresheafDiagram.enrichedUnitHomEquiv X.obj Y.obj f.hom ⊗ₘ gk) ≫
        eComp SSet.{u} X.obj Y.obj Z.obj) =
      SimplicialPresheafDiagram.tensorMap (𝟙 X.obj) (λ_ K).hom ≫
        (SimplicialPresheafDiagram.tensorMappingHomEquiv X.obj Z.obj K).symm
          (gk ≫ eHomWhiskerRight SSet.{u} f Z) := by
    apply SimplicialPresheafDiagram.hom_ext
    intro d
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨w, ⟨⟨⟩, a⟩⟩
    rw [tensorMappingHomEquiv_symm_app, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.tensorMap_component]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
      SimplicialPresheafDiagram.component_id]
    rfl
  have h2 := congrArg (fun t : SimplicialPresheafDiagram.tensorObject X.obj (𝟙_ SSet.{u} ⊗ K) ⟶ Z.obj ↦
    (SimplicialPresheafDiagram.component t c).app n ⟨v, ⟨PUnit.unit, k⟩⟩) hlhs
  rw [hcomp, tensorMappingHomEquiv_symm_unitHom f.hom c n, Equiv.symm_apply_apply] at h2
  rw [SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.tensorMap_component] at h2
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    SimplicialPresheafDiagram.component_id] at h2
  exact h2

private def evaluateLeibniz (P : Products C)
    {K L : SSet.{u}} {X Y : StrictDiagram P} {j : K ⟶ L} {p : X ⟶ Y}
    (Q : (cotensor P).PullbackObjObj j p) (c : C) :
    internalHom.PullbackObjObj j ((strictEvalAt P c).map p) where
  pt := (strictEvalAt P c).obj Q.pt
  fst := (strictEvalAt P c).map Q.fst
  snd := (strictEvalAt P c).map Q.snd
  isPullback := by
    let : PreservesLimitsOfShape WalkingCospan (SimplicialPresheafDiagram.valueFunctor (B := C) c) :=
      SimplicialPresheafDiagram.preservesLimitsOfShape_valueFunctor c
    have hpb := Q.isPullback.map (strictEvalAt P c)
    change IsPullback ((strictEvalAt P c).map Q.fst) ((strictEvalAt P c).map Q.snd)
      ((strictEvalAt P c).map (((cotensor P).obj (op K)).map p))
      ((strictEvalAt P c).map (((cotensor P).map j.op).app Y)) at hpb
    have hmap : (strictEvalAt P c).map (((cotensor P).obj (op K)).map p) =
        (ihom K).map ((strictEvalAt P c).map p) :=
      SimplicialPresheafDiagram.cotensorMap_id_parameter K p.hom c
    have happ : (strictEvalAt P c).map (((cotensor P).map j.op).app Y) =
        (internalHom.map j.op).app ((strictEvalAt P c).obj Y) :=
      SimplicialPresheafDiagram.cotensorMap_id_diagram j Y.obj c
    rw [hmap, happ] at hpb
    exact hpb
  π := (strictEvalAt P c).map Q.π
  π_fst := by
    have h := (CategoryTheory.Functor.map_comp (strictEvalAt P c) Q.π Q.fst).symm.trans
      (congrArg (strictEvalAt P c).map Q.π_fst)
    have happ : (strictEvalAt P c).map (((cotensor P).map j.op).app X) =
        (internalHom.map j.op).app ((strictEvalAt P c).obj X) :=
      SimplicialPresheafDiagram.cotensorMap_id_diagram j X.obj c
    rw [happ] at h
    exact h
  π_snd := by
    have h := (CategoryTheory.Functor.map_comp (strictEvalAt P c) Q.π Q.snd).symm.trans
      (congrArg (strictEvalAt P c).map Q.π_snd)
    have hmap : (strictEvalAt P c).map (((cotensor P).obj (op L)).map p) =
        (ihom L).map ((strictEvalAt P c).map p) :=
      SimplicialPresheafDiagram.cotensorMap_id_parameter L p.hom c
    rw [hmap] at h
    exact h

private theorem strictLeibniz (P : Products C)
    {K L : SSet.{u}} {X Y : StrictDiagram P} {j : K ⟶ L} {p : X ⟶ Y}
    (Q : (cotensor P).PullbackObjObj j p) (hj : Mono j) :
    letI := modelCategory P
    Fibration p → Fibration Q.π ∧
      (WeakEquivalence p ∨ anodyneExtensions j → trivialFibrations (StrictDiagram P) Q.π) := by
  let := modelCategory P
  let := kanQuillenModelCategory.{u}
  have hfib : ∀ ⦃A B : StrictDiagram P⦄ (q : A ⟶ B),
      Fibration q ↔ ∀ c : C, Fibration ((strictEvalAt P c).map q) := fun A B q ↦
    (fibration_iff q).trans ((fibrations_iff P q).trans (forall_congr' fun c ↦
      (SSet.modelCategoryQuillen.fibration_iff ((strictEvalAt P c).map q)).symm))
  have hwe : ∀ ⦃A B : StrictDiagram P⦄ (q : A ⟶ B),
      WeakEquivalence q ↔ ∀ c : C, WeakEquivalence ((strictEvalAt P c).map q) := fun A B q ↦
    (weakEquivalence_iff q).trans ((weakEquivalences_iff P q).trans (forall_congr' fun c ↦
      (weakEquivalence_iff ((strictEvalAt P c).map q)).symm))
  intro hp
  have pointwise (c : C) :=
    ProductPreservingDiagramSimplicial.kanLeibniz (evaluateLeibniz P Q c) hj ((hfib p).1 hp c)
  have hQ : Fibration Q.π := (hfib _).2 (fun c ↦ (pointwise c).1)
  refine ⟨hQ, fun h ↦ (mem_trivialFibrations_iff _).2 ⟨hQ, (hwe _).2 fun c ↦ ?_⟩⟩
  apply (weakEquivalence_iff _).2
  exact ((pointwise c).2 (h.imp (fun h ↦ (hwe p).1 h c) id)).2

private theorem strictPushoutProduct (P : Products C)
    {K L : SSet.{u}} {A B : StrictDiagram P} {j : K ⟶ L} {i : A ⟶ B}
    (Q : (tensor P).PushoutObjObj i j) :
    letI := modelCategory P
    Cofibration i → Mono j →
      Cofibration Q.ι ∧
        (WeakEquivalence i ∨ anodyneExtensions j → trivialCofibrations (StrictDiagram P) Q.ι) := by
  let := modelCategory P
  intro hi hj
  constructor
  · apply (cofibration_iff _).2
    rw [← trivialFibrations_llp (C := StrictDiagram P)]
    intro X Y p hp
    let R := PullbackObjObj.ofHasPullback (cotensor P) j p
    apply ((tensorCotensor P).hasLiftingProperty_iff Q.flip R).2
    obtain ⟨hpf, hpw⟩ := (mem_trivialFibrations_iff _).1 hp
    obtain ⟨hRf, hRw⟩ := (mem_trivialFibrations_iff _).1
      ((strictLeibniz P R hj hpf).2 (Or.inl hpw))
    let := hRf
    let := hRw
    exact ModelCategory.cm4b _ _
  · intro h
    rw [← fibrations_llp (C := StrictDiagram P)]
    intro X Y p hp
    let R := PullbackObjObj.ofHasPullback (cotensor P) j p
    apply ((tensorCotensor P).hasLiftingProperty_iff Q.flip R).2
    have hR := strictLeibniz P R hj ((fibration_iff _).2 hp)
    let := hR.1
    rcases h with hiw | hja
    · let := hiw
      exact ModelCategory.cm4a _ _
    · have hRw := (mem_trivialFibrations_iff _).1 (hR.2 (Or.inr hja))
      let := hRw.2
      exact ModelCategory.cm4b _ _

/-- The transferred model structure on `StrictDiagram P` is a simplicial model category,
generalizing HTT Proposition 5.5.9.1 to small simplicial categories. -/
theorem isSimplicialModelCategory (P : Products C) :
    letI := modelCategory P
    IsSimplicialModelCategory.{u} (StrictDiagram P) := by
  let := modelCategory P
  let := kanQuillenModelCategory.{u}
  have := kanQuillen_isMonoidalModelCategory.{u}
  let T := SimplicialTensorCotensor.ofEnriched (strictEnrichedTensors P) (strictEnrichedCotensors P)
  have eT : T.tensor ≅ tensor P :=
    parametrizedLeftAdjointUniq (strictEnrichedTensors P).tensorHomAdjunction (tensorHom P)
  have hpp : PushoutProductModelAxiom (tensor P) := by
    refine .of_exists fun A B K L i j hi hj ↦ ?_
    have hjmono : Mono j := (SSet.modelCategoryQuillen.cofibration_iff j).1 hj
    have h := strictPushoutProduct P (PushoutObjObj.ofHasPushout (tensor P) i j) hi hjmono
    refine ⟨PushoutObjObj.ofHasPushout (tensor P) i j, h.1, fun hw ↦ ?_⟩
    exact h.2 (hw.imp_right fun hjw ↦
      (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2
        ⟨hjmono, (weakEquivalence_iff j).1 hjw⟩)
  exact ⟨T, T.isModelCompatible_iff_pushoutProductModelAxiom.2 (hpp.of_iso eT.symm)⟩

end SimplicialStructure

section AmbientAndUnit

variable {C : SmallSimplicialCategory.{u}}

private theorem ambient_cofibrations_eq (C : SmallSimplicialCategory.{u}) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    cofibrations (SimplicialPresheafDiagram C) =
      SimplicialPresheafDiagram.projectiveCofibrations C := by
  rfl

private theorem ambient_fibrations_eq (C : SmallSimplicialCategory.{u}) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    fibrations (SimplicialPresheafDiagram C) =
      SimplicialPresheafDiagram.projectiveFibrations C := by
  rfl

private theorem ambient_weakEquivalences_eq (C : SmallSimplicialCategory.{u}) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    weakEquivalences (SimplicialPresheafDiagram C) =
      SimplicialPresheafDiagram.projectiveWeakEquivalences C := by
  rfl

/-- HTT Lemma 5.5.9.9(1) for an arbitrary small simplicial category `C` with finite products:
the reflection adjunction is a Quillen adjunction between the projective model structure on
simplicial diagrams and the transferred model structure on strictly product-preserving diagrams. -/
theorem reflection_isQuillenAdjunction (P : Products C) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    letI := modelCategory P
    IsQuillenAdjunction (reflectionAdjunction P) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let strict := modelCategory P
  let : CategoryWithWeakEquivalences (StrictDiagram P) := strict.categoryWithWeakEquivalences
  have hFib : fibrations (StrictDiagram P) =
      (fibrations (SimplicialPresheafDiagram C)).inverseImage (inclusion P) := by
    rw [fibrations_eq, fibrationClass, ambient_fibrations_eq]
  have hWE : weakEquivalences (StrictDiagram P) =
      (weakEquivalences (SimplicialPresheafDiagram C)).inverseImage (inclusion P) := by
    rw [weakEquivalences_eq, weakEquivalenceClass, ambient_weakEquivalences_eq]
  have mapFibration {X Y : StrictDiagram P} (p : X ⟶ Y) (hp : fibrations (StrictDiagram P) p) :
      fibrations (SimplicialPresheafDiagram C) ((inclusion P).map p) := by
    change ((fibrations (SimplicialPresheafDiagram C)).inverseImage (inclusion P)) p
    rw [← hFib]
    exact hp
  have mapWeakEquivalence {X Y : StrictDiagram P} (p : X ⟶ Y)
      (hp : weakEquivalences (StrictDiagram P) p) :
      weakEquivalences (SimplicialPresheafDiagram C) ((inclusion P).map p) := by
    change ((weakEquivalences (SimplicialPresheafDiagram C)).inverseImage (inclusion P)) p
    rw [← hWE]
    exact hp
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp (C := SimplicialPresheafDiagram C)] at hi
    rw [← trivialFibrations_llp (C := StrictDiagram P)]
    intro U V p hp
    exact ((reflectionAdjunction P).hasLiftingProperty_iff i p).2
      (hi _ ⟨mapFibration p hp.1, mapWeakEquivalence p hp.2⟩)
  · intro X Y i hi
    rw [← fibrations_llp (C := SimplicialPresheafDiagram C)] at hi
    rw [← fibrations_llp (C := StrictDiagram P)]
    intro U V p hp
    exact ((reflectionAdjunction P).hasLiftingProperty_iff i p).2 (hi _ (mapFibration p hp))

/-- Every strictly product-preserving simplicial diagram preserves finite products up to weak
homotopy equivalence. -/
theorem weaklyPreservesProducts_of_preserves (P : Products C)
    (F : SimplicialPresheafDiagram C) (hF : Diagram.PreservesProducts P F) :
    Diagram.WeaklyPreservesProducts P F := fun X ↦ by
  have := hF X
  exact Diagram.weakEquivalence_of_isIso _

/-- Weak preservation of finite products is invariant under pointwise weak homotopy equivalences. -/
theorem weaklyPreservesProducts_iff_of_weakEquivalence (P : Products C)
    {F G : SimplicialPresheafDiagram C} (f : F ⟶ G)
    (hf : SimplicialPresheafDiagram.projectiveWeakEquivalences C f) :
    Diagram.WeaklyPreservesProducts P F ↔ Diagram.WeaklyPreservesProducts P G := by
  have := Diagram.weakEquivalences_twoOutOfThree.{u}
  refine forall_congr' fun X ↦ ?_
  have sq : SimplicialPresheafDiagram.component f (P.obj X) ≫ Diagram.productComparison P G X =
      Diagram.productComparison P F X ≫
        ProductPreservingDiagramModel.tupleMap fun i ↦
          SimplicialPresheafDiagram.component f (X.obj i) := by
    apply (tupleIsLimit fun i ↦ G.presheaf.value (X.obj i)).hom_ext
    rintro ⟨i⟩
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro v
    exact (component_act f (P.leg X i n) v).symm
  rw [← simplicialGeometricWeakEquivalences.precomp_iff
      (SimplicialPresheafDiagram.component f (P.obj X)) (Diagram.productComparison P G X)
      (hf (P.obj X)), sq]
  exact (simplicialGeometricWeakEquivalences.postcomp_iff _ _
    (ProductPreservingDiagramModel.tupleMap_weakEquivalence _ fun i ↦ hf (X.obj i))).symm

private theorem weakEquivalences_ambient_iff {F G : SimplicialPresheafDiagram C} (f : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    WeakEquivalence f ↔ SimplicialPresheafDiagram.projectiveWeakEquivalences C f := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  rw [weakEquivalence_iff, ambient_weakEquivalences_eq]

private theorem weakEquivalence_strict_iff (P : Products C) {X Y : StrictDiagram P} (f : X ⟶ Y) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    letI := (modelCategory P).categoryWithWeakEquivalences
    WeakEquivalence f ↔ WeakEquivalence ((inclusion P).map f) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let strict := modelCategory P
  let : CategoryWithWeakEquivalences (StrictDiagram P) := strict.categoryWithWeakEquivalences
  rw [weakEquivalences_ambient_iff, weakEquivalence_iff]
  exact weakEquivalences_iff P f

private theorem kanComplex_of_isFibrant (F : SimplicialPresheafDiagram C)
    (hF : letI := SimplicialPresheafDiagram.projectiveModelCategory C; IsFibrant F) (c : C) :
    (F.presheaf.value c).KanComplex := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let := kanQuillenModelCategory.{u}
  have hf := (fibration_iff _).1 ((isFibrant_iff F).1 hF)
  rw [ambient_fibrations_eq] at hf
  have hfib : Fibration ((SimplicialPresheafDiagram.valueFunctor c).map (terminal.from F)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (hf c)
  let : PreservesLimitsOfShape (Discrete PEmpty.{1})
      (SimplicialPresheafDiagram.valueFunctor (B := C) c) :=
    SimplicialPresheafDiagram.preservesLimitsOfShape_valueFunctor c
  exact (isFibrant_iff_of_isTerminal ((SimplicialPresheafDiagram.valueFunctor c).map (terminal.from F))
    (terminalIsTerminal.isTerminalObj (SimplicialPresheafDiagram.valueFunctor c) _)).2 hfib

private theorem projectiveCofibrations_eq_diagram (C : SmallSimplicialCategory.{u}) :
    SimplicialPresheafDiagram.projectiveCofibrations C = Diagram.projectiveCofibrations C := by
  have htriv : SimplicialPresheafDiagram.projectiveTrivialFibrations C =
      Diagram.projectiveTrivialFibrations C := by
    ext F G f
    change (∀ c : C, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component f c)) ↔
      (∀ c : C, SSet.modelCategoryQuillen.I.rlp (SimplicialPresheafDiagram.component f c))
    rw [SSet.rlp_monomorphisms]
  exact congrArg MorphismProperty.llp htriv

/-- HTT Lemma 5.5.9.9(2) for an arbitrary small simplicial category `C` admitting finite products,
unconditionally (with no Kan-complex assumption): if a simplicial diagram `F` is projectively
cofibrant and weakly preserves finite products, then the reflection unit `F ⟶ L⁺ F` is a
pointwise weak homotopy equivalence. -/
theorem unit_weakEquivalence (P : Products C) (F : SimplicialPresheafDiagram C)
    (hw : Diagram.WeaklyPreservesProducts P F) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory C
    [IsCofibrant F] → WeakEquivalence ((reflectionAdjunction P).unit.app F) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let strict := modelCategory P
  let : CategoryWithWeakEquivalences (StrictDiagram P) := strict.categoryWithWeakEquivalences
  intro _
  let j := FibrantObject.HoCat.iResolutionObj F
  let F' := FibrantObject.HoCat.resolutionObj F
  have : IsCofibrant F' := isCofibrant_of_cofibration j
  have hw' : Diagram.WeaklyPreservesProducts P F' :=
    (weaklyPreservesProducts_iff_of_weakEquivalence P j
      ((weakEquivalences_ambient_iff j).1 inferInstance)).1 hw
  have h' : WeakEquivalence ((reflectionAdjunction P).unit.app F') := by
    rw [weakEquivalences_ambient_iff]
    have hunit : (reflectionAdjunction P).unit.app F' = Diagram.unit P F' := by
      change reflectionUnit P F' ≫ (inclusion P).map (𝟙 (reflectionObj P F')) = _
      exact Category.comp_id _
    rw [hunit]
    change SimplicialPresheafDiagram.projectiveWeakEquivalences C (Diagram.unit P F')
    have : (Diagram.terminalValue P F').KanComplex :=
      kanComplex_of_isFibrant F' inferInstance (P.obj Products.terminalFamily)
    have hI := Diagram.isInitialOfEmpty (Diagram.emptyDiagram C) fun _ _ ↦ ⟨fun p ↦ p.elim⟩
    have hcof : Diagram.projectiveCofibrations C (hI.to F') := by
      rw [← projectiveCofibrations_eq_diagram C, ← ambient_cofibrations_eq C]
      exact (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial (hI.to F') hI).1 inferInstance)
    exact Diagram.unit_weakEquivalence_of_kanComplex P hI hcof hw'
  have hj : WeakEquivalence ((inclusion P).map ((reflection P).map j)) :=
    (weakEquivalence_strict_iff P _).1
      ((reflection_isQuillenAdjunction P).map_cofibrant_weakEquivalence j)
  have sq := (reflectionAdjunction P).unit.naturality j
  have : WeakEquivalence ((reflectionAdjunction P).unit.app F ≫
      (inclusion P).map ((reflection P).map j)) := by
    change WeakEquivalence ((reflectionAdjunction P).unit.app F ≫
      (reflection P ⋙ inclusion P).map j)
    rw [← sq]
    change WeakEquivalence (j ≫ (reflectionAdjunction P).unit.app F')
    infer_instance
  exact weakEquivalence_of_postcomp _ ((inclusion P).map ((reflection P).map j))

end AmbientAndUnit

section Derived

variable {C : SmallSimplicialCategory.{u}}

/-- The homotopy category of the projective model structure on all simplicial diagrams on `C`. -/
abbrev HomotopyCategory (C : SmallSimplicialCategory.{u}) :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  (weakEquivalences (SimplicialPresheafDiagram C)).Localization

/-- The localization functor from simplicial diagrams on `C` to `HomotopyCategory C`. -/
abbrev toHomotopyCategory (C : SmallSimplicialCategory.{u}) :
    SimplicialPresheafDiagram C ⥤ HomotopyCategory C :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  (weakEquivalences (SimplicialPresheafDiagram C)).Q

/-- The homotopy category of strictly product-preserving simplicial diagrams. -/
abbrev StrictHomotopyCategory (P : Products C) :=
  letI := (modelCategory P).categoryWithWeakEquivalences
  (weakEquivalences (StrictDiagram P)).Localization

/-- The localization functor from strictly product-preserving simplicial diagrams to
`StrictHomotopyCategory P`. -/
abbrev toStrictHomotopyCategory (P : Products C) :
    StrictDiagram P ⥤ StrictHomotopyCategory P :=
  letI := (modelCategory P).categoryWithWeakEquivalences
  (weakEquivalences (StrictDiagram P)).Q

/-- The right derived functor `RG` of the inclusion of strictly finite-product-preserving
simplicial diagrams into all simplicial diagrams with the projective model structure. -/
@[expose] def derivedInclusion (P : Products C) :
    StrictHomotopyCategory P ⥤ HomotopyCategory C :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  letI := modelCategory P
  (reflection_isQuillenAdjunction P).rightDerived

/-- The canonical comparison from `inclusion P` to its right derived functor. -/
@[expose] def derivedInclusionComparison (P : Products C) :
    inclusion P ⋙ toHomotopyCategory C ⟶
      toStrictHomotopyCategory P ⋙ derivedInclusion P :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  letI := modelCategory P
  (reflection_isQuillenAdjunction P).rightComparison

private def derivedReflection (P : Products C) :
    HomotopyCategory C ⥤ StrictHomotopyCategory P :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  letI := modelCategory P
  (reflection_isQuillenAdjunction P).leftDerived

private def derivedReflectionComparison (P : Products C) :
    toHomotopyCategory C ⋙ derivedReflection P ⟶
      reflection P ⋙ toStrictHomotopyCategory P :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  letI := modelCategory P
  (reflection_isQuillenAdjunction P).leftComparison

private def derivedAdjunction (P : Products C) :
    derivedReflection P ⊣ derivedInclusion P :=
  letI := SimplicialPresheafDiagram.projectiveModelCategory C
  letI := modelCategory P
  (reflection_isQuillenAdjunction P).derivedAdjunction

private theorem isIso_toHomotopyCategory_map_iff {F G : SimplicialPresheafDiagram C} (f : F ⟶ G) :
    IsIso ((toHomotopyCategory C).map f) ↔
      SimplicialPresheafDiagram.projectiveWeakEquivalences C f := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  rw [← weakEquivalences_ambient_iff]
  exact (weakEquivalence_iff_localization_isIso f).symm

private theorem isIso_toStrictHomotopyCategory_map_iff (P : Products C)
    {X Y : StrictDiagram P} (f : X ⟶ Y) :
    IsIso ((toStrictHomotopyCategory P).map f) ↔
      SimplicialPresheafDiagram.projectiveWeakEquivalences C f.hom := by
  let := modelCategory P
  let : CategoryWithWeakEquivalences (StrictDiagram P) :=
    (modelCategory P).categoryWithWeakEquivalences
  exact (weakEquivalence_iff_localization_isIso f).symm.trans
    ((weakEquivalence_iff f).trans (weakEquivalences_iff P f))

private theorem derivedInclusionComparison_isIso_of_fibrant (P : Products C)
    (Y : StrictDiagram P) (hY : letI := modelCategory P; IsFibrant Y) :
    IsIso ((derivedInclusionComparison P).app Y) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let := modelCategory P
  have := hY
  exact (reflection_isQuillenAdjunction P).isIso_rightComparison Y

/-- The inclusion preserves all weak equivalences, so its right derived functor is computed by the
inclusion itself at every strictly product-preserving simplicial diagram. -/
instance derivedInclusionComparison_isIso (P : Products C) :
    IsIso (derivedInclusionComparison P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  obtain ⟨Z, i, hZ, hi⟩ : ∃ (Z : StrictDiagram P) (i : Y ⟶ Z),
      (letI := modelCategory P; IsFibrant Z) ∧
        SimplicialPresheafDiagram.projectiveWeakEquivalences C i.hom := by
    let := modelCategory P
    let : CategoryWithWeakEquivalences (StrictDiagram P) :=
      (modelCategory P).categoryWithWeakEquivalences
    exact ⟨_, FibrantObject.HoCat.iResolutionObj Y, inferInstance,
      (weakEquivalences_iff P _).1 ((weakEquivalence_iff _).1 inferInstance)⟩
  have := derivedInclusionComparison_isIso_of_fibrant P Z hZ
  have : IsIso ((toStrictHomotopyCategory P).map i) :=
    (isIso_toStrictHomotopyCategory_map_iff P i).2 hi
  have : IsIso ((toHomotopyCategory C).map ((inclusion P).map i)) :=
    (isIso_toHomotopyCategory_map_iff _).2 hi
  have sq := (derivedInclusionComparison P).naturality i
  have : IsIso ((derivedInclusionComparison P).app Y ≫
      (derivedInclusion P).map ((toStrictHomotopyCategory P).map i)) := by
    change IsIso ((derivedInclusionComparison P).app Y ≫
      (toStrictHomotopyCategory P ⋙ derivedInclusion P).map i)
    rw [← sq]
    change IsIso ((toHomotopyCategory C).map ((inclusion P).map i) ≫ _)
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedInclusion P).map ((toStrictHomotopyCategory P).map i))

private theorem derivedAdjunction_unit_comp (P : Products C)
    {X : SimplicialPresheafDiagram C} {Y : StrictDiagram P}
    (f : (reflection P).obj X ⟶ Y) :
    (derivedAdjunction P).unit.app ((toHomotopyCategory C).obj X) ≫
        (derivedInclusion P).map ((derivedReflectionComparison P).app X ≫
          (toStrictHomotopyCategory P).map f) =
      (toHomotopyCategory C).map
        ((reflectionAdjunction P).unit.app X ≫ (inclusion P).map f) ≫
          (derivedInclusionComparison P).app Y := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let := modelCategory P
  have h := (reflection_isQuillenAdjunction P).derived_homEquiv f
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit] at h
  exact h

private theorem derivedReflectionComparison_isIso (P : Products C)
    (X : SimplicialPresheafDiagram C)
    (hX : letI := SimplicialPresheafDiagram.projectiveModelCategory C; IsCofibrant X) :
    IsIso ((derivedReflectionComparison P).app X) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  let := modelCategory P
  have := hX
  exact (reflection_isQuillenAdjunction P).isIso_leftComparison X

private theorem exists_cofibrant (F : SimplicialPresheafDiagram C) :
    ∃ (X : SimplicialPresheafDiagram C) (p : X ⟶ F),
      (letI := SimplicialPresheafDiagram.projectiveModelCategory C; IsCofibrant X) ∧
        SimplicialPresheafDiagram.projectiveWeakEquivalences C p := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  exact ⟨_, CofibrantObject.HoCat.pResolutionObj F, inferInstance,
    (weakEquivalences_ambient_iff _).1 inferInstance⟩

private theorem unit_app_weakEquivalence (P : Products C) (X : SimplicialPresheafDiagram C)
    (hX : letI := SimplicialPresheafDiagram.projectiveModelCategory C; IsCofibrant X)
    (hw : Diagram.WeaklyPreservesProducts P X) :
    SimplicialPresheafDiagram.projectiveWeakEquivalences C
      ((reflectionAdjunction P).unit.app X) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  have := hX
  exact (weakEquivalences_ambient_iff _).1 (unit_weakEquivalence P X hw)

private theorem derivedUnit_isIso_of_cofibrant (P : Products C)
    (X : SimplicialPresheafDiagram C)
    (hX : letI := SimplicialPresheafDiagram.projectiveModelCategory C; IsCofibrant X)
    (hw : Diagram.WeaklyPreservesProducts P X) :
    IsIso ((derivedAdjunction P).unit.app ((toHomotopyCategory C).obj X)) := by
  have e₁ : (derivedReflectionComparison P).app X ≫
      (toStrictHomotopyCategory P).map (𝟙 ((reflection P).obj X)) =
        (derivedReflectionComparison P).app X := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have e₂ : (reflectionAdjunction P).unit.app X ≫
      (inclusion P).map (𝟙 ((reflection P).obj X)) = (reflectionAdjunction P).unit.app X :=
    Category.comp_id _
  have h := derivedAdjunction_unit_comp P (𝟙 ((reflection P).obj X))
  rw [e₁, e₂] at h
  have := derivedReflectionComparison_isIso P X hX
  have : IsIso ((toHomotopyCategory C).map ((reflectionAdjunction P).unit.app X)) :=
    (isIso_toHomotopyCategory_map_iff _).2 (unit_app_weakEquivalence P X hX hw)
  have : IsIso ((derivedAdjunction P).unit.app ((toHomotopyCategory C).obj X) ≫
      (derivedInclusion P).map ((derivedReflectionComparison P).app X)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((derivedInclusion P).map ((derivedReflectionComparison P).app X))

private theorem derivedUnit_isIso (P : Products C) (F : SimplicialPresheafDiagram C)
    (hw : Diagram.WeaklyPreservesProducts P F) :
    IsIso ((derivedAdjunction P).unit.app ((toHomotopyCategory C).obj F)) := by
  obtain ⟨X, p, hX, hp⟩ := exists_cofibrant F
  have : IsIso ((toHomotopyCategory C).map p) := (isIso_toHomotopyCategory_map_iff p).2 hp
  have := derivedUnit_isIso_of_cofibrant P X hX
    ((weaklyPreservesProducts_iff_of_weakEquivalence P p hp).2 hw)
  exact (NatTrans.isIso_app_iff_of_iso (derivedAdjunction P).unit
    (asIso ((toHomotopyCategory C).map p))).1 this

private instance derivedCounit_isIso (P : Products C) : IsIso (derivedAdjunction P).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Z
  obtain ⟨Y, rfl⟩ : ∃ Y, (toStrictHomotopyCategory P).obj Y = Z :=
    (Localization.Construction.objEquiv _).surjective Z
  obtain ⟨X, p, hX, hp⟩ := exists_cofibrant Y.obj
  have hw : Diagram.WeaklyPreservesProducts P X :=
    (weaklyPreservesProducts_iff_of_weakEquivalence P p hp).2
      (weaklyPreservesProducts_of_preserves P Y.obj Y.property)
  let f : (reflection P).obj X ⟶ Y := ((reflectionAdjunction P).homEquiv X Y).symm p
  have hf : (reflectionAdjunction P).unit.app X ≫ (inclusion P).map f = p :=
    ((reflectionAdjunction P).homEquiv_unit X Y f).symm.trans (Equiv.apply_symm_apply _ _)
  have : IsIso ((toStrictHomotopyCategory P).map f) := by
    refine (isIso_toStrictHomotopyCategory_map_iff P f).2 fun c ↦ ?_
    have := Diagram.weakEquivalences_twoOutOfThree.{u}
    refine simplicialGeometricWeakEquivalences.of_precomp _ _
      (unit_app_weakEquivalence P X hX hw c) ?_
    have hc : SimplicialPresheafDiagram.component ((reflectionAdjunction P).unit.app X) c ≫
        SimplicialPresheafDiagram.component f.hom c =
        SimplicialPresheafDiagram.component p c := by
      have h := congrArg (fun g : X ⟶ Y.obj ↦ SimplicialPresheafDiagram.component g c) hf
      exact (SimplicialPresheafDiagram.component_comp
        ((reflectionAdjunction P).unit.app X) f.hom c).symm.trans h
    exact hc ▸ hp c
  have := derivedReflectionComparison_isIso P X hX
  have := derivedUnit_isIso P X hw
  let e := asIso ((derivedReflectionComparison P).app X ≫ (toStrictHomotopyCategory P).map f)
  refine (NatTrans.isIso_app_iff_of_iso (derivedAdjunction P).counit e).1 ?_
  have ht := (derivedAdjunction P).left_triangle_components ((toHomotopyCategory C).obj X)
  have : IsIso ((derivedReflection P).map
      ((derivedAdjunction P).unit.app ((toHomotopyCategory C).obj X)) ≫
        (derivedAdjunction P).counit.app ((derivedReflection P).obj
          ((toHomotopyCategory C).obj X))) := by
    rw [ht]
    exact IsIso.id _
  have h : IsIso ((derivedAdjunction P).counit.app ((derivedReflection P).obj
      ((toHomotopyCategory C).obj X))) :=
    IsIso.of_isIso_comp_left ((derivedReflection P).map
      ((derivedAdjunction P).unit.app ((toHomotopyCategory C).obj X))) _
  exact h

/-- **HTT Remark 5.5.9.10** (generalizing Proposition 5.5.9.2, first assertion): for any small
simplicial category `C` admitting finite products, the right derived functor of the inclusion of
strictly finite-product-preserving simplicial diagrams into all simplicial diagrams is fully
faithful. -/
def derivedInclusionFullyFaithful (P : Products C) : (derivedInclusion P).FullyFaithful :=
  (derivedAdjunction P).fullyFaithfulROfIsIsoCounit

instance (P : Products C) : (derivedInclusion P).Full :=
  (derivedInclusionFullyFaithful P).full

instance (P : Products C) : (derivedInclusion P).Faithful :=
  (derivedInclusionFullyFaithful P).faithful

private theorem exists_bifibrant (P : Products C) (F : SimplicialPresheafDiagram C) :
    ∃ X : SimplicialPresheafDiagram C,
      (letI := SimplicialPresheafDiagram.projectiveModelCategory C;
        IsCofibrant X ∧ IsFibrant X) ∧
      (Diagram.WeaklyPreservesProducts P X ↔ Diagram.WeaklyPreservesProducts P F) ∧
      Nonempty ((toHomotopyCategory C).obj X ≅ (toHomotopyCategory C).obj F) := by
  obtain ⟨X, p, hX, hp⟩ := exists_cofibrant F
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  have := hX
  let j := FibrantObject.HoCat.iResolutionObj X
  have hj := (weakEquivalences_ambient_iff j).1 inferInstance
  have : IsIso ((toHomotopyCategory C).map p) := (isIso_toHomotopyCategory_map_iff p).2 hp
  have : IsIso ((toHomotopyCategory C).map j) := (isIso_toHomotopyCategory_map_iff j).2 hj
  exact ⟨_, ⟨isCofibrant_of_cofibration j, inferInstance⟩,
    (weaklyPreservesProducts_iff_of_weakEquivalence P j hj).symm.trans
      (weaklyPreservesProducts_iff_of_weakEquivalence P p hp),
    ⟨(asIso ((toHomotopyCategory C).map j)).symm ≪≫ asIso ((toHomotopyCategory C).map p)⟩⟩

/-- Weak preservation of finite products depends only on the isomorphism class in the homotopy
category of simplicial diagrams. -/
theorem weaklyPreservesProducts_iff_of_iso (P : Products C)
    {F G : SimplicialPresheafDiagram C}
    (e : (toHomotopyCategory C).obj F ≅ (toHomotopyCategory C).obj G) :
    Diagram.WeaklyPreservesProducts P F ↔ Diagram.WeaklyPreservesProducts P G := by
  obtain ⟨X, hX, hXF, ⟨a⟩⟩ := exists_bifibrant P F
  obtain ⟨Y, hY, hYG, ⟨b⟩⟩ := exists_bifibrant P G
  rw [← hXF, ← hYG]
  let := SimplicialPresheafDiagram.projectiveModelCategory C
  have := hX.1
  have := hY.2
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization (X := X) (Y := Y) (toHomotopyCategory C)
    (a ≪≫ e ≪≫ b.symm).hom
  exact weaklyPreservesProducts_iff_of_weakEquivalence P f
    ((isIso_toHomotopyCategory_map_iff f).1 (hf ▸ inferInstance))

/-- **HTT Remark 5.5.9.10** (generalizing Proposition 5.5.9.2, second assertion): an object of
the homotopy category of simplicial diagrams lies in the essential image of the right derived
inclusion of strictly product-preserving simplicial diagrams if and only if it preserves finite
products up to weak homotopy equivalence. -/
theorem essImage_derivedInclusion_iff (P : Products C) (F : SimplicialPresheafDiagram C) :
    (derivedInclusion P).essImage ((toHomotopyCategory C).obj F) ↔
      Diagram.WeaklyPreservesProducts P F := by
  constructor
  · rintro ⟨Z, ⟨e⟩⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, (toStrictHomotopyCategory P).obj Y = Z :=
      (Localization.Construction.objEquiv _).surjective Z
    exact (weaklyPreservesProducts_iff_of_iso P
      ((asIso (derivedInclusionComparison P)).app Y ≪≫ e)).1
        (weaklyPreservesProducts_of_preserves P Y.obj Y.property)
  · intro hw
    have := derivedUnit_isIso P F hw
    exact ⟨_, ⟨(asIso ((derivedAdjunction P).unit.app ((toHomotopyCategory C).obj F))).symm⟩⟩

end Derived

section DiscreteCompatibility

variable (D : Type u) [SmallCategory D]

/-- The finite-product structure on the discrete opposite simplicial category of an ordinary
category `D` admitting finite products. -/
def discreteProducts [HasFiniteProducts D] :
    Products (RelativeNerve.OrdinaryOppositeBase D) :=
  ProductPreservingDiagramModel.products (C := D)

private instance ordinaryFunctor_faithful :
    (ProductPreservingDiagramModel.ordinaryFunctor (C := D)).Faithful :=
  ⟨fun {P Q} _ _ h ↦ (ProductPreservingDiagramModel.ordinaryHomEquiv P Q).injective h⟩

private instance ordinaryFunctor_full :
    (ProductPreservingDiagramModel.ordinaryFunctor (C := D)).Full :=
  ⟨fun {P Q} f ↦ (ProductPreservingDiagramModel.ordinaryHomEquiv P Q).surjective f⟩

private instance ordinaryFunctor_essSurj :
    (ProductPreservingDiagramModel.ordinaryFunctor (C := D)).EssSurj :=
  ⟨fun F ↦ ⟨ProductPreservingDiagramModel.enrich F,
    ⟨ProductPreservingDiagramModel.ordinaryEnrichIso F⟩⟩⟩

private instance ordinaryFunctor_isEquivalence :
    (ProductPreservingDiagramModel.ordinaryFunctor (C := D)).IsEquivalence where

/-- Equivalence between simplicial presheaves on the discrete opposite of an ordinary category `D`
and ordinary covariant diagrams `D ⥤ SSet`. -/
def discreteDiagramEquiv :
    SimplicialPresheafDiagram (RelativeNerve.OrdinaryOppositeBase D) ≌ (D ⥤ SSet.{u}) :=
  (ProductPreservingDiagramModel.ordinaryFunctor (C := D)).asEquivalence

private def discreteStrictFunctor [HasFiniteProducts D] :
    StrictDiagram (discreteProducts D) ⥤ ProductPreservingDiagramModel.Diagram D where
  obj X := ⟨(discreteDiagramEquiv D).functor.obj X.obj,
    (ProductPreservingDiagramModel.ordinaryDiagram_preserves_iff (C := D) X.obj).2 X.property⟩
  map f := ObjectProperty.homMk ((discreteDiagramEquiv D).functor.map f.hom)
  map_id X := by
    apply ObjectProperty.hom_ext
    exact (discreteDiagramEquiv D).functor.map_id X.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (discreteDiagramEquiv D).functor.map_comp f.hom g.hom

private instance discreteStrictFunctor_faithful [HasFiniteProducts D] :
    (discreteStrictFunctor D).Faithful :=
  ⟨fun {X Y} _ _ h ↦ ObjectProperty.hom_ext _
    ((discreteDiagramEquiv D).functor.map_injective
      (congrArg (fun k : (discreteStrictFunctor D).obj X ⟶ (discreteStrictFunctor D).obj Y ↦ k.hom) h))⟩

private instance discreteStrictFunctor_full [HasFiniteProducts D] :
    (discreteStrictFunctor D).Full :=
  ⟨fun {X Y} f ↦ by
    obtain ⟨g, hg⟩ := (discreteDiagramEquiv D).functor.map_surjective f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩⟩

private instance discreteStrictFunctor_essSurj [HasFiniteProducts D] :
    (discreteStrictFunctor D).EssSurj :=
  ⟨fun Y ↦ by
    let : PreservesFiniteProducts Y.obj := Y.property
    let e := ProductPreservingDiagramModel.ordinaryEnrichIso Y.obj
    refine ⟨⟨ProductPreservingDiagramModel.enrich Y.obj,
        ProductPreservingDiagramModel.enrich_preserves (C := D) Y.obj⟩,
      ⟨{ hom := ObjectProperty.homMk e.hom
         inv := ObjectProperty.homMk e.inv
         hom_inv_id := ObjectProperty.hom_ext _ e.hom_inv_id
         inv_hom_id := ObjectProperty.hom_ext _ e.inv_hom_id }⟩⟩⟩

private instance discreteStrictFunctor_isEquivalence [HasFiniteProducts D] :
    (discreteStrictFunctor D).IsEquivalence where

/-- Equivalence between strictly product-preserving simplicial diagrams on the discrete opposite
of `D` and ordinary strictly finite-product-preserving diagrams
(`ProductPreservingDiagramModel.Diagram D`). -/
def discreteStrictDiagramEquiv [HasFiniteProducts D] :
    StrictDiagram (discreteProducts D) ≌ ProductPreservingDiagramModel.Diagram D :=
  (discreteStrictFunctor D).asEquivalence

/-- On a discrete simplicial category, ambient weak equivalences match projective Kan–Quillen
weak equivalences on `D ⥤ SSet`. -/
theorem discreteDiagramEquiv_weakEquivalences_iff
    {F G : SimplicialPresheafDiagram (RelativeNerve.OrdinaryOppositeBase D)} (f : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory (RelativeNerve.OrdinaryOppositeBase D)
    letI := projectiveKanQuillenModelCategory D
    WeakEquivalence f ↔ WeakEquivalence ((discreteDiagramEquiv D).functor.map f) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory (RelativeNerve.OrdinaryOppositeBase D)
  let := projectiveKanQuillenModelCategory D
  rw [weakEquivalences_ambient_iff, ProductPreservingDiagramModel.weakEquivalences_ambient_iff]
  exact ⟨fun h d ↦ h (op d), fun h d ↦ h d.unop⟩

/-- On a discrete simplicial category, ambient fibrations match projective Kan–Quillen
fibrations on `D ⥤ SSet`. -/
theorem discreteDiagramEquiv_fibrations_iff
    {F G : SimplicialPresheafDiagram (RelativeNerve.OrdinaryOppositeBase D)} (f : F ⟶ G) :
    letI := SimplicialPresheafDiagram.projectiveModelCategory (RelativeNerve.OrdinaryOppositeBase D)
    letI := projectiveKanQuillenModelCategory D
    Fibration f ↔ Fibration ((discreteDiagramEquiv D).functor.map f) := by
  let := SimplicialPresheafDiagram.projectiveModelCategory (RelativeNerve.OrdinaryOppositeBase D)
  let := projectiveKanQuillenModelCategory D
  rw [fibration_iff, ambient_fibrations_eq, fibration_iff,
    projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  exact ⟨fun h d ↦ h (op d), fun h d ↦ h d.unop⟩

/-- On a discrete simplicial category, weak preservation of enriched products matches
`ProductPreservingDiagramModel.WeaklyPreservesFiniteProducts`. -/
theorem discreteDiagramEquiv_weaklyPreserves_iff [HasFiniteProducts D]
    (F : SimplicialPresheafDiagram (RelativeNerve.OrdinaryOppositeBase D)) :
    Diagram.WeaklyPreservesProducts (discreteProducts D) F ↔
      ProductPreservingDiagramModel.WeaklyPreservesFiniteProducts
        ((discreteDiagramEquiv D).functor.obj F) := by
  rw [ProductPreservingDiagramModel.weaklyPreserves_iff_productMap]
  constructor
  · intro h k X
    exact h (ProductPreservingDiagramModel.familyOf X)
  · intro h X
    exact h X.size (fun i ↦ (X.obj i).unop)

/-- On a discrete simplicial category, weak equivalences of strictly product-preserving diagrams
agree with those of `ProductPreservingDiagramModel.modelCategory`. -/
theorem discreteStrictDiagramEquiv_weakEquivalences_iff [HasFiniteProducts D]
    {X Y : StrictDiagram (discreteProducts D)} (f : X ⟶ Y) :
    letI := modelCategory (discreteProducts D)
    letI := ProductPreservingDiagramModel.modelCategory (C := D)
    WeakEquivalence f ↔ WeakEquivalence ((discreteStrictDiagramEquiv D).functor.map f) := by
  let := modelCategory (discreteProducts D)
  let := ProductPreservingDiagramModel.modelCategory (C := D)
  rw [weakEquivalence_iff, weakEquivalences_iff, weakEquivalence_iff,
    ProductPreservingDiagramModel.weakEquivalences_iff]
  exact ⟨fun h d ↦ h (op d), fun h d ↦ h d.unop⟩

/-- On a discrete simplicial category, fibrations of strictly product-preserving diagrams
agree with those of `ProductPreservingDiagramModel.modelCategory`. -/
theorem discreteStrictDiagramEquiv_fibrations_iff [HasFiniteProducts D]
    {X Y : StrictDiagram (discreteProducts D)} (f : X ⟶ Y) :
    letI := modelCategory (discreteProducts D)
    letI := ProductPreservingDiagramModel.modelCategory (C := D)
    Fibration f ↔ Fibration ((discreteStrictDiagramEquiv D).functor.map f) := by
  let := modelCategory (discreteProducts D)
  let := ProductPreservingDiagramModel.modelCategory (C := D)
  rw [fibration_iff, fibrations_iff, fibration_iff,
    ProductPreservingDiagramModel.fibrations_iff]
  exact ⟨fun h d ↦ h (op d), fun h d ↦ h d.unop⟩

/-- On a discrete simplicial category, the strict diagram equivalence is a Quillen adjunction
whose derived functors are equivalences between the simplicial and ordinary homotopy categories
of strictly product-preserving diagrams. -/
theorem discreteStrictDiagramEquiv_isQuillenAdjunction [HasFiniteProducts D] :
    letI := modelCategory (discreteProducts D)
    letI := ProductPreservingDiagramModel.modelCategory (C := D)
    IsQuillenAdjunction (discreteStrictDiagramEquiv D).toAdjunction := by
  let := modelCategory (discreteProducts D)
  let := ProductPreservingDiagramModel.modelCategory (C := D)
  have mapFib : ∀ ⦃A B : ProductPreservingDiagramModel.Diagram D⦄ (p : A ⟶ B),
      Fibration p → Fibration ((discreteStrictDiagramEquiv D).inverse.map p) := by
    intro A B p hp
    rw [discreteStrictDiagramEquiv_fibrations_iff]
    have sq : (discreteStrictDiagramEquiv D).functor.map
        ((discreteStrictDiagramEquiv D).inverse.map p) ≫
        (discreteStrictDiagramEquiv D).counitIso.hom.app B =
        (discreteStrictDiagramEquiv D).counitIso.hom.app A ≫ p :=
      (discreteStrictDiagramEquiv D).counitIso.hom.naturality p
    have heq : (discreteStrictDiagramEquiv D).functor.map
        ((discreteStrictDiagramEquiv D).inverse.map p) =
        (discreteStrictDiagramEquiv D).counitIso.hom.app A ≫ p ≫
          (discreteStrictDiagramEquiv D).counitIso.inv.app B := by
      rw [← Category.assoc, ← sq, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [heq]
    infer_instance
  have mapWE : ∀ ⦃A B : ProductPreservingDiagramModel.Diagram D⦄ (p : A ⟶ B),
      WeakEquivalence p → WeakEquivalence ((discreteStrictDiagramEquiv D).inverse.map p) := by
    intro A B p hp
    rw [discreteStrictDiagramEquiv_weakEquivalences_iff]
    have sq : (discreteStrictDiagramEquiv D).functor.map
        ((discreteStrictDiagramEquiv D).inverse.map p) ≫
        (discreteStrictDiagramEquiv D).counitIso.hom.app B =
        (discreteStrictDiagramEquiv D).counitIso.hom.app A ≫ p :=
      (discreteStrictDiagramEquiv D).counitIso.hom.naturality p
    have heq : (discreteStrictDiagramEquiv D).functor.map
        ((discreteStrictDiagramEquiv D).inverse.map p) =
        (discreteStrictDiagramEquiv D).counitIso.hom.app A ≫ p ≫
          (discreteStrictDiagramEquiv D).counitIso.inv.app B := by
      rw [← Category.assoc, ← sq, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id _).symm
    rw [heq]
    infer_instance
  constructor
  · intro X Y i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro U V p hp
    exact ((discreteStrictDiagramEquiv D).toAdjunction.hasLiftingProperty_iff i p).2
      (hi _ ⟨(fibration_iff _).1 (mapFib p ((fibration_iff _).2 hp.1)),
        (weakEquivalence_iff _).1 (mapWE p ((weakEquivalence_iff _).2 hp.2))⟩)
  · intro X Y i hi
    rw [← fibrations_llp] at hi ⊢
    intro U V p hp
    exact ((discreteStrictDiagramEquiv D).toAdjunction.hasLiftingProperty_iff i p).2
      (hi _ ((fibration_iff _).1 (mapFib p ((fibration_iff _).2 hp))))

/-- On a discrete simplicial category, the strict diagram equivalence satisfies the Quillen
equivalence criterion, so its left and right derived functors are equivalences of homotopy
categories. -/
theorem discreteStrictDiagramEquiv_isQuillenEquivalence [HasFiniteProducts D] :
    letI := modelCategory (discreteProducts D)
    letI := ProductPreservingDiagramModel.modelCategory (C := D)
    (discreteStrictDiagramEquiv_isQuillenAdjunction D).leftDerived.IsEquivalence ∧
      (discreteStrictDiagramEquiv_isQuillenAdjunction D).rightDerived.IsEquivalence := by
  let := modelCategory (discreteProducts D)
  let := ProductPreservingDiagramModel.modelCategory (C := D)
  have hcrit : (discreteStrictDiagramEquiv_isQuillenAdjunction D).WeakEquivalenceCriterion := by
    intro X Y _ _ f
    rw [discreteStrictDiagramEquiv_weakEquivalences_iff]
    have h1 : ((discreteStrictDiagramEquiv D).toAdjunction.homEquiv X Y).symm f =
        (discreteStrictDiagramEquiv D).functor.map f ≫
          (discreteStrictDiagramEquiv D).counitIso.hom.app Y := by
      rw [Adjunction.homEquiv_counit]
      rfl
    rw [h1]
    exact ⟨fun _ ↦ inferInstance,
      fun _ ↦ weakEquivalence_of_postcomp
        ((discreteStrictDiagramEquiv D).functor.map f)
        ((discreteStrictDiagramEquiv D).counitIso.hom.app Y)⟩
  exact ⟨(discreteStrictDiagramEquiv_isQuillenAdjunction D).left_isEquivalence_iff_criterion.2 hcrit,
    (discreteStrictDiagramEquiv_isQuillenAdjunction D).right_isEquivalence_iff_criterion.2 hcrit⟩

/-- The strict inclusion on the discrete simplicial category strictly commutes with the ordinary
inclusion `ProductPreservingDiagramModel.inclusion D`. -/
theorem discreteStrictDiagramEquiv_inclusion [HasFiniteProducts D] :
    (discreteStrictDiagramEquiv D).functor ⋙ ProductPreservingDiagramModel.inclusion D =
      inclusion (discreteProducts D) ⋙ (discreteDiagramEquiv D).functor := by
  rfl

end DiscreteCompatibility

end

end HigherToposTheory.SimplicialProductPreservingModel
