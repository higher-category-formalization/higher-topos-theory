module

public import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
public import HigherToposTheory.Chapter5.SubcategoryLimitClosureComplete
public import HigherToposTheory.Chapter5.PresentableFibrationClassifiers
public import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
public import HigherToposTheory.Chapter5.LimitClosedSectionNonRepleteRefutation
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# CoCartesian classification criterion for Proposition 5.4.7.11 hypotheses (HTT 5.4.7.12)

This file settles
[HTT Remark 5.4.7.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471)
(April 9, 2017, printed p. 453, PDF p. 471), which asserts that hypotheses `(i)` through `(iii)`
of [HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470) are
satisfied, in particular, if `p : X ⟶ S` is a coCartesian fibration classified by a functor
`S ⟶ C ⊆ Ĉat∞`.

## Contents

1. **Corrected replete form via genuine coCartesian classification (HTT Def. 3.3.2.2 / Prop. 3.3.2.5)**:
   Using `ClassifiesCocartesianFibration` (mounted in
   `HigherToposTheory.Chapter5.PresentableFibrationClassifiers`, the corrected coCartesian clause
   of Definition 3.3.2.2) in place of the earlier necessary condition
   `IsClassifiedByCocartesianFibration`, we prove for every replete subcategory
   `C : CatInfinitySubcategory.{v}` of `catInfinity.{v}` (with `v = u + 1` giving
   `largeCatInfinity.{u} = catInfinity.{u + 1}`):
   - `ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_iff_factorsThrough`:
     if `χ : S↑ ⟶ catInfinity.{v}` classifies `p : X ⟶ S`, then
     `SatisfiesSectionLimitHypotheses C p ↔ FactorsThroughSubcategory χ C.subcomplex`;
   - `ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_of_factorsThrough` and
     `ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_of_comp`:
     the replete form of Remark 5.4.7.12;
   - `satisfiesSectionLimitHypotheses_iff_exists_classifier_factorsThrough` and
     `exists_unique_classifier_subcomplex_of_satisfiesSectionLimitHypotheses`:
     a coCartesian fibration `p : X ⟶ S` satisfies hypotheses `(i)`–`(iii)` relative to `C` if and
     only if it is classified by a functor `S↑ ⟶ C.subcomplex`, unique up to homotopy in
     `C.subcomplex` (`CatInfinitySubcategory.areHomotopic_of_comp_subcomplex_ι`);
   - `ClassifiesCocartesianFibration.locallyCocartesianSections_of_factorsThrough` (and
     specializations to `colimitSubcategory` and `limitSubcategory`): direct bridge into
     `locallyCocartesianSectionsStatement` (corrected Proposition 5.4.7.11).

2. **Refutation of the literal printed non-replete statement (Hub #3700, #4252)**:
   Just as Propositions 5.4.7.10 and 5.4.7.11 fail without repleteness of `C`, the literal printed
   assertion of Remark 5.4.7.12 fails for non-replete HTT §1.2.11 subcategories
   `C : CatInfinitySubcategorySpec.{u + 1}` even when `C` satisfies printed conditions `(a)`–`(c)`
   of Proposition 5.4.7.11. Taking `C = doubleExponentialSpec.{u}` (from
   `LimitClosedSectionNonRepleteRefutation`), `S = Δ[0]`, `X = coskZero (Fin 3 → ULift (Fin 2))`,
   `p : X ⟶ Δ[0]`, and `χ = pointClassifier ⟨coskZero (ULift (Fin 2)), _⟩`:
   - `χ` factors through `doubleExponentialSubcategory.{u}`,
   - `χ` classifies `p` under both the corrected Definition 3.3.2.2
     (`classifiesCocartesianFibration_counterexamplePointProjection`) and the literal printed
     Definition 3.3.2.2 (`classifiesCartesianFibration_op_counterexamplePointProjection`),
   - yet the fiber over `0 ∈ Δ[0]` (both `vertexSections p 0` and strict `fiber p 0`) is isomorphic
     to `X`, which has `8 ≠ 2 ^ 2 ^ k` vertices and therefore fails hypothesis `(ii)` of
     Proposition 5.4.7.11 (`not_printedCocartesianClassifierSectionHypothesesStatement`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherToposTheory.ColimitPreservingSubcategoryCriteria
open HigherToposTheory.SubcategoryLimitClosureComplete
open HigherToposTheory.LocallyCocartesianSectionsNonRepleteCounterexample
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Equivalence invariance and edgewise factorization for `CatInfinitySubcategory` -/

namespace ColimitPreservingSubcategoryCriteria.CatInfinitySubcategory

/-- Morphism membership in a replete subcategory `C : CatInfinitySubcategory.{v}` is invariant
under `AreEquivalentFunctors`. -/
theorem hom_iff_of_areEquivalentFunctors (C : CatInfinitySubcategory.{v})
    {A B A' B' : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f')
    (hA : C.obj A) (hB : C.obj B) :
    C.hom f ↔ C.hom f' := by
  have forward {X Y X' Y' : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
      [X'.Quasicategory] [Y'.Quasicategory] {g : X ⟶ Y} {g' : X' ⟶ Y'}
      (hg : AreEquivalentFunctors g g') (hX : C.obj X) (hY : C.obj Y) (hmem : C.hom g) :
      C.hom g' := by
    obtain ⟨a, b, ha, hb, hab⟩ := hg
    have hX' : C.obj X' := C.obj_of_categoricalEquivalence ha hX
    have hY' : C.obj Y' := C.obj_of_categoricalEquivalence hb hY
    obtain ⟨a', ha₁, ha₂⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
    have ha'_eq : categoricalEquivalences a' :=
      (categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
    have ha'_hom : C.hom a' := C.hom_of_categoricalEquivalence hX' hX ha'_eq
    have hb_hom : C.hom b := C.hom_of_categoricalEquivalence hY hY' hb
    have hcomp : C.hom (a' ≫ g ≫ b) :=
      C.hom_comp hX' hX hY' ha'_hom (C.hom_comp hX hY hY' hmem hb_hom)
    have h1 : AreHomotopic (a' ≫ g ≫ b) (a' ≫ a ≫ g') := hab.comp_left a'
    have h2 : AreHomotopic (a' ≫ a) (𝟙 X') :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₂
    have h3 : AreHomotopic (a' ≫ a ≫ g') g' := by
      have h3' := h2.comp_right g'
      rw [Category.id_comp] at h3'
      rwa [← Category.assoc]
    exact C.hom_of_areHomotopic hX' hY' (h1.trans h3) hcomp
  obtain ⟨a, b, ha, hb, -⟩ := id h
  have hA' : C.obj A' := C.obj_of_categoricalEquivalence ha hA
  have hB' : C.obj B' := C.obj_of_categoricalEquivalence hb hB
  exact ⟨forward h hA hB, forward h.symm hA' hB'⟩

/-- An edge `catInfinityEdgeOf F` of `catInfinity.{v}` lies in `C.subcomplex` if and only if its
source and target belong to `C.obj` and `F` belongs to `C.hom`. -/
theorem mem_subcomplex_catInfinityEdgeOf_iff (C : CatInfinitySubcategory.{v})
    {A B : SmallQuasicategory.{v}} (F : A.1 ⟶ B.1) :
    SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ C.subcomplex.obj (op ⦋1⦌) ↔
      C.obj A.1 ∧ C.obj B.1 ∧ C.hom F := by
  let x : catInfinity.{v} _⦋0⦌ := catInfinity.vertexEquiv.symm A
  let y : catInfinity.{v} _⦋0⦌ := catInfinity.vertexEquiv.symm B
  have hx : catInfinity.vertexEquiv x = A := Equiv.apply_symm_apply _ A
  have hy : catInfinity.vertexEquiv y = B := Equiv.apply_symm_apply _ B
  let e : catInfinity.{v}.Edge x y :=
    Edge.mk (SSet.yonedaEquiv (catInfinityEdgeOf F))
      (by
        apply catInfinity.vertexEquiv.injective
        change catInfinity.vertexEquiv
          (catInfinity.{v}.map (SimplexCategory.δ (1 : Fin 2)).op
            (SSet.yonedaEquiv (catInfinityEdgeOf F))) = catInfinity.vertexEquiv x
        rw [SSet.yonedaEquiv_naturality, hx]
        exact ((catInfinity.edgeEquiv A B).symm F).property.1)
      (by
        apply catInfinity.vertexEquiv.injective
        change catInfinity.vertexEquiv
          (catInfinity.{v}.map (SimplexCategory.δ (0 : Fin 2)).op
            (SSet.yonedaEquiv (catInfinityEdgeOf F))) = catInfinity.vertexEquiv y
        rw [SSet.yonedaEquiv_naturality, hy]
        exact ((catInfinity.edgeEquiv A B).symm F).property.2)
  have hmem := C.mem_subcomplex_edge_iff e
  have hEq : ∀ {A' B' : SmallQuasicategory.{v}} (hA : A' = A) (hB : B' = B)
      (c : CoherentNerveEdge (show catInfinitySimplicial.{v} from A') B'),
      c.val = catInfinityEdgeOf F →
      (C.obj A'.1 ∧ C.obj B'.1 ∧ C.hom (catInfinity.edgeEquiv A' B' c) ↔
        C.obj A.1 ∧ C.obj B.1 ∧ C.hom F) := by
    rintro A' B' rfl rfl c hc
    have hce : c = (catInfinity.edgeEquiv A' B').symm F := Subtype.ext hc
    rw [hce, Equiv.apply_symm_apply]
  refine hmem.trans (hEq hx hy (coherentNerveEdgeOfEdge e) ?_)
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (catInfinityEdgeOf F)) = catInfinityEdgeOf F
  exact Equiv.symm_apply_apply _ _

/-- A functor `χ : T ⟶ catInfinity.{v}` factors through `C.subcomplex` if and only if its value
on every edge `Δ¹ ⟶ T` lies in `C.subcomplex`. -/
theorem factorsThrough_subcomplex_iff_edge (C : CatInfinitySubcategory.{v})
    {T : SSet.{v + 1}} (χ : T ⟶ catInfinity.{v}) :
    FactorsThroughSubcategory χ C.subcomplex ↔
      ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ T,
        SSet.yonedaEquiv (e ≫ χ) ∈ C.subcomplex.obj (op ⦋1⦌) := by
  constructor
  · rintro ⟨χ', rfl⟩ e
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (e ≫ χ')).property
  · intro h
    refine ⟨Subcomplex.lift χ ?_, Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨t, rfl⟩
    refine (C.mem_subcomplex_iff_edges (χ.app n t)).2 fun θ ↦ ?_
    have hval : catInfinity.{v}.map θ.op (χ.app n t) =
        SSet.yonedaEquiv ((stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t) ≫ χ) := by
      rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact (NatTrans.naturality_apply χ θ.op t).symm
    rw [hval]
    exact h (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm t)

private theorem areHomotopic_coherentIso {K : SSet.{w}} (f g : K ⟶ coherentIso.{w}) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{w}
  obtain ⟨z, H, h₀, h₁⟩ := exists_coherentIsoHomotopy_const_of_isWeaklyContractible
    coherentIso_isWeaklyContractible (𝟙 coherentIso.{w})
  have h : AreHomotopic (SSet.const z) (𝟙 coherentIso.{w}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁)
  have key (k : K ⟶ coherentIso.{w}) : AreHomotopic (SSet.const z) k := by
    simpa only [SSet.comp_const, Category.comp_id] using h.comp_left k
  exact (key f).symm.trans (key g)

private theorem areHomotopic_comp_coherentCylinder {K T D : SSet.{w}} [D.Quasicategory]
    (H : T ⊗ coherentIso.{w} ⟶ D) (a : K ⟶ T) (f g : K ⟶ coherentIso.{w}) :
    AreHomotopic (lift a f ≫ H) (lift a g ≫ H) := by
  have := coherentIso_kanComplex.{w}
  obtain ⟨G, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_coherentIso f g))
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder (lift (fst _ _ ≫ a) G ≫ H) ?_ ?_)
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₀]
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₁]

/-- Two functors `f, g : T ⟶ C.subcomplex` into a replete subcategory `C` of `catInfinity.{v}`
are homotopic in `C.subcomplex` if they are homotopic as functors into `catInfinity.{v}`. -/
theorem areHomotopic_of_comp_subcomplex_ι (C : CatInfinitySubcategory.{v})
    {T : SSet.{v + 1}} {f g : T ⟶ (C.subcomplex : SSet.{v + 1})}
    (h : AreHomotopic (f ≫ C.subcomplex.ι) (g ≫ C.subcomplex.ι)) :
    AreHomotopic f g := by
  obtain ⟨H, h₀, h₁⟩ :=
    exists_coherentCylinder_of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH : FactorsThroughSubcategory H C.subcomplex := by
    refine (C.factorsThrough_subcomplex_iff_edge H).2 fun e ↦ ?_
    let e₀ : (Δ[1] : SSet.{v + 1}) ⟶ T ⊗ coherentIso :=
      lift (e ≫ fst _ _) (SSet.const coherentIso.x₀)
    have he₀ : e₀ ≫ H = (e ≫ fst _ _) ≫ f ≫ C.subcomplex.ι := by
      rw [← h₀, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    have hhom : AreHomotopic (e ≫ H) (e₀ ≫ H) := by
      have he : lift (e ≫ fst _ _) (e ≫ snd _ _) = e := by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      have h' := areHomotopic_comp_coherentCylinder H (e ≫ fst _ _) (e ≫ snd _ _)
        (SSet.const coherentIso.x₀)
      rwa [he] at h'
    obtain ⟨A, B, F, hF⟩ : ∃ (A B : SmallQuasicategory.{v}) (F : A.1 ⟶ B.1),
      e ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨A', B', F', hF'⟩ : ∃ (A B : SmallQuasicategory.{v}) (F : A.1 ⟶ B.1),
      e₀ ≫ H = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hFF : AreEquivalentFunctors F F' :=
      .of_catInfinityEdgeOf_areHomotopic (by rwa [← hF, ← hF'])
    have := A.2
    have := B.2
    have := A'.2
    have := B'.2
    have hmem : SSet.yonedaEquiv (e₀ ≫ H) ∈ C.subcomplex.obj (op ⦋1⦌) := by
      rw [he₀]
      exact (C.factorsThrough_subcomplex_iff_edge (f ≫ C.subcomplex.ι)).1 ⟨f, rfl⟩ _
    rw [hF', C.mem_subcomplex_catInfinityEdgeOf_iff F'] at hmem
    obtain ⟨a, b, ha, hb, -⟩ := id hFF
    have hA : C.obj A.1 := (C.obj_iff_of_categoricalEquivalence ha).2 hmem.1
    have hB : C.obj B.1 := (C.obj_iff_of_categoricalEquivalence hb).2 hmem.2.1
    rw [hF, C.mem_subcomplex_catInfinityEdgeOf_iff F]
    exact ⟨hA, hB, (C.hom_iff_of_areEquivalentFunctors hFF hA hB).2 hmem.2.2⟩
  obtain ⟨H', rfl⟩ := hH
  have : (C.subcomplex : SSet.{v + 1}).Quasicategory := C.quasicategory_subcomplex
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · rw [← cancel_mono C.subcomplex.ι, Category.assoc, h₀]
  · rw [← cancel_mono C.subcomplex.ι, Category.assoc, h₁]

end ColimitPreservingSubcategoryCriteria.CatInfinitySubcategory

/-! ### Section 2: Corrected replete HTT Remark 5.4.7.12 via `ClassifiesCocartesianFibration` -/

private theorem exists_liftEdge {S : SSet.{v}}
    (e : (Δ[1] : SSet.{v + 1}) ⟶ (SSet.uliftFunctor.{v + 1, v}).obj S) :
    ∃ e₀ : (Δ[1] : SSet.{v}) ⟶ S,
      (uliftStdIso.{v, v + 1} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v + 1, v}).map e₀ = e := by
  obtain ⟨e₀, h⟩ := fullyFaithfulSSetULift.map_surjective ((uliftStdIso.{v, v + 1} ⦋1⦌).hom ≫ e)
  exact ⟨e₀, by rw [h, Iso.inv_hom_id_assoc]⟩

/-- **HTT Remark 5.4.7.12 (replete biconditional form, via Definition 3.3.2.2).**
Let `C : CatInfinitySubcategory.{v}` be a replete subcategory of `catInfinity.{v}` and let
`χ : S↑ ⟶ catInfinity.{v}` classify a coCartesian fibration `p : X ⟶ S`
(`ClassifiesCocartesianFibration p χ`). Then `p` satisfies hypotheses `(i)`–`(iii)` of
Proposition 5.4.7.11 relative to `C` if and only if `χ` factors through `C.subcomplex`. -/
theorem ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_iff_factorsThrough
    (C : CatInfinitySubcategory.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration p χ) :
    SatisfiesSectionLimitHypotheses C p ↔ FactorsThroughSubcategory χ C.subcomplex := by
  have hp : InnerFibration p :=
    SimplicialMap.IsCategoricalFibration.innerFibration hχ.1.isCategoricalFibration
  have (t : (Δ[0] : SSet.{v}) ⟶ S) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  have key (e : (Δ[1] : SSet.{v}) ⟶ S)
      (g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1))
      (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
      SSet.yonedaEquiv (classifierEdge χ e) ∈ C.subcomplex.obj (op ⦋1⦌) ↔
        C.obj (pullback p (edgeEndpointPoint e 0)) ∧
        C.obj (pullback p (edgeEndpointPoint e 1)) ∧
        C.hom g := by
    obtain ⟨A, B, F, hF⟩ : ∃ (A B : SmallQuasicategory.{v}) (F : A.1 ⟶ B.1),
      classifierEdge χ e = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have h := hχ.areEquivalentFunctors e hg hF
    have := A.2
    have := B.2
    obtain ⟨a, b, ha, hb, -⟩ := id h
    rw [hF, C.mem_subcomplex_catInfinityEdgeOf_iff F,
      ← C.obj_iff_of_categoricalEquivalence ha,
      ← C.obj_iff_of_categoricalEquivalence hb]
    exact and_congr_right fun h0 ↦ and_congr_right fun h1 ↦
      (C.hom_iff_of_areEquivalentFunctors h h0 h1).symm
  have exists_g (e : (Δ[1] : SSet.{v}) ⟶ S) :
      ∃ g, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g :=
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
      ((isLocallyCocartesianFibration_of_isCocartesianFibration hχ.1).isCocartesianFibration_pullback e)
  rw [C.factorsThrough_subcomplex_iff_edge]
  constructor
  · intro hsat e'
    obtain ⟨e, rfl⟩ := exists_liftEdge e'
    obtain ⟨g, hg⟩ := exists_g e
    exact (key e g hg).2 ⟨hsat.fiber_mem _, hsat.fiber_mem _, hsat.edgeFunctor_mem e g hg⟩
  · intro h
    refine
      { isCategoricalFibration := hχ.1.isCategoricalFibration
        isLocallyCocartesian := isLocallyCocartesianFibration_of_isCocartesianFibration hχ.1
        fiber_mem := fun s ↦ ?_
        edgeFunctor_mem := fun e g hg ↦ ((key e g hg).1 (h _)).2.2 }
    obtain ⟨g, hg⟩ := exists_g (SSet.const s)
    have h₀ := ((key _ g hg).1 (h _)).1
    rwa [edgeEndpointPoint_zero, SSet.comp_const] at h₀

/-- **HTT Remark 5.4.7.12 (replete form, via Definition 3.3.2.2).**
If `p : X ⟶ S` is a coCartesian fibration classified by a functor `χ : S↑ ⟶ catInfinity.{v}`
that factors through a replete subcategory `C.subcomplex ⊆ catInfinity.{v}`, then `p` satisfies
hypotheses `(i)`–`(iii)` of Proposition 5.4.7.11 relative to `C`. -/
theorem ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_of_factorsThrough
    (C : CatInfinitySubcategory.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hχ : ClassifiesCocartesianFibration p χ)
    (hfac : FactorsThroughSubcategory χ C.subcomplex) :
    SatisfiesSectionLimitHypotheses C p :=
  (hχ.satisfiesSectionLimitHypotheses_iff_factorsThrough C).2 hfac

/-- **HTT Remark 5.4.7.12 (replete form, explicit subcomplex classifier).**
If `p : X ⟶ S` is a coCartesian fibration classified by `G ≫ C.subcomplex.ι` for a functor
`G : S↑ ⟶ C.subcomplex` into a replete subcategory `C` of `catInfinity.{v}`, then `p` satisfies
hypotheses `(i)`–`(iii)` of Proposition 5.4.7.11 relative to `C`. -/
theorem ClassifiesCocartesianFibration.satisfiesSectionLimitHypotheses_of_comp
    (C : CatInfinitySubcategory.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    {G : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (C.subcomplex : SSet.{v + 1})}
    (hG : ClassifiesCocartesianFibration p (G ≫ C.subcomplex.ι)) :
    SatisfiesSectionLimitHypotheses C p :=
  hG.satisfiesSectionLimitHypotheses_of_factorsThrough C ⟨G, rfl⟩

/-- **HTT Remark 5.4.7.12 (replete existential classification characterization).**
A coCartesian fibration `p : X ⟶ S` satisfies hypotheses `(i)`–`(iii)` of Proposition 5.4.7.11
relative to a replete subcategory `C : CatInfinitySubcategory.{v}` if and only if `p` is
classified by a functor `G : S↑ ⟶ C.subcomplex ⊆ catInfinity.{v}`. -/
theorem satisfiesSectionLimitHypotheses_iff_exists_classifier_factorsThrough
    (C : CatInfinitySubcategory.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) :
    SatisfiesSectionLimitHypotheses C p ↔
      ∃ G : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (C.subcomplex : SSet.{v + 1}),
        ClassifiesCocartesianFibration p (G ≫ C.subcomplex.ι) := by
  constructor
  · intro hsat
    obtain ⟨χ, hχ⟩ := exists_classifiesCocartesianFibration hp
    obtain ⟨G, rfl⟩ := (hχ.satisfiesSectionLimitHypotheses_iff_factorsThrough C).1 hsat
    exact ⟨G, hχ⟩
  · rintro ⟨G, hG⟩
    exact hG.satisfiesSectionLimitHypotheses_of_comp C

/-- Every coCartesian fibration `p : X ⟶ S` satisfying hypotheses `(i)`–`(iii)` relative to a
replete subcategory `C : CatInfinitySubcategory.{v}` is classified by a functor
`G : S↑ ⟶ C.subcomplex`, unique up to homotopy of functors to `C.subcomplex`. -/
theorem exists_unique_classifier_subcomplex_of_satisfiesSectionLimitHypotheses
    (C : CatInfinitySubcategory.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (hsat : SatisfiesSectionLimitHypotheses C p) :
    ∃ G : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (C.subcomplex : SSet.{v + 1}),
      ClassifiesCocartesianFibration p (G ≫ C.subcomplex.ι) ∧
        ∀ G' : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (C.subcomplex : SSet.{v + 1}),
          ClassifiesCocartesianFibration p (G' ≫ C.subcomplex.ι) ↔ AreHomotopic G G' := by
  obtain ⟨G, hG⟩ := (satisfiesSectionLimitHypotheses_iff_exists_classifier_factorsThrough C hp).1 hsat
  exact ⟨G, hG, fun G' ↦
    ⟨fun hG' ↦ C.areHomotopic_of_comp_subcomplex_ι (hG.areHomotopic hG'),
     fun h ↦ hG.of_areHomotopic (h.comp_right _)⟩⟩

/-- **Combined HTT Remark 5.4.7.12 → Proposition 5.4.7.11 (replete bridge via genuine
classification).** If `p : X ⟶ S` over a `u`-small base `S` is a coCartesian fibration classified
by a functor `χ : S↑ ⟶ catInfinity.{v}` factoring through `C.subcomplex` for a replete subcategory
`C` compatible with `L : LimitClosedCatSubcategory.{u, v}`, then for every edge set `E`, the
section category `edgeCocartesianSections p E` belongs to `L` and morphisms into it are detected
by vertex evaluations. -/
theorem ClassifiesCocartesianFibration.locallyCocartesianSections_of_factorsThrough
    (C : CatInfinitySubcategory.{v}) (L : LimitClosedCatSubcategory.{u, v})
    (hObj : ∀ X : SSet.{v}, X.Quasicategory → (C.obj X ↔ L.Obj X))
    (hMor : ∀ {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y), C.hom f ↔ L.Mor f)
    {X S : SSet.{v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n))
    (hχ : ClassifiesCocartesianFibration p χ)
    (hfac : FactorsThroughSubcategory χ C.subcomplex)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    L.Obj (edgeCocartesianSections p E : SSet.{v}) ∧
      ∀ {Z : SSet.{v}}, L.Obj Z → ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
        L.Mor f ↔ ∀ s : S _⦋0⦌, L.Mor (f ≫ edgeCocartesianSectionsEvaluation p E s) :=
  satisfiesSectionLimitHypotheses_to_locallyCocartesianSections C L hObj hMor p hS
    (hχ.satisfiesSectionLimitHypotheses_of_factorsThrough C hfac) E

/-- **Combined HTT Proposition 5.4.7.11 + Remarks 5.4.7.12 & 5.4.7.13 (colimits, genuine
classification).** -/
theorem ClassifiesCocartesianFibration.colimitSubcategory_locallyCocartesianSections_of_factorsThrough
    (𝒦 : ObjectProperty SSet.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n))
    (hχ : ClassifiesCocartesianFibration p χ)
    (hfac : FactorsThroughSubcategory χ (colimitSubcategory 𝒦).subcomplex)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (edgeCocartesianSections p E : SSet.{v}).Quasicategory ∧
      AdmitsColimitsIndexedBy 𝒦 (edgeCocartesianSections p E : SSet.{v}) ∧
      ∀ {Z : SSet.{v}} [Z.Quasicategory], AdmitsColimitsIndexedBy 𝒦 Z →
        ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
          PreservesColimitsIndexedBy 𝒦 f ↔
            ∀ s : S _⦋0⦌, PreservesColimitsIndexedBy 𝒦
              (f ≫ edgeCocartesianSectionsEvaluation p E s) :=
  colimitSubcategory_locallyCocartesianSections 𝒦 p hS
    (hχ.satisfiesSectionLimitHypotheses_of_factorsThrough _ hfac) E

/-- **Combined HTT Proposition 5.4.7.11 + Remarks 5.4.7.12 & 5.4.7.13 (limits, genuine
classification).** -/
theorem ClassifiesCocartesianFibration.limitSubcategory_locallyCocartesianSections_of_factorsThrough
    (𝒦 : ObjectProperty SSet.{v}) {X S : SSet.{v}} {p : X ⟶ S}
    {χ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ catInfinity.{v}}
    (hS : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n))
    (hχ : ClassifiesCocartesianFibration p χ)
    (hfac : FactorsThroughSubcategory χ (limitSubcategory 𝒦).subcomplex)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (edgeCocartesianSections p E : SSet.{v}).Quasicategory ∧
      AdmitsLimitsIndexedBy 𝒦 (edgeCocartesianSections p E : SSet.{v}) ∧
      ∀ {Z : SSet.{v}} [Z.Quasicategory], AdmitsLimitsIndexedBy 𝒦 Z →
        ∀ f : Z ⟶ (edgeCocartesianSections p E : SSet.{v}),
          PreservesLimitsIndexedBy 𝒦 f ↔
            ∀ s : S _⦋0⦌, PreservesLimitsIndexedBy 𝒦
              (f ≫ edgeCocartesianSectionsEvaluation p E s) :=
  limitSubcategory_locallyCocartesianSections 𝒦 p hS
    (hχ.satisfiesSectionLimitHypotheses_of_factorsThrough _ hfac) E

/-! ### Section 3: Refutation of the literal printed non-replete HTT Remark 5.4.7.12 -/

namespace CocartesianClassifierNonRepleteCounterexample

/-- The eight-vertex contractible Kan complex `coskZero (Fin 3 → ULift (Fin 2))`. -/
abbrev eightPoints : SSet.{u + 1} :=
  coskZero (Fin 3 → ULift.{u + 1} (Fin 2))

instance : eightPoints.{u}.KanComplex := coskZero.kanComplex

/-- The coCartesian fibration `eightPoints ⟶ Δ[0]` of the counterexample. -/
abbrev counterexamplePointProjection : eightPoints.{u} ⟶ (Δ[0] : SSet.{u + 1}) :=
  stdSimplex.isTerminalObj₀.from eightPoints.{u}

/-- The classifying functor `Δ[0]↑ ⟶ Ĉat∞` sending the single vertex to `twoPoints`
(`coskZero (ULift (Fin 2))`). -/
abbrev counterexampleClassifier :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[0] : SSet.{u + 1}) ⟶ largeCatInfinity.{u} :=
  pointClassifier ⟨twoPoints.{u}, inferInstance⟩

/-- `counterexampleClassifier` factors through the non-replete subcategory
`doubleExponentialSubcategory`. -/
theorem factorsThrough_counterexampleClassifier :
    FactorsThroughSubcategory counterexampleClassifier.{u} doubleExponentialSubcategory.{u} := by
  refine ⟨SSet.const twoPointsVertex.{u}, ?_⟩
  ext n x
  rfl

/-- Any map between nonempty `0`-coskeletal simplicial sets is a categorical equivalence
(both are contractible Kan complexes). -/
private theorem isCategoricalEquivalence_coskZero {A B : Type (u + 1)}
    [Nonempty A] [Nonempty B] (f : coskZero A ⟶ coskZero B) :
    SimplicialMap.IsCategoricalEquivalence f := by
  have : (coskZero A).KanComplex := coskZero.kanComplex
  have : (coskZero B).KanComplex := coskZero.kanComplex
  have htriv {C : Type (u + 1)} [Nonempty C] :
      categoricalEquivalences (terminal.from (coskZero C)) := by
    have h : (SSet.categoricalFibrations ⊓ SSet.categoricalEquivalences)
        (terminal.from (coskZero C)) := by
      rw [SSet.categoricalFibrations_inf_categoricalEquivalences,
        ← trivialKanFibrations_eq_rlp_monomorphisms]
      exact coskZero.trivialKanFibrations_terminal_from
    exact h.2
  have hA : categoricalEquivalences (terminal.from (coskZero A)) := htriv
  have hB : categoricalEquivalences (terminal.from (coskZero B)) := htriv
  have hcomp : f ≫ terminal.from (coskZero B) = terminal.from (coskZero A) :=
    terminal.hom_ext _ _
  exact .of_categoricalEquivalences f
    (categoricalEquivalences.of_postcomp f (terminal.from (coskZero B)) hB (hcomp ▸ hA))

/-- `counterexampleClassifier` classifies `counterexamplePointProjection` in the corrected sense
of HTT Definition 3.3.2.2 (`ClassifiesCocartesianFibration`). -/
theorem classifiesCocartesianFibration_counterexamplePointProjection :
    ClassifiesCocartesianFibration counterexamplePointProjection.{u} counterexampleClassifier.{u} := by
  refine (classifiesCocartesianFibration_point_iff eightPoints.{u}
    ⟨twoPoints.{u}, inferInstance⟩).2 ?_
  refine ⟨(coskZero.homEquiv twoPoints.{u}).symm (fun _ _ ↦ ULift.up 0), ?_⟩
  exact isCategoricalEquivalence_coskZero _

/-- Every `coskZero A` is isomorphic to its own opposite via order reversal on `Fin (n + 1)`. -/
private def coskZeroOpIso (A : Type (u + 1)) : (coskZero A).op ≅ coskZero A where
  hom :=
    { app n := TypeCat.ofHom fun x i ↦ x i.rev
      naturality n m f := by
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        change x (f.unop.toOrderHom i.rev.rev).rev = x (f.unop.toOrderHom i).rev
        rw [Fin.rev_rev] }
  inv :=
    { app n := TypeCat.ofHom fun x i ↦ x i.rev
      naturality n m f := by
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        change x (f.unop.toOrderHom i.rev) = x (f.unop.toOrderHom i.rev).rev.rev
        rw [Fin.rev_rev] }
  hom_inv_id := by
    ext n x
    funext i
    exact congrArg x (Fin.rev_rev i)
  inv_hom_id := by
    ext n x
    funext i
    exact congrArg x (Fin.rev_rev i)

/-- `counterexampleClassifier` also classifies `counterexamplePointProjection` under the literal
printed coCartesian clause of HTT Definition 3.3.2.2 (`χᵒᵖ` classifies `pᵒᵖ`). -/
theorem classifiesCartesianFibration_op_counterexamplePointProjection :
    ClassifiesCartesianFibration (S := (Δ[0] : SSet.{u + 1}).op)
      (opFunctor.map counterexamplePointProjection.{u})
      (opFunctor.map counterexampleClassifier.{u} ≫ catInfinity.oppositeIso.hom) := by
  refine (classifiesCartesianFibration_op_point_iff eightPoints.{u}
    ⟨twoPoints.{u}, inferInstance⟩).2 ?_
  let f : twoPoints.{u}.op ⟶ eightPoints.{u} :=
    (coskZeroOpIso (ULift.{u + 1} (Fin 2))).hom ≫
      (coskZero.homEquiv twoPoints.{u}).symm (fun _ _ ↦ ULift.up 0)
  have hf : SimplicialMap.IsCategoricalEquivalence f :=
    .of_categoricalEquivalences f (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _)
      (isCategoricalEquivalence_coskZero _).categoricalEquivalences)
  exact ⟨f, hf⟩

/-- `eightPoints` does not satisfy `DoubleExponentialObj` because `2 ^ 3 ≠ 2 ^ 2 ^ k`. -/
theorem not_doubleExponentialObj_eightPoints : ¬ DoubleExponentialObj eightPoints.{u} := by
  rintro ⟨A, ⟨e⟩, k, hk⟩
  let e₀ : eightPoints.{u} _⦋0⦌ ≃ A :=
    (e.app (op ⦋0⦌)).toEquiv.trans (Equiv.funUnique (Fin 1) A)
  let e₁ : eightPoints.{u} _⦋0⦌ ≃ (Fin 3 → ULift.{u + 1} (Fin 2)) :=
    Equiv.funUnique (Fin 1) (Fin 3 → ULift.{u + 1} (Fin 2))
  have h8 : Nat.card A = 2 ^ 3 := by
    rw [Nat.card_congr (e₀.symm.trans e₁), Nat.card_fun]
    simp
  exact two_pow_three_ne k (h8.symm.trans hk)

/-- The strict fiber `fiber counterexamplePointProjection 0` is isomorphic to `eightPoints` and
therefore does not belong to `doubleExponentialSpec`. -/
theorem not_doubleExponentialObj_fiber :
    ¬ DoubleExponentialObj
      (fiber counterexamplePointProjection.{u} (stdSimplex.obj₀Equiv.symm 0)) := by
  intro ⟨A, ⟨e⟩, k, hk⟩
  have hs : IsIso (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)]
    infer_instance
  let π : fiber counterexamplePointProjection.{u} (stdSimplex.obj₀Equiv.symm 0) ≅ eightPoints.{u} :=
    asIso (pullback.fst counterexamplePointProjection.{u} _)
  exact not_doubleExponentialObj_eightPoints.{u} ⟨A, ⟨π.symm ≪≫ e⟩, k, hk⟩

/-- The section-space fiber `vertexSections counterexamplePointProjection 0` is isomorphic to
`eightPoints` and therefore does not belong to `doubleExponentialSpec`. -/
theorem not_doubleExponentialObj_vertexSections :
    ¬ DoubleExponentialObj
      (vertexSections counterexamplePointProjection.{u} (stdSimplex.obj₀Equiv.symm 0)) := by
  intro ⟨A, ⟨e⟩, k, hk⟩
  let eIso : fiber counterexamplePointProjection.{u} (stdSimplex.obj₀Equiv.symm 0) ≅
      vertexSections counterexamplePointProjection.{u} (stdSimplex.obj₀Equiv.symm 0) :=
    pullback.congrHom rfl (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply]) ≪≫
      (pointSectionSpaceIso counterexamplePointProjection.{u} _).symm
  exact not_doubleExponentialObj_fiber.{u} ⟨A, ⟨eIso ≪≫ e⟩, k, hk⟩

end CocartesianClassifierNonRepleteCounterexample

open CocartesianClassifierNonRepleteCounterexample

/-- **[HTT Remark 5.4.7.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471), as printed
(non-replete `C ⊆ Ĉat∞`).**
For every HTT §1.2.11 subcategory `C : CatInfinitySubcategorySpec.{u + 1}` of `Ĉat∞` satisfying
printed conditions `(a)`, `(b)`, `(c)` of Proposition 5.4.7.11, every `u`-small base `S`, and
every coCartesian fibration `p : X ⟶ S` classified by a functor `χ : S↑ ⟶ Ĉat∞` factoring through
`C`, `p` satisfies hypothesis `(ii)` of Proposition 5.4.7.11 (every fiber `vertexSections p s`
belongs to `C`). -/
def PrintedCocartesianClassifierSectionHypothesesStatement : Prop :=
  ∀ C : CatInfinitySubcategorySpec.{u + 1},
    (∀ {K : SSet.{u + 2}}, (∀ n : SimplexCategoryᵒᵖ, Small.{u} (K.obj n)) →
      ∀ q : K ⟶ (catInfinitySubcategoryOfSpec C : SSet.{u + 2}),
        ∃ g : simplicialLeftCone K ⟶ (catInfinitySubcategoryOfSpec C : SSet.{u + 2}),
          simplicialLeftConeDiagram.app K ≫ g = q ∧ IsLimitDiagram g) →
    (∀ {K : SSet.{u + 2}}, (∀ n : SimplexCategoryᵒᵖ, Small.{u} (K.obj n)) →
      ∀ g : simplicialLeftCone K ⟶ (catInfinitySubcategoryOfSpec C : SSet.{u + 2}),
        IsLimitDiagram g → IsLimitDiagram (g ≫ (catInfinitySubcategoryOfSpec C).ι)) →
    (∀ X : SmallQuasicategory.{u + 1}, C.obj X →
      C.obj ⟨(ihom (Δ[1] : SSet.{u + 1})).obj X.1,
        @functorSimplicialSet_quasicategory _ _ X.2⟩) →
    (∀ X Y : SmallQuasicategory.{u + 1}, C.obj X → C.obj Y →
      ∀ f : X.1 ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y.1,
        C.hom (C := X) (D := ⟨_, @functorSimplicialSet_quasicategory _ _ Y.2⟩) f ↔
          ∀ v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1],
            C.hom (C := X) (D := Y) (f ≫ arrowEvaluation v Y.1)) →
    ∀ {X S : SSet.{u + 1}} (p : X ⟶ S)
      (χ : (SSet.uliftFunctor.{u + 2, u + 1}).obj S ⟶ largeCatInfinity.{u}),
      (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
      ClassifiesCocartesianFibration p χ →
      FactorsThroughSubcategory χ (catInfinitySubcategoryOfSpec C) →
      ∀ s : S _⦋0⦌, ∃ h : (vertexSections p s).Quasicategory, C.obj ⟨_, h⟩

/-- **The literal printed HTT Remark 5.4.7.12 is false without repleteness of `C`.**
On `doubleExponentialSpec.{u}` (which satisfies printed conditions `(a)`–`(c)` of Proposition
5.4.7.11), `eightPoints ⟶ Δ[0]` is a coCartesian fibration classified by the constant functor at
`twoPoints ∈ doubleExponentialSpec`, yet its fiber over `0 ∈ Δ[0]` has `8 ≠ 2 ^ 2 ^ k` vertices
and fails hypothesis `(ii)`. -/
theorem not_printedCocartesianClassifierSectionHypothesesStatement :
    ¬ PrintedCocartesianClassifierSectionHypothesesStatement.{u} := by
  intro h
  obtain ⟨_, hfib⟩ := h doubleExponentialSpec.{u}
    (fun _ q ↦ exists_isLimitDiagram_doubleExponentialSubcategory q)
    (fun _ g _ ↦ isLimitDiagram_comp_doubleExponentialSubcategory_ι g)
    (fun _ hX ↦ doubleExponentialObj_ihom hX)
    (fun _ _ _ _ _ ↦ ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩)
    counterexamplePointProjection.{u}
    counterexampleClassifier.{u}
    (small_stdSimplex 0)
    classifiesCocartesianFibration_counterexamplePointProjection.{u}
    factorsThrough_counterexampleClassifier.{u}
    (stdSimplex.obj₀Equiv.symm 0)
  exact not_doubleExponentialObj_vertexSections.{u} hfib

end

end HigherToposTheory
