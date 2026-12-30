module

public import HigherToposTheory.Chapter2.LocallyCartesianFibrations
public import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.OppositeSectionSpaces
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.LimitClosedSectionNonRepleteRefutation
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Cartesian dual of HTT Proposition 5.4.7.11 (HTT Remark 5.4.7.14)

[HTT Remark 5.4.7.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471)
(April 9, 2017, printed p. 453) asserts that in the situation of
[HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(printed pp. 452–453), one can replace "coCartesian" by "Cartesian" everywhere to obtain a dual
result, by applying Proposition 5.4.7.11 to `Xᵒᵖ ⟶ Sᵒᵖ` after replacing `C` by its preimage under
the opposition involution of `hĈat∞`.

This module establishes both halves of the formal status of Remark 5.4.7.14:

1. **Refutation of the literal printed non-replete statement (Claim A, Hub #3700).**
   Just as for Propositions 5.4.7.10 and 5.4.7.11, HTT subcategories (Section 1.2.11) need not be
   replete. On the non-replete full subcategory `doubleExponentialSpec` of `Ĉat∞` from
   `HigherToposTheory/Chapter5/LimitClosedSectionNonRepleteRefutation.lean`, the product projection
   `coskZero (Fin 2) × Δ² ⟶ Δ²` is also a Cartesian (hence locally Cartesian) fibration with fibers
   in `C`, yet for `E = ∅` its section category `markedCartesianSections p ∅` has `8` vertices and
   does not belong to `C`. This refutes `PrintedLocallyCartesianSectionsStatement` in every
   universe (`not_printedLocallyCartesianSectionsStatement`).

2. **Unconditional corrected replete Cartesian dual via `p.op` and `C.op` (Claim B).**
   For a replete limit-closed subcategory `C : LimitClosedCatSubcategory.{u, v}`, we construct its
   opposition preimage `LimitClosedCatSubcategory.op C : LimitClosedCatSubcategory.{u, v}`, show
   that simplicial opposition intertwines local Cartesianity (`isLocallyCocartesianFibration_op_iff`),
   right- and left-associated edge functors, and the actual marked section full subcategories
   `markedCartesianSectionsOpIso : (markedCartesianSections p E : SSet.{v}).op ≅
   (edgeCocartesianSections (SSet.opFunctor.map p) (opEdgeMap '' E) : SSet.{v})` compatibly with
   vertex evaluations (`markedCartesianSectionsEvaluation_op_comm`), and apply
   `locallyCocartesianSectionsStatement` to `C.op` and `SSet.opFunctor.map p` to obtain
   `locallyCartesianSectionsStatement : LocallyCartesianSectionsStatement.{u, v}`.

## Attribution

The opposition-adapter design for marked sections, evaluation squares, and the guarded morphism
predicate of `LimitClosedCatSubcategory.op` adapts the sketches and public-API formulas contributed
by `Yonoha` on Hub #3818:
- Pullback-edge opposition (`lop`, `original_edge`, `original_edge_iff`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3818#issuecomment-7979886790
- Guarded `LimitClosedCatSubcategory.op` morphism predicate,
  `IntervalCorrespondence.isAssociatedRight_opposite_iff` edge-transport reduction, and marked
  full-subcategory isomorphism assembly:
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3818#issuecomment-8020917213
- Family evaluation comparison (`sectionSpaceOpIso_family`):
  https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3818#issuecomment-8044208761
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Marked Cartesian section subcategories -/

section MarkedCartesianSections

variable {X S : SSet.{v}}

/-- The Cartesian dual of condition `(∗)` in HTT Proposition 5.4.7.11 (HTT Remark 5.4.7.14):
the section carries every edge `e ∈ E` to a `pₑ`-Cartesian edge of `Δ¹ ×_S X`. -/
@[expose]
def cartesianOnEdges (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    ObjectProperty (sectionSpace p (𝟙 S)).HomotopyCategory := fun x ↦
  ∀ e ∈ E, HigherToposTheory.IsCartesianEdge (pullback.snd p e)
    (sectionEdge p (SSet.HomotopyCategory.objEquiv x) e)

/-- The full subcategory `Y ⊆ Map_S(S, X)` of sections carrying every edge `e ∈ E` to a
`pₑ`-Cartesian edge of `Δ¹ ×_S X`. -/
abbrev markedCartesianSections (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (sectionSpace p (𝟙 S)).Subcomplex :=
  fullSubcategory _ (cartesianOnEdges p E)

/-- The evaluation `Y ⟶ X_s` at a vertex `s` of `S`. -/
abbrev markedCartesianSectionsEvaluation (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S))
    (s : S _⦋0⦌) : (markedCartesianSections p E : SSet.{v}) ⟶ vertexSections p s :=
  (markedCartesianSections p E).ι ≫ sectionVertexEvaluation p (𝟙 S) s

/-- When `E = ∅`, the Cartesian and coCartesian marked section subcomplexes coincide literally. -/
theorem markedCartesianSections_empty_eq_edgeCocartesianSections (p : X ⟶ S) :
    markedCartesianSections p ∅ = edgeCocartesianSections p ∅ := by
  have hprop : cartesianOnEdges p ∅ = cocartesianOnEdges p ∅ := by
    ext x
    simp [cartesianOnEdges, cocartesianOnEdges]
  rw [markedCartesianSections, edgeCocartesianSections, hprop]

end MarkedCartesianSections

/-! ### Claim A: Formal refutation of the literal printed non-replete Remark 5.4.7.14 -/

section PrintedRefutation

open LocallyCocartesianSectionsNonRepleteCounterexample

/-- **[HTT Remark 5.4.7.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471), as
printed** (Cartesian dual of Proposition 5.4.7.11 without assuming repleteness of `C`). -/
@[expose]
def PrintedLocallyCartesianSectionsStatement : Prop :=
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
    ∀ {X S : SSet.{u + 1}} (p : X ⟶ S),
      (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
      categoricalFibrations p → IsLocallyCartesianFibration p →
      (∀ s : S _⦋0⦌, ∃ h : (vertexSections p s).Quasicategory, C.obj ⟨_, h⟩) →
      (∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 1 ⟶
          correspondenceFiber (pullback.snd p e) 0),
        (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedRight F →
          ∀ h₁ h₀, C.hom (C := ⟨_, h₁⟩) (D := ⟨_, h₀⟩) F) →
      ∀ E : Set ((Δ[1] : SSet.{u + 1}) ⟶ S),
        ∃ hY : (markedCartesianSections p E : SSet.{u + 1}).Quasicategory,
          C.obj ⟨_, hY⟩ ∧
            ∀ Z : SmallQuasicategory.{u + 1}, C.obj Z →
              ∀ f : Z.1 ⟶ (markedCartesianSections p E : SSet.{u + 1}),
                C.hom (C := Z) (D := ⟨_, hY⟩) f ↔
                  ∀ (s : S _⦋0⦌) (h : (vertexSections p s).Quasicategory),
                    C.hom (C := Z) (D := ⟨_, h⟩) (f ≫ markedCartesianSectionsEvaluation p E s)

/-- The product projection `X ⊗ S ⟶ S` is a Cartesian fibration whenever `X` is a
quasicategory. -/
theorem isCartesianFibration_snd_of_quasicategory (X S : SSet.{v}) [X.Quasicategory] :
    IsCartesianFibration (snd X S) := by
  have hpb : IsPullback (fst X S) (snd X S) (terminal.from X) (terminal.from S) := by
    refine ⟨⟨terminal.hom_ext _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift s.fst s.snd)
      (fun s ↦ CartesianMonoidalCategory.lift_fst _ _)
      (fun s ↦ CartesianMonoidalCategory.lift_snd _ _)
      (fun s m hm₁ hm₂ ↦ CartesianMonoidalCategory.hom_ext _ _ (by simpa) (by simpa))⟩⟩
  have hKan : (⊤_ SSet.{v}).KanComplex := by
    have htriv : trivialKanFibrations (terminal.from (⊤_ SSet.{v})) := by
      rw [show terminal.from (⊤_ SSet.{v}) = 𝟙 _ from terminal.hom_ext _ _]
      exact trivialKanFibrations.of_isIso _
    exact kanComplex_of_trivialKanFibrations_terminal_from htriv
  have hTerm : IsCartesianFibration (terminal.from X) :=
    isCartesianFibration_iff_categoricalFibrations_of_kanComplex.2
      ((quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance)
  exact isCartesianFibration_of_isPullback hpb hTerm

/-- The product projection `coskZero (Fin 2) ⊗ Δ² ⟶ Δ²` is also a Cartesian fibration. -/
theorem isCartesianFibration_counterexampleProjection :
    IsCartesianFibration counterexampleProjection.{u} :=
  isCartesianFibration_snd_of_quasicategory twoPoints.{u} (Δ[2] : SSet.{u + 1})

/-- The product projection `coskZero (Fin 2) ⊗ Δ² ⟶ Δ²` is a locally Cartesian fibration. -/
theorem isLocallyCartesianFibration_counterexampleProjection :
    IsLocallyCartesianFibration counterexampleProjection.{u} :=
  isCartesianFibration_counterexampleProjection.isLocallyCartesianFibration

/-- For `E = ∅`, `markedCartesianSections counterexampleProjection ∅` is not in
`doubleExponentialSpec`. -/
theorem not_doubleExponentialObj_markedCartesianSections :
    ¬ DoubleExponentialObj
      (markedCartesianSections counterexampleProjection.{u} ∅ : SSet.{u + 1}) := by
  rw [markedCartesianSections_empty_eq_edgeCocartesianSections]
  exact not_doubleExponentialObj_edgeCocartesianSections

/-- **The literal printed non-replete HTT Remark 5.4.7.14 is false** in every universe `u`. -/
theorem not_printedLocallyCartesianSectionsStatement :
    ¬ PrintedLocallyCartesianSectionsStatement.{u} := by
  intro h
  obtain ⟨_, hY, -⟩ := h doubleExponentialSpec
    (fun _ q ↦ exists_isLimitDiagram_doubleExponentialSubcategory q)
    (fun _ g _ ↦ isLimitDiagram_comp_doubleExponentialSubcategory_ι g)
    (fun _ hX ↦ doubleExponentialObj_ihom hX)
    (fun _ _ _ _ _ ↦ ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩)
    counterexampleProjection (small_stdSimplex 2)
    categoricalFibrations_counterexampleProjection
    isLocallyCartesianFibration_counterexampleProjection
    (fun s ↦ by
      have := (doubleExponentialObj_vertexSections s).kanComplex
      exact ⟨inferInstance, doubleExponentialObj_vertexSections s⟩)
    (fun _ _ _ _ _ ↦ trivial) ∅
  exact not_doubleExponentialObj_markedCartesianSections hY

end PrintedRefutation

/-! ### Opposition helpers for Claim B -/

section OpHelpers

private theorem quasicategory_of_op_general {X : SSet.{v}} (hX : X.op.Quasicategory) :
    X.Quasicategory := by
  have hOpOp : ((opFunctor ⋙ opFunctor).obj X).Quasicategory := quasicategory_op
  refine (quasicategory_iff_categoricalFibrations_terminal_from X).2 ?_
  rw [show terminal.from X = (opFunctorCompOpFunctorIso.app X).inv ≫
      terminal.from ((opFunctor ⋙ opFunctor).obj X) from Subsingleton.elim _ _]
  exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
    ((quasicategory_iff_categoricalFibrations_terminal_from _).1 hOpOp)

private theorem op_op_map_eq_general {C D : SSet.{v}} (k : C ⟶ D) :
    opFunctor.map (opFunctor.map k) =
      (opFunctorCompOpFunctorIso.app C).hom ≫ k ≫ (opFunctorCompOpFunctorIso.app D).inv := by
  have hnat : opFunctor.map (opFunctor.map k) ≫ (opFunctorCompOpFunctorIso.app D).hom =
      (opFunctorCompOpFunctorIso.app C).hom ≫ k :=
    opFunctorCompOpFunctorIso.hom.naturality k
  rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem stdSimplex_zero_hom_one_cases_general (x : (Δ[0] : SSet.{v}) ⟶ Δ[1]) :
    x = stdSimplex.δ 0 ∨ x = stdSimplex.δ 1 := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (stdSimplex.obj₀Equiv (yonedaEquiv x)) with h | h
  · right
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]; rfl
  · left
    apply yonedaEquiv.injective
    apply stdSimplex.obj₀Equiv.injective
    rw [h]; rfl

private theorem arrowEvaluation_eq_evalAtVertex (v : (Δ[0] : SSet.{v}) ⟶ Δ[1]) (Y : SSet.{v}) :
    arrowEvaluation v Y = evalAtVertex (yonedaEquiv v) Y := by
  rw [arrowEvaluation, pointCotensorNatIso_hom_app, ← Category.assoc]
  have h1 : (pre v).app Y ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 ((ihom (Δ[0] : SSet.{v})).obj Y)) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom (Δ[1] : SSet.{v})).obj Y)) ≫
        ((Δ[0] : SSet.{v}) ◁ (pre v).app Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [h1, Category.assoc, ← uncurry_eq, ← Category.id_comp ((pre v).app Y), uncurry_pre_app,
    uncurry_id_eq_ev, ← Category.assoc]
  have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
      (𝟙 ((ihom (Δ[1] : SSet.{v})).obj Y)) ≫ (v ▷ (ihom (Δ[1] : SSet.{v})).obj Y) =
      lift (SSet.const (yonedaEquiv v)) (𝟙 ((ihom (Δ[1] : SSet.{v})).obj Y)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
        SSet.const_comp]
      congr 1
      have h0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{v}) _⦋0⦌) =
          yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) := by
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [h0, ← SSet.yonedaEquiv_comp, Category.id_comp]
    · simp
  rw [h2]
  rfl

/-- Opposition isomorphism on arrow categories `Fun(Δ¹, Y)ᵒᵖ ≅ Fun(Δ¹, Yᵒᵖ)`. -/
def arrowCategoryOpIso (Y : SSet.{v}) :
    ((ihom (Δ[1] : SSet.{v})).obj Y).op ≅ (ihom (Δ[1] : SSet.{v})).obj Y.op :=
  let ePre : (ihom (Δ[1] : SSet.{v}).op).obj Y.op ≅ (ihom (Δ[1] : SSet.{v})).obj Y.op :=
    { hom := (pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app Y.op
      inv := (pre (stdSimplex.opIso.{v} ⦋1⦌).hom).app Y.op
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl }
  functorSimplicialSetOpIso (Δ[1] : SSet.{v}) Y ≪≫ ePre

set_option backward.isDefEq.respectTransparency false in
theorem arrowCategoryOpIso_hom_arrowEvaluation (Y : SSet.{v}) (i : Fin 2) :
    (arrowCategoryOpIso Y).hom ≫ arrowEvaluation (stdSimplex.δ i.rev) Y.op =
      opFunctor.map (arrowEvaluation (stdSimplex.δ i) Y) := by
  rw [arrowEvaluation_eq_evalAtVertex, arrowEvaluation_eq_evalAtVertex]
  have hPre : (pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app Y.op ≫
      evalAtVertex (SSet.yonedaEquiv (stdSimplex.δ i.rev)) Y.op =
      evalAtVertex (opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ i))) Y.op := by
    rw [comp_evalAtVertex, ← Category.id_comp ((pre _).app Y.op), uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc]
    have hlift : lift (SSet.const (SSet.yonedaEquiv (stdSimplex.δ i.rev)))
          (𝟙 ((ihom (Δ[1] : SSet.{v}).op).obj Y.op)) ≫
        ((stdSimplex.opIso.{v} ⦋1⦌).inv ▷ (ihom (Δ[1] : SSet.{v}).op).obj Y.op) =
        lift (SSet.const (opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ i))))
          (𝟙 ((ihom (Δ[1] : SSet.{v}).op).obj Y.op)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
        congr 1
        have hδ := LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality.{v}
          (SimplexCategory.δ i.rev)
        rw [SimplexCategory.rev_map_δ, Fin.rev_rev] at hδ
        have h1 : SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ (stdSimplex.opIso.{v} ⦋1⦌).inv) =
            SSet.yonedaEquiv ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i)) :=
          congrArg SSet.yonedaEquiv hδ
        rw [SSet.yonedaEquiv_comp] at h1
        rw [h1]
        have h0 : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ i) =
            SSet.yonedaEquiv.symm (opObjEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ i))) := by
          have hEq : stdSimplex.δ i = SSet.const (SSet.yonedaEquiv (stdSimplex.δ i)) := by
            rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
          rw [SSet.yonedaEquiv_symm_zero, hEq, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc,
            SSet.yonedaEquiv_const]
        rw [h0, Equiv.apply_symm_apply]
      · simp
    rw [hlift]
    rfl
  change (functorSimplicialSetOpIso (Δ[1] : SSet.{v}) Y).hom ≫
      ((pre (stdSimplex.opIso.{v} ⦋1⦌).inv).app Y.op ≫
        evalAtVertex (SSet.yonedaEquiv (stdSimplex.δ i.rev)) Y.op) = _
  rw [hPre]
  exact functorSimplicialSetOpIso_hom_evalAtVertex (SSet.yonedaEquiv (stdSimplex.δ i)) Y

end OpHelpers

/-! ### Opposition of `LimitClosedCatSubcategory` -/

namespace LimitClosedCatSubcategory

/-- The preimage of a replete limit-closed subcategory `C ⊆ Ĉat∞` under the opposition
involution (HTT Remark 5.4.7.14). Objects are quasicategories `X` with `X.op ∈ C`, and morphisms
are functors `f : X ⟶ Y` between objects of `C.op` with `f.op ∈ C`. -/
def op (C : LimitClosedCatSubcategory.{u, v}) : LimitClosedCatSubcategory.{u, v} where
  Obj X := C.Obj X.op
  Mor {X Y} f := C.Obj X.op ∧ C.Obj Y.op ∧ C.Mor (opFunctor.map f)
  quasicategory_of_obj hX := quasicategory_of_op_general (C.quasicategory_of_obj hX)
  mor_id hX := ⟨hX, hX, by rw [opFunctor.map_id]; exact C.mor_id hX⟩
  mor_comp hf hg := ⟨hf.1, hg.2.1, by rw [opFunctor.map_comp]; exact C.mor_comp hf.2.2 hg.2.2⟩
  obj_of_categoricalEquivalence {X Y} f hX hY hf := by
    let : Y.Quasicategory := hY
    let : Y.op.Quasicategory := quasicategory_op
    exact C.obj_of_categoricalEquivalence (opFunctor.map f) hX inferInstance
      ((categoricalEquivalences_op_iff f).2 hf)
  mor_of_categoricalEquivalence f hX hY hf :=
    ⟨hX, hY, C.mor_of_categoricalEquivalence (opFunctor.map f) hX hY
      ((categoricalEquivalences_op_iff f).2 hf)⟩
  mor_congr {X Y f g} h hf := by
    let : Y.Quasicategory := quasicategory_of_op_general (C.quasicategory_of_obj hf.2.1)
    let : Y.op.Quasicategory := C.quasicategory_of_obj hf.2.1
    have hHom : AreHomotopic (opFunctor.map f) (opFunctor.map g) :=
      ((areHomotopic_iff_functionSpaceIsoClass_eq f g).2 h).opFunctor_map
    exact ⟨hf.1, hf.2.1, C.mor_congr ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom) hf.2.2⟩
  product {I _ D c} hc hD := by
    let : PreservesLimits opFunctor.{v} :=
      SSet.opEquivalence.{v}.toAdjunction.rightAdjoint_preservesLimits
    let cOp : Fan (fun i : I ↦ (D i).op) := Fan.mk c.pt.op (fun i ↦ opFunctor.map (c.proj i))
    have hcOp : IsLimit cOp := by
      have hMap : IsLimit (opFunctor.mapCone c) := isLimitOfPreserves opFunctor hc
      let toCone (s : Cone (Discrete.functor (fun i : I ↦ (D i).op))) :
          Cone (Discrete.functor D ⋙ opFunctor) :=
        ⟨s.pt,
          { app := fun ⟨i⟩ ↦ s.π.app ⟨i⟩
            naturality := fun ⟨i⟩ ⟨j⟩ φ ↦ by
              obtain rfl : i = j := Discrete.eq_of_hom φ
              simp }⟩
      exact
        { lift := fun s ↦ hMap.lift (toCone s)
          fac := fun s ⟨i⟩ ↦ hMap.fac (toCone s) ⟨i⟩
          uniq := fun s m hm ↦ hMap.uniq (toCone s) m fun ⟨i⟩ ↦ hm ⟨i⟩ }
    obtain ⟨hpt, hproj, hdet⟩ := C.product hcOp hD
    refine ⟨hpt, fun i ↦ ⟨hpt, hD i, hproj i⟩, fun {Z} hZ f ↦ ?_⟩
    constructor
    · intro hf i
      exact ⟨hZ, hD i, by rw [opFunctor.map_comp]; exact (hdet hZ (opFunctor.map f)).1 hf.2.2 i⟩
    · intro hf
      refine ⟨hZ, hpt, (hdet hZ (opFunctor.map f)).2 fun i ↦ ?_⟩
      simpa only [cOp, Fan.proj, Fan.mk_π_app, opFunctor.map_comp] using (hf i).2.2
  pullback {P A B Q fst' snd' f g} sq hg hA hB hQ hf hgM := by
    let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    have sqOp : IsPullback (opFunctor.map fst') (opFunctor.map snd')
        (opFunctor.map f) (opFunctor.map g) :=
      SSet.opEquivalence.{v}.functor.map_isPullback sq
    have hgOp : categoricalFibrations (opFunctor.map g) := (categoricalFibrations_op_iff g).2 hg
    obtain ⟨hP, hfst, hsnd, hdet⟩ := C.pullback sqOp hgOp hA hB hQ hf.2.2 hgM.2.2
    refine ⟨hP, ⟨hP, hA, hfst⟩, ⟨hP, hB, hsnd⟩, fun {Z} hZ h ↦ ?_⟩
    constructor
    · intro hh
      have ⟨h1, h2⟩ := (hdet hZ (opFunctor.map h)).1 hh.2.2
      exact ⟨⟨hZ, hA, by rw [opFunctor.map_comp]; exact h1⟩,
        ⟨hZ, hB, by rw [opFunctor.map_comp]; exact h2⟩⟩
    · intro ⟨h1, h2⟩
      exact ⟨hZ, hP, (hdet hZ (opFunctor.map h)).2
        ⟨by simpa only [opFunctor.map_comp] using h1.2.2,
         by simpa only [opFunctor.map_comp] using h2.2.2⟩⟩
  tower {F c} hc hF hfib hmor := by
    let : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    let : PreservesLimitsOfSize.{0, 0} opFunctor.{v} := inferInstance
    let : PreservesLimit F opFunctor.{v} := inferInstance
    have hcOp : IsLimit (opFunctor.mapCone c) := isLimitOfPreserves opFunctor hc
    have hfibOp (n : ℕ) :
        categoricalFibrations ((F ⋙ opFunctor).map (homOfLE (Nat.le_succ n)).op) :=
      (categoricalFibrations_op_iff _).2 (hfib n)
    obtain ⟨hpt, hπ, hdet⟩ := C.tower hcOp hF hfibOp (fun n ↦ (hmor n).2.2)
    refine ⟨hpt, fun n ↦ ⟨hpt, hF n, hπ n⟩, fun {Z} hZ h ↦ ?_⟩
    constructor
    · intro hh n
      exact ⟨hZ, hF n, by rw [opFunctor.map_comp]; exact (hdet hZ (opFunctor.map h)).1 hh.2.2 n⟩
    · intro hh
      refine ⟨hZ, hpt, (hdet hZ (opFunctor.map h)).2 fun n ↦ ?_⟩
      simpa only [opFunctor.map_comp, Functor.mapCone_π_app] using (hh n).2.2
  obj_arrow {X} hX := C.obj_of_iso (arrowCategoryOpIso X).symm (C.obj_arrow hX)
  mor_arrow_iff {X Y} hX hY f := by
    have hAY : C.Obj ((ihom (Δ[1] : SSet.{v})).obj Y.op) := C.obj_arrow hY
    have hAY' : C.Obj (((ihom (Δ[1] : SSet.{v})).obj Y).op) :=
      C.obj_of_iso (arrowCategoryOpIso Y).symm hAY
    have hcomp : C.Mor (opFunctor.map f) ↔ C.Mor (opFunctor.map f ≫ (arrowCategoryOpIso Y).hom) :=
      (C.mor_comp_iso_iff (arrowCategoryOpIso Y) hAY' (opFunctor.map f)).symm
    have hstep (i : Fin 2) :
        (opFunctor.map f ≫ (arrowCategoryOpIso Y).hom) ≫ arrowEvaluation (stdSimplex.δ i.rev) Y.op =
          opFunctor.map (f ≫ arrowEvaluation (stdSimplex.δ i) Y) := by
      rw [opFunctor.map_comp, Category.assoc, arrowCategoryOpIso_hom_arrowEvaluation]
    constructor
    · intro hf v
      refine ⟨hX, hY, ?_⟩
      have hAll := (C.mor_arrow_iff hX hY (opFunctor.map f ≫ (arrowCategoryOpIso Y).hom)).1
        (hcomp.1 hf.2.2)
      rcases stdSimplex_zero_hom_one_cases_general v with rfl | rfl
      · rw [← hstep 0]; exact hAll _
      · rw [← hstep 1]; exact hAll _
    · intro hv
      refine ⟨hX, hAY', hcomp.2 ((C.mor_arrow_iff hX hY _).2 fun w ↦ ?_)⟩
      rcases stdSimplex_zero_hom_one_cases_general w with rfl | rfl
      · have := (hv (stdSimplex.δ 1)).2.2
        rwa [← hstep 1] at this
      · have := (hv (stdSimplex.δ 0)).2.2
        rwa [← hstep 0] at this

@[simp]
theorem op_obj (C : LimitClosedCatSubcategory.{u, v}) (X : SSet.{v}) :
    C.op.Obj X ↔ C.Obj X.op := Iff.rfl

@[simp]
theorem op_mor (C : LimitClosedCatSubcategory.{u, v}) {X Y : SSet.{v}} (f : X ⟶ Y) :
    C.op.Mor f ↔ C.Obj X.op ∧ C.Obj Y.op ∧ C.Mor (opFunctor.map f) := Iff.rfl

end LimitClosedCatSubcategory

/-! ### Opposition of section spaces, marked sections, and evaluations -/

section MarkedOpposition

private abbrev O := SSet.opFunctor.{v}

private abbrev opProd (B T : SSet.{v}) := Functor.Monoidal.μIso O.{v} B T

private theorem sectionSpaceOpIso_family {E S B T : SSet.{v}} (p : E ⟶ S) (b : B ⟶ S)
    (f : T ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv (O.map p) (O.map b) T.op
      (O.map f ≫ (sectionSpaceOpIso p b).hom)).val =
      (opProd B T).hom ≫ O.map (sectionSpaceHomEquiv p b T f).val := by
  change (sectionSpaceHomEquiv (O.map p) (O.map b) T.op
    (O.map f ≫ sectionSpaceOpHom p b)).val = _
  rw [sectionSpaceOpHom_probe, sectionOpTests_val]

private theorem family_cast {E S B T : SSet.{v}} (p : E ⟶ S) {b b' : B ⟶ S}
    (h : b = b') (f : T ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv p b' T (f ≫ (eqToIso (congrArg (sectionSpace p) h)).hom)).val =
      (sectionSpaceHomEquiv p b T f).val := by
  subst h
  simp

/-- The opposition isomorphism on all sections `Map_S(S, X)ᵒᵖ ≅ Map_{Sᵒᵖ}(Sᵒᵖ, Xᵒᵖ)`. -/
def allSectionsOpIso {X S : SSet.{v}} (p : X ⟶ S) :
    (sectionSpace p (𝟙 S)).op ≅ sectionSpace (opFunctor.map p) (𝟙 S.op) :=
  sectionSpaceOpIso p (𝟙 S) ≪≫ eqToIso (congrArg (sectionSpace (opFunctor.map p)) (opFunctor.map_id S))

/-- The opposition isomorphism on vertex fibers `X_sᵒᵖ ≅ (Xᵒᵖ)_{sᵒᵖ}`. -/
def vertexSectionsOpIso {X S : SSet.{v}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (vertexSections p s).op ≅ vertexSections (opFunctor.map p) (opObjEquiv.symm s) :=
  let e0 := stdSimplex.opIso.{v} ⦋0⦌
  have h0 : e0.inv ≫ opFunctor.map (yonedaEquiv.symm s) = yonedaEquiv.symm (opObjEquiv.symm s) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have h0' : e0.hom ≫ yonedaEquiv.symm (opObjEquiv.symm s) =
      opFunctor.map (yonedaEquiv.symm s) := by
    rw [← h0, Iso.hom_inv_id_assoc]
  sectionSpaceOpIso p (yonedaEquiv.symm s) ≪≫
    { hom := sectionSpaceRestrictTo (opFunctor.map p) e0.inv h0
      inv := sectionSpaceRestrictTo (opFunctor.map p) e0.hom h0'
      hom_inv_id := by
        rw [sectionSpaceRestrictTo_comp]
        exact (sectionSpaceRestrictTo_congr (opFunctor.map p) e0.hom_inv_id _ (Category.id_comp _)).trans
          (sectionSpaceRestrictTo_id _ _ (Category.id_comp _))
      inv_hom_id := by
        rw [sectionSpaceRestrictTo_comp]
        exact (sectionSpaceRestrictTo_congr (opFunctor.map p) e0.inv_hom_id _ (Category.id_comp _)).trans
          (sectionSpaceRestrictTo_id _ _ (Category.id_comp _)) }

private theorem sectionSpaceOpIso_eqToHom {E S B : SSet.{v}} (p : E ⟶ S)
    {b₁ b₂ : B ⟶ S} (hb : b₁ = b₂) :
    opFunctor.map (eqToHom (congrArg (sectionSpace p) hb)) ≫ (sectionSpaceOpIso p b₂).hom =
      (sectionSpaceOpIso p b₁).hom ≫
        eqToHom (congrArg (sectionSpace (opFunctor.map p)) (congrArg opFunctor.map hb)) := by
  subst hb
  simp

private theorem eqToHom_comp_sectionSpaceRestrictTo {E S A B : SSet.{v}} (p : E ⟶ S)
    {g₁ g₂ : B ⟶ S} (hg : g₁ = g₂) (k : A ⟶ B) {g' : A ⟶ S} (h : k ≫ g₂ = g') :
    eqToHom (congrArg (sectionSpace p) hg) ≫ sectionSpaceRestrictTo p k h =
      sectionSpaceRestrictTo p k (by rw [hg, h]) := by
  subst hg
  simp

/-- Opposition intertwines `sectionVertexEvaluation` with `allSectionsOpIso` and
`vertexSectionsOpIso`. -/
theorem sectionVertexEvaluation_op_comm {X S : SSet.{v}} (p : X ⟶ S) (s : S _⦋0⦌) :
    opFunctor.map (sectionVertexEvaluation p (𝟙 S) s) ≫ (vertexSectionsOpIso p s).hom =
      (allSectionsOpIso p).hom ≫
        sectionVertexEvaluation (opFunctor.map p) (𝟙 S.op) (opObjEquiv.symm s) := by
  let e0 := stdSimplex.opIso.{v} ⦋0⦌
  have h0 : e0.inv ≫ opFunctor.map (yonedaEquiv.symm s) = yonedaEquiv.symm (opObjEquiv.symm s) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
  have h1 : sectionVertexEvaluation p (𝟙 S) s =
      sectionSpaceRestriction (yonedaEquiv.symm s) p (𝟙 S) ≫
        eqToHom (congrArg (sectionSpace p) (Category.comp_id _)) := by
    rw [sectionVertexEvaluation, sectionSpaceRestrictTo_eq]
  rw [h1, opFunctor.map_comp, Category.assoc]
  dsimp only [vertexSectionsOpIso, allSectionsOpIso, Iso.trans_hom]
  rw [← Category.assoc (opFunctor.map (eqToHom _)), sectionSpaceOpIso_eqToHom p (Category.comp_id _),
    ← Category.assoc, ← Category.assoc, sectionSpaceOpIso_restriction, Category.assoc, Category.assoc]
  congr 1
  have hcomp : sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map (yonedaEquiv.symm s))
        (opFunctor.map_comp (yonedaEquiv.symm s) (𝟙 S)).symm ≫
      eqToHom (congrArg (sectionSpace (opFunctor.map p))
        (congrArg opFunctor.map (Category.comp_id (yonedaEquiv.symm s)))) ≫
      sectionSpaceRestrictTo (opFunctor.map p) e0.inv h0 =
      eqToHom (congrArg (sectionSpace (opFunctor.map p)) (opFunctor.map_id S)) ≫
      sectionSpaceRestrictTo (opFunctor.map p) (yonedaEquiv.symm (opObjEquiv.symm s))
        (yonedaEquiv_symm_comp_vertex (𝟙 S.op) (opObjEquiv.symm s)) := by
    have hL : sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map (yonedaEquiv.symm s))
          (opFunctor.map_comp (yonedaEquiv.symm s) (𝟙 S)).symm ≫
        eqToHom (congrArg (sectionSpace (opFunctor.map p))
          (congrArg opFunctor.map (Category.comp_id (yonedaEquiv.symm s)))) =
        sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map (yonedaEquiv.symm s))
          (by rw [← opFunctor.map_comp, Category.comp_id]) := by
      rw [sectionSpaceRestrictTo_eq, Category.assoc, eqToHom_trans]
    rw [← Category.assoc, hL, sectionSpaceRestrictTo_comp,
      eqToHom_comp_sectionSpaceRestrictTo (opFunctor.map p) (opFunctor.map_id S)]
    exact sectionSpaceRestrictTo_congr (opFunctor.map p) h0 _ _
  exact hcomp

/-- Pullback comparison `(X ×_S Δ¹)ᵒᵖ ≅ Xᵒᵖ ×_{Sᵒᵖ} Δ¹` along an edge `e : Δ¹ ⟶ S`. -/
def edgePullbackOpIso {X S : SSet.{v}} (p : X ⟶ S) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (pullback p e).op ≅ pullback (opFunctor.map p) (opEdgeMap e) := by
  letI : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact PreservesPullback.iso opFunctor p e ≪≫
    asIso (pullback.map (opFunctor.map p) (opFunctor.map e) (opFunctor.map p) (opEdgeMap e)
      (𝟙 _) (stdSimplex.opIso.{v} ⦋1⦌).hom (𝟙 _) (by simp) (by simp [opEdgeMap]))

theorem edgePullbackOpIso_hom_fst {X S : SSet.{v}} (p : X ⟶ S) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (edgePullbackOpIso p e).hom ≫ pullback.fst _ _ = opFunctor.map (pullback.fst p e) := by
  simp [edgePullbackOpIso]

theorem edgePullbackOpIso_hom_snd {X S : SSet.{v}} (p : X ⟶ S) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    (edgePullbackOpIso p e).hom ≫ pullback.snd _ _ =
      opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso.{v} ⦋1⦌).hom := by
  simp [edgePullbackOpIso]

private theorem cocartesianFibrations_iff_of_iso {A B A' B' : SSet.{v}}
    {f : A ⟶ B} {f' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B') (comm : a.hom ≫ f' = f ≫ b.hom) :
    cocartesianFibrations f ↔ cocartesianFibrations f' := by
  have hpb : IsPullback a.hom f f' b.hom := IsPullback.of_horiz_isIso ⟨comm⟩
  have hpb' : IsPullback a.inv f' f b.inv := IsPullback.of_horiz_isIso ⟨by
    apply (cancel_mono b.hom).1
    simp [Category.assoc, ← comm]⟩
  exact ⟨fun hf ↦ cocartesianFibrations_of_isPullback hpb' hf,
    fun hf' ↦ cocartesianFibrations_of_isPullback hpb hf'⟩

private theorem isCartesianFibration_op_iff_cocartesian {X S : SSet.{v}} (p : X ⟶ S) :
    IsCocartesianFibration (opFunctor.map p) ↔ IsCartesianFibration p := by
  rw [isCocartesianFibration_iff_shared, isCartesianFibration_iff_shared,
    cocartesianFibrations_iff_op_cartesianFibrations]
  have hpb : IsPullback (opFunctorCompOpFunctorIso.app X).hom
      (opFunctor.map (opFunctor.map p)) p (opFunctorCompOpFunctorIso.app S).hom :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  have hpb' : IsPullback (opFunctorCompOpFunctorIso.app X).inv
      p (opFunctor.map (opFunctor.map p)) (opFunctorCompOpFunctorIso.app S).inv :=
    IsPullback.of_horiz_isIso ⟨by
      apply (cancel_mono (opFunctorCompOpFunctorIso.app S).hom).1
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        op_op_map_eq_general p]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]⟩
  exact ⟨fun h ↦ (isCartesianFibration_iff_shared _).1
      (isCartesianFibration_of_isPullback hpb' ((isCartesianFibration_iff_shared _).2 h)),
    fun h ↦ (isCartesianFibration_iff_shared _).1
      (isCartesianFibration_of_isPullback hpb ((isCartesianFibration_iff_shared _).2 h))⟩

/-- A map `p : X ⟶ S` is locally Cartesian if and only if `pᵒᵖ : Xᵒᵖ ⟶ Sᵒᵖ` is locally
coCartesian. -/
theorem isLocallyCocartesianFibration_op_iff {X S : SSet.{v}} (p : X ⟶ S) :
    IsLocallyCocartesianFibration (opFunctor.map p) ↔ IsLocallyCartesianFibration p := by
  have hInner : InnerFibration (opFunctor.map p) ↔ InnerFibration p := by
    rw [innerFibration_iff, innerFibration_iff]
    exact (innerFibrations_iff_op_innerFibrations p).symm
  have hEdge (e : (Δ[1] : SSet.{v}) ⟶ S) :
      IsCocartesianFibration (pullback.snd (opFunctor.map p) (opEdgeMap e)) ↔
        IsCartesianFibration (pullback.snd p e) := by
    rw [isCocartesianFibration_iff_shared,
      ← cocartesianFibrations_iff_of_iso (edgePullbackOpIso p e) (stdSimplex.opIso.{v} ⦋1⦌)
        (edgePullbackOpIso_hom_snd p e),
      ← isCocartesianFibration_iff_shared]
    exact isCartesianFibration_op_iff_cocartesian (pullback.snd p e)
  let ff : opFunctor.{v}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  have hSurj : Function.Surjective (opEdgeMap (X := S)) := fun e' ↦
    ⟨ff.preimage ((stdSimplex.opIso.{v} ⦋1⦌).hom ≫ e'), by
      simp [opEdgeMap, ff.map_preimage]⟩
  constructor
  · rintro ⟨hi, hpb⟩
    exact ⟨hInner.1 hi, fun e ↦ (hEdge e).1 (hpb (opEdgeMap e))⟩
  · rintro ⟨hi, hpb⟩
    refine ⟨hInner.2 hi, fun e' ↦ ?_⟩
    obtain ⟨e, rfl⟩ := hSurj e'
    exact (hEdge e).2 (hpb e)

/-- Under `allSectionsOpIso`, the underlying section `Sᵒᵖ ⟶ Xᵒᵖ` of a vertex `σ'` is the
opposite of the underlying section `S ⟶ X` of `σ`. -/
theorem sectionOfVertex_allSectionsOpIso {X S : SSet.{v}} (p : X ⟶ S)
    (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    sectionOfVertex (opFunctor.map p)
        ((allSectionsOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm σ)) =
      opFunctor.map (sectionOfVertex p σ) := by
  let e0 := stdSimplex.opIso.{v} ⦋0⦌
  let σ' := (allSectionsOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm σ)
  have hy : yonedaEquiv.symm σ' =
      e0.inv ≫ (opFunctor.map (yonedaEquiv.symm σ) ≫ (allSectionsOpIso p).hom) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have h0 : e0.inv ≫ opFunctor.map (yonedaEquiv.symm σ) =
        yonedaEquiv.symm (opObjEquiv.symm σ) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
        opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
    rw [h0, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hfam : (sectionSpaceHomEquiv (opFunctor.map p) (𝟙 S.op) Δ[0] (yonedaEquiv.symm σ')).val =
      (S.op ◁ e0.inv) ≫ (opProd S Δ[0]).hom ≫
        opFunctor.map (sectionSpaceHomEquiv p (𝟙 S) Δ[0] (yonedaEquiv.symm σ)).val := by
    rw [hy, sectionSpaceHomEquiv_comp_parameter]
    dsimp only [allSectionsOpIso, Iso.trans_hom]
    rw [← Category.assoc, family_cast (opFunctor.map p) (opFunctor.map_id S),
      sectionSpaceOpIso_family]
  rw [sectionOfVertex, hfam, sectionOfVertex, opFunctor.map_comp, ← Category.assoc,
    ← Category.assoc]
  congr 1

private theorem isCocartesianEdge_congr {U V U' V' : SSet.{v}} (t : U ⟶ V) (t' : U' ⟶ V')
    (a : U ≅ U') (b : V ≅ V') (comm : a.hom ≫ t' = t ≫ b.hom) (v : (Δ[1] : SSet.{v}) ⟶ U) :
    HigherToposTheory.IsCocartesianEdge t v ↔
      HigherToposTheory.IsCocartesianEdge t' (v ≫ a.hom) := by
  have hpb : IsPullback a.hom t t' b.hom := IsPullback.of_horiz_isIso ⟨comm⟩
  have hpb' : IsPullback a.inv t' t b.inv := IsPullback.of_horiz_isIso ⟨by
    apply (cancel_mono b.hom).1
    simp [Category.assoc, ← comm]⟩
  constructor
  · intro h
    exact isCocartesianEdge_of_isPullback hpb' _ (by simpa using h)
  · exact isCocartesianEdge_of_isPullback hpb v

/-- Opposition transports `sectionEdge` along `edgePullbackOpIso`. -/
theorem opEdgeMap_sectionEdge_comp_edgePullbackOpIso {X S : SSet.{v}} (p : X ⟶ S)
    (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    opEdgeMap (sectionEdge p σ e) ≫ (edgePullbackOpIso p e).hom =
      sectionEdge (opFunctor.map p)
        ((allSectionsOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm σ)) (opEdgeMap e) := by
  apply pullback.hom_ext
  · rw [Category.assoc, edgePullbackOpIso_hom_fst, ← opEdgeMap_comp, sectionEdge,
      pullback.lift_fst, opEdgeMap_comp, sectionEdge, pullback.lift_fst,
      sectionOfVertex_allSectionsOpIso]
  · rw [Category.assoc, edgePullbackOpIso_hom_snd, ← Category.assoc, ← opEdgeMap_comp,
      sectionEdge, pullback.lift_snd, sectionEdge, pullback.lift_snd]
    simp [opEdgeMap]

/-- A section `σ` carries `e` to a `pₑ`-Cartesian edge if and only if its opposite carries
`opEdgeMap e` to a `(pᵒᵖ)_{eᵒᵖ}`-coCartesian edge. -/
theorem isCartesianEdge_sectionEdge_iff_op {X S : SSet.{v}} (p : X ⟶ S)
    (σ : (sectionSpace p (𝟙 S)) _⦋0⦌) (e : (Δ[1] : SSet.{v}) ⟶ S) :
    HigherToposTheory.IsCartesianEdge (pullback.snd p e) (sectionEdge p σ e) ↔
      HigherToposTheory.IsCocartesianEdge (pullback.snd (opFunctor.map p) (opEdgeMap e))
        (sectionEdge (opFunctor.map p)
          ((allSectionsOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm σ)) (opEdgeMap e)) := by
  rw [isCartesianEdge_iff_isCocartesianEdge_op,
    isCocartesianEdge_congr _ _ (edgePullbackOpIso p e) (stdSimplex.opIso.{v} ⦋1⦌)
      (edgePullbackOpIso_hom_snd p e),
    opEdgeMap_sectionEdge_comp_edgePullbackOpIso]

private theorem cartesianOnEdges_iff_op {X S : SSet.{v}} (p : X ⟶ S)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) (x : (sectionSpace p (𝟙 S)).op _⦋0⦌) :
    PointwiseKanExtension.oppositeObjectProperty (cartesianOnEdges p E) (HomotopyCategory.mk x) ↔
      cocartesianOnEdges (opFunctor.map p) (opEdgeMap '' E)
        (HomotopyCategory.mk ((allSectionsOpIso p).hom.app (op ⦋0⦌) x)) := by
  obtain ⟨σ, rfl⟩ := opObjEquiv.symm.surjective x
  rw [PointwiseKanExtension.oppositeObjectProperty_mk]
  change (∀ e ∈ E, HigherToposTheory.IsCartesianEdge (pullback.snd p e) (sectionEdge p σ e)) ↔
    ∀ e' ∈ opEdgeMap '' E,
      HigherToposTheory.IsCocartesianEdge (pullback.snd (opFunctor.map p) e')
        (sectionEdge (opFunctor.map p)
          ((allSectionsOpIso p).hom.app (op ⦋0⦌) (opObjEquiv.symm σ)) e')
  constructor
  · rintro h _ ⟨e, he, rfl⟩
    exact (isCartesianEdge_sectionEdge_iff_op p σ e).1 (h e he)
  · intro h e he
    exact (isCartesianEdge_sectionEdge_iff_op p σ e).2 (h _ ⟨e, he, rfl⟩)

private def restrictFullSubcategoryLocal {A B : SSet.{v}} (f : A ⟶ B)
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory}
    (h : ∀ x : A _⦋0⦌, P (HomotopyCategory.mk x) → Q (HomotopyCategory.mk (f.app (op ⦋0⦌) x))) :
    (fullSubcategory A P : SSet.{v}) ⟶ (fullSubcategory B Q : SSet.{v}) :=
  Subcomplex.lift ((fullSubcategory A P).ι ≫ f) (range_le_fullSubcategory_of_vertices Q _ fun x ↦
    h x.val ((mem_fullSubcategory_obj_zero P x.val).1 x.property))

@[reassoc (attr := simp)]
private theorem restrictFullSubcategoryLocal_ι {A B : SSet.{v}} (f : A ⟶ B)
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory} (h) :
    restrictFullSubcategoryLocal f (P := P) (Q := Q) h ≫ (fullSubcategory B Q).ι =
      (fullSubcategory A P).ι ≫ f :=
  Subcomplex.lift_ι _ _

private def restrictFullSubcategoryIsoLocal {A B : SSet.{v}} (e : A ≅ B)
    {P : ObjectProperty A.HomotopyCategory} {Q : ObjectProperty B.HomotopyCategory}
    (h : ∀ x : A _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (e.hom.app (op ⦋0⦌) x))) :
    (fullSubcategory A P : SSet.{v}) ≅ (fullSubcategory B Q : SSet.{v}) where
  hom := restrictFullSubcategoryLocal e.hom (fun x ↦ (h x).1)
  inv := restrictFullSubcategoryLocal e.inv (fun y hy ↦ (h (e.inv.app (op ⦋0⦌) y)).2 (by
    rw [show e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y from
      ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) y]
    exact hy))
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory A P).ι).1
    simp only [Category.assoc, restrictFullSubcategoryLocal_ι,
      restrictFullSubcategoryLocal_ι_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (fullSubcategory B Q).ι).1
    simp only [Category.assoc, restrictFullSubcategoryLocal_ι,
      restrictFullSubcategoryLocal_ι_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **Marked section opposition isomorphism.** For arbitrary `p : X ⟶ S` and arbitrary marked edge
set `E`, opposition restricts `allSectionsOpIso p` to an isomorphism between the full subcategory
of `E`-Cartesian sections of `p` and the full subcategory of `(opEdgeMap '' E)`-coCartesian
sections of `pᵒᵖ`. -/
def markedCartesianSectionsOpIso {X S : SSet.{v}} (p : X ⟶ S) (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (markedCartesianSections p E : SSet.{v}).op ≅
      (edgeCocartesianSections (opFunctor.map p) (opEdgeMap '' E) : SSet.{v}) :=
  PointwiseKanExtension.fullSubcategoryOppositeIso (cartesianOnEdges p E) ≪≫
    restrictFullSubcategoryIsoLocal (allSectionsOpIso p) (cartesianOnEdges_iff_op p E)

/-- `markedCartesianSectionsOpIso` is compatible with the full-subcategory inclusions into
section spaces. -/
theorem markedCartesianSectionsOpIso_hom_ι {X S : SSet.{v}} (p : X ⟶ S)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) :
    (markedCartesianSectionsOpIso p E).hom ≫
        (edgeCocartesianSections (opFunctor.map p) (opEdgeMap '' E)).ι =
      opFunctor.map (markedCartesianSections p E).ι ≫ (allSectionsOpIso p).hom := by
  dsimp only [markedCartesianSectionsOpIso, Iso.trans_hom, restrictFullSubcategoryIsoLocal]
  rw [Category.assoc, restrictFullSubcategoryLocal_ι,
    PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι_assoc]

/-- `markedCartesianSectionsOpIso` intertwines the actual vertex evaluations with
`vertexSectionsOpIso`. -/
theorem markedCartesianSectionsEvaluation_op_comm {X S : SSet.{v}} (p : X ⟶ S)
    (E : Set ((Δ[1] : SSet.{v}) ⟶ S)) (s : S _⦋0⦌) :
    opFunctor.map (markedCartesianSectionsEvaluation p E s) ≫ (vertexSectionsOpIso p s).hom =
      (markedCartesianSectionsOpIso p E).hom ≫
        edgeCocartesianSectionsEvaluation (opFunctor.map p) (opEdgeMap '' E)
          (opObjEquiv.symm s) := by
  rw [markedCartesianSectionsEvaluation, opFunctor.map_comp, Category.assoc,
    sectionVertexEvaluation_op_comm p s, ← Category.assoc,
    ← markedCartesianSectionsOpIso_hom_ι p E, Category.assoc]

end MarkedOpposition

/-! ### Edge-transport duality -/

section EdgeTransportDuality

/-- Transport `IsAssociatedRight` across an isomorphism of interval correspondences over `Δ[1]`
that fixes `Δ[1]`. -/
private theorem isAssociatedRight_of_iso {C D C' D' : SSet.{v}}
    {M : IntervalCorrespondence C D} {N : IntervalCorrespondence C' D'}
    (Φ : M.total ≅ N.total) (hProj : Φ.hom ≫ N.projection = M.projection)
    (φ₀ : C ≅ C') (φ₁ : D ≅ D')
    (hSrc : φ₀.hom ≫ N.sourceInclusion = M.sourceInclusion ≫ Φ.hom)
    (hTgt : φ₁.hom ≫ N.targetInclusion = M.targetInclusion ≫ Φ.hom)
    {g' : D' ⟶ C'} (hg' : N.IsAssociatedRight g') :
    M.IsAssociatedRight (φ₁.hom ≫ g' ≫ φ₀.inv) := by
  obtain ⟨G, hG⟩ := hg'
  let H : M.Cylinder ((φ₁.hom ≫ g' ≫ φ₀.inv) ≫ M.sourceInclusion) M.targetInclusion :=
    { hom := (φ₁.hom ▷ Δ[1]) ≫ G.hom ≫ Φ.inv
      over := by
        rw [Category.assoc, Category.assoc, show Φ.inv ≫ M.projection = N.projection by
            rw [← hProj, Iso.inv_hom_id_assoc], G.over, CartesianMonoidalCategory.whiskerRight_snd]
      atSource := by
        have hface : IntervalCorrespondence.intervalFace D 0 ≫ (φ₁.hom ▷ Δ[1]) =
            φ₁.hom ≫ IntervalCorrespondence.intervalFace D' 0 := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
        have hSrcInv : N.sourceInclusion ≫ Φ.inv = φ₀.inv ≫ M.sourceInclusion := by
          rw [Iso.comp_inv_eq, Category.assoc, ← hSrc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, hface, Category.assoc,
          ← Category.assoc (IntervalCorrespondence.intervalFace D' 0), G.atSource, Category.assoc]
        change φ₁.hom ≫ g' ≫ N.sourceInclusion ≫ Φ.inv = _
        rw [hSrcInv]
        simp only [Category.assoc]
      atTarget := by
        have hface : IntervalCorrespondence.intervalFace D 1 ≫ (φ₁.hom ▷ Δ[1]) =
            φ₁.hom ≫ IntervalCorrespondence.intervalFace D' 1 := by
          apply CartesianMonoidalCategory.hom_ext <;>
            simp [IntervalCorrespondence.intervalFace, SSet.comp_const]
        rw [← Category.assoc, hface, Category.assoc,
          ← Category.assoc (IntervalCorrespondence.intervalFace D' 1), G.atTarget, ← Category.assoc,
          hTgt, Category.assoc, Iso.hom_inv_id, Category.comp_id] }
  refine ⟨H, fun x ↦ ?_⟩
  have hEdge : IntervalCorrespondence.intervalEdge x ≫ H.hom =
      (IntervalCorrespondence.intervalEdge (φ₁.hom.app (op ⦋0⦌) x) ≫ G.hom) ≫ Φ.inv := by
    have he : IntervalCorrespondence.intervalEdge x ≫ (φ₁.hom ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge (φ₁.hom.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    dsimp only [H]
    rw [← Category.assoc, he, Category.assoc]
  rw [hEdge]
  have hCart := hG (φ₁.hom.app (op ⦋0⦌) x)
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at hCart ⊢
  intro n d c sq hfinal
  have sq' : CommSq (d ≫ Φ.hom) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι N.projection c :=
    ⟨by rw [Category.assoc, hProj, sq.w]⟩
  have hfinal' : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫ (d ≫ Φ.hom) =
      IntervalCorrespondence.intervalEdge (φ₁.hom.app (op ⦋0⦌) x) ≫ G.hom := by
    rw [← Category.assoc, hfinal, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := hCart n sq' hfinal'
  refine ⟨⟨{ l := l.l ≫ Φ.inv, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, show Φ.inv ≫ M.projection = N.projection by
      rw [← hProj, Iso.inv_hom_id_assoc], l.fac_right]

private theorem op_stdSimplex_opIso_hom_comp (n : SimplexCategory) :
    opFunctor.map (stdSimplex.opIso.{v} n).hom ≫ (stdSimplex.opIso.{v} n).hom =
      (opFunctorCompOpFunctorIso.app (stdSimplex.obj n)).hom := by
  rcases n with ⟨n⟩
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  refine stdSimplex.ext _ _ fun i ↦ ?_
  change (stdSimplex.opObjEquiv.{v, v} (opObjEquiv.symm (stdSimplex.opObjEquiv.{v, v} (opObjEquiv x)))) i =
    (opObjEquiv (opObjEquiv x)) i
  rw [stdSimplex.opObjEquiv_apply.{v, v}, Equiv.apply_symm_apply, stdSimplex.opObjEquiv_apply.{v, v},
    Fin.rev_rev, Fin.rev_rev]

end EdgeTransportDuality

/-! ### Claim B: Unconditional corrected replete Cartesian dual (HTT Remark 5.4.7.14) -/

/-- **[HTT Remark 5.4.7.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471), as
corrected** (Cartesian dual of Proposition 5.4.7.11 for a replete limit-closed subcategory
`C ⊆ Ĉat∞` satisfying (a)–(c)).

Hypotheses on `p : X ⟶ S`: `S` is `u`-small, (i) `p` is a categorical fibration and a locally
Cartesian fibration, (ii) every fiber `vertexSections p s` belongs to `C`, and (iii) for every
edge `e : Δ¹ ⟶ S`, every right-associated functor `X_{e(1)} ⟶ X_{e(0)}` of the Cartesian
fibration `Δ¹ ×_S X ⟶ Δ¹` is a morphism of `C`. -/
@[expose]
def LocallyCartesianSectionsStatement : Prop :=
  ∀ (C : LimitClosedCatSubcategory.{u, v}) {X S : SSet.{v}} (p : X ⟶ S),
    (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
    categoricalFibrations p → IsLocallyCartesianFibration p →
    (∀ s : S _⦋0⦌, C.Obj (vertexSections p s)) →
    (∀ (e : (Δ[1] : SSet.{v}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 1 ⟶
        correspondenceFiber (pullback.snd p e) 0),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedRight F → C.Mor F) →
    ∀ E : Set ((Δ[1] : SSet.{v}) ⟶ S),
      C.Obj (markedCartesianSections p E : SSet.{v}) ∧
        ∀ {Z : SSet.{v}}, C.Obj Z → ∀ f : Z ⟶ (markedCartesianSections p E : SSet.{v}),
          C.Mor f ↔ ∀ s : S _⦋0⦌, C.Mor (f ≫ markedCartesianSectionsEvaluation p E s)

/-- **[HTT Remark 5.4.7.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471),
corrected replete Cartesian dual (unconditional).**
Proved by applying `locallyCocartesianSectionsStatement` (corrected HTT Proposition 5.4.7.11) to
`C.op : LimitClosedCatSubcategory.{u, v}`, `opFunctor.map p : X.op ⟶ S.op`, and `opEdgeMap '' E`,
then transporting the marked section subcategory and its vertex evaluations back via
`markedCartesianSectionsOpIso` and `markedCartesianSectionsEvaluation_op_comm`. -/
theorem locallyCartesianSectionsStatement : LocallyCartesianSectionsStatement.{u, v} := by
  intro C X S p hS hp hlc hfib hF E
  let q := opFunctor.map p
  have hSop : ∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.op.obj n) := fun n ↦
    small_of_injective (f := (SSet.opObjEquiv (X := S) (n := n) : S.op.obj n → S.obj n))
      SSet.opObjEquiv.injective
  have hqCat : categoricalFibrations q := (categoricalFibrations_op_iff p).2 hp
  have hqLoc : IsLocallyCocartesianFibration q := (isLocallyCocartesianFibration_op_iff p).2 hlc
  have hfibOp : ∀ s' : S.op _⦋0⦌, C.op.Obj (vertexSections q s') := fun s' ↦ by
    let s := opObjEquiv s'
    have hs : opObjEquiv.symm s = s' := Equiv.symm_apply_apply _ _
    let eIso : vertexSections p s ≅ (vertexSections q s').op :=
      (opFunctorCompOpFunctorIso.app (vertexSections p s)).symm ≪≫
        opFunctor.mapIso (vertexSectionsOpIso p s ≪≫ eqToIso (by rw [hs]))
    exact C.obj_of_iso eIso (hfib s)
  have hSurj : Function.Surjective (opEdgeMap (X := S)) := fun e' ↦ by
    let ff : opFunctor.{v}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
    exact ⟨ff.preimage ((stdSimplex.opIso.{v} ⦋1⦌).hom ≫ e'), by
      simp [opEdgeMap, ff.map_preimage]⟩
  have hFOp : ∀ (e' : (Δ[1] : SSet.{v}) ⟶ S.op)
      (F' : correspondenceFiber (pullback.snd q e') 0 ⟶
        correspondenceFiber (pullback.snd q e') 1),
      (strictSectionIntervalCorrespondence (pullback.snd q e')).IsAssociatedLeft F' →
        C.op.Mor F' := by
    intro e' F' hF'
    obtain ⟨e, rfl⟩ := hSurj e'
    let pe := pullback.snd p e
    let qe' := pullback.snd q (opEdgeMap e)
    let M := strictSectionIntervalCorrespondence pe
    let N := strictSectionIntervalCorrespondence qe'
    have hF'Right : N.opposite.IsAssociatedRight (opFunctor.map F') :=
      (IntervalCorrespondence.isAssociatedRight_opposite_iff N F').2 hF'
    -- Total-space isomorphism `θ : pullback p e ≅ (pullback q (opEdgeMap e)).op` over `Δ[1]`.
    let θ : pullback p e ≅ (pullback q (opEdgeMap e)).op :=
      (opFunctorCompOpFunctorIso.app (pullback p e)).symm ≪≫
        opFunctor.mapIso (edgePullbackOpIso p e)
    have hθ_proj : θ.hom ≫ N.opposite.projection = M.projection := by
      dsimp only [θ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, N, M,
        IntervalCorrespondence.opposite, IntervalCorrespondence.oppositeProjection,
        strictSectionIntervalCorrespondence]
      rw [Category.assoc, ← opFunctor.map_comp_assoc, edgePullbackOpIso_hom_snd,
        opFunctor.map_comp, Category.assoc, op_stdSimplex_opIso_hom_comp,
        op_op_map_eq_general pe]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    -- Fiber isomorphisms `φ₀ : correspondenceFiber pe 0 ≅ (correspondenceFiber qe' 1).op`
    -- and `φ₁ : correspondenceFiber pe 1 ≅ (correspondenceFiber qe' 0).op`.
    let mkFibIso (i : Fin 2) :
        correspondenceFiber pe i ≅
          correspondenceFiber (IntervalCorrespondence.oppositeProjection qe') i :=
      let pb : IsPullback
          (pullback.fst pe (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ θ.hom)
          (pullback.snd pe (SSet.const (stdSimplex.obj₀Equiv.symm i)))
          (IntervalCorrespondence.oppositeProjection qe')
          (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
        (IsPullback.of_hasPullback pe _).of_iso
          (Iso.refl _) θ (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) (by rw [Iso.refl_hom, Category.comp_id]; exact hθ_proj.symm) (by simp)
      pb.isoPullback
    let φ₀ : correspondenceFiber pe 0 ≅ (correspondenceFiber qe' 1).op :=
      mkFibIso (Fin.rev 1) ≪≫ (IntervalCorrespondence.oppositeFiberIso qe' 1).symm
    let φ₁ : correspondenceFiber pe 1 ≅ (correspondenceFiber qe' 0).op :=
      mkFibIso (Fin.rev 0) ≪≫ (IntervalCorrespondence.oppositeFiberIso qe' 0).symm
    have hφ₀_src : φ₀.hom ≫ N.opposite.sourceInclusion = M.sourceInclusion ≫ θ.hom := by
      have h1 : (IntervalCorrespondence.oppositeFiberIso qe' 1).inv ≫
          N.opposite.sourceInclusion =
          pullback.fst (IntervalCorrespondence.oppositeProjection qe')
            (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.rev 1))) := by
        change (IntervalCorrespondence.oppositeFiberIso qe' 1).inv ≫
          (opFunctor.map (𝟙 _) ≫ (IntervalCorrespondence.oppositeFiberIso qe' 1).hom ≫
            pullback.fst (IntervalCorrespondence.oppositeProjection qe') _) = _
        rw [opFunctor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
      change (mkFibIso (Fin.rev 1)).hom ≫
          ((IntervalCorrespondence.oppositeFiberIso qe' 1).inv ≫ N.opposite.sourceInclusion) =
          (𝟙 _ ≫ pullback.fst pe _) ≫ θ.hom
      rw [h1, Category.id_comp]
      exact IsPullback.isoPullback_hom_fst _
    have hφ₁_tgt : φ₁.hom ≫ N.opposite.targetInclusion = M.targetInclusion ≫ θ.hom := by
      have h1 : (IntervalCorrespondence.oppositeFiberIso qe' 0).inv ≫
          N.opposite.targetInclusion =
          pullback.fst (IntervalCorrespondence.oppositeProjection qe')
            (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.rev 0))) := by
        change (IntervalCorrespondence.oppositeFiberIso qe' 0).inv ≫
          (opFunctor.map (𝟙 _) ≫ (IntervalCorrespondence.oppositeFiberIso qe' 0).hom ≫
            pullback.fst (IntervalCorrespondence.oppositeProjection qe') _) = _
        rw [opFunctor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
      change (mkFibIso (Fin.rev 0)).hom ≫
          ((IntervalCorrespondence.oppositeFiberIso qe' 0).inv ≫ N.opposite.targetInclusion) =
          (𝟙 _ ≫ pullback.fst pe _) ≫ θ.hom
      rw [h1, Category.id_comp]
      exact IsPullback.isoPullback_hom_fst _
    have hgRight : M.IsAssociatedRight (φ₁.hom ≫ opFunctor.map F' ≫ φ₀.inv) :=
      isAssociatedRight_of_iso θ hθ_proj φ₀ φ₁ hφ₀_src hφ₁_tgt hF'Right
    have hgMor : C.Mor (φ₁.hom ≫ opFunctor.map F' ≫ φ₀.inv) := hF e _ hgRight
    have hFib0 : C.Obj (correspondenceFiber pe 0) :=
      C.obj_pullback_edge_vertex hfib e _
    have hFib1 : C.Obj (correspondenceFiber pe 1) :=
      C.obj_pullback_edge_vertex hfib e _
    have hDomOp : C.Obj (correspondenceFiber qe' 0).op := C.obj_of_iso φ₁ hFib1
    have hCodOp : C.Obj (correspondenceFiber qe' 1).op := C.obj_of_iso φ₀ hFib0
    have hF'Mor : C.Mor (opFunctor.map F') := by
      have h1 := C.mor_comp (C.mor_of_iso φ₁.symm hDomOp)
        (C.mor_comp hgMor (C.mor_of_iso φ₀ hFib0))
      simpa only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
        Category.comp_id] using h1
    exact ⟨hDomOp, hCodOp, hF'Mor⟩
  -- Apply corrected HTT Proposition 5.4.7.11 to `C.op`, `q = p.op`, and `opEdgeMap '' E`.
  obtain ⟨hYOp, hDetOp⟩ := locallyCocartesianSectionsStatement.{u, v} C.op q hSop hqCat hqLoc
    hfibOp hFOp (opEdgeMap '' E)
  -- Transport `markedCartesianSections p E` back from `(edgeCocartesianSections q (opEdgeMap '' E)).op`.
  let eYDouble : (markedCartesianSections p E : SSet.{v}) ≅
      (edgeCocartesianSections q (opEdgeMap '' E) : SSet.{v}).op :=
    (opFunctorCompOpFunctorIso.app (markedCartesianSections p E : SSet.{v})).symm ≪≫
      opFunctor.mapIso (markedCartesianSectionsOpIso p E)
  have hY : C.Obj (markedCartesianSections p E : SSet.{v}) :=
    C.obj_of_iso eYDouble.symm hYOp
  refine ⟨hY, fun {Z} hZ f ↦ ?_⟩
  have hZop : C.op.Obj Z.op :=
    C.obj_of_iso (opFunctorCompOpFunctorIso.app Z).symm hZ
  have hPreZ {W : SSet.{v}} (g : Z ⟶ W) :
      C.Mor ((opFunctorCompOpFunctorIso.app Z).hom ≫ g) ↔ C.Mor g := by
    refine ⟨fun h ↦ ?_, fun h ↦ C.mor_comp (C.mor_of_iso (opFunctorCompOpFunctorIso.app Z) hZop) h⟩
    have := C.mor_comp (C.mor_of_iso (opFunctorCompOpFunctorIso.app Z).symm hZ) h
    simpa only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc] using this
  have hLHS : C.op.Mor (opFunctor.map f ≫ (markedCartesianSectionsOpIso p E).hom) ↔ C.Mor f := by
    have heq : opFunctor.map (opFunctor.map f ≫ (markedCartesianSectionsOpIso p E).hom) =
        (opFunctorCompOpFunctorIso.app Z).hom ≫ f ≫ eYDouble.hom := by
      rw [opFunctor.map_comp, op_op_map_eq_general f]
      simp only [eYDouble, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    change (C.Obj Z.op.op ∧ C.Obj (edgeCocartesianSections q (opEdgeMap '' E) : SSet.{v}).op ∧
      C.Mor (opFunctor.map (opFunctor.map f ≫ (markedCartesianSectionsOpIso p E).hom))) ↔ C.Mor f
    rw [heq, hPreZ (f ≫ eYDouble.hom), C.mor_comp_iso_iff eYDouble hY f]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hZop, hYOp, h⟩⟩
  have hEval (s : S _⦋0⦌) :
      C.op.Mor ((opFunctor.map f ≫ (markedCartesianSectionsOpIso p E).hom) ≫
        edgeCocartesianSectionsEvaluation q (opEdgeMap '' E) (opObjEquiv.symm s)) ↔
      C.Mor (f ≫ markedCartesianSectionsEvaluation p E s) := by
    have hcomm : (opFunctor.map f ≫ (markedCartesianSectionsOpIso p E).hom) ≫
        edgeCocartesianSectionsEvaluation q (opEdgeMap '' E) (opObjEquiv.symm s) =
        opFunctor.map (f ≫ markedCartesianSectionsEvaluation p E s) ≫
          (vertexSectionsOpIso p s).hom := by
      rw [opFunctor.map_comp, Category.assoc, Category.assoc,
        markedCartesianSectionsEvaluation_op_comm p E s]
    rw [hcomm]
    let eFibDouble : vertexSections p s ≅ (vertexSections q (opObjEquiv.symm s)).op :=
      (opFunctorCompOpFunctorIso.app (vertexSections p s)).symm ≪≫
        opFunctor.mapIso (vertexSectionsOpIso p s)
    have heq : opFunctor.map (opFunctor.map (f ≫ markedCartesianSectionsEvaluation p E s) ≫
        (vertexSectionsOpIso p s).hom) =
        (opFunctorCompOpFunctorIso.app Z).hom ≫
          (f ≫ markedCartesianSectionsEvaluation p E s) ≫ eFibDouble.hom := by
      rw [opFunctor.map_comp, op_op_map_eq_general (f ≫ markedCartesianSectionsEvaluation p E s)]
      simp only [eFibDouble, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    change (C.Obj Z.op.op ∧ C.Obj (vertexSections q (opObjEquiv.symm s)).op ∧
      C.Mor (opFunctor.map (opFunctor.map (f ≫ markedCartesianSectionsEvaluation p E s) ≫
        (vertexSectionsOpIso p s).hom))) ↔ C.Mor (f ≫ markedCartesianSectionsEvaluation p E s)
    rw [heq, hPreZ ((f ≫ markedCartesianSectionsEvaluation p E s) ≫ eFibDouble.hom),
      C.mor_comp_iso_iff eFibDouble (hfib s) _]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hZop, hfibOp (opObjEquiv.symm s), h⟩⟩
  rw [← hLHS, hDetOp hZop]
  constructor
  · intro h s
    exact (hEval s).1 (h (opObjEquiv.symm s))
  · intro h s'
    have hs : opObjEquiv.symm (opObjEquiv s') = s' := Equiv.symm_apply_apply _ _
    rw [← hs]
    exact (hEval (opObjEquiv s')).2 (h (opObjEquiv s'))

end

end HigherToposTheory
