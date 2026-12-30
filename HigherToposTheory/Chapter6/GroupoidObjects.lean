module

public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
public import HigherToposTheory.Chapter6.SimplicialObjectFaceSquare
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter1.SliceNerve
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import LeanFormalizations.Quasicategories.JoinWithTerminal
import LeanFormalizations.Quasicategories.NerveJoin

/-!
# Groupoid objects, Čech nerves, and effective groupoids

Formalization of HTT §6.1.2 (`6.1.2.7`, `6.1.2.8`, `6.1.2.10`, `6.1.2.11`, `6.1.2.13`, `6.1.2.14`,
`6.1.2.15`; April 9, 2017, [PDF pp. 559–561](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=559),
printed pp. 541–543).

- **Definition 6.1.2.7**: `IsGroupoidObject` (exposed predicate for simplicial objects satisfying
  the equivalent criteria of Proposition 6.1.2.6) and the full subcategory `groupoidObjects C`
  (`Gpd(C) ⊆ C^{Δᵒᵖ}`).
- **Remark 6.1.2.8**: `isGroupoidObject_iff_compl_edge_faceSquare` (checking the pullback square
  condition `(4'')` only on the small class of face–edge decompositions `{r}ᶜ ∪ {i, r} = [n]` for
  `n ≥ 2`).
- **Notation 6.1.2.10**: `truncatedAugmentedSimplexProperty`, `truncatedAugmentedSimplexIndex`
  (`N(Δ_+^{≤ n})ᵒᵖ`), and its inclusion into `augmentedSimplicialObjectIndex`.
- **Proposition 6.1.2.11**: `IsPointwiseRightKan`, `IsCechNerve`, `augmentationPullbackSquare`,
  and `isCechNerve_iff` characterizing Čech nerves as augmented simplicial objects whose underlying
  simplicial object is a groupoid object and whose degree-`≤ 1` restriction is a pullback square.
- **Remark 6.1.2.13**: `geometricRealizations_eq_bot_or_contractibleKan` (geometric realizations of
  a simplicial object form an empty or contractible Kan complex inside `C_{U/}`).
- **Definition 6.1.2.14 & Remark 6.1.2.15**: `IsEffectiveGroupoid` and
  `IsEffectiveGroupoid.isGroupoidObject`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Groupoid objects and small-class criterion (6.1.2.7–6.1.2.8) -/

/-- **HTT Definition 6.1.2.7.** A simplicial object `U : N(Δ)ᵒᵖ ⟶ C` of an ∞-category `C` is a
groupoid object if it satisfies the equivalent conditions of Proposition 6.1.2.6, formulated here
via the face-square pullback criterion `(4'')`. -/
@[expose] def IsGroupoidObject {C : SSet.{u}} (U : SimplicialObjectIn C) : Prop :=
  ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)),
    S ∪ T = Finset.univ → ∀ h : S ∩ T = {s},
      IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U S T s h)

/-- Defining equivalence of `IsGroupoidObject` with condition `(4'')` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_faceSquare {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ (n : ℕ) (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)),
        S ∪ T = Finset.univ → ∀ h : S ∩ T = {s},
          IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U S T s h) :=
  Iff.rfl

/-- Equivalence of `IsGroupoidObject` with condition `(1)` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_weakEquivalence {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ {K L : SSet.{u}} (f : K ⟶ L), simplicialGeometricWeakEquivalences f →
        Function.Bijective (f.app (op ⦋0⦌)) →
          SimplicialMap.IsCategoricalEquivalence (SimplicialObjectRestriction.restrict U f) :=
  ((simplicialObjectRestriction_criteria U).out 8 1)

/-- Equivalence of `IsGroupoidObject` with condition `(2)` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_mono_weakEquivalence {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ {K L : SSet.{u}} (f : K ⟶ L), Mono f → simplicialGeometricWeakEquivalences f →
        Function.Bijective (f.app (op ⦋0⦌)) →
          SimplicialMap.IsCategoricalEquivalence (SimplicialObjectRestriction.restrict U f) :=
  ((simplicialObjectRestriction_criteria U).out 8 2)

/-- Equivalence of `IsGroupoidObject` with condition `(2')` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_mono_trivialKan {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ {K L : SSet.{u}} (f : K ⟶ L), Mono f → simplicialGeometricWeakEquivalences f →
        Function.Bijective (f.app (op ⦋0⦌)) →
          trivialKanFibrations (SimplicialObjectRestriction.restrict U f) :=
  ((simplicialObjectRestriction_criteria U).out 8 3)

/-- Equivalence of `IsGroupoidObject` with condition `(3)` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_horn {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ n (i : Fin (n + 3)),
        SimplicialMap.IsCategoricalEquivalence
          (SimplicialObjectRestriction.restrict U (horn (n + 2) i).ι) :=
  ((simplicialObjectRestriction_criteria U).out 8 4)

/-- Equivalence of `IsGroupoidObject` with condition `(3')` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_horn_trivialKan {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ n (i : Fin (n + 3)),
        trivialKanFibrations (SimplicialObjectRestriction.restrict U (horn (n + 2) i).ι) :=
  ((simplicialObjectRestriction_criteria U).out 8 5)

/-- Equivalence of `IsGroupoidObject` with condition `(4)` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_faceWedge {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
        S ∩ T = {s} →
          SimplicialMap.IsCategoricalEquivalence
            (SimplicialObjectRestriction.restrict U (SimplicialObjectRestriction.faceWedge S T).ι) :=
  ((simplicialObjectRestriction_criteria U).out 8 6)

/-- Equivalence of `IsGroupoidObject` with condition `(4')` of Proposition 6.1.2.6. -/
theorem isGroupoidObject_iff_faceWedge_trivialKan {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ n (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)), S ∪ T = Finset.univ →
        S ∩ T = {s} →
          trivialKanFibrations
            (SimplicialObjectRestriction.restrict U (SimplicialObjectRestriction.faceWedge S T).ι) :=
  ((simplicialObjectRestriction_criteria U).out 8 7)

/-- Equivalence between vertices of `simplicialObjectCategory C` and simplicial objects
`SimplicialObjectIn C`. -/
@[expose] def simplicialObjectVertexEquiv (C : SSet.{u}) :
    (simplicialObjectCategory C) _⦋0⦌ ≃ SimplicialObjectIn C where
  toFun x :=
    CartesianMonoidalCategory.lift (𝟙 (simplexCategoryNerve.{u}).op)
        (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)
  invFun U :=
    SSet.yonedaEquiv (MonoidalClosed.curry
      (CartesianMonoidalCategory.fst (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ U))
  left_inv x := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, ← Category.assoc]
    have hId : CartesianMonoidalCategory.fst (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫
        CartesianMonoidalCategory.lift (𝟙 (simplexCategoryNerve.{u}).op)
          (SSet.stdSimplex.isTerminalObj₀.from _) =
        𝟙 ((simplexCategoryNerve.{u}).op ⊗ (Δ[0] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hId, Category.id_comp]
  right_inv U := by
    dsimp only
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, Category.id_comp]

/-- The object property on `h(C^{Δᵒᵖ})` selecting groupoid objects of `C`. -/
@[expose] def groupoidObjectProperty (C : SSet.{u}) :
    ObjectProperty (simplicialObjectCategory C).HomotopyCategory := fun X ↦
  IsGroupoidObject (simplicialObjectVertexEquiv C (SSet.HomotopyCategory.objEquiv X))

/-- **HTT Definition 6.1.2.7.** The full subcategory `Gpd(C) ⊆ C^{Δᵒᵖ}` spanned by the groupoid
objects of `C`. -/
@[expose] def groupoidObjects (C : SSet.{u}) : (simplicialObjectCategory C).Subcomplex :=
  fullSubcategory (simplicialObjectCategory C) (groupoidObjectProperty C)

/-- A vertex of `C^{Δᵒᵖ}` belongs to `groupoidObjects C` if and only if the corresponding
simplicial object is a groupoid object. -/
theorem mem_groupoidObjects_obj_zero_iff {C : SSet.{u}}
    (x : (simplicialObjectCategory C) _⦋0⦌) :
    x ∈ (groupoidObjects C).obj (op ⦋0⦌) ↔
      IsGroupoidObject (simplicialObjectVertexEquiv C x) := by
  rw [groupoidObjects, mem_fullSubcategory_obj_zero]
  rfl

/-- Canonical choice of a vertex `r ≠ i` in `Fin (n + 3)` for HTT Remark 6.1.2.8. -/
@[expose] def otherVertex {n : ℕ} (i : Fin (n + 3)) : Fin (n + 3) :=
  if i = 0 then 1 else 0

theorem otherVertex_ne {n : ℕ} (i : Fin (n + 3)) : otherVertex i ≠ i := by
  unfold otherVertex
  split_ifs with h
  · subst h; exact one_ne_zero
  · exact Ne.symm h

theorem compl_otherVertex_inter {n : ℕ} (i : Fin (n + 3)) :
    ({otherVertex i}ᶜ : Finset (Fin (n + 3))) ∩ {i, otherVertex i} = {i} := by
  ext k
  by_cases hk : k = otherVertex i
  · subst hk; simp [otherVertex_ne i]
  · simp [hk]

theorem compl_otherVertex_union {n : ℕ} (i : Fin (n + 3)) :
    ({otherVertex i}ᶜ : Finset (Fin (n + 3))) ∪ {i, otherVertex i} = Finset.univ := by
  ext k
  by_cases hk : k = otherVertex i <;> simp [hk]

private def localTrivialRestrictions {C : SSet.{u}} (U : SimplicialObjectIn C) :
    MorphismProperty SSet.{u} := fun _ _ f ↦
  trivialKanFibrations (SimplicialObjectRestriction.restrict U f)

private instance {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (localTrivialRestrictions U).ContainsIdentities where
  id_mem _ := by
    change trivialKanFibrations (SimplicialObjectRestriction.restrict U (𝟙 _))
    rw [SimplicialObjectRestriction.restrict_id]
    exact trivialKanFibrations.id_mem _

private instance {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (localTrivialRestrictions U).IsStableUnderComposition where
  comp_mem f g hf hg := by
    change trivialKanFibrations (SimplicialObjectRestriction.restrict U (f ≫ g))
    rw [SimplicialObjectRestriction.restrict_comp]
    exact trivialKanFibrations.comp_mem _ _ hg hf

private instance {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (localTrivialRestrictions U).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f hf ↦ by
    change trivialKanFibrations (SimplicialObjectRestriction.restrict U f)
    have hIso : IsIso (SimplicialObjectRestriction.restrict U f) :=
      ⟨SimplicialObjectRestriction.restrict U (inv f),
        by rw [← SimplicialObjectRestriction.restrict_comp, IsIso.inv_hom_id,
          SimplicialObjectRestriction.restrict_id],
        by rw [← SimplicialObjectRestriction.restrict_comp, IsIso.hom_inv_id,
          SimplicialObjectRestriction.restrict_id]⟩
    exact trivialKanFibrations.of_isIso _

private instance {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (localTrivialRestrictions U).IsStableUnderCobaseChange where
  of_isPushout sq h :=
    trivialKanFibrations.of_isPullback
      (SimplicialObjectRestriction.isPullback_restrict_of_isPushout U sq.flip) h

/-- **HTT Remark 6.1.2.8.** To verify that a simplicial object `U` in an ∞-category `C` is a
groupoid object, it suffices to verify the pullback square condition `(4'')` only on the small
class of face–edge decompositions `({r}ᶜ, {i, r})` with `r = otherVertex i` for `n ≥ 2` and
`i : Fin (n + 1)` (just `n + 1` squares in each dimension `n ≥ 2`). -/
theorem isGroupoidObject_iff_compl_edge_faceSquare {C : SSet.{u}} [C.Quasicategory]
    (U : SimplicialObjectIn C) :
    IsGroupoidObject U ↔
      ∀ (n : ℕ) (i : Fin (n + 3)),
        IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U
          ({otherVertex i}ᶜ : Finset (Fin (n + 3))) {i, otherVertex i} i
          (compl_otherVertex_inter i)) := by
  constructor
  · intro hU n i
    exact hU (n + 2) {otherVertex i}ᶜ {i, otherVertex i} i
      (compl_otherVertex_union i) (compl_otherVertex_inter i)
  · intro hSmall
    rw [isGroupoidObject_iff_horn_trivialKan]
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i
      let r := otherVertex i
      have hr : r ≠ i := otherVertex_ne i
      have hSq : IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U
          ({r}ᶜ : Finset (Fin (n + 3))) {i, r} i (compl_otherVertex_inter i)) := hSmall n i
      have hW : SimplicialMap.IsCategoricalEquivalence
          (SimplicialObjectRestriction.restrict U
            (SimplicialObjectRestriction.faceWedge ({r}ᶜ : Finset (Fin (n + 3))) {i, r}).ι) :=
        (SimplicialObjectRestriction.categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram
          U {r}ᶜ {i, r} i (compl_otherVertex_inter i)).2 hSq
      let j := Subcomplex.homOfLE
        (SimplicialObjectRestriction.faceWedge_compl_edge_le_horn.{u} i r hr)
      have hj : localTrivialRestrictions U j := by
        apply SimplicialObjectRestriction.faceWedge_compl_edge_to_horn_mem i r hr.symm
        intro m hm hmn k
        obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
        exact ih p (by omega) k
      have hj' := (SimplicialObjectRestriction.categoricalEquivalence_restrict_iff_trivialKanFibrations
        U j).2 hj
      change SimplicialMap.IsCategoricalEquivalence
        (SimplicialObjectRestriction.restrict U (j ≫ (horn (n + 2) i).ι)) at hW
      rw [SimplicialObjectRestriction.restrict_comp] at hW
      exact (SimplicialObjectRestriction.categoricalEquivalence_restrict_iff_trivialKanFibrations
        U _).1 (hj'.of_postcomp hW)

/-! ### Section 2: Truncated augmented simplex indices and Čech nerves (6.1.2.10–6.1.2.11) -/

/-- The integer degree of an object of `AugmentedSimplexCategory`: `-1` for the empty ordinal
`WithInitial.star`, and `k` for `WithInitial.of ⦋k⦌`. -/
@[expose] def augmentedSimplexDegree (a : AugmentedSimplexCategory) : ℤ :=
  match a with
  | WithInitial.star => -1
  | WithInitial.of m => (m.len : ℤ)

/-- **HTT Notation 6.1.2.10.** The object property on `h(N(Δ_+)ᵒᵖ)` selecting objects of degree
at most `n` (i.e. `Δ_+^{≤ n}`). -/
@[expose] def truncatedAugmentedSimplexProperty (n : ℤ) :
    ObjectProperty (augmentedSimplicialObjectIndex.{u}).HomotopyCategory := fun X ↦
  augmentedSimplexDegree ((AsSmall.down).obj ((SSet.HomotopyCategory.objEquiv X).obj 0).unop) ≤ n

/-- **HTT Notation 6.1.2.10.** The full subcategory `N(Δ_+^{≤ n})ᵒᵖ ⊆ N(Δ_+)ᵒᵖ` spanned by the
objects `{[k]}_{-1 ≤ k ≤ n}`. -/
@[expose] def truncatedAugmentedSimplexIndex (n : ℤ) :
    (augmentedSimplicialObjectIndex.{u}).Subcomplex :=
  fullSubcategory augmentedSimplicialObjectIndex.{u} (truncatedAugmentedSimplexProperty.{u} n)

/-- The canonical inclusion `N(Δ_+^{≤ n})ᵒᵖ ↪ N(Δ_+)ᵒᵖ`. -/
abbrev truncatedAugmentedSimplexInclusion (n : ℤ) :
    (truncatedAugmentedSimplexIndex.{u} n : SSet.{u}) ⟶ augmentedSimplicialObjectIndex.{u} :=
  (truncatedAugmentedSimplexIndex.{u} n).ι

/-- The vertex of `augmentedSimplicialObjectIndex` corresponding to `WithInitial.of ⦋n⦌`. -/
@[expose] def augmentedSimplexVertex (n : ℕ) : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌ :=
  nerveVertex (op ⟨WithInitial.of ⦋n⦌⟩ : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)

/-- The vertex of `augmentedSimplicialObjectIndex` corresponding to the empty ordinal `[-1]`. -/
@[expose] def augmentedEmptyVertex : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌ :=
  nerveVertex (op ⟨WithInitial.star⟩ : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ)

/-- A diagram `f : B ⟶ C` is a pointwise right Kan extension of its restriction to the full
subcategory `P` (dual to `IsPointwiseLeftKan` in HTT Definition 4.3.2.2 / Remark 4.3.2.18) if for
every vertex `x : B _⦋0⦌`, the induced outgoing comma cone `inducedRightCommaCone P f x` is a limit
diagram in `C`. -/
@[expose] def IsPointwiseRightKan {B C : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) (f : B ⟶ C) : Prop :=
  ∀ x : B _⦋0⦌, IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone P f x)

/-- Defining equivalence of `IsPointwiseRightKan`. -/
theorem isPointwiseRightKan_iff {B C : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) (f : B ⟶ C) :
    IsPointwiseRightKan P f ↔
      ∀ x : B _⦋0⦌, IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone P f x) :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- `IsPointwiseRightKan P f` coincides with `PointwiseKanExtension.IsPointwiseRelativeRightKanExtension`
over the terminal simplicial set `⊤_ SSet.{u}`. -/
theorem isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension {B C : SSet.{u}}
    [C.Quasicategory] (P : ObjectProperty B.HomotopyCategory) (f : B ⟶ C) :
    IsPointwiseRightKan P f ↔
      PointwiseKanExtension.IsPointwiseRelativeRightKanExtension P
        ((fullSubcategory B P).ι ≫ f) (terminal.from C) (terminal.from B) f := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have hRel (x : B _⦋0⦌) :
      PointwiseKanExtension.IsRelativeLimitDiagram (terminal.from C)
        (PointwiseKanExtension.inducedRightCommaCone P f x) ↔
      IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone P f x) := by
    change PointwiseKanExtension.IsRelativeColimitDiagram
        (SSet.opFunctor.map (terminal.from C))
        (oppositeLimitConeDiagram (PointwiseKanExtension.inducedRightCommaCone P f x)) ↔
      IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone P f x)
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared]
    have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
      IsTerminal.ofUniqueHom
        (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
          SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
        (fun X m ↦ by
          apply SSet.opEquivalence.inverse.map_injective
          have h1 : (SSet.opEquivalence.inverse.obj (SSet.opFunctor.obj (⊤_ SSet.{u}))) ≅
              ⊤_ SSet.{u} :=
            SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
          exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
    rw [isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite
      (PointwiseKanExtension.inducedRightCommaCone P f x)).symm
  constructor
  · intro hf
    exact ⟨rfl, terminal.hom_ext _ _, fun x ↦ (hRel x).2 (hf x)⟩
  · intro hf x
    exact (hRel x).1 (hf.pointwise x)

/-- **HTT Proposition 6.1.2.11.** An augmented simplicial object `V : N(Δ_+)ᵒᵖ ⟶ C` is a Čech
nerve if it is a pointwise right Kan extension of its restriction `V | N(Δ_+^{≤ 0})ᵒᵖ`. -/
@[expose] def IsCechNerve {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) : Prop :=
  IsPointwiseRightKan (truncatedAugmentedSimplexProperty.{u} 0) V

/-- Defining equivalence of `IsCechNerve`. -/
theorem isCechNerve_iff_isPointwiseRightKan {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve V ↔ IsPointwiseRightKan (truncatedAugmentedSimplexProperty.{u} 0) V :=
  Iff.rfl

/-! ### Section 3: Wide spans, the degree-`≤ 1` pullback square, and Čech nerve reduction (6.1.2.11) -/

private abbrev PointCat := ULift.{u} (Fin 1)
private abbrev AugCovCat := AsSmall.{u} AugmentedSimplexCategory

/-- Two simplicial maps into the nerve of a thin category are equal if they agree on vertices. -/
private theorem nerve_hom_ext_of_thin {X : SSet.{u}} {J : Type u} [SmallCategory J] [Quiver.IsThin J]
    {f g : X ⟶ nerve J} (h : f.app (op ⦋0⦌) = g.app (op ⦋0⦌)) : f = g := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  have hObj (i : Fin (m + 1)) : (f.app (op ⦋m⦌) x).obj i = (g.app (op ⦋m⦌) x).obj i := by
    have hi (u : X ⟶ nerve J) :
        (u.app (op ⦋m⦌) x).obj i = (u.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op x)).obj 0 := by
      have hnat := ConcreteCategory.congr_hom (u.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op) x
      exact (congrArg (fun c : ComposableArrows J 0 ↦ c.obj 0) hnat).symm
    rw [hi f, hi g, h]
  exact CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) (fun _ ↦ Subsingleton.elim _ _)) hObj

private theorem nerveMap_comp {I J K : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory K]
    (F : I ⥤ J) (G : J ⥤ K) : nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  (nerveFunctor.map_comp F.toCatHom G.toCatHom).symm

private theorem nerveMap_id (J : Type u) [SmallCategory J] : nerveMap (𝟭 J) = 𝟙 (nerve J) :=
  nerveFunctor.map_id (Cat.of J)

set_option backward.isDefEq.respectTransparency false in
/-- Strict isomorphism `(N(Δ_+)ᵒᵖ)ᵒᵖ ≅ N(Δ_+)`. -/
private def augOpIso : augmentedSimplicialObjectIndex.{u}.op ≅ nerve AugCovCat.{u} where
  hom := (nerveOpIso AugCovCat.{u}ᵒᵖ).inv ≫ nerveMap (opOpEquivalence AugCovCat.{u}).functor
  inv := nerveMap (opOpEquivalence AugCovCat.{u}).inverse ≫ (nerveOpIso AugCovCat.{u}ᵒᵖ).hom
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (nerveMap (opOpEquivalence AugCovCat.{u}).functor),
      nerveMap_comp]
    change (nerveOpIso AugCovCat.{u}ᵒᵖ).inv ≫ nerveMap (𝟭 _) ≫ (nerveOpIso AugCovCat.{u}ᵒᵖ).hom = _
    rw [nerveMap_id, Category.id_comp, Iso.inv_hom_id]
    rfl
  inv_hom_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, nerveMap_comp]
    rfl

private abbrev covTruncatedProperty (n : ℤ) :
    ObjectProperty (nerve AugCovCat.{u}).HomotopyCategory := fun X ↦
  augmentedSimplexDegree ((AsSmall.down).obj ((SSet.HomotopyCategory.objEquiv X).obj 0)) ≤ n

set_option backward.isDefEq.respectTransparency false in
private theorem augOpIso_hom_obj_zero (x : (augmentedSimplicialObjectIndex.{u}).op _⦋0⦌) :
    (augOpIso.hom.app (op ⦋0⦌) x).obj 0 = ((SSet.opObjEquiv x).obj 0).unop := by
  have hx : x = SSet.opObjEquiv.symm (SSet.opObjEquiv x) := (Equiv.symm_apply_apply _ _).symm
  rw [hx]
  dsimp only [augOpIso]
  change (opOpEquivalence AugCovCat.{u}).functor.obj
    (((nerveOpIso AugCovCat.{u}ᵒᵖ).inv.app (op ⦋0⦌)
      (SSet.opObjEquiv.symm (SSet.opObjEquiv x))).obj 0) = _
  rw [nerveOpIso_inv_app]
  rfl

private theorem augOpIso_hom_mem_fullSubcategory_iff (n : ℤ)
    (x : (augmentedSimplicialObjectIndex.{u}).op _⦋0⦌) :
    PointwiseKanExtension.oppositeObjectProperty (truncatedAugmentedSimplexProperty.{u} n)
        (SSet.HomotopyCategory.mk x) ↔
      covTruncatedProperty.{u} n (SSet.HomotopyCategory.mk (augOpIso.hom.app (op ⦋0⦌) x)) := by
  have hx : x = SSet.opObjEquiv.symm (SSet.opObjEquiv x) := (Equiv.symm_apply_apply _ _).symm
  rw [hx, PointwiseKanExtension.oppositeObjectProperty_mk, ← hx]
  change augmentedSimplexDegree ((AsSmall.down).obj ((SSet.opObjEquiv x).obj 0).unop) ≤ n ↔
    augmentedSimplexDegree ((AsSmall.down).obj ((augOpIso.hom.app (op ⦋0⦌) x).obj 0)) ≤ n
  rw [augOpIso_hom_obj_zero]

/-- The thin poset `WideSpan α` with objects `Option α`: `none` is the bottom element (`none ≤ x`
for all `x`), and there are no other non-identity morphisms. -/
private structure WideSpan (α : Type u) where
  val : Option α
deriving DecidableEq

private instance (α : Type u) : PartialOrder (WideSpan α) where
  le x y := x.val = none ∨ x.val = y.val
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with hx | hxy
    · exact Or.inl hx
    · rcases hyz with hy | hyz
      · exact Or.inl (hxy.trans hy)
      · exact Or.inr (hxy.trans hyz)
  le_antisymm x y hxy hyx := by
    cases x with | mk xv =>
    cases y with | mk yv =>
    rcases hxy with rfl | h
    · rcases hyx with rfl | h'
      · rfl
      · exact congrArg WideSpan.mk h'.symm
    · exact congrArg WideSpan.mk h

private abbrev wideSpanVertex {α : Type u} (a : α) : WideSpan α := ⟨some a⟩
private abbrev wideSpanSource (α : Type u) : WideSpan α := ⟨none⟩

private instance (α : Type u) : Quiver.IsThin (WideSpan α) :=
  fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (PLift _)))

private instance (α : Type u) : Quiver.IsThin (Join (WideSpan α) PointCat.{u}) := by
  intro x y
  cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance

private instance : Quiver.IsThin SimplicialObjectRestriction.FaceCospan.{u} :=
  fun _ _ ↦ inferInstanceAs (Subsingleton (ULift (_ ⟶ _ : Type)))

private instance : Quiver.IsThin (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) := by
  intro x y
  cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance

private theorem augCovCat_hom_ext {a b : AugCovCat.{u}} {f g : a ⟶ b}
    (h : (AsSmall.down).map f = (AsSmall.down).map g) : f = g :=
  ULift.ext h

/-- Canonical functor from `Join (WideSpan (ULift (Fin (n + 1)))) PointCat` into
`AsSmall AugmentedSimplexCategory`: `none` maps to `[-1]`, `some j` maps to `[0]` with edge
`{j} ↪ [n]` to the right cone point `[n]`. -/
private def wideSpanCoconeToAug (n : ℕ) :
    Join (WideSpan (ULift.{u} (Fin (n + 1)))) PointCat.{u} ⥤ AugCovCat.{u} where
  obj
    | Join.left ⟨none⟩ => ⟨WithInitial.star⟩
    | Join.left ⟨some _⟩ => ⟨WithInitial.of ⦋0⦌⟩
    | Join.right _ => ⟨WithInitial.of ⦋n⦌⟩
  map {x y} f := by
    cases x with
    | left w₁ =>
      cases y with
      | left w₂ =>
        rcases w₁ with ⟨_ | j₁⟩ <;> rcases w₂ with ⟨_ | j₂⟩
        · exact 𝟙 _
        · exact AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋0⦌))
        · exfalso; rcases f.down.down with h | h <;> cases h
        · exact 𝟙 _
      | right _ =>
        rcases w₁ with ⟨_ | j⟩
        · exact AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋n⦌))
        · exact AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j.down))
    | right _ =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right _ => exact 𝟙 _
  map_id x := by
    cases x with
    | left w => rcases w with ⟨_ | _⟩ <;> rfl
    | right _ => rfl
  map_comp {x y z} f g := by
    cases x with
    | left w₁ =>
      cases y with
      | left w₂ =>
        cases z with
        | left w₃ =>
          rcases w₁ with ⟨_ | j₁⟩ <;> rcases w₂ with ⟨_ | j₂⟩ <;> rcases w₃ with ⟨_ | j₃⟩
          · exact (Category.id_comp _).symm
          · exact (Category.id_comp _).symm
          · exfalso; rcases g.down.down with h | h <;> cases h
          · exact (Category.comp_id _).symm
          · exfalso; rcases f.down.down with h | h <;> cases h
          · exfalso; rcases f.down.down with h | h <;> cases h
          · exfalso; rcases g.down.down with h | h <;> cases h
          · exact (Category.id_comp _).symm
        | right _ =>
          rcases w₁ with ⟨_ | j₁⟩ <;> rcases w₂ with ⟨_ | j₂⟩
          · exact (Category.id_comp _).symm
          · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
          · exfalso; rcases f.down.down with h | h <;> cases h
          · have hEq : j₁ = j₂ := by
              rcases f.down.down with h | h
              · cases h
              · exact Option.some.inj h
            subst hEq
            exact (Category.id_comp _).symm
      | right _ =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right _ => rcases w₁ with ⟨_ | _⟩ <;> exact (Category.comp_id _).symm
    | right _ =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right _ =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right _ => exact (Category.id_comp _).symm

private def rightConeNerveIso (J : Type u) [SmallCategory J] :
    simplicialJoin (nerve J) (Δ[0] : SSet.{u}) ≅ nerve (Join J PointCat.{u}) :=
  simplicialJoinBifunctor.mapIso
    ((Iso.refl (nerve J)).prod (stdSimplex.isoNerve.{u} 0)) ≪≫
    (LeanFormalizations.Quasicategories.nerveJoinIso J PointCat.{u}).symm

private def leftConeNerveIso (J : Type u) [SmallCategory J] :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve J) ≅ nerve (Join PointCat.{u} J) :=
  simplicialJoinBifunctor.mapIso
    ((stdSimplex.isoNerve.{u} 0).prod (Iso.refl (nerve J))) ≪≫
    (LeanFormalizations.Quasicategories.nerveJoinIso PointCat.{u} J).symm

private def wideSpanCoconeIndex (n : ℕ) :
    simplicialJoin (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) (Δ[0] : SSet.{u}) ⟶
      nerve AugCovCat.{u} :=
  (rightConeNerveIso (WideSpan (ULift.{u} (Fin (n + 1))))).hom ≫
    nerveMap (wideSpanCoconeToAug n)

private def augmentedOpDiag {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    nerve AugCovCat.{u} ⟶ C.op :=
  augOpIso.inv ≫ SSet.opFunctor.map V

private def wideSpanCocone {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) (n : ℕ) :
    simplicialJoin (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) (Δ[0] : SSet.{u}) ⟶ C.op :=
  wideSpanCoconeIndex n ≫ augmentedOpDiag V

private theorem pointNerveIso_hom_eq :
    (stdSimplex.isoNerve.{u} 0).hom =
      SSet.const (nerveVertex (ULift.up (0 : Fin 1) : PointCat.{u})) := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 0).inv).1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private def covSimplexVertex (n : ℕ) : (nerve AugCovCat.{u}) _⦋0⦌ :=
  nerveVertex (⟨WithInitial.of ⦋n⦌⟩ : AugCovCat.{u})

private def wideSpanToAug (n : ℕ) :
    WideSpan (ULift.{u} (Fin (n + 1))) ⥤ AugCovCat.{u} :=
  Join.inclLeft _ PointCat.{u} ⋙ wideSpanCoconeToAug n

set_option backward.isDefEq.respectTransparency false in
private theorem wideSpanCoconeIndex_inr (n : ℕ) :
    simplicialJoinInr (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) (Δ[0] : SSet.{u}) ≫
      wideSpanCoconeIndex n = SSet.yonedaEquiv.symm (covSimplexVertex n) := by
  dsimp only [wideSpanCoconeIndex, rightConeNerveIso]
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
  change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
    nerveMap (wideSpanCoconeToAug n) = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
    LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointNerveIso_hom_eq,
    ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem wideSpanCoconeIndex_inl (n : ℕ) :
    simplicialJoinInl (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) (Δ[0] : SSet.{u}) ≫
      wideSpanCoconeIndex n = nerveMap (wideSpanToAug n) := by
  dsimp only [wideSpanCoconeIndex, rightConeNerveIso]
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
  change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv ≫
    nerveMap (wideSpanCoconeToAug n) = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
    LeanFormalizations.Quasicategories.nerveJoinIso_inl]
  rfl

private theorem nerveMap_wideSpanToAug_range_le (n : ℕ) :
    Subcomplex.range (nerveMap (wideSpanToAug.{u} n)) ≤
      fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0) := by
  rintro ⟨⟨k⟩⟩ _ ⟨c, rfl⟩
  intro α
  change augmentedSimplexDegree ((AsSmall.down).obj
    ((wideSpanToAug n).obj (c.obj (α.toOrderHom 0)))) ≤ 0
  rcases c.obj (α.toOrderHom 0) with ⟨_ | j⟩
  · change (-1 : ℤ) ≤ 0; omega
  · change (0 : ℤ) ≤ 0; omega

set_option backward.isDefEq.respectTransparency false in
private def wideSpanToCommaLink (n : ℕ) :
    nerve (WideSpan (ULift.{u} (Fin (n + 1)))) ⟶
      PointwiseKanExtension.commaLink (covTruncatedProperty.{u} 0) (covSimplexVertex n) :=
  pullback.lift
    ((simplicialOvercategoryHomEquiv
      (SSet.yonedaEquiv.symm (covSimplexVertex n)) _).symm
      ⟨wideSpanCoconeIndex n, wideSpanCoconeIndex_inr n⟩)
    ((fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0)).lift
      (nerveMap (wideSpanToAug n)) (nerveMap_wideSpanToAug_range_le n))
    (by
      rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply,
        wideSpanCoconeIndex_inl]
      exact (Subcomplex.lift_ι (nerveMap (wideSpanToAug n))
        (nerveMap_wideSpanToAug_range_le n)).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem wideSpanToCommaLink_evaluation (n : ℕ) :
    simplicialJoinBifunctor.map (wideSpanToCommaLink n ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      PointwiseKanExtension.linkEvaluation
        (fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0)).ι
        (SSet.yonedaEquiv.symm (covSimplexVertex n)) =
      wideSpanCoconeIndex n := by
  rw [PointwiseKanExtension.linkEvaluation_on_probe]
  change (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm (covSimplexVertex n)) _
    (pullback.lift _ _ _ ≫ pullback.fst _ _)).val = _
  rw [pullback.lift_fst, Equiv.apply_symm_apply]

private def liftToRightConeObj {n k : ℕ}
    (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k)
    (t : Fin (k + 2)) : Join (WideSpan (ULift.{u} (Fin (n + 1)))) PointCat.{u} :=
  if h : t.val < k + 1 then Join.left (c.obj ⟨t.val, h⟩) else Join.right (ULift.up (0 : Fin 1))

private theorem liftToRightConeObj_castSucc {n k : ℕ}
    (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k) (i : Fin (k + 1)) :
    liftToRightConeObj c i.castSucc = Join.left (c.obj i) := by
  simp [liftToRightConeObj, i.isLt]

private theorem liftToRightConeObj_last {n k : ℕ}
    (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k) :
    liftToRightConeObj c (Fin.last (k + 1)) = Join.right (ULift.up (0 : Fin 1)) := by
  simp [liftToRightConeObj]

private def liftToRightCone {n k : ℕ}
    (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k) :
    ComposableArrows (Join (WideSpan (ULift.{u} (Fin (n + 1)))) PointCat.{u}) (k + 1) where
  obj := liftToRightConeObj c
  map {a b} f := by
    dsimp only [liftToRightConeObj]
    split_ifs with ha hb hb
    · exact (Join.inclLeft _ PointCat.{u}).map (c.map (homOfLE (by exact leOfHom f)))
    · exact Join.edge (C := WideSpan (ULift.{u} (Fin (n + 1)))) (D := PointCat.{u})
        (c.obj ⟨a.val, ha⟩) (ULift.up (0 : Fin 1))
    · exfalso; have hle : a.val ≤ b.val := leOfHom f; omega
    · exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem liftToRightCone_map_edge {n k : ℕ}
    (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k) (i : Fin (k + 1)) :
    (liftToRightCone c).map (homOfLE (Fin.le_last i.castSucc)) =
      eqToHom (liftToRightConeObj_castSucc c i) ≫
      Join.edge (C := WideSpan (ULift.{u} (Fin (n + 1)))) (D := PointCat.{u})
        (c.obj i) (ULift.up (0 : Fin 1)) ≫
      eqToHom (liftToRightConeObj_last c).symm :=
  Subsingleton.elim _ _

private theorem nerveMap_to_thin_eq {J : Type u} [SmallCategory J] [Quiver.IsThin J] {m : ℕ}
    {f g : ComposableArrows J m} (h : ∀ i : Fin (m + 1), f.obj i = g.obj i) : f = g :=
  CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i ↦ eqToIso (h i)) (fun _ ↦ Subsingleton.elim _ _)) h

private theorem wideSpan_const_injective {n : ℕ} {j₁ j₂ : Fin (n + 1)}
    (h : AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j₁)) =
      AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j₂))) :
    j₁ = j₂ := by
  have h1 : SimplexCategory.const ⦋0⦌ ⦋n⦌ j₁ = SimplexCategory.const ⦋0⦌ ⦋n⦌ j₂ :=
    congrArg ULift.down h
  exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ ↦ φ.toOrderHom 0) h1

private theorem augCovCat_deg_le_zero_thin {a b : AugCovCat.{u}}
    (ha : augmentedSimplexDegree ((AsSmall.down).obj a) ≤ 0)
    (hb : augmentedSimplexDegree ((AsSmall.down).obj b) ≤ 0)
    (f g : a ⟶ b) : f = g := by
  apply augCovCat_hom_ext
  obtain ⟨a'⟩ := a
  obtain ⟨b'⟩ := b
  cases a' with
  | star => exact WithInitial.starInitial.hom_ext _ _
  | of ma =>
    have hma : ma = ⦋0⦌ := by
      cases ma with | mk len =>
      have : (len : ℤ) ≤ 0 := ha
      have : len = 0 := by omega
      subst this; rfl
    subst hma
    cases b' with
    | star => exact ((AsSmall.down).map f : PEmpty).elim
    | of mb =>
      have hmb : mb = ⦋0⦌ := by
        cases mb with | mk len =>
        have : (len : ℤ) ≤ 0 := hb
        have : len = 0 := by omega
        subst this; rfl
      subst hmb
      change ((AsSmall.down).map f : ⦋0⦌ ⟶ ⦋0⦌) = ((AsSmall.down).map g : ⦋0⦌ ⟶ ⦋0⦌)
      apply SimplexCategory.Hom.ext
      ext i
      have h1 : (((AsSmall.down).map f : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom i).val < 1 :=
        (((AsSmall.down).map f : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom i).isLt
      have h2 : (((AsSmall.down).map g : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom i).val < 1 :=
        (((AsSmall.down).map g : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom i).isLt
      omega

private theorem nerve_yonedaEquiv_obj {J : Type u} [SmallCategory J] {m : ℕ}
    (f : (Δ[m] : SSet.{u}) ⟶ nerve J) (s : Fin (m + 1)) :
    (SSet.yonedaEquiv f).obj s =
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ s) ≫ f)).obj 0 := by
  have h := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ s) f
  exact congrArg (fun c : ComposableArrows J 0 ↦ c.obj 0) h

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_wideSpanToCommaLink (n : ℕ) :
    IsIso (wideSpanToCommaLink.{u} n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro ⟨⟨k⟩⟩
  rw [isIso_iff_bijective]
  let p := SSet.yonedaEquiv.symm (covSimplexVertex.{u} n)
  let P := covTruncatedProperty.{u} 0
  let iP := (fullSubcategory (nerve AugCovCat.{u}) P).ι
  let toChain (z : (PointwiseKanExtension.commaLink P (covSimplexVertex n)) _⦋k⦌) :
      ComposableArrows AugCovCat.{u} (k + 1) :=
    SSet.yonedaEquiv ((simplicialJoinStdIso k 0).inv ≫
      (simplicialOvercategoryHomEquiv p Δ[k]
        (SSet.yonedaEquiv.symm ((pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z))).val)
  have hToChain_inj : Function.Injective toChain := by
    intro z₁ z₂ hz
    have h1 := (cancel_epi (simplicialJoinStdIso k 0).inv).1 (SSet.yonedaEquiv.injective hz)
    have h2 : (pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z₁ =
        (pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z₂ :=
      SSet.yonedaEquiv.symm.injective
        ((simplicialOvercategoryHomEquiv p Δ[k]).injective (Subtype.ext h1))
    have h3 : (SSet.yonedaEquiv.symm z₁ : (Δ[k] : SSet.{u}) ⟶ _) = SSet.yonedaEquiv.symm z₂ := by
      apply pullback.hom_ext
      · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h2]
      · apply (cancel_mono iP).1
        rw [Category.assoc, Category.assoc, ← pullback.condition,
          ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp, h2]
    exact SSet.yonedaEquiv.symm.injective h3
  have hInrStd : simplicialJoinInr (Δ[k] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso k 0).hom =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) := by
    rw [simplicialJoinStdIso_inr]
    congr 1; apply SimplexCategory.Hom.ext; ext j; have hj := Fin.eq_zero j; subst hj
    exact congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋k⦌ ⦋0⦌ 0)
  have hInlStd (i : Fin (k + 1)) :
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
        simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso k 0).hom =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.castSucc) := by
    rw [simplicialJoinStdIso_inl, ← Functor.map_comp]
    congr 1
  have hToChain (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k) :
      toChain ((wideSpanToCommaLink n).app (op ⦋k⦌) c) =
        liftToRightCone c ⋙ wideSpanCoconeToAug n := by
    let φ : (Δ[k + 1] : SSet.{u}) ⟶ nerve (Join (WideSpan (ULift.{u} (Fin (n + 1)))) PointCat.{u}) :=
      (simplicialJoinStdIso k 0).inv ≫
        simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm c ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (rightConeNerveIso _).hom
    have hEq : toChain ((wideSpanToCommaLink n).app (op ⦋k⦌) c) =
        SSet.yonedaEquiv (φ ≫ nerveMap (wideSpanCoconeToAug n)) := by
      dsimp only [toChain, φ]
      congr 1
      rw [Category.assoc, Category.assoc]
      congr 1
      have hApp : SSet.yonedaEquiv.symm
          ((pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌)
            ((wideSpanToCommaLink n).app (op ⦋k⦌) c)) =
          SSet.yonedaEquiv.symm c ≫ wideSpanToCommaLink n ≫
            pullback.fst (simplicialOvercategoryProjection p) iP := by
        rw [← Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rw [hApp]
      have hLift : SSet.yonedaEquiv.symm c ≫ wideSpanToCommaLink n ≫
          pullback.fst (simplicialOvercategoryProjection p) iP =
          SSet.yonedaEquiv.symm c ≫
            (simplicialOvercategoryHomEquiv p _).symm ⟨wideSpanCoconeIndex n, wideSpanCoconeIndex_inr n⟩ := by
        dsimp only [wideSpanToCommaLink]
        rw [pullback.lift_fst]
      rw [hLift, simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [hEq]
    have hφ : SSet.yonedaEquiv φ = liftToRightCone c := by
      apply nerveMap_to_thin_eq
      intro t
      rw [nerve_yonedaEquiv_obj φ t]
      induction t using Fin.lastCases with
      | last =>
        rw [← hInrStd, Category.assoc]
        dsimp only [φ, rightConeNerveIso]
        rw [Iso.hom_inv_id_assoc]
        have hStep : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[k] : SSet.{u}) Δ[0] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm c ×ₘ 𝟙 _) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv =
            SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1)))) := by
          rw [← Category.assoc, LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
            Category.id_comp, ← Category.assoc,
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
            LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointNerveIso_hom_eq,
            SSet.const_comp]
          rfl
        change (SSet.yonedaEquiv (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[k] : SSet.{u}) Δ[0] ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm c ×ₘ 𝟙 _) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv)).obj 0 =
          liftToRightConeObj c (Fin.last (k + 1))
        rw [hStep, SSet.yonedaEquiv_const, liftToRightConeObj_last]
        rfl
      | cast i =>
        rw [← hInlStd i, Category.assoc, Category.assoc]
        dsimp only [φ, rightConeNerveIso]
        rw [Iso.hom_inv_id_assoc]
        let c' : (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) _⦋k⦌ := c
        have hci : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
            SSet.yonedaEquiv.symm c' =
            SSet.const (nerveVertex (c.obj i)) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_const, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          apply nerveMap_to_thin_eq; intro x; have hx := Fin.eq_zero x; subst hx; rfl
        have hStep : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
            LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm c' ×ₘ 𝟙 _) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv =
            SSet.const (nerveVertex (Join.left (c.obj i))) := by
          rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
            LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
            ← Category.assoc (SSet.stdSimplex.map _), ← Category.assoc (SSet.stdSimplex.map _),
            hci, Category.assoc,
            ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
            LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
            LeanFormalizations.Quasicategories.nerveJoinIso_inl, SSet.const_comp]
          rfl
        change (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
          LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm c ×ₘ 𝟙 _) ≫
          LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso _ _).inv)).obj 0 =
          liftToRightConeObj c i.castSucc
        rw [hStep, SSet.yonedaEquiv_const, liftToRightConeObj_castSucc]
        rfl
    have hNat : SSet.yonedaEquiv (φ ≫ nerveMap (wideSpanCoconeToAug n)) =
        (SSet.yonedaEquiv φ) ⋙ wideSpanCoconeToAug n := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [hNat, hφ]
  constructor
  · intro c₁ c₂ hc
    have hCh : liftToRightCone c₁ ⋙ wideSpanCoconeToAug n =
        liftToRightCone c₂ ⋙ wideSpanCoconeToAug n := by
      rw [← hToChain c₁, ← hToChain c₂, hc]
    apply nerveMap_to_thin_eq
    intro i
    have hObj := congrArg (fun F : ComposableArrows AugCovCat.{u} (k + 1) ↦ F.obj i.castSucc) hCh
    rcases h1 : c₁.obj i with ⟨_ | j₁⟩ <;> rcases h2 : c₂.obj i with ⟨_ | j₂⟩
    · rfl
    · exfalso
      simp only [Functor.comp_obj, liftToRightCone, liftToRightConeObj_castSucc, h1, h2, wideSpanCoconeToAug] at hObj
      have h' : (WithInitial.star : AugmentedSimplexCategory) = WithInitial.of ⦋0⦌ :=
        congrArg AsSmall.down.obj hObj
      cases h'
    · exfalso
      simp only [Functor.comp_obj, liftToRightCone, liftToRightConeObj_castSucc, h1, h2, wideSpanCoconeToAug] at hObj
      have h' : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) = WithInitial.star :=
        congrArg AsSmall.down.obj hObj
      cases h'
    · have hEdge (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k)
          (j : ULift.{u} (Fin (n + 1))) (hcj : c.obj i = ⟨some j⟩) :
          HEq ((liftToRightCone c ⋙ wideSpanCoconeToAug n).map (homOfLE (Fin.le_last i.castSucc)))
            (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j.down))) := by
        change HEq ((wideSpanCoconeToAug n).map ((liftToRightCone c).map (homOfLE (Fin.le_last i.castSucc)))) _
        rw [liftToRightCone_map_edge c i, Functor.map_comp, Functor.map_comp,
          eqToHom_map, eqToHom_map]
        have h1 : HEq (eqToHom (congrArg (wideSpanCoconeToAug n).obj (liftToRightConeObj_castSucc c i)) ≫
            (wideSpanCoconeToAug n).map (Join.edge (C := WideSpan (ULift.{u} (Fin (n + 1))))
              (D := PointCat.{u}) (c.obj i) (ULift.up (0 : Fin 1))) ≫
            eqToHom (congrArg (wideSpanCoconeToAug n).obj (liftToRightConeObj_last c).symm))
            ((wideSpanCoconeToAug n).map (Join.edge (C := WideSpan (ULift.{u} (Fin (n + 1))))
              (D := PointCat.{u}) (c.obj i) (ULift.up (0 : Fin 1)))) := by
          simp only [eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]
        refine h1.trans ?_
        rw [hcj]
        rfl
      have hEqEdge : HEq ((liftToRightCone c₁ ⋙ wideSpanCoconeToAug n).map (homOfLE (Fin.le_last i.castSucc)))
          ((liftToRightCone c₂ ⋙ wideSpanCoconeToAug n).map (homOfLE (Fin.le_last i.castSucc))) := by
        rw [hCh]
      have hMap' : AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j₁.down)) =
          AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j₂.down)) :=
        eq_of_heq (((hEdge c₁ j₁ h1).symm.trans hEqEdge).trans (hEdge c₂ j₂ h2))
      have hj : j₁.down = j₂.down := wideSpan_const_injective hMap'
      exact congrArg (fun x : Fin (n + 1) ↦ (⟨some ⟨x⟩⟩ : WideSpan (ULift.{u} (Fin (n + 1))))) hj
  · intro z
    let α : ComposableArrows AugCovCat.{u} (k + 1) := toChain z
    have hαLast : α.obj (Fin.last (k + 1)) = AsSmall.up.obj (WithInitial.of ⦋n⦌) := by
      let u := (simplicialOvercategoryHomEquiv p Δ[k]
        (SSet.yonedaEquiv.symm ((pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z)))
      have h1 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last (k + 1))) ≫
          (simplicialJoinStdIso k 0).inv ≫ u.val = p := by
        rw [← hInrStd, Category.assoc, Iso.hom_inv_id_assoc]
        exact u.property
      change (SSet.yonedaEquiv ((simplicialJoinStdIso k 0).inv ≫ u.val)).obj (Fin.last (k + 1)) = _
      rw [nerve_yonedaEquiv_obj _ (Fin.last (k + 1)), h1]
      dsimp only [p]
      rw [Equiv.apply_symm_apply]
      rfl
    have hαDeg (i : Fin (k + 1)) :
        augmentedSimplexDegree ((AsSmall.down).obj (α.obj i.castSucc)) ≤ 0 := by
      let u := (simplicialOvercategoryHomEquiv p Δ[k]
        (SSet.yonedaEquiv.symm ((pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z)))
      have hInl : simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫ u.val =
          SSet.yonedaEquiv.symm ((pullback.snd (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z) ≫ iP := by
        have hProj := simplicialOvercategoryProjection_homEquiv p
          (SSet.yonedaEquiv.symm ((pullback.fst (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z))
        have hCond := NatTrans.congr_app
          (pullback.condition (f := simplicialOvercategoryProjection p) (g := iP)) (op ⦋k⦌)
        have hCondZ := ConcreteCategory.congr_hom hCond z
        dsimp only [u]
        rw [← hProj, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm hCondZ
      have hMem : (SSet.yonedaEquiv (simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫ u.val)) ∈
          (fullSubcategory (nerve AugCovCat.{u}) P).obj (op ⦋k⦌) := by
        rw [hInl, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact ((pullback.snd (simplicialOvercategoryProjection p) iP).app (op ⦋k⦌) z).property
      have hEqObj : α.obj i.castSucc =
          (SSet.yonedaEquiv (simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫ u.val)).obj i := by
        change (SSet.yonedaEquiv ((simplicialJoinStdIso k 0).inv ≫ u.val)).obj i.castSucc = _
        rw [nerve_yonedaEquiv_obj _ i.castSucc, nerve_yonedaEquiv_obj _ i]
        have hMapEq : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.castSucc) ≫
              (simplicialJoinStdIso k 0).inv ≫ u.val =
            SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
              simplicialJoinInl (Δ[k] : SSet.{u}) Δ[0] ≫ u.val := by
          rw [← hInlStd i, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
        rw [hMapEq]
      rw [hEqObj]
      exact hMem (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)
    let wObj (i : Fin (k + 1)) : WideSpan (ULift.{u} (Fin (n + 1))) :=
      match h : (AsSmall.down).obj (α.obj i.castSucc) with
      | WithInitial.star => ⟨none⟩
      | WithInitial.of m =>
        let hm : m = ⦋0⦌ := by
          cases m with | mk len =>
          have hdeg : (len : ℤ) ≤ 0 := by have hd := hαDeg i; rw [h] at hd; exact hd
          have hlen : len = 0 := by omega
          subst hlen; rfl
        let hEq0 : AsSmall.up.obj (WithInitial.of ⦋0⦌) = α.obj i.castSucc :=
          ULift.ext (h.trans (congrArg WithInitial.of hm)).symm
        let f0 : AsSmall.up.obj (WithInitial.of ⦋0⦌) ⟶ AsSmall.up.obj (WithInitial.of ⦋n⦌) :=
          eqToHom hEq0 ≫ α.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hαLast
        let g0 : ⦋0⦌ ⟶ ⦋n⦌ := (AsSmall.down).map f0
        ⟨some ⟨g0.toOrderHom 0⟩⟩
    have hwObj_eq (i : Fin (k + 1)) :
        (wideSpanToAug n).obj (wObj i) = α.obj i.castSucc := by
      dsimp only [wObj]
      split
      next h => exact ULift.ext h.symm
      next m h =>
        have hm : m = ⦋0⦌ := by
          cases m with | mk len =>
          have hdeg : (len : ℤ) ≤ 0 := by have hd := hαDeg i; rw [h] at hd; exact hd
          have hlen : len = 0 := by omega
          subst hlen; rfl
        exact ULift.ext (h.trans (congrArg WithInitial.of hm)).symm
    have hwMono : Monotone wObj := by
      intro i₁ i₂ hi
      change (wObj i₁).val = none ∨ (wObj i₁).val = (wObj i₂).val
      by_cases h1 : (wObj i₁).val = none
      · exact Or.inl h1
      · right
        have hObj1 : α.obj i₁.castSucc = AsSmall.up.obj (WithInitial.of ⦋0⦌) := by
          rw [← hwObj_eq i₁]
          rcases h' : wObj i₁ with ⟨_ | j₁⟩
          · exact absurd (congrArg WideSpan.val h') h1
          · rfl
        have hObj2 : α.obj i₂.castSucc = AsSmall.up.obj (WithInitial.of ⦋0⦌) := by
          rw [← hwObj_eq i₂]
          rcases h' : wObj i₂ with ⟨_ | j₂⟩
          · exfalso
            have hArr : AsSmall.up.obj (WithInitial.of ⦋0⦌) ⟶ AsSmall.up.obj (WithInitial.star) :=
              eqToHom hObj1.symm ≫ α.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr hi)) ≫
                eqToHom (by rw [← hwObj_eq i₂, h']; rfl)
            exact ((AsSmall.down).map hArr : PEmpty).elim
          · rfl
        have hMid : eqToHom hObj1.symm ≫ α.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr hi)) ≫
            eqToHom hObj2 = 𝟙 (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
          augCovCat_deg_le_zero_thin (by change (0 : ℤ) ≤ 0; omega) (by change (0 : ℤ) ≤ 0; omega) _ _
        have hComp : eqToHom hObj1.symm ≫ α.map (homOfLE (Fin.le_last i₁.castSucc)) ≫ eqToHom hαLast =
            eqToHom hObj2.symm ≫ α.map (homOfLE (Fin.le_last i₂.castSucc)) ≫ eqToHom hαLast := by
          calc
            eqToHom hObj1.symm ≫ α.map (homOfLE (Fin.le_last i₁.castSucc)) ≫ eqToHom hαLast =
                eqToHom hObj1.symm ≫ (α.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr hi)) ≫
                  α.map (homOfLE (Fin.le_last i₂.castSucc))) ≫ eqToHom hαLast := by
              rw [← α.map_comp]; rfl
            _ = (eqToHom hObj1.symm ≫ α.map (homOfLE (Fin.castSucc_le_castSucc_iff.mpr hi)) ≫
                  eqToHom hObj2) ≫ eqToHom hObj2.symm ≫ α.map (homOfLE (Fin.le_last i₂.castSucc)) ≫
                  eqToHom hαLast := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            _ = eqToHom hObj2.symm ≫ α.map (homOfLE (Fin.le_last i₂.castSucc)) ≫ eqToHom hαLast := by
              rw [hMid, Category.id_comp]
        have hVal (i : Fin (k + 1)) (hOi : α.obj i.castSucc = AsSmall.up.obj (WithInitial.of ⦋0⦌)) :
            (wObj i).val = some ⟨((AsSmall.down).map
              (eqToHom hOi.symm ≫ α.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hαLast :
                AsSmall.up.obj (WithInitial.of ⦋0⦌) ⟶ AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
              ⦋0⦌ ⟶ ⦋n⦌).toOrderHom 0⟩ := by
          dsimp only [wObj]
          split
          next h =>
            have h' : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) = WithInitial.star := by
              rw [← h, hOi]; rfl
            cases h'
          next m h =>
            have hm : m = ⦋0⦌ := by
              have h' : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) = WithInitial.of m := by
                rw [← h, hOi]; rfl
              exact (WithInitial.of.inj h').symm
            subst hm; rfl
        rw [hVal i₁ hObj1, hVal i₂ hObj2, hComp]
    let c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) k := hwMono.functor
    refine ⟨c, hToChain_inj ?_⟩
    rw [hToChain c]
    have hObjAll (t : Fin (k + 2)) :
        (liftToRightCone c ⋙ wideSpanCoconeToAug n).obj t = α.obj t := by
      induction t using Fin.lastCases with
      | last =>
        change (wideSpanCoconeToAug n).obj (liftToRightConeObj c (Fin.last (k + 1))) = _
        rw [liftToRightConeObj_last]
        exact hαLast.symm
      | cast i =>
        change (wideSpanCoconeToAug n).obj (liftToRightConeObj c i.castSucc) = _
        rw [liftToRightConeObj_castSucc]
        exact hwObj_eq i
    refine CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun t ↦ eqToIso (hObjAll t)) ?_) hObjAll
    intro a b hab
    change (liftToRightCone c ⋙ wideSpanCoconeToAug n).map hab ≫ (eqToIso (hObjAll b)).hom =
      (eqToIso (hObjAll a)).hom ≫ α.map hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        have hhab : hab = 𝟙 _ := Subsingleton.elim _ _
        subst hhab; simp
      | cast i =>
        have hhab : hab = homOfLE (Fin.le_last i.castSucc) := Subsingleton.elim _ _
        subst hhab
        have hStepMap : (liftToRightCone c ⋙ wideSpanCoconeToAug n).map (homOfLE (Fin.le_last i.castSucc)) =
            eqToHom (congrArg (wideSpanCoconeToAug n).obj (liftToRightConeObj_castSucc c i)) ≫
            (wideSpanCoconeToAug n).map (Join.edge (C := WideSpan (ULift.{u} (Fin (n + 1))))
              (D := PointCat.{u}) (wObj i) (ULift.up (0 : Fin 1))) ≫
            eqToHom (congrArg (wideSpanCoconeToAug n).obj (liftToRightConeObj_last c).symm) := by
          change (wideSpanCoconeToAug n).map ((liftToRightCone c).map (homOfLE (Fin.le_last i.castSucc))) = _
          rw [liftToRightCone_map_edge c i, Functor.map_comp, Functor.map_comp,
            eqToHom_map, eqToHom_map]
          rfl
        rw [hStepMap, Category.assoc, Category.assoc]
        change (eqToIso (congrArg (wideSpanCoconeToAug n).obj (liftToRightConeObj_castSucc c i))).hom ≫
          (wideSpanCoconeToAug n).map _ ≫ eqToHom _ ≫ eqToHom (hObjAll (Fin.last (k + 1))) =
          eqToHom (hObjAll i.castSucc) ≫ α.map (homOfLE (Fin.le_last i.castSucc))
        rw [eqToHom_trans, ← Iso.eq_inv_comp, eqToIso.inv, eqToHom_trans_assoc]
        have hCase (w : WideSpan (ULift.{u} (Fin (n + 1)))) (hw : wObj i = w) :
            (wideSpanCoconeToAug n).map (Join.edge (C := WideSpan (ULift.{u} (Fin (n + 1))))
                (D := PointCat.{u}) w (ULift.up (0 : Fin 1))) ≫
              eqToHom hαLast.symm = eqToHom (hw ▸ hwObj_eq i) ≫ α.map (homOfLE (Fin.le_last i.castSucc)) := by
          rcases w with ⟨_ | j⟩
          · have hSt : α.obj i.castSucc = AsSmall.up.obj (WithInitial.star) := by
              rw [← hwObj_eq i, hw]; rfl
            have hgoal : ∀ (a0 : AugCovCat.{u}) (ha0 : a0 = AsSmall.up.obj WithInitial.star)
                (f0 : a0 ⟶ AsSmall.up.obj (WithInitial.of ⦋n⦌)),
                AsSmall.up.map (WithInitial.starInitial.to (WithInitial.of ⦋n⦌)) =
                  eqToHom ha0.symm ≫ f0 := by
              rintro a0 rfl f0
              simp only [eqToHom_refl, Category.id_comp]
              exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
            change _ ≫ (eqToIso hαLast.symm).hom = _
            rw [← Iso.eq_comp_inv, eqToIso.inv, Category.assoc]
            exact hgoal (α.obj i.castSucc) hSt (α.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hαLast)
          · rcases j with ⟨j⟩
            have hO : α.obj i.castSucc = AsSmall.up.obj (WithInitial.of ⦋0⦌) := by
              rw [← hwObj_eq i, hw]; rfl
            have hj : j = ((AsSmall.down).map
                (eqToHom hO.symm ≫ α.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hαLast :
                  AsSmall.up.obj (WithInitial.of ⦋0⦌) ⟶ AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
                ⦋0⦌ ⟶ ⦋n⦌).toOrderHom 0 := by
              have hval : (wObj i).val = some ⟨j⟩ := congrArg WideSpan.val hw
              dsimp only [wObj] at hval
              split at hval
              · cases hval
              · next m hm =>
                have hm0 : m = ⦋0⦌ := by
                  have h' : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) = WithInitial.of m := by
                    rw [← hm, hO]; rfl
                  exact (WithInitial.of.inj h').symm
                subst hm0
                exact (congrArg ULift.down (Option.some.inj hval)).symm
            subst hj
            have hgoal : ∀ (a0 : AugCovCat.{u}) (ha0 : a0 = AsSmall.up.obj (WithInitial.of ⦋0⦌))
                (f0 : a0 ⟶ AsSmall.up.obj (WithInitial.of ⦋n⦌)),
                AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌
                  (((AsSmall.down).map (eqToHom ha0.symm ≫ f0 :
                    AsSmall.up.obj (WithInitial.of ⦋0⦌) ⟶ AsSmall.up.obj (WithInitial.of ⦋n⦌)) :
                    ⦋0⦌ ⟶ ⦋n⦌).toOrderHom 0))) =
                  eqToHom ha0.symm ≫ f0 := by
              rintro a0 rfl f0
              simp only [eqToHom_refl, Category.id_comp]
              apply augCovCat_hom_ext
              change WithInitial.incl.map _ = WithInitial.incl.map ((AsSmall.down).map f0 : ⦋0⦌ ⟶ ⦋n⦌)
              congr 1; apply SimplexCategory.Hom.ext; ext t; have ht := Fin.eq_zero t; subst ht; rfl
            change _ ≫ (eqToIso hαLast.symm).hom = _
            rw [← Iso.eq_comp_inv, eqToIso.inv, Category.assoc]
            exact hgoal (α.obj i.castSucc) hO (α.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hαLast)
        exact hCase (wObj i) rfl
    | cast i₂ =>
      induction a using Fin.lastCases with
      | last => exact absurd (leOfHom hab) (not_le_of_gt (Fin.castSucc_lt_last i₂))
      | cast i₁ =>
        apply augCovCat_deg_le_zero_thin
        · rw [hObjAll i₁.castSucc]; exact hαDeg i₁
        · exact hαDeg i₂

/-- Equivalence between `WideSpan (ULift (Fin 2))` and `FaceCospanᵒᵖ`. -/
private def faceCospanOpToWideSpanOne :
    SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ⥤ WideSpan (ULift.{u} (Fin 2)) where
  obj x :=
    match (AsSmall.down).obj x.unop with
    | WalkingCospan.left => wideSpanVertex ⟨0⟩
    | WalkingCospan.right => wideSpanVertex ⟨1⟩
    | WalkingCospan.one => wideSpanSource _
  map {x y} f := by
    obtain ⟨⟨x'⟩⟩ := x
    obtain ⟨⟨y'⟩⟩ := y
    obtain ⟨f'⟩ := f.unop
    change WalkingCospan.Hom y' x' at f'
    cases f' with
    | id _ => exact 𝟙 _
    | term p => cases p <;> exact homOfLE (Or.inl rfl)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def wideSpanOneToFaceCospanOp :
    WideSpan (ULift.{u} (Fin 2)) ⥤ SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ where
  obj x :=
    match x.val with
    | none => op ((AsSmall.up).obj WalkingCospan.one)
    | some ⟨0⟩ => op ((AsSmall.up).obj WalkingCospan.left)
    | some ⟨1⟩ => op ((AsSmall.up).obj WalkingCospan.right)
  map {x y} f := by
    rcases x with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rcases y with ⟨_ | ⟨⟨y, hy⟩⟩⟩
    · exact 𝟙 _
    · match y, hy with
      | 0, _ => exact (AsSmall.up.map WalkingCospan.Hom.inl).op
      | 1, _ => exact (AsSmall.up.map WalkingCospan.Hom.inr).op
    · exfalso; rcases f.down.down with h | h <;> cases h
    · have hxy : x = y := by
        rcases f.down.down with h | h
        · cases h
        · exact congrArg (fun t : ULift.{u} (Fin 2) ↦ t.down.val) (Option.some.inj h)
      subst hxy
      exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def faceCospanOpIsoWideSpanOne :
    Cat.of SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ≅
      Cat.of (WideSpan (ULift.{u} (Fin 2))) where
  hom := faceCospanOpToWideSpanOne.toCatHom
  inv := wideSpanOneToFaceCospanOp.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change faceCospanOpToWideSpanOne ⋙ wideSpanOneToFaceCospanOp = 𝟭 _
    have hObj (x : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ) :
        (faceCospanOpToWideSpanOne ⋙ wideSpanOneToFaceCospanOp).obj x = x := by
      obtain ⟨⟨x'⟩⟩ := x
      rcases x' with _ | (_ | _) <;> rfl
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun x ↦ eqToIso (hObj x)) (fun _ ↦ Subsingleton.elim _ _)) hObj
  inv_hom_id := by
    apply Cat.Hom.ext
    change wideSpanOneToFaceCospanOp ⋙ faceCospanOpToWideSpanOne = 𝟭 _
    have hObj (x : WideSpan (ULift.{u} (Fin 2))) :
        (wideSpanOneToFaceCospanOp ⋙ faceCospanOpToWideSpanOne).obj x = x := by
      rcases x with ⟨_ | ⟨⟨i, hi⟩⟩⟩
      · rfl
      · match i, hi with | 0, _ => rfl | 1, _ => rfl
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun x ↦ eqToIso (hObj x)) (fun _ ↦ Subsingleton.elim _ _)) hObj

/-- Functor from `(Join PointCat FaceCospan)ᵒᵖ` to `Join (WideSpan (ULift (Fin 2))) PointCat`. -/
private def faceSquareOpToWideSpanConeOne :
    (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})ᵒᵖ ⥤
      Join (WideSpan (ULift.{u} (Fin 2))) PointCat.{u} where
  obj x :=
    match x.unop with
    | Join.left p => Join.right p
    | Join.right c => Join.left (faceCospanOpToWideSpanOne.obj (op c))
  map {x y} f := by
    obtain ⟨x'⟩ := x
    obtain ⟨y'⟩ := y
    cases x' with
    | left px =>
      cases y' with
      | left py =>
        have h : px = py := ULift.ext (Subsingleton.elim _ _)
        subst h
        exact 𝟙 (Join.right px)
      | right _ => exact (f.unop : PEmpty).elim
    | right cx =>
      cases y' with
      | left py =>
        exact Join.edge (C := WideSpan (ULift.{u} (Fin 2))) (D := PointCat.{u})
          (faceCospanOpToWideSpanOne.obj (op cx)) py
      | right cy =>
        obtain ⟨g⟩ := f
        let g' : Join.right cy ⟶ Join.right cx := g
        exact (Join.inclLeft (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}).map
          (faceCospanOpToWideSpanOne.map ((Join.inclRightFullyFaithful (C := PointCat.{u})
            (D := SimplicialObjectRestriction.FaceCospan.{u})).preimage g').op)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Functor `Join PointCat FaceCospan ⥤ (AsSmall AugmentedSimplexCategory)ᵒᵖ` presenting the
degree-`≤ 1` square `[1] → [0], [0] → [-1]`. -/
private def faceCospanConeToAug :
    Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u} ⥤ AugCovCat.{u}ᵒᵖ :=
  (opOpEquivalence _).inverse ⋙ (faceSquareOpToWideSpanConeOne ⋙ wideSpanCoconeToAug 1).op

/-- **HTT Proposition 6.1.2.11.** The indexing map for the degree-`≤ 1` square
`V₁ → V₀, V₀ → V_{-1}` inside `N(Δ_+)ᵒᵖ`. -/
def augmentationPullbackSquareIndex :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶
      augmentedSimplicialObjectIndex.{u} :=
  (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
    nerveMap faceCospanConeToAug

/-- **HTT Proposition 6.1.2.11.** The degree-`≤ 1` square `V₁ → V₀, V₀ → V_{-1}` of an augmented
simplicial object `V`. -/
@[expose] def augmentationPullbackSquare {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶ C :=
  augmentationPullbackSquareIndex ≫ V

/-- The cospan functor `FaceCospan ⥤ (AsSmall AugmentedSimplexCategory)ᵒᵖ` representing
`[0] → [-1] ← [0]` in `N(Δ_+)ᵒᵖ`. -/
@[expose] def augmentationCospanFunctor :
    SimplicialObjectRestriction.FaceCospan.{u} ⥤ (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ :=
  AsSmall.down ⋙
    { obj := fun c ↦
        match c with
        | .none => op ((AsSmall.up).obj WithInitial.star)
        | .some _ => op ((AsSmall.up).obj (WithInitial.of ⦋0⦌))
      map := fun {c₁ c₂} f ↦
        match (f : WidePullbackShape.Hom c₁ c₂) with
        | .id _ => 𝟙 _
        | .term _ => (AsSmall.up.map (WithInitial.homTo ⦋0⦌)).op
      map_id := fun _ ↦ rfl
      map_comp := fun {c₁ c₂ c₃} f g ↦ by
        change WidePullbackShape.Hom c₁ c₂ at f
        change WidePullbackShape.Hom c₂ c₃ at g
        cases f with
        | id => cases g with
          | id => exact (Category.id_comp _).symm
          | term _ => simp
        | term _ => cases g with
          | id => simp }

set_option backward.isDefEq.respectTransparency false in
/-- `augmentationPullbackSquareIndex` sends the cone point `Δ[0]` to the vertex `[1]` of `N(Δ_+)ᵒᵖ`. -/
theorem augmentationPullbackSquareIndex_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
      augmentationPullbackSquareIndex.{u} = SSet.const (augmentedSimplexVertex 1) := by
  dsimp only [augmentationPullbackSquareIndex, leftConeNerveIso]
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
  change ((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv) ≫ nerveMap faceCospanConeToAug = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
    Category.assoc (stdSimplex.isoNerve.{u} 0).hom,
    ← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
    LeanFormalizations.Quasicategories.nerveJoinIso_inl, pointNerveIso_hom_eq, SSet.const_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `augmentationPullbackSquareIndex` restricts on the cospan base `N(FaceCospan)` to the cospan
`[0] → [-1] ← [0]` (`nerveMap augmentationCospanFunctor`). -/
theorem augmentationPullbackSquareIndex_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
      augmentationPullbackSquareIndex.{u} = nerveMap augmentationCospanFunctor.{u} := by
  dsimp only [augmentationPullbackSquareIndex, leftConeNerveIso]
  rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
  change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv) ≫ nerveMap faceCospanConeToAug = _
  rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
    LeanFormalizations.Quasicategories.nerveJoinIso_inr, nerveMap_comp]
  congr 1
  refine CategoryTheory.Functor.ext (fun c ↦ ?_) (fun {c₁ c₂} f ↦ ?_)
  · rcases c with ⟨_ | (_ | _)⟩ <;> rfl
  · rcases c₁ with ⟨c₁⟩; rcases c₂ with ⟨c₂⟩
    let f' : WidePullbackShape.Hom c₁ c₂ := f.down
    cases f' with
    | id =>
      have hf : f = 𝟙 _ := Subsingleton.elim _ _
      subst hf
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    | term p =>
      cases p <;>
      · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (WithInitial.starInitial.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem leftConeNerveIso_edge {C : Type u} [SmallCategory C] (c : C) :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌)) ≫
      (leftConeNerveIso C).hom =
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (Join.edge (C := PointCat.{u}) (D := C) (ULift.up (0 : Fin 1)) c)) := by
  let F : (Δ[1] : SSet.{u}) ⟶ nerve (Join PointCat.{u} C) :=
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌)) ≫
      (leftConeNerveIso C).hom
  have hInl : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ F =
      SSet.const (ComposableArrows.mk₀ (Join.left (ULift.up (0 : Fin 1)) : Join PointCat.{u} C)) := by
    have hδ1 : SimplexCategory.δ (1 : Fin 2) = AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ := by
      ext i; fin_cases i; rfl
    have h0 : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [hδ1, ← simplicialJoinStdIso_inl 0 0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [F]
    rw [← Category.assoc, h0]
    dsimp only [leftConeNerveIso]
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌))) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve C))) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality,
      Category.assoc, LeanFormalizations.Quasicategories.nerveJoinIso_inl, pointNerveIso_hom_eq,
      SSet.const_comp]
    rfl
  have hInr : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ F =
      SSet.const (ComposableArrows.mk₀ (Join.right c : Join PointCat.{u} C)) := by
    have hδ0 : SimplexCategory.δ (0 : Fin 2) = AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ := by
      ext i; fin_cases i; rfl
    have h1 : SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso.{u} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
      rw [hδ0, ← simplicialJoinStdIso_inr 0 0, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [F]
    rw [← Category.assoc, h1]
    dsimp only [leftConeNerveIso]
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (ComposableArrows.mk₀ c : (nerve C) _⦋0⦌))) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 (nerve C))) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.assoc (SSet.const _),
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality,
      Category.id_comp, Category.assoc (SSet.const _),
      LeanFormalizations.Quasicategories.nerveJoinIso_inr, SSet.const_comp]
    rfl
  change F = _
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hNat (i : Fin 2) :
      (nerve (Join PointCat.{u} C)).map (SimplexCategory.δ i).op (SSet.yonedaEquiv F) =
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ F) := by
    have h := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.δ i).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    change F.app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map (SimplexCategory.δ i).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) =
      (nerve (Join PointCat.{u} C)).map (SimplexCategory.δ i).op (SSet.yonedaEquiv F) at h
    rw [← h, SSet.yonedaEquiv_comp]
    rfl
  have hObj0 : (SSet.yonedaEquiv F).obj 0 = Join.left (ULift.up (0 : Fin 1)) := by
    have h := congrArg (fun a : ComposableArrows (Join PointCat.{u} C) 0 ↦ a.obj 0)
      ((hNat 1).trans (congrArg SSet.yonedaEquiv hInl))
    exact h
  have hObj1 : (SSet.yonedaEquiv F).obj 1 = Join.right c := by
    have h := congrArg (fun a : ComposableArrows (Join PointCat.{u} C) 0 ↦ a.obj 0)
      ((hNat 0).trans (congrArg SSet.yonedaEquiv hInr))
    exact h
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun {a b} f ↦ ?_)
  · fin_cases i
    · exact hObj0
    · exact hObj1
  · fin_cases a <;> fin_cases b
    · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
    · have hSub : Subsingleton ((SSet.yonedaEquiv F).obj 0 ⟶ (SSet.yonedaEquiv F).obj 1) := by
        rw [hObj0, hObj1]; infer_instance
      have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _
      subst hf
      exact @Subsingleton.elim _ hSub _ _
    · exact absurd (leOfHom f) (by decide)
    · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp

set_option backward.isDefEq.respectTransparency false in
/-- `augmentationPullbackSquareIndex` sends the left cone edge (`conePoint ⟶ left`) to the face
`d₁ : [1] → [0]` (opposite of `SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 : ⦋0⦌ ⟶ ⦋1⦌`) in `N(Δ_+)ᵒᵖ`. -/
theorem augmentationPullbackSquareIndex_edge_left :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          SSet.const (ComposableArrows.mk₀
            (AsSmall.up.obj WalkingCospan.left : SimplicialObjectRestriction.FaceCospan.{u}))) ≫
      augmentationPullbackSquareIndex.{u} =
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) := by
  dsimp only [augmentationPullbackSquareIndex]
  have hPre := congrArg (· ≫ nerveMap faceCospanConeToAug.{u})
    (leftConeNerveIso_edge (C := SimplicialObjectRestriction.FaceCospan.{u})
      (AsSmall.up.obj WalkingCospan.left))
  simp only [Category.assoc] at hPre
  refine hPre.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (nerveMap faceCospanConeToAug.{u}).app (op ⦋1⦌) _ =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌))
  rw [Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun {a b} f ↦ ?_)
  fin_cases a <;> fin_cases b
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
  · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf; rfl
  · exact absurd (leOfHom f) (by decide)
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp

set_option backward.isDefEq.respectTransparency false in
/-- `augmentationPullbackSquareIndex` sends the right cone edge (`conePoint ⟶ right`) to the face
`d₀ : [1] → [0]` (opposite of `SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 : ⦋0⦌ ⟶ ⦋1⦌`) in `N(Δ_+)ᵒᵖ`. -/
theorem augmentationPullbackSquareIndex_edge_right :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          SSet.const (ComposableArrows.mk₀
            (AsSmall.up.obj WalkingCospan.right : SimplicialObjectRestriction.FaceCospan.{u}))) ≫
      augmentationPullbackSquareIndex.{u} =
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) := by
  dsimp only [augmentationPullbackSquareIndex]
  have hPre := congrArg (· ≫ nerveMap faceCospanConeToAug.{u})
    (leftConeNerveIso_edge (C := SimplicialObjectRestriction.FaceCospan.{u})
      (AsSmall.up.obj WalkingCospan.right))
  simp only [Category.assoc] at hPre
  refine hPre.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (nerveMap faceCospanConeToAug.{u}).app (op ⦋1⦌) _ =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁
        (AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌))
  rw [Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun {a b} f ↦ ?_)
  fin_cases a <;> fin_cases b
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
  · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf; rfl
  · exact absurd (leOfHom f) (by decide)
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp

set_option backward.isDefEq.respectTransparency false in
/-- `augmentationPullbackSquareIndex` sends the diagonal cone edge (`conePoint ⟶ one`) to the
unique augmentation morphism `[1] → [-1]` (`(WithInitial.homTo ⦋1⦌).op`) in `N(Δ_+)ᵒᵖ`. -/
theorem augmentationPullbackSquareIndex_edge_one :
    (simplicialJoinStdIso.{u} 0 0).inv ≫
      simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ
          SSet.const (ComposableArrows.mk₀
            (AsSmall.up.obj WalkingCospan.one : SimplicialObjectRestriction.FaceCospan.{u}))) ≫
      augmentationPullbackSquareIndex.{u} =
    SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.homTo ⦋1⦌)).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌) := by
  dsimp only [augmentationPullbackSquareIndex]
  have hPre := congrArg (· ≫ nerveMap faceCospanConeToAug.{u})
    (leftConeNerveIso_edge (C := SimplicialObjectRestriction.FaceCospan.{u})
      (AsSmall.up.obj WalkingCospan.one))
  simp only [Category.assoc] at hPre
  refine hPre.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (nerveMap faceCospanConeToAug.{u}).app (op ⦋1⦌) _ =
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.homTo ⦋1⦌)).op :
        augmentedSimplicialObjectIndex.{u} _⦋1⦌))
  rw [Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl) (fun {a b} f ↦ ?_)
  fin_cases a <;> fin_cases b
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
  · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim _ _; subst hf
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unop_inj
    exact congrArg AsSmall.up.map (WithInitial.starInitial.hom_ext _ _)
  · exact absurd (leOfHom f) (by decide)
  · have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp

/-- `augmentationPullbackSquareIndex` factors through `truncatedAugmentedSimplexIndex 1`
(`N(Δ_+^{≤ 1})ᵒᵖ`), so `augmentationPullbackSquare V` depends only on `V | N(Δ_+^{≤ 1})ᵒᵖ`. -/
theorem range_augmentationPullbackSquareIndex_le :
    Subcomplex.range augmentationPullbackSquareIndex.{u} ≤ truncatedAugmentedSimplexIndex.{u} 1 := by
  rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
  intro α
  let c := (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom.app (op ⦋k⦌) x
  change augmentedSimplexDegree ((AsSmall.down).obj
    (faceCospanConeToAug.obj (c.obj (α.toOrderHom 0))).unop) ≤ 1
  rcases c.obj (α.toOrderHom 0) with p | ⟨c'⟩
  · change augmentedSimplexDegree (AsSmall.down.obj
      ((wideSpanCoconeToAug.{u} 1).obj (faceSquareOpToWideSpanConeOne.{u}.obj (op (Join.left p))))) ≤ 1
    change (1 : ℤ) ≤ 1; omega
  · rcases c' with _ | (_ | _)
    · change augmentedSimplexDegree (AsSmall.down.obj
        ((wideSpanCoconeToAug.{u} 1).obj (faceSquareOpToWideSpanConeOne.{u}.obj (op (Join.right ⟨WalkingCospan.one⟩))))) ≤ 1
      change (-1 : ℤ) ≤ 1; omega
    · change augmentedSimplexDegree (AsSmall.down.obj
        ((wideSpanCoconeToAug.{u} 1).obj (faceSquareOpToWideSpanConeOne.{u}.obj (op (Join.right ⟨WalkingCospan.left⟩))))) ≤ 1
      change (0 : ℤ) ≤ 1; omega
    · change augmentedSimplexDegree (AsSmall.down.obj
        ((wideSpanCoconeToAug.{u} 1).obj (faceSquareOpToWideSpanConeOne.{u}.obj (op (Join.right ⟨WalkingCospan.right⟩))))) ≤ 1
      change (0 : ℤ) ≤ 1; omega

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_augmentationPullbackSquare_iff
    {C : SSet.{u}} [C.Quasicategory] (V : AugmentedSimplicialObjectIn C) :
    IsLimitDiagram (augmentationPullbackSquare V) ↔ IsColimitDiagram (wideSpanCocone V 1) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite]
  let e : (nerve SimplicialObjectRestriction.FaceCospan.{u}).op ≅
      nerve (WideSpan (ULift.{u} (Fin 2))) :=
    (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).symm ≪≫
      nerveFunctor.mapIso faceCospanOpIsoWideSpanOne
  -- Compare the two maps `simplicialJoin (nerve FaceCospan).op Δ[0] ⟶ nerve (Join (WideSpan (Fin 2)) PointCat)`
  -- via `nerve_hom_ext_of_thin` (only checking `0`-simplices)!
  let ψL : simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ⟶
      nerve (Join (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}) :=
    (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
      SSet.opFunctor.map (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
      (nerveOpIso (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
      nerveMap faceSquareOpToWideSpanConeOne
  let ψRIso : simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≅
      nerve (Join (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}) :=
    simplicialJoinBifunctor.mapIso (e.prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫
      rightConeNerveIso (WideSpan (ULift.{u} (Fin 2)))
  let ψR : simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ⟶
      nerve (Join (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}) := ψRIso.hom
  have hψR_inl : simplicialJoinInl (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫ ψR =
      e.hom ≫ nerveMap (Join.inclLeft (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}) := by
    dsimp only [ψR, ψRIso, rightConeNerveIso]
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _)) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc e.hom,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      Category.assoc e.hom, LeanFormalizations.Quasicategories.nerveJoinIso_inl]
  have hψR_inr : simplicialJoinInr (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫ ψR =
      SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
    dsimp only [ψR, ψRIso, rightConeNerveIso]
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _)) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} (WideSpan (ULift.{u} (Fin 2))) PointCat.{u}).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointNerveIso_hom_eq, SSet.const_comp]
    rfl
  have hψ : ψL = ψR := by
    have hJoin : (simplicialJoinInl (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫ ψL =
        simplicialJoinInl _ _ ≫ ψR) ∧
        (simplicialJoinInr (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫ ψL =
        simplicialJoinInr _ _ ≫ ψR) := by
      constructor
      · have h1 : simplicialJoinInl (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫
            (simplicialLeftConeOpIso _).inv =
            SSet.opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u})) :=
          simplicialLeftConeOpIso_inv_diagram (nerve SimplicialObjectRestriction.FaceCospan.{u})
        have h2 : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
            (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom =
            nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) := by
          dsimp only [leftConeNerveIso]
          rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
            LeanFormalizations.Quasicategories.nerveJoinIso_inr]
        have h3 : simplicialJoinInl _ _ ≫ ψL =
            (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
              nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op ≫
              nerveMap faceSquareOpToWideSpanConeOne := by
          dsimp only [ψL]
          rw [← Category.assoc (simplicialJoinInl _ _), h1, ← Category.assoc,
            ← SSet.opFunctor.map_comp, h2, ← Category.assoc]
          have hNatInv : SSet.opFunctor.map (nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})) ≫
              (nerveOpIso (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})).inv =
              (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
              nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op := by
            rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
          rw [hNatInv, Category.assoc]
        rw [h3, hψR_inl]
        dsimp only [e]
        rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, nerveMap_comp]
        change (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫ _ =
          (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
            nerveMap faceCospanOpToWideSpanOne ≫ nerveMap (Join.inclLeft _ _)
        rw [nerveMap_comp]
        have hEqFunc : (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op ⋙
            faceSquareOpToWideSpanConeOne =
            faceCospanOpToWideSpanOne ⋙ Join.inclLeft (WideSpan (ULift.{u} (Fin 2))) PointCat.{u} :=
          CategoryTheory.Functor.ext_of_iso
            (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)) (fun _ ↦ rfl)
        rw [hEqFunc]
      · have h1 : simplicialJoinInr (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫
            (simplicialLeftConeOpIso _).inv =
            (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
              SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u})) := by
          rw [Iso.comp_inv_eq]
          dsimp only [simplicialLeftConeOpIso]
          rw [Iso.trans_hom, Category.assoc, ← Category.assoc (SSet.opFunctor.map _)]
          change _ = (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
            (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl _ _) ≫
              (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ _).hom) ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom)
          rw [LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
            LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]
          rfl
        have h2 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
            (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom =
            SSet.const (nerveVertex (Join.left (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
          dsimp only [leftConeNerveIso]
          rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
            LeanFormalizations.Quasicategories.nerveJoinIso_inl, pointNerveIso_hom_eq, SSet.const_comp]
          rfl
        have h3 : simplicialJoinInr _ _ ≫ ψL =
            SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
          dsimp only [ψL]
          rw [← Category.assoc (simplicialJoinInr _ _), h1, Category.assoc,
            ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp, h2]
          apply nerve_hom_ext_of_thin; apply ConcreteCategory.hom_ext; intro w
          let v0 : (nerve (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})) _⦋0⦌ :=
            nerveVertex (Join.left (ULift.up (0 : Fin 1)))
          have hconst : (SSet.opFunctor.map (SSet.const v0 : (Δ[0] : SSet.{u}) ⟶ _) :
              (Δ[0] : SSet.{u}).op ⟶ _) = SSet.const (SSet.opObjEquiv.symm v0) := by
            apply NatTrans.ext; funext ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro y
            rfl
          rw [hconst, SSet.const_comp, SSet.comp_const]
          apply nerveMap_to_thin_eq; intro i; have hi := Fin.eq_zero i; subst hi
          change faceSquareOpToWideSpanConeOne.obj
            (((nerveOpIso (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})).inv.app (op ⦋0⦌)
              (SSet.opObjEquiv.symm v0)).obj 0) = _
          rw [nerveOpIso_inv_app]
          rfl
        rw [h3, hψR_inr]
    -- Since `ψRIso` is an isomorphism, it suffices to show `ψRIso.inv ≫ ψL = 𝟙 _`.
    apply (cancel_epi ψRIso.inv).1
    dsimp only [ψR]
    rw [Iso.inv_hom_id]
    apply nerve_hom_ext_of_thin
    apply ConcreteCategory.hom_ext
    intro w
    have hw : w = nerveVertex (w.obj 0) :=
      nerveMap_to_thin_eq (fun i ↦ by have hi := Fin.eq_zero i; subst hi; rfl)
    rcases h0 : w.obj 0 with x | p
    · have hwL : w = (simplicialJoinInl (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫ ψR).app (op ⦋0⦌)
          (e.inv.app (op ⦋0⦌) (nerveVertex x)) := by
        rw [hψR_inl]
        change w = (nerveMap (Join.inclLeft _ _)).app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (nerveVertex x)))
        rw [Iso.inv_hom_id_app_apply, hw, h0]
        rfl
      have hInvW : ψRIso.inv.app (op ⦋0⦌) w =
          (simplicialJoinInl _ _).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (nerveVertex x)) := by
        rw [hwL]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ψRIso.hom_inv_id (op ⦋0⦌)) _
      change ψL.app (op ⦋0⦌) (ψRIso.inv.app (op ⦋0⦌) w) = w
      rw [hInvW]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hJoin.1 (op ⦋0⦌)) _).trans hwL.symm
    · have hp : p = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
      subst hp
      let u₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
      have hwR : w = (simplicialJoinInr (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫ ψR).app (op ⦋0⦌) u₀ := by
        rw [hψR_inr, hw, h0]; rfl
      have hInvW : ψRIso.inv.app (op ⦋0⦌) w = (simplicialJoinInr _ _).app (op ⦋0⦌) u₀ := by
        rw [hwR]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ψRIso.hom_inv_id (op ⦋0⦌)) _
      change ψL.app (op ⦋0⦌) (ψRIso.inv.app (op ⦋0⦌) w) = w
      rw [hInvW]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hJoin.2 (op ⦋0⦌)) u₀).trans hwR.symm
  have hOp : oppositeLimitConeDiagram (augmentationPullbackSquare V) =
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ wideSpanCocone V 1 := by
    have hComp : (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
        SSet.opFunctor.map (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
        SSet.opFunctor.map (nerveMap faceCospanConeToAug) =
        ψL ≫ nerveMap (wideSpanCoconeToAug 1) ≫ augOpIso.inv := by
      dsimp only [ψL]
      rw [Category.assoc, Category.assoc, Category.assoc]
      congr 1; congr 1
      have h1 : (nerveOpIso (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
          nerveMap faceSquareOpToWideSpanConeOne ≫ nerveMap (wideSpanCoconeToAug 1) ≫
          augOpIso.inv =
          SSet.opFunctor.map (nerveMap faceCospanConeToAug) := by
        rw [← Category.assoc (nerveMap faceSquareOpToWideSpanConeOne), nerveMap_comp,
          ← Category.assoc (nerveOpIso _).inv, Iso.comp_inv_eq]
        let J := Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}
        have hNatInv : SSet.opFunctor.map (nerveMap faceCospanConeToAug) ≫
            (nerveOpIso AugCovCat.{u}ᵒᵖ).inv =
            (nerveOpIso J).inv ≫ nerveMap faceCospanConeToAug.op := by
          rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
        dsimp only [augOpIso]
        rw [← Category.assoc, hNatInv, Category.assoc, nerveMap_comp]
        rfl
      exact h1.symm
    change (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
      SSet.opFunctor.map (((leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
        nerveMap faceCospanConeToAug) ≫ V) = _
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc,
      Category.assoc (simplicialLeftConeOpIso _).inv, hComp, hψ]
    dsimp only [ψR, ψRIso, wideSpanCocone, wideSpanCoconeIndex, augmentedOpDiag]
    simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
  rw [hOp]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (wideSpanCocone V 1)).symm

/-- Every vertex of `N(Δ_+)` is the empty ordinal or some `[n]`. -/
private theorem covVertex_cases (y : (nerve AugCovCat.{u}) _⦋0⦌) :
    y = nerveVertex (AsSmall.up.obj WithInitial.star) ∨ ∃ n : ℕ, y = covSimplexVertex.{u} n := by
  have hy : y = nerveVertex (y.obj 0) :=
    CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun i ↦ eqToIso (by have hi := Fin.eq_zero i; subst hi; rfl))
        (fun {i j} f ↦ by
          have hi := Fin.eq_zero i; have hj := Fin.eq_zero j; subst hi; subst hj
          have hf : f = 𝟙 0 := Subsingleton.elim _ _
          subst hf; rw [y.map_id, Category.id_comp]; simp [nerveVertex]))
      (fun i ↦ by have hi := Fin.eq_zero i; subst hi; rfl)
  rcases h : y.obj 0 with ⟨a⟩
  cases a with
  | star => left; rw [hy, h]; rfl
  | of m =>
    cases m with | mk n =>
    right; exact ⟨n, by rw [hy, h]; rfl⟩

/-- The objects of degree at most `0` in `(N(Δ_+)ᵒᵖ)ᵒᵖ`. -/
private abbrev truncatedOpProperty :=
  PointwiseKanExtension.oppositeObjectProperty (truncatedAugmentedSimplexProperty.{u} 0)

private theorem range_truncatedOp_le :
    Subcomplex.range ((fullSubcategory _ truncatedOpProperty.{u}).ι ≫ augOpIso.hom) ≤
      fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0) := by
  rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
  intro α
  have hx := x.property α
  have hnat : (nerve AugCovCat.{u}).map α.op (augOpIso.hom.app (op ⦋k⦌) x.val) =
      augOpIso.hom.app (op ⦋0⦌) (augmentedSimplicialObjectIndex.{u}.op.map α.op x.val) :=
    (ConcreteCategory.congr_hom (augOpIso.hom.naturality α.op) x.val).symm
  change covTruncatedProperty.{u} 0
    (SSet.HomotopyCategory.mk ((nerve AugCovCat.{u}).map α.op (augOpIso.hom.app (op ⦋k⦌) x.val)))
  rw [hnat]
  exact (augOpIso_hom_mem_fullSubcategory_iff 0 _).1 hx

private theorem range_truncatedCov_le :
    Subcomplex.range ((fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0)).ι ≫
      augOpIso.inv) ≤ fullSubcategory _ truncatedOpProperty.{u} := by
  rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
  intro α
  have hx := x.property α
  have hnat : augmentedSimplicialObjectIndex.{u}.op.map α.op (augOpIso.inv.app (op ⦋k⦌) x.val) =
      augOpIso.inv.app (op ⦋0⦌) ((nerve AugCovCat.{u}).map α.op x.val) :=
    (ConcreteCategory.congr_hom (augOpIso.inv.naturality α.op) x.val).symm
  have hInvHom : augOpIso.hom.app (op ⦋0⦌) (augOpIso.inv.app (op ⦋0⦌)
      ((nerve AugCovCat.{u}).map α.op x.val)) = (nerve AugCovCat.{u}).map α.op x.val :=
    ConcreteCategory.congr_hom (NatTrans.congr_app augOpIso.inv_hom_id (op ⦋0⦌)) _
  change truncatedOpProperty.{u} (SSet.HomotopyCategory.mk
    (augmentedSimplicialObjectIndex.{u}.op.map α.op (augOpIso.inv.app (op ⦋k⦌) x.val)))
  rw [hnat]
  exact (augOpIso_hom_mem_fullSubcategory_iff 0 _).2 (by rw [hInvHom]; exact hx)

/-- `augOpIso` restricts to an isomorphism of the degree-`≤ 0` full subcategories. -/
private def truncatedOpIso :
    (fullSubcategory _ truncatedOpProperty.{u} : SSet.{u}) ≅
      (fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0) : SSet.{u}) where
  hom := Subcomplex.lift _ range_truncatedOp_le
  inv := Subcomplex.lift _ range_truncatedCov_le
  hom_inv_id := (cancel_mono (fullSubcategory _ truncatedOpProperty.{u}).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := (cancel_mono (fullSubcategory (nerve AugCovCat.{u}) _).ι).1 (by
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp])

private theorem truncatedOpIso_hom_ι :
    truncatedOpIso.{u}.hom ≫
        (fullSubcategory (nerve AugCovCat.{u}) (covTruncatedProperty.{u} 0)).ι =
      (fullSubcategory _ truncatedOpProperty.{u}).ι ≫ augOpIso.hom :=
  Subcomplex.lift_ι _ range_truncatedOp_le

set_option backward.isDefEq.respectTransparency false in
private theorem isCechNerve_iff_forall_wideSpanCocone {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve V ↔ ∀ n : ℕ, 1 ≤ n → IsColimitDiagram (wideSpanCocone V n) := by
  let : (augmentedSimplicialObjectIndex.{u}).Quasicategory := by
    dsimp only [augmentedSimplicialObjectIndex]; infer_instance
  let : (augmentedSimplicialObjectIndex.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
        SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        have h1 := SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
        exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
  let : (SSet.opFunctor.obj (⊤_ SSet.{u})).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) hTerm).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (SSet.opFunctor.map (terminal.from C)) :=
    (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
        (SSet.mem_innerFibrations (terminal.from C)))
  have hStep1 : IsCechNerve V ↔
      ∀ y : (nerve AugCovCat.{u}) _⦋0⦌,
        IsColimitDiagram (PointwiseKanExtension.inducedCommaCone
          (covTruncatedProperty.{u} 0) (augmentedOpDiag V) y) := by
    rw [isCechNerve_iff_isPointwiseRightKan,
      isPointwiseRightKan_iff_isPointwiseRelativeRightKanExtension,
      PointwiseKanExtension.isPointwiseRelativeRightKanExtension_iff_opposite]
    -- Transport along the strict isomorphism `augOpIso : augmentedSimplicialObjectIndex.op ≅ nerve AugCovCat`.
    let P₁ := PointwiseKanExtension.oppositeObjectProperty (truncatedAugmentedSimplexProperty.{u} 0)
    let P₂ := covTruncatedProperty.{u} 0
    let g₀ := truncatedOpIso.{u}.hom
    have hw : (fullSubcategory _ P₁).ι ≫ augOpIso.hom =
        g₀ ≫ (fullSubcategory (nerve AugCovCat.{u}) P₂).ι :=
      truncatedOpIso_hom_ι.symm
    have hwF : SSet.opFunctor.map V ≫ 𝟙 C.op = augOpIso.hom ≫ augmentedOpDiag V := by
      dsimp only [augmentedOpDiag]
      rw [Category.comp_id, Iso.hom_inv_id_assoc]
    have hEqDiag : PointwiseKanExtension.oppositeFullSubcategoryDiagram
        (truncatedAugmentedSimplexProperty.{u} 0)
        ((fullSubcategory augmentedSimplicialObjectIndex.{u} (truncatedAugmentedSimplexProperty.{u} 0)).ι ≫ V) =
        (fullSubcategory _ P₁).ι ≫ SSet.opFunctor.map V := by
      let : SSet.InnerFibration (𝟙 C) := (SSet.innerFibration_iff _).2 (SSet.innerFibrations.id_mem C)
      have hId : PointwiseKanExtension.IsPointwiseRelativeRightKanExtension
          (truncatedAugmentedSimplexProperty.{u} 0)
          ((fullSubcategory augmentedSimplicialObjectIndex.{u} (truncatedAugmentedSimplexProperty.{u} 0)).ι ≫ V)
          (𝟙 C) V V :=
        ⟨rfl, Category.comp_id V, fun x ↦ by
          change PointwiseKanExtension.IsRelativeColimitDiagram (SSet.opFunctor.map (𝟙 C)) _
          rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
            ← isRelativeColimitDiagram_iff_shared, SSet.opFunctor.map_id]
          exact isRelativeColimitDiagram_of_trivialKanFibrations (trivialKanFibrations.id_mem C.op) _⟩
      exact ((PointwiseKanExtension.isPointwiseRelativeRightKanExtension_iff_opposite _ _ _ _ _).1 hId).prefix_eq.symm
    have hEqBase1 : SSet.opFunctor.map (terminal.from augmentedSimplicialObjectIndex.{u}) =
        SSet.opFunctor.map V ≫ SSet.opFunctor.map (terminal.from C) := by
      rw [← SSet.opFunctor.map_comp]; congr 1; exact terminal.hom_ext _ _
    rw [hEqDiag, hEqBase1]
    have hTrans := PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_categoricalEquivalences
      (P := P₁) (P' := P₂) (F := SSet.opFunctor.map V) (F' := augmentedOpDiag V)
      (p := SSet.opFunctor.map (terminal.from C)) (p' := SSet.opFunctor.map (terminal.from C))
      hw hwF (by rw [Category.id_comp, Category.comp_id])
      (SSet.categoricalEquivalences.of_isIso g₀)
      (SSet.categoricalEquivalences.of_isIso augOpIso.hom)
      (SSet.categoricalEquivalences.id_mem _)
      (SSet.categoricalEquivalences.id_mem _)
    rw [hTrans]
    have hRelColim (y : (nerve AugCovCat.{u}) _⦋0⦌) :
        PointwiseKanExtension.IsRelativeColimitDiagram (SSet.opFunctor.map (terminal.from C))
          (PointwiseKanExtension.inducedCommaCone P₂ (augmentedOpDiag V) y) ↔
        IsColimitDiagram (PointwiseKanExtension.inducedCommaCone P₂ (augmentedOpDiag V) y) := by
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm]
    constructor
    · intro h y; exact (hRelColim y).1 (h.pointwise y)
    · intro h; exact ⟨rfl, rfl, fun y ↦ (hRelColim y).2 (h y)⟩
  rw [hStep1]
  have hCovCases := covVertex_cases.{u}
  have hAt (n : ℕ) :
      IsColimitDiagram (wideSpanCocone V n) ↔
        IsColimitDiagram (PointwiseKanExtension.inducedCommaCone
          (covTruncatedProperty.{u} 0) (augmentedOpDiag V) (covSimplexVertex n)) := by
    let : IsIso (wideSpanToCommaLink.{u} n) := isIso_wideSpanToCommaLink n
    let e := asIso (wideSpanToCommaLink.{u} n)
    have hEq : wideSpanCocone V n =
        simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          PointwiseKanExtension.inducedCommaCone
            (covTruncatedProperty.{u} 0) (augmentedOpDiag V) (covSimplexVertex n) := by
      dsimp only [wideSpanCocone, PointwiseKanExtension.inducedCommaCone, e]
      rw [← Category.assoc, asIso_hom, wideSpanToCommaLink_evaluation]
    rw [hEq]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).symm
  constructor
  · intro hV n _
    exact (hAt n).2 (hV (covSimplexVertex n))
  · intro hAll y
    rcases hCovCases y with rfl | ⟨n, rfl⟩
    · have hInc : covTruncatedProperty.{u} 0
          (PointwiseKanExtension.vertexAt (nerveVertex (AsSmall.up.obj WithInitial.star)) 0) := by
        change (-1 : ℤ) ≤ 0; omega
      have hRel := PointwiseKanExtension.isRelativeColimitDiagram_inducedCommaCone_of_included
        (P := covTruncatedProperty.{u} 0) (p := SSet.opFunctor.map (terminal.from C))
        (augmentedOpDiag V) (nerveVertex (AsSmall.up.obj WithInitial.star)) hInc
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm] at hRel
      exact hRel
    · by_cases hn : n = 0
      · subst hn
        have hInc : covTruncatedProperty.{u} 0
            (PointwiseKanExtension.vertexAt (covSimplexVertex.{u} 0) 0) := by
          change (0 : ℤ) ≤ 0; omega
        have hRel := PointwiseKanExtension.isRelativeColimitDiagram_inducedCommaCone_of_included
          (P := covTruncatedProperty.{u} 0) (p := SSet.opFunctor.map (terminal.from C))
          (augmentedOpDiag V) (covSimplexVertex.{u} 0) hInc
        rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
          ← isRelativeColimitDiagram_iff_shared,
          isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm] at hRel
        exact hRel
      · exact (hAt n).1 (hAll n (by omega))

/-! ### Section 4: Proof of Proposition 6.1.2.11 via span decomposition -/

set_option backward.isDefEq.respectTransparency false in
/-- The degree-`0` wide-span cocone is always a colimit diagram (since `[0] ∈ Δ_+^{≤ 0}`). -/
private theorem isColimitDiagram_wideSpanCocone_zero {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) :
    IsColimitDiagram (wideSpanCocone V 0) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : SSet.InnerFibration (terminal.from C) :=
    (quasicategory_iff_innerFibration C).1 inferInstance
  have hTerm : IsTerminal (SSet.opFunctor.obj (⊤_ SSet.{u})) :=
    IsTerminal.ofUniqueHom
      (fun X ↦ (SSet.opEquivalence.counitIso.inv.app X) ≫
        SSet.opFunctor.map (terminal.from (SSet.opEquivalence.inverse.obj X)))
      (fun X m ↦ by
        apply SSet.opEquivalence.inverse.map_injective
        have h1 := SSet.opEquivalence.unitIso.symm.app (⊤_ SSet.{u})
        exact (terminalIsTerminal.ofIso h1.symm).hom_ext _ _)
  let : (SSet.opFunctor.obj (⊤_ SSet.{u})).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) hTerm).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (SSet.opFunctor.map (terminal.from C)) :=
    (SSet.innerFibration_iff _).2
      ((LeanFormalizations.Quasicategories.innerFibrations_iff_op_innerFibrations _).1
        (SSet.mem_innerFibrations (terminal.from C)))
  let : IsIso (wideSpanToCommaLink.{u} 0) := isIso_wideSpanToCommaLink 0
  let e := asIso (wideSpanToCommaLink.{u} 0)
  have hEq : wideSpanCocone V 0 =
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        PointwiseKanExtension.inducedCommaCone
          (covTruncatedProperty.{u} 0) (augmentedOpDiag V) (covSimplexVertex 0) := by
    dsimp only [wideSpanCocone, PointwiseKanExtension.inducedCommaCone, e]
    rw [← Category.assoc, asIso_hom, wideSpanToCommaLink_evaluation]
  rw [hEq, ← isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom)]
  have hInc : covTruncatedProperty.{u} 0
      (PointwiseKanExtension.vertexAt (covSimplexVertex.{u} 0) 0) := by
    change (0 : ℤ) ≤ 0; omega
  have hRel := PointwiseKanExtension.isRelativeColimitDiagram_inducedCommaCone_of_included
    (P := covTruncatedProperty.{u} 0) (p := SSet.opFunctor.map (terminal.from C))
    (augmentedOpDiag V) (covSimplexVertex.{u} 0) hInc
  rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
    ← isRelativeColimitDiagram_iff_shared,
    isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal hTerm] at hRel
  exact hRel

/-- Construct a simplicial map `X ⟶ nerve J` into the nerve of a thin preorder `J` from a map
on `0`-simplices that is monotone along every `1`-simplex. -/
private def ssetToThinNerve {X : SSet.{u}} {J : Type u} [Preorder J]
    (v : X _⦋0⦌ → J)
    (hEdge : ∀ e : X _⦋1⦌,
      v (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≤
      v (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)) :
    X ⟶ nerve J where
  app Δ := TypeCat.ofHom fun x ↦
    (show Monotone (fun i : Fin (Δ.unop.len + 1) ↦
        v (X.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op x)) from by
      intro i j hij
      let σ : ⦋1⦌ ⟶ Δ.unop := SimplexCategory.mkHom
        ⟨fun t ↦ if t = 0 then i else j, fun t₁ t₂ ht ↦ by
          fin_cases t₁ <;> fin_cases t₂
          · exact le_rfl
          · exact hij
          · exact absurd ht (by decide)
          · exact le_rfl⟩
      have h0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ σ = SimplexCategory.const ⦋0⦌ Δ.unop i := by
        apply SimplexCategory.Hom.ext; ext t; have ht := Fin.eq_zero t; subst ht; rfl
      have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ σ = SimplexCategory.const ⦋0⦌ Δ.unop j := by
        apply SimplexCategory.Hom.ext; ext t; have ht := Fin.eq_zero t; subst ht; rfl
      have he := hEdge (X.map σ.op x)
      have h0' : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (X.map σ.op x) =
          X.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op x := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, h0]
      have h1' : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op (X.map σ.op x) =
          X.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op x := by
        rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, h1]
      rwa [h0', h1'] at he).functor
  naturality Δ₁ Δ₂ f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    apply nerveMap_to_thin_eq
    intro i
    change v (X.map (SimplexCategory.const ⦋0⦌ Δ₂.unop i).op (X.map f x)) =
      v (X.map (SimplexCategory.const ⦋0⦌ Δ₁.unop (f.unop.toOrderHom i)).op x)
    have hcomp : SimplexCategory.const ⦋0⦌ Δ₂.unop i ≫ f.unop =
        SimplexCategory.const ⦋0⦌ Δ₁.unop (f.unop.toOrderHom i) := by
      apply SimplexCategory.Hom.ext; ext t; have ht := Fin.eq_zero t; subst ht; rfl
    have hcompOp : f ≫ (SimplexCategory.const ⦋0⦌ Δ₂.unop i).op =
        (SimplexCategory.const ⦋0⦌ Δ₁.unop (f.unop.toOrderHom i)).op := by
      rw [← f.op_unop, ← op_comp, hcomp]; rfl
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, hcompOp]

private theorem ssetToThinNerve_app_zero {X : SSet.{u}} {J : Type u} [Preorder J]
    (v : X _⦋0⦌ → J)
    (hEdge : ∀ e : X _⦋1⦌,
      v (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) ≤
      v (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e))
    (x : X _⦋0⦌) :
    (ssetToThinNerve v hEdge).app (op ⦋0⦌) x = nerveVertex (v x) := by
  apply nerveMap_to_thin_eq
  intro i; have hi := Fin.eq_zero i; subst hi
  change v (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = v x
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext; ext t; have ht := Fin.eq_zero t; subst ht; rfl
  rw [hid, op_id, X.map_id]
  rfl

/-- Inclusion `WideSpan (ULift D₁) ⥤ WideSpan (ULift D₂)` induced by a map `α → β`. -/
private def wideSpanMap {α β : Type u} (f : α → β) : WideSpan α ⥤ WideSpan β where
  obj w := ⟨w.val.map f⟩
  map {x y} h := homOfLE (by
    rcases x with ⟨_ | a⟩ <;> rcases y with ⟨_ | b⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exfalso; rcases h.down.down with h' | h' <;> cases h'
    · right
      rcases h.down.down with h' | h'
      · cases h'
      · exact congrArg (Option.map f) h')
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem mono_nerveMap_wideSpanMap {α β : Type u} {f : α → β} (hf : Function.Injective f) :
    Mono (nerveMap (wideSpanMap f)) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun Δ ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  intro c₁ c₂ hc
  apply nerveMap_to_thin_eq
  intro i
  have hObj : (c₁.obj i).val.map f = (c₂.obj i).val.map f :=
    congrArg (fun c : ComposableArrows (WideSpan β) Δ.unop.len ↦ (c.obj i).val) hc
  rcases h1 : c₁.obj i with ⟨_ | a₁⟩ <;> rcases h2 : c₂.obj i with ⟨_ | a₂⟩
  · rfl
  · rw [h1, h2] at hObj; cases hObj
  · rw [h1, h2] at hObj; cases hObj
  · rw [h1, h2] at hObj
    exact congrArg (fun a ↦ (⟨some a⟩ : WideSpan α)) (hf (Option.some.inj hObj))

private def wideSpanSubIncl {n : ℕ} (D : Finset (Fin (n + 1))) :
    WideSpan (ULift.{u} D) ⥤ WideSpan (ULift.{u} (Fin (n + 1))) :=
  wideSpanMap (fun d ↦ ⟨d.down.val⟩)

private def wideSpanInclOfSubset {n : ℕ} {D₁ D₂ : Finset (Fin (n + 1))} (h : D₁ ⊆ D₂) :
    WideSpan (ULift.{u} D₁) ⥤ WideSpan (ULift.{u} D₂) :=
  wideSpanMap (fun d ↦ ⟨⟨d.down.val, h d.down.property⟩⟩)

/-- Every chain in `WideSpan α` uses at most one `some a` value, namely the value of its last
vertex (if any). -/
private theorem wideSpan_chain_val {α : Type u} {m : ℕ} (c : ComposableArrows (WideSpan α) m)
    (i : Fin (m + 1)) :
    (c.obj i).val = none ∨ (c.obj i).val = (c.obj (Fin.last m)).val :=
  (c.map (homOfLE (Fin.le_last i))).down.down

set_option backward.isDefEq.respectTransparency false in
/-- Strict pushout `N(WideSpan [n]) = N(WideSpan S) ⨿_{N(WideSpan {s})} N(WideSpan T)` whenever
`S ∪ T = Finset.univ` and `S ∩ T = {s}`. -/
private theorem isPushout_wideSpanNerve {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hUnion : S ∪ T = Finset.univ) (hInter : S ∩ T = {s}) :
    let hS : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
    let hT : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
    IsPushout
      (nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT)))
      (nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS)))
      (nerveMap (wideSpanSubIncl.{u} T))
      (nerveMap (wideSpanSubIncl.{u} S)) := by
  intro hS hT
  have hw : nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT)) ≫
      nerveMap (wideSpanSubIncl.{u} T) =
      nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS)) ≫
      nerveMap (wideSpanSubIncl.{u} S) := by
    rw [nerveMap_comp, nerveMap_comp]
    congr 1
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun w ↦ eqToIso (by rcases w with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rfl))
        (fun _ ↦ Subsingleton.elim _ _))
      (fun w ↦ by rcases w with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rfl)
  refine ⟨⟨hw⟩, ⟨evaluationJointlyReflectsColimits _ fun Δ ↦ ?_⟩⟩
  let m := Δ.unop.len
  let liftChain (D : Finset (Fin (n + 1)))
      (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) m)
      (hD : ∀ i : Fin (m + 1), ∀ j : Fin (n + 1), (c.obj i).val = some ⟨j⟩ → j ∈ D) :
      ComposableArrows (WideSpan (ULift.{u} D)) m :=
    (show Monotone (fun i : Fin (m + 1) ↦
        match h : (c.obj i).val with
        | none => (⟨none⟩ : WideSpan (ULift.{u} D))
        | some ⟨j⟩ => ⟨some ⟨⟨j, hD i j h⟩⟩⟩) from by
      intro i₁ i₂ hi
      have hle : (c.obj i₁).val = none ∨ (c.obj i₁).val = (c.obj i₂).val :=
        (c.map (homOfLE hi)).down.down
      change _ = none ∨ _ = _
      dsimp only
      split
      · exact Or.inl rfl
      · next j₁ h₁ =>
        rw [h₁] at hle
        rcases hle with h' | h'
        · cases h'
        · right
          split
          · next h₂ => rw [h₂] at h'; cases h'
          · next j₂ h₂ =>
            rw [h₂] at h'
            have hj : j₁ = j₂ := congrArg ULift.down (Option.some.inj h')
            subst hj; rfl).functor
  have hLiftComp (D : Finset (Fin (n + 1)))
      (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) m)
      (hD : ∀ i j, (c.obj i).val = some ⟨j⟩ → j ∈ D) :
      (nerveMap (wideSpanSubIncl.{u} D)).app Δ (liftChain D c hD) = c := by
    apply nerveMap_to_thin_eq
    intro i
    change WideSpan.mk ((match h : (c.obj i).val with
      | none => (⟨none⟩ : WideSpan (ULift.{u} D))
      | some ⟨j⟩ => ⟨some ⟨⟨j, hD i j h⟩⟩⟩).val.map (fun d : ULift.{u} D ↦ ⟨d.down.val⟩)) =
      WideSpan.mk (c.obj i).val
    congr 1
    split
    · next h => exact h.symm
    · next j h => exact h.symm
  have hSubIn (D : Finset (Fin (n + 1)))
      (c : ComposableArrows (WideSpan (ULift.{u} D)) m) (i : Fin (m + 1)) (j : Fin (n + 1))
      (h : (((nerveMap (wideSpanSubIncl.{u} D)).app Δ c).obj i).val = some ⟨j⟩) : j ∈ D := by
    change (c.obj i).val.map (fun d : ULift.{u} D ↦ (⟨d.down.val⟩ : ULift.{u} (Fin (n + 1)))) = some ⟨j⟩ at h
    rcases hc : c.obj i with ⟨_ | ⟨⟨x, hx⟩⟩⟩
    · rw [hc] at h; cases h
    · rw [hc] at h
      have hxj : x = j := congrArg ULift.down (Option.some.inj h)
      subst hxj; exact hx
  have hInSOrT (c : ComposableArrows (WideSpan (ULift.{u} (Fin (n + 1)))) m) :
      (∀ i j, (c.obj i).val = some ⟨j⟩ → j ∈ S) ∨ (∀ i j, (c.obj i).val = some ⟨j⟩ → j ∈ T) := by
    rcases hlast : (c.obj (Fin.last m)).val with _ | ⟨⟨x⟩⟩
    · left
      intro i j hj
      rcases wideSpan_chain_val c i with h0 | h1
      · rw [h0] at hj; cases hj
      · rw [hlast] at h1; rw [h1] at hj; cases hj
    · have hx : x ∈ S ∪ T := by rw [hUnion]; exact Finset.mem_univ x
      rcases Finset.mem_union.1 hx with hxS | hxT
      · left
        intro i j hj
        rcases wideSpan_chain_val c i with h0 | h1
        · rw [h0] at hj; cases hj
        · rw [hlast] at h1; rw [h1] at hj
          have hjeq : x = j := congrArg ULift.down (Option.some.inj hj)
          subst hjeq; exact hxS
      · right
        intro i j hj
        rcases wideSpan_chain_val c i with h0 | h1
        · rw [h0] at hj; cases hj
        · rw [hlast] at h1; rw [h1] at hj
          have hjeq : x = j := congrArg ULift.down (Option.some.inj hj)
          subst hjeq; exact hxT
  classical
  refine (PushoutCocone.isColimitMapCoconeEquiv _ _).2 <|
    PushoutCocone.IsColimit.mk _
    (fun coc ↦ TypeCat.ofHom fun c ↦
      if hCS : ∀ i j, (c.obj i).val = some ⟨j⟩ → j ∈ S then
        coc.inr (liftChain S c hCS)
      else
        coc.inl (liftChain T c (by
          rcases hInSOrT c with h1 | h2
          · exact absurd h1 hCS
          · exact h2)))
    (fun coc ↦ ConcreteCategory.hom_ext _ _ fun cT ↦ by
      change (if hCS : ∀ i j, (((nerveMap (wideSpanSubIncl.{u} T)).app Δ cT).obj i).val = some ⟨j⟩ → j ∈ S
        then coc.inr _ else coc.inl _) = coc.inl cT
      split_ifs with hCS
      · have hBoth : ∀ i j, (((nerveMap (wideSpanSubIncl.{u} T)).app Δ cT).obj i).val = some ⟨j⟩ →
            j ∈ ({s} : Finset (Fin (n + 1))) := by
          intro i j hj
          rw [← hInter, Finset.mem_inter]
          exact ⟨hCS i j hj, hSubIn T cT i j hj⟩
        let c0 : (nerve (WideSpan (ULift.{u} ({s} : Finset (Fin (n + 1)))))).obj Δ :=
          liftChain {s} ((nerveMap (wideSpanSubIncl.{u} T)).app Δ cT) hBoth
        have hfacT : nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT)) ≫
            nerveMap (wideSpanSubIncl.{u} T) = nerveMap (wideSpanSubIncl.{u} {s}) := by
          rw [nerveMap_comp]; congr 1
          exact CategoryTheory.Functor.ext_of_iso
            (NatIso.ofComponents (fun w ↦ eqToIso (by rcases w with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rfl))
              (fun _ ↦ Subsingleton.elim _ _))
            (fun w ↦ by rcases w with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rfl)
        have hfacS : nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS)) ≫
            nerveMap (wideSpanSubIncl.{u} S) = nerveMap (wideSpanSubIncl.{u} {s}) :=
          hw.symm.trans hfacT
        have hc0S : (nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS))).app Δ c0 =
            liftChain S ((nerveMap (wideSpanSubIncl.{u} T)).app Δ cT) hCS := by
          apply (CategoryTheory.mono_iff_injective ((nerveMap (wideSpanSubIncl.{u} S)).app Δ)).1
            ((NatTrans.mono_iff_mono_app _).1 (mono_nerveMap_wideSpanMap
              (fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h)))) Δ)
          have hL : (nerveMap (wideSpanSubIncl.{u} S)).app Δ
              ((nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS))).app Δ c0) =
              (nerveMap (wideSpanSubIncl.{u} {s})).app Δ c0 := by
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hfacS]
          rw [hL, hLiftComp S, hLiftComp {s}]
        have hc0T : (nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT))).app Δ c0 =
            cT := by
          apply (CategoryTheory.mono_iff_injective ((nerveMap (wideSpanSubIncl.{u} T)).app Δ)).1
            ((NatTrans.mono_iff_mono_app _).1 (mono_nerveMap_wideSpanMap
              (fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h)))) Δ)
          have hL : (nerveMap (wideSpanSubIncl.{u} T)).app Δ
              ((nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT))).app Δ c0) =
              (nerveMap (wideSpanSubIncl.{u} {s})).app Δ c0 := by
            rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hfacT]
          rw [hL, hLiftComp {s}]
        rw [← hc0S, ← hc0T]
        exact (ConcreteCategory.congr_hom coc.condition c0).symm
      · congr 1
        apply (CategoryTheory.mono_iff_injective ((nerveMap (wideSpanSubIncl.{u} T)).app Δ)).1
          ((NatTrans.mono_iff_mono_app _).1 (mono_nerveMap_wideSpanMap
            (fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h)))) Δ)
        exact hLiftComp T _ _)
    (fun coc ↦ ConcreteCategory.hom_ext _ _ fun cS ↦ by
      have hCS : ∀ i j, (((nerveMap (wideSpanSubIncl.{u} S)).app Δ cS).obj i).val = some ⟨j⟩ → j ∈ S :=
        hSubIn S cS
      change (if h : ∀ i j, (((nerveMap (wideSpanSubIncl.{u} S)).app Δ cS).obj i).val = some ⟨j⟩ → j ∈ S
        then coc.inr (liftChain S ((nerveMap (wideSpanSubIncl.{u} S)).app Δ cS) h) else coc.inl _) =
        coc.inr cS
      split_ifs
      congr 1
      apply (CategoryTheory.mono_iff_injective ((nerveMap (wideSpanSubIncl.{u} S)).app Δ)).1
        ((NatTrans.mono_iff_mono_app _).1 (mono_nerveMap_wideSpanMap
          (fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h)))) Δ)
      exact hLiftComp S _ hCS)
    (fun coc f hfL hfR ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
      change f c = if hCS : _ then coc.inr _ else coc.inl _
      split_ifs with hCS
      · exact (congrArg f (hLiftComp S c hCS).symm).trans (ConcreteCategory.congr_hom hfR _)
      · have hCT : ∀ i j, (c.obj i).val = some ⟨j⟩ → j ∈ T := by
          rcases hInSOrT c with h1 | h2
          · exact absurd h1 hCS
          · exact h2
        exact (congrArg f (hLiftComp T c hCT).symm).trans (ConcreteCategory.congr_hom hfL _))

/-- Canonical order isomorphism `Fin (D.card - 1 + 1) ≃o D` for a nonempty face `D ⊆ Fin (n + 1)`. -/
private def faceOrderIso {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    Fin (D.card - 1 + 1) ≃o D :=
  Finset.orderIsoOfFin D (by have := Finset.card_pos.2 hD; omega)

/-- Strictly monotone simplex map `⦋D.card - 1⦌ ⟶ ⦋n⦌` enumerating a nonempty face `D`. -/
private def faceSimplexMap {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    ⦋D.card - 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ (faceOrderIso D hD i).val,
     fun _ _ hij ↦ (faceOrderIso D hD).monotone hij⟩

private theorem faceSimplexMap_injective {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    Function.Injective (faceSimplexMap D hD).toOrderHom := by
  intro i j h
  exact (faceOrderIso D hD).injective (Subtype.ext h)

private theorem faceSimplexMap_mem {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (i : Fin (D.card - 1 + 1)) : (faceSimplexMap D hD).toOrderHom i ∈ D :=
  (faceOrderIso D hD i).property

/-- Induced simplex map `⦋D₁.card - 1⦌ ⟶ ⦋D₂.card - 1⦌` for nonempty faces `D₁ ⊆ D₂`. -/
private def faceInclOfSubset {n : ℕ} {D₁ D₂ : Finset (Fin (n + 1))}
    (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) (hSub : D₁ ⊆ D₂) :
    ⦋D₁.card - 1⦌ ⟶ ⦋D₂.card - 1⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ (faceOrderIso D₂ h₂).symm ⟨(faceOrderIso D₁ h₁ i).val, hSub (faceOrderIso D₁ h₁ i).property⟩,
     fun _ _ hij ↦ (faceOrderIso D₂ h₂).symm.monotone ((faceOrderIso D₁ h₁).monotone hij)⟩

private theorem faceInclOfSubset_comp_faceSimplexMap {n : ℕ} {D₁ D₂ : Finset (Fin (n + 1))}
    (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) (hSub : D₁ ⊆ D₂) :
    faceInclOfSubset h₁ h₂ hSub ≫ faceSimplexMap D₂ h₂ = faceSimplexMap D₁ h₁ := by
  apply SimplexCategory.Hom.ext; ext i
  change ((faceOrderIso D₂ h₂) ((faceOrderIso D₂ h₂).symm
    ⟨(faceOrderIso D₁ h₁ i).val, hSub (faceOrderIso D₁ h₁ i).property⟩)).val.val = _
  rw [(faceOrderIso D₂ h₂).apply_symm_apply]
  rfl

private theorem faceSimplexMap_comp_cancel {n : ℕ} {D : Finset (Fin (n + 1))} (hD : D.Nonempty)
    {m : ℕ} {f g : ⦋m⦌ ⟶ ⦋D.card - 1⦌}
    (h : f ≫ faceSimplexMap D hD = g ≫ faceSimplexMap D hD) : f = g := by
  apply SimplexCategory.Hom.ext; ext i
  have hi : (faceSimplexMap D hD).toOrderHom (f.toOrderHom i) =
      (faceSimplexMap D hD).toOrderHom (g.toOrderHom i) :=
    congrArg (fun φ : ⦋m⦌ ⟶ ⦋n⦌ ↦ φ.toOrderHom i) h
  exact congrArg Fin.val (faceSimplexMap_injective D hD hi)

private theorem faceInclOfSubset_id {n : ℕ} {D : Finset (Fin (n + 1))} (hD : D.Nonempty) :
    faceInclOfSubset hD hD Finset.Subset.rfl = 𝟙 ⦋D.card - 1⦌ :=
  faceSimplexMap_comp_cancel hD (by rw [faceInclOfSubset_comp_faceSimplexMap, Category.id_comp])

private theorem faceInclOfSubset_comp {n : ℕ} {D₁ D₂ D₃ : Finset (Fin (n + 1))}
    (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty) (h₃ : D₃.Nonempty)
    (h₁₂ : D₁ ⊆ D₂) (h₂₃ : D₂ ⊆ D₃) :
    faceInclOfSubset h₁ h₂ h₁₂ ≫ faceInclOfSubset h₂ h₃ h₂₃ =
      faceInclOfSubset h₁ h₃ (h₁₂.trans h₂₃) :=
  faceSimplexMap_comp_cancel h₃ (by
    rw [Category.assoc, faceInclOfSubset_comp_faceSimplexMap,
      faceInclOfSubset_comp_faceSimplexMap, faceInclOfSubset_comp_faceSimplexMap])

private theorem faceSimplexMap_singleton {n : ℕ} (j : Fin (n + 1)) :
    faceSimplexMap ({j} : Finset (Fin (n + 1))) (Finset.singleton_nonempty j) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by
  apply SimplexCategory.Hom.ext; ext i
  have hi := Fin.eq_zero i; subst hi
  have hmem := faceSimplexMap_mem ({j} : Finset (Fin (n + 1))) (Finset.singleton_nonempty j) 0
  rw [Finset.mem_singleton] at hmem
  exact congrArg Fin.val hmem

private theorem faceSimplexMap_univ (n : ℕ) :
    faceSimplexMap (Finset.univ : Finset (Fin (n + 1))) ⟨0, Finset.mem_univ 0⟩ =
      eqToHom (by
        have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        rw [hc]) := by
  have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hEqFin : (Finset.univ : Finset (Fin (n + 1))).card - 1 + 1 = n + 1 := by omega
  let iso := faceOrderIso (Finset.univ : Finset (Fin (n + 1))) ⟨0, Finset.mem_univ 0⟩
  let e : Fin (n + 1) ≃o Fin (n + 1) :=
    { toFun := fun x ↦ (iso (Fin.cast hEqFin.symm x)).val
      invFun := fun y ↦ Fin.cast hEqFin (iso.symm ⟨y, Finset.mem_univ y⟩)
      left_inv := fun x ↦ by
        change Fin.cast hEqFin (iso.symm (iso (Fin.cast hEqFin.symm x))) = x
        rw [iso.symm_apply_apply]; exact Fin.ext rfl
      right_inv := fun y ↦ by
        change (iso (Fin.cast hEqFin.symm (Fin.cast hEqFin (iso.symm ⟨y, Finset.mem_univ y⟩)))).val = y
        have hcast : Fin.cast hEqFin.symm (Fin.cast hEqFin (iso.symm ⟨y, Finset.mem_univ y⟩)) =
            iso.symm ⟨y, Finset.mem_univ y⟩ := Fin.ext rfl
        rw [hcast, iso.apply_symm_apply]
      map_rel_iff' := fun {a b} ↦ by
        change (iso (Fin.cast hEqFin.symm a)) ≤ (iso (Fin.cast hEqFin.symm b)) ↔ a ≤ b
        rw [iso.le_iff_le]; rfl }
  have he : e = OrderIso.refl (Fin (n + 1)) := Subsingleton.elim _ _
  apply SimplexCategory.Hom.ext; ext i
  have h1 : (faceSimplexMap (Finset.univ : Finset (Fin (n + 1))) ⟨0, Finset.mem_univ 0⟩).toOrderHom i =
      e (Fin.cast hEqFin i) := by
    change (iso i).val = (iso (Fin.cast hEqFin.symm (Fin.cast hEqFin i))).val
    have hcast : Fin.cast hEqFin.symm (Fin.cast hEqFin i) = i := Fin.ext rfl
    rw [hcast]
  rw [h1, he]
  change (Fin.cast hEqFin i).val = ((eqToHom _ : ⦋(Finset.univ : Finset (Fin (n + 1))).card - 1⦌ ⟶ ⦋n⦌).toOrderHom i).val
  have hEq : ∀ (a b : ℕ) (hab : a = b) (x : Fin (a + 1)),
      ((eqToHom (congrArg SimplexCategory.mk hab) : ⦋a⦌ ⟶ ⦋b⦌).toOrderHom x).val = x.val := by
    rintro a _ rfl x; rfl
  rw [hEq _ _ hc i]; rfl

/-- Order isomorphism `WideSpan (ULift (Fin (D.card - 1 + 1))) ≅ WideSpan (ULift D)`. -/
private def wideSpanFinIso {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    Cat.of (WideSpan (ULift.{u} (Fin (D.card - 1 + 1)))) ≅ Cat.of (WideSpan (ULift.{u} D)) where
  hom := (wideSpanMap (fun t : ULift.{u} (Fin (D.card - 1 + 1)) ↦
    ULift.up (faceOrderIso D hD t.down))).toCatHom
  inv := (wideSpanMap (fun d : ULift.{u} D ↦
    ULift.up ((faceOrderIso D hD).symm d.down))).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change wideSpanMap _ ⋙ wideSpanMap _ = 𝟭 _
    have hObj (w : WideSpan (ULift.{u} (Fin (D.card - 1 + 1)))) :
        (wideSpanMap (fun t : ULift.{u} (Fin (D.card - 1 + 1)) ↦
          ULift.up (faceOrderIso D hD t.down)) ⋙
         wideSpanMap (fun d : ULift.{u} D ↦
          ULift.up ((faceOrderIso D hD).symm d.down))).obj w = w := by
      rcases w with ⟨_ | ⟨⟨t⟩⟩⟩
      · rfl
      · change (⟨some ⟨(faceOrderIso D hD).symm (faceOrderIso D hD t)⟩⟩ :
            WideSpan (ULift.{u} (Fin (D.card - 1 + 1)))) = _
        rw [(faceOrderIso D hD).symm_apply_apply]
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun w ↦ eqToIso (hObj w)) (fun _ ↦ Subsingleton.elim _ _)) hObj
  inv_hom_id := by
    apply Cat.Hom.ext
    change wideSpanMap _ ⋙ wideSpanMap _ = 𝟭 _
    have hObj (w : WideSpan (ULift.{u} D)) :
        (wideSpanMap (fun d : ULift.{u} D ↦
          ULift.up ((faceOrderIso D hD).symm d.down)) ⋙
         wideSpanMap (fun t : ULift.{u} (Fin (D.card - 1 + 1)) ↦
          ULift.up (faceOrderIso D hD t.down))).obj w = w := by
      rcases w with ⟨_ | ⟨⟨d⟩⟩⟩
      · rfl
      · change (⟨some ⟨(faceOrderIso D hD) ((faceOrderIso D hD).symm d)⟩⟩ :
            WideSpan (ULift.{u} D)) = _
        rw [(faceOrderIso D hD).apply_symm_apply]
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun w ↦ eqToIso (hObj w)) (fun _ ↦ Subsingleton.elim _ _)) hObj

/-- Auxiliary finite thin preorder for comparing `decompositionSSet (spanDiagram h)` with
`WideSpan`, its 3 cone restrictions, and the face square. -/
private inductive PSub (n : ℕ) : Type u where
  | bot
  | vtx (j : Fin (n + 1))
  | cone (i : SpanIdx.{u})

private structure PSubCat {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) : Type u where
  val : PSub.{u} n

private def spanSubset {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (i : SpanIdx.{u}) : Finset (Fin (n + 1)) :=
  match i with
  | .mid => {s}
  | .left => S
  | .right => T

private theorem spanSubset_mono {n : ℕ} {S T : Finset (Fin (n + 1))} {s : Fin (n + 1)}
    (hS : s ∈ S) (hT : s ∈ T) {i₁ i₂ : SpanIdx.{u}} (h : i₁ ≤ i₂) :
    spanSubset S T s i₁ ⊆ spanSubset S T s i₂ := by
  rcases h with rfl | rfl
  · exact Finset.Subset.rfl
  · cases i₂
    · exact Finset.Subset.rfl
    · exact Finset.singleton_subset_iff.2 hS
    · exact Finset.singleton_subset_iff.2 hT

private theorem spanSubset_nonempty {n : ℕ} {S T : Finset (Fin (n + 1))} {s : Fin (n + 1)}
    (hS : s ∈ S) (hT : s ∈ T) (i : SpanIdx.{u}) :
    (spanSubset S T s i).Nonempty := by
  cases i
  · exact ⟨s, Finset.mem_singleton_self s⟩
  · exact ⟨s, hS⟩
  · exact ⟨s, hT⟩

private def psubLE {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) (x y : PSubCat.{u} S T s hS hT) : Prop :=
  match x, y with
  | ⟨.bot⟩, _ => True
  | ⟨.vtx j₁⟩, ⟨.vtx j₂⟩ => j₁ = j₂
  | ⟨.vtx j⟩, ⟨.cone i⟩ => j ∈ spanSubset S T s i
  | ⟨.cone i₁⟩, ⟨.cone i₂⟩ => i₁ ≤ i₂
  | _, _ => False

private instance {n : ℕ} {S T : Finset (Fin (n + 1))} {s : Fin (n + 1)}
    (hS : s ∈ S) (hT : s ∈ T) : Preorder (PSubCat.{u} S T s hS hT) where
  le := psubLE S T s hS hT
  le_refl x := by
    rcases x with ⟨_ | _ | _⟩
    · trivial
    · rfl
    · exact le_rfl
  le_trans x y z hxy hyz := by
    rcases x with ⟨_ | j₁ | i₁⟩ <;> rcases y with ⟨_ | j₂ | i₂⟩ <;> rcases z with ⟨_ | j₃ | i₃⟩
    all_goals first
      | trivial
      | exact hxy.trans hyz
      | (subst hxy; exact hyz)
      | exact spanSubset_mono hS hT hyz hxy

private def psubConeSubset {n : ℕ} {S T : Finset (Fin (n + 1))} {s : Fin (n + 1)}
    {hS : s ∈ S} {hT : s ∈ T}
    (x : Join (PSubCat.{u} S T s hS hT) PointCat.{u}) : Finset (Fin (n + 1)) :=
  match x with
  | Join.left ⟨.bot⟩ => ∅
  | Join.left ⟨.vtx j⟩ => {j}
  | Join.left ⟨.cone i⟩ => spanSubset S T s i
  | Join.right _ => Finset.univ

private theorem psubConeSubset_mono {n : ℕ} {S T : Finset (Fin (n + 1))} {s : Fin (n + 1)}
    (hS : s ∈ S) (hT : s ∈ T)
    {x y : Join (PSubCat.{u} S T s hS hT) PointCat.{u}} (f : x ⟶ y) :
    psubConeSubset x ⊆ psubConeSubset y := by
  cases x with
  | left x =>
    cases y with
    | left y =>
      have hle : psubLE S T s hS hT x y := f.down.down.down
      rcases x with ⟨_ | j₁ | i₁⟩ <;> rcases y with ⟨_ | j₂ | i₂⟩
      · exact Finset.empty_subset _
      · exact Finset.empty_subset _
      · exact Finset.empty_subset _
      · exact False.elim hle
      · rw [show j₁ = j₂ from hle]
      · exact Finset.singleton_subset_iff.2 hle
      · exact False.elim hle
      · exact False.elim hle
      · exact spanSubset_mono hS hT hle
    | right _ => exact Finset.subset_univ _
  | right _ =>
    cases y with
    | left _ => exact (f : PEmpty).elim
    | right _ => exact Finset.Subset.rfl

/-- Functor `Join (PSubCat S T s hS hT) PointCat ⥤ AugCovCat` sending `bot ↦ [-1]`, `vtx j ↦ [0]`
(at `j`), `cone i ↦ [|subset i| - 1]`, and the top point to `[n]`. -/
private def psubToAug {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) :
    Join (PSubCat.{u} S T s hS hT) PointCat.{u} ⥤ AugCovCat.{u} := by
  let objOf : Join (PSubCat.{u} S T s hS hT) PointCat.{u} → AugCovCat.{u} := fun x ↦
    match x with
    | Join.left ⟨.bot⟩ => AsSmall.up.obj WithInitial.star
    | Join.left ⟨.vtx _⟩ => AsSmall.up.obj (WithInitial.of ⦋0⦌)
    | Join.left ⟨.cone i⟩ => AsSmall.up.obj (WithInitial.of ⦋(spanSubset S T s i).card - 1⦌)
    | Join.right _ => AsSmall.up.obj (WithInitial.of ⦋n⦌)
  let nonEmptyOf : ∀ x : Join (PSubCat.{u} S T s hS hT) PointCat.{u}, x ≠ Join.left ⟨.bot⟩ →
      (psubConeSubset x).Nonempty := by
    intro x hx
    cases x with
    | left x =>
      rcases x with ⟨_ | j | i⟩
      · exact absurd rfl hx
      · exact Finset.singleton_nonempty j
      · exact spanSubset_nonempty hS hT i
    | right _ => exact ⟨0, Finset.mem_univ 0⟩
  let dimEq : ∀ x (hx : x ≠ Join.left ⟨.bot⟩),
      objOf x = AsSmall.up.obj (WithInitial.of ⦋(psubConeSubset x).card - 1⦌) := by
    intro x hx
    cases x with
    | left x =>
      rcases x with ⟨_ | j | i⟩
      · exact absurd rfl hx
      · rfl
      · rfl
    | right _ =>
      have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
        rw [Finset.card_univ (α := Fin (n + 1)), Fintype.card_fin]; omega
      change AsSmall.up.obj (WithInitial.of ⦋n⦌) =
        AsSmall.up.obj (WithInitial.of ⦋(Finset.univ : Finset (Fin (n + 1))).card - 1⦌)
      rw [hc]
  refine
    { obj := objOf
      map := fun {x y} f ↦ by
        by_cases hx : x = Join.left ⟨.bot⟩
        · subst hx
          exact AsSmall.up.map (WithInitial.starInitial.to _)
        · have hy : y ≠ Join.left ⟨.bot⟩ := by
            intro hyEq; subst hyEq
            have hSub := psubConeSubset_mono hS hT f
            obtain ⟨a, ha⟩ := nonEmptyOf x hx
            exact Finset.notMem_empty a (hSub ha)
          exact eqToHom (dimEq x hx) ≫
            AsSmall.up.map (WithInitial.incl.map
              (faceInclOfSubset (nonEmptyOf x hx) (nonEmptyOf y hy) (psubConeSubset_mono hS hT f))) ≫
            eqToHom (dimEq y hy).symm
      map_id := fun x ↦ by
        by_cases hx : x = Join.left ⟨.bot⟩
        · subst hx
          simp only [↓reduceDIte]
          exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
        · simp only [hx, ↓reduceDIte]
          rw [faceInclOfSubset_id]
          change eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = 𝟙 _
          rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
      map_comp := fun {x y z} f g ↦ by
        by_cases hx : x = Join.left ⟨.bot⟩
        · subst hx
          simp only [↓reduceDIte]
          exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
        · have hy : y ≠ Join.left ⟨.bot⟩ := by
            intro hyEq; subst hyEq
            obtain ⟨a, ha⟩ := nonEmptyOf x hx
            exact Finset.notMem_empty a (psubConeSubset_mono hS hT f ha)
          have hz : z ≠ Join.left ⟨.bot⟩ := by
            intro hzEq; subst hzEq
            obtain ⟨a, ha⟩ := nonEmptyOf y hy
            exact Finset.notMem_empty a (psubConeSubset_mono hS hT g ha)
          simp only [hx, hy, ↓reduceDIte]
          rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc (AsSmall.up.map _), ← AsSmall.up.map_comp,
            ← WithInitial.incl.map_comp, faceInclOfSubset_comp] }

/-- Simplicial map `decompositionSSet (spanDiagram h) ⟶ nerve (PSubCat S T s hS hT)`. -/
private def decompositionToPSub {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hUnion : S ∪ T = Finset.univ) (hInter : S ∩ T = {s}) :
    DiagramDecomposition.decompositionSSet
        (spanDiagram (isPushout_wideSpanNerve.{u} S T s hUnion hInter)) ⟶
      nerve (PSubCat.{u} S T s
        (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
        (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2) := by
  let hS : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
  let hT : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
  let h := isPushout_wideSpanNerve.{u} S T s hUnion hInter
  let F := spanDiagram h
  let wToP : WideSpan (ULift.{u} (Fin (n + 1))) → PSubCat.{u} S T s hS hT := fun w ↦
    match w with
    | ⟨none⟩ => ⟨.bot⟩
    | ⟨some ⟨j⟩⟩ => ⟨.vtx j⟩
  let v : (DiagramDecomposition.decompositionSSet F) _⦋0⦌ → PSubCat.{u} S T s hS hT := fun x ↦
    match x with
    | ⟨.leftOnly k, hk, d⟩ => by
      have hk0 : k = 0 := by change k + 1 = 1 at hk; omega
      subst hk0
      exact wToP (d.obj 0)
    | ⟨.rightOnly l, hl, c⟩ => by
      have hl0 : l = 0 := by change 0 + (l + 1) = 1 at hl; omega
      subst hl0
      exact ⟨.cone (c.obj 0)⟩
    | ⟨.mixed k l, hkl, _⟩ => by
      exfalso; change (k + 1) + (l + 1) = 1 at hkl; omega
  refine ssetToThinNerve v ?_
  intro e
  rcases e with ⟨shape, hsize, data⟩
  cases shape with
  | leftOnly k =>
    have hk1 : k = 1 := by change k + 1 = 2 at hsize; omega
    subst hk1
    have h0 : (DiagramDecomposition.decompositionSSet F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        ⟨.leftOnly 1, rfl, data⟩ =
        ⟨.leftOnly 0, rfl, (nerve (WideSpan (ULift.{u} (Fin (n + 1))))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op data⟩ :=
      DiagramDecomposition.CutFamily.Simplex.restrict_leftOnly
        (D := DiagramDecomposition.cutFamily F) data (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom
    have h1 : (DiagramDecomposition.decompositionSSet F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        ⟨.leftOnly 1, rfl, data⟩ =
        ⟨.leftOnly 0, rfl, (nerve (WideSpan (ULift.{u} (Fin (n + 1))))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op data⟩ :=
      DiagramDecomposition.CutFamily.Simplex.restrict_leftOnly
        (D := DiagramDecomposition.cutFamily F) data (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom
    rw [h0, h1]
    change psubLE S T s hS hT (wToP (data.obj 0)) (wToP (data.obj 1))
    have hle : (data.obj 0).val = none ∨ (data.obj 0).val = (data.obj 1).val :=
      (data.map (homOfLE (Fin.zero_le 1))).down.down
    rcases hd0 : data.obj 0 with ⟨_ | ⟨j₀⟩⟩ <;> rcases hd1 : data.obj 1 with ⟨_ | ⟨j₁⟩⟩
    · trivial
    · trivial
    · rw [hd0, hd1] at hle; rcases hle with h' | h' <;> cases h'
    · rw [hd0, hd1] at hle
      rcases hle with h' | h'
      · cases h'
      · exact congrArg ULift.down (Option.some.inj h')
  | rightOnly l =>
    have hl1 : l = 1 := by change 0 + (l + 1) = 2 at hsize; omega
    subst hl1
    have h0 : (DiagramDecomposition.decompositionSSet F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        ⟨.rightOnly 1, hsize, data⟩ =
        ⟨.rightOnly 0, Nat.zero_add 1, (nerve SpanIdx.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op data⟩ :=
      DiagramDecomposition.CutFamily.Simplex.restrict_rightOnly
        (D := DiagramDecomposition.cutFamily F) data (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom
    have h1 : (DiagramDecomposition.decompositionSSet F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        ⟨.rightOnly 1, hsize, data⟩ =
        ⟨.rightOnly 0, Nat.zero_add 1, (nerve SpanIdx.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op data⟩ :=
      DiagramDecomposition.CutFamily.Simplex.restrict_rightOnly
        (D := DiagramDecomposition.cutFamily F) data (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom
    rw [h0, h1]
    exact (data.map (homOfLE (Fin.zero_le 1))).down.down
  | mixed k l =>
    have hk0 : k = 0 := by change (k + 1) + (l + 1) = 2 at hsize; omega
    have hl0 : l = 0 := by change (k + 1) + (l + 1) = 2 at hsize; omega
    subst hk0; subst hl0
    have hInlEq : (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom =
        (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom := by
      ext t; have ht := Fin.eq_zero t; subst ht
      exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋0⦌ ⦋0⦌ 0)).symm
    have hInrEq : (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom =
        (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom := by
      ext t; have ht := Fin.eq_zero t; subst ht
      exact (congrArg Fin.val (AugmentedSimplexCategory.inr'_eval ⦋0⦌ ⦋0⦌ 0)).symm
    have h0 : (DiagramDecomposition.decompositionSSet F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
        ⟨.mixed 0 0, hsize, data⟩ =
        (DiagramDecomposition.prefixInclusion F).app (op ⦋0⦌) data.base := by
      have hr := DiagramDecomposition.CutFamily.Simplex.restrict_inl_mixed
        (D := DiagramDecomposition.cutFamily F) (p := 0) (q := 0) data hsize
      change ({ shape := .mixed 0 0, size := hsize, data := data } :
        (DiagramDecomposition.cutFamily F).Simplex 1).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom = _
      rw [hInlEq, hr]
      rfl
    have h1 : (DiagramDecomposition.decompositionSSet F).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
        ⟨.mixed 0 0, hsize, data⟩ =
        (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) data.chain := by
      have hr := DiagramDecomposition.CutFamily.Simplex.restrict_inr_mixed
        (D := DiagramDecomposition.cutFamily F) (p := 0) (q := 0) data hsize
      change ({ shape := .mixed 0 0, size := hsize, data := data } :
        (DiagramDecomposition.cutFamily F).Simplex 1).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom = _
      rw [hInrEq, hr]
      rfl
    rw [h0, h1]
    have hLiftIn : ∀ (i : SpanIdx.{u}) (lf : (F.obj i).left _⦋0⦌),
        psubLE S T s hS hT (wToP (((F.obj i).hom.app (op ⦋0⦌) lf).obj 0)) ⟨.cone i⟩ := by
      intro i lf
      cases i with
      | mid =>
        rcases hlw : lf.obj 0 with ⟨_ | ⟨⟨x, hx⟩⟩⟩
        · change psubLE S T s hS hT (wToP ((wideSpanSubIncl.{u} S).obj
            ((wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS)).obj (lf.obj 0)))) ⟨.cone .mid⟩
          rw [hlw]; trivial
        · change psubLE S T s hS hT (wToP ((wideSpanSubIncl.{u} S).obj
            ((wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS)).obj (lf.obj 0)))) ⟨.cone .mid⟩
          rw [hlw]; exact hx
      | left =>
        rcases hlw : lf.obj 0 with ⟨_ | ⟨⟨x, hx⟩⟩⟩
        · change psubLE S T s hS hT (wToP ((wideSpanSubIncl.{u} S).obj (lf.obj 0))) ⟨.cone .left⟩
          rw [hlw]; trivial
        · change psubLE S T s hS hT (wToP ((wideSpanSubIncl.{u} S).obj (lf.obj 0))) ⟨.cone .left⟩
          rw [hlw]; exact hx
      | right =>
        rcases hlw : lf.obj 0 with ⟨_ | ⟨⟨x, hx⟩⟩⟩
        · change psubLE S T s hS hT (wToP ((wideSpanSubIncl.{u} T).obj (lf.obj 0))) ⟨.cone .right⟩
          rw [hlw]; trivial
        · change psubLE S T s hS hT (wToP ((wideSpanSubIncl.{u} T).obj (lf.obj 0))) ⟨.cone .right⟩
          rw [hlw]; exact hx
    exact hLiftIn (data.chain.obj 0) data.lift

private theorem faceInclOfSubset_singleton_eq_const {n : ℕ} {D : Finset (Fin (n + 1))}
    (hD : D.Nonempty) (t : Fin (D.card - 1 + 1)) :
    faceInclOfSubset (Finset.singleton_nonempty (faceOrderIso D hD t).val) hD
      (Finset.singleton_subset_iff.2 (faceOrderIso D hD t).property) =
      SimplexCategory.const ⦋0⦌ ⦋D.card - 1⦌ t := by
  apply faceSimplexMap_comp_cancel hD
  rw [faceInclOfSubset_comp_faceSimplexMap, faceSimplexMap_singleton]
  apply SimplexCategory.Hom.ext; ext x; have hx := Fin.eq_zero x; subst hx
  rfl

private def faceCospanOpToSpanIdx :
    SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ⥤ SpanIdx.{u} where
  obj x :=
    match (AsSmall.down).obj x.unop with
    | WalkingCospan.one => .mid
    | WalkingCospan.left => .left
    | WalkingCospan.right => .right
  map {x y} f := by
    obtain ⟨⟨x'⟩⟩ := x
    obtain ⟨⟨y'⟩⟩ := y
    obtain ⟨f'⟩ := f.unop
    change WalkingCospan.Hom y' x' at f'
    cases f' with
    | id _ => exact 𝟙 _
    | term p => cases p <;> exact homOfLE (Or.inr rfl)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def spanIdxToFaceCospanOp :
    SpanIdx.{u} ⥤ SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ where
  obj i :=
    match i with
    | .mid => op (AsSmall.up.obj WalkingCospan.one)
    | .left => op (AsSmall.up.obj WalkingCospan.left)
    | .right => op (AsSmall.up.obj WalkingCospan.right)
  map {i j} f := by
    cases i <;> cases j
    · exact 𝟙 _
    · exact (AsSmall.up.map WalkingCospan.Hom.inl).op
    · exact (AsSmall.up.map WalkingCospan.Hom.inr).op
    · exfalso; rcases f.down.down with h | h <;> cases h
    · exact 𝟙 _
    · exfalso; rcases f.down.down with h | h <;> cases h
    · exfalso; rcases f.down.down with h | h <;> cases h
    · exfalso; rcases f.down.down with h | h <;> cases h
    · exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def faceCospanOpIsoSpanIdx :
    Cat.of SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ≅ Cat.of SpanIdx.{u} where
  hom := faceCospanOpToSpanIdx.toCatHom
  inv := spanIdxToFaceCospanOp.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change faceCospanOpToSpanIdx ⋙ spanIdxToFaceCospanOp = 𝟭 _
    have hObj (x : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ) :
        (faceCospanOpToSpanIdx ⋙ spanIdxToFaceCospanOp).obj x = x := by
      obtain ⟨⟨x'⟩⟩ := x; rcases x' with _ | (_ | _) <;> rfl
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun x ↦ eqToIso (hObj x)) (fun _ ↦ Subsingleton.elim _ _)) hObj
  inv_hom_id := by
    apply Cat.Hom.ext
    change spanIdxToFaceCospanOp ⋙ faceCospanOpToSpanIdx = 𝟭 _
    have hObj (i : SpanIdx.{u}) : (spanIdxToFaceCospanOp ⋙ faceCospanOpToSpanIdx).obj i = i := by
      cases i <;> rfl
    exact CategoryTheory.Functor.ext_of_iso
      (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) (fun _ ↦ Subsingleton.elim _ _)) hObj

private instance : Quiver.IsThin (Join SpanIdx.{u} PointCat.{u}) := by
  intro x y
  cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance

private def faceSquareOpToSpanCone :
    (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})ᵒᵖ ⥤
      Join SpanIdx.{u} PointCat.{u} where
  obj x :=
    match x.unop with
    | Join.left p => Join.right p
    | Join.right c => Join.left (faceCospanOpToSpanIdx.obj (op c))
  map {x y} f := by
    obtain ⟨x'⟩ := x
    obtain ⟨y'⟩ := y
    cases x' with
    | left px =>
      cases y' with
      | left py =>
        have h : px = py := ULift.ext (Subsingleton.elim _ _)
        subst h; exact 𝟙 (Join.right px)
      | right _ => exact (f.unop : PEmpty).elim
    | right cx =>
      cases y' with
      | left py =>
        exact Join.edge (C := SpanIdx.{u}) (D := PointCat.{u})
          (faceCospanOpToSpanIdx.obj (op cx)) py
      | right cy =>
        obtain ⟨g⟩ := f
        let g' : Join.right cy ⟶ Join.right cx := g
        exact (Join.inclLeft SpanIdx.{u} PointCat.{u}).map
          (faceCospanOpToSpanIdx.map ((Join.inclRightFullyFaithful (C := PointCat.{u})
            (D := SimplicialObjectRestriction.FaceCospan.{u})).preimage g').op)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem range_faceSimplexMap_le_face {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    Subcomplex.range (SSet.stdSimplex.map (faceSimplexMap D hD) : (Δ[D.card - 1] : SSet.{u}) ⟶ Δ[n]) ≤
      SSet.stdSimplex.face D := by
  rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
  rw [SSet.stdSimplex.mem_face_iff]
  intro i
  change (faceSimplexMap D hD).toOrderHom ((SSet.stdSimplex.objEquiv x).toOrderHom i) ∈ D
  exact faceSimplexMap_mem D hD _

private theorem mono_stdSimplex_faceSimplexMap {n : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty) :
    Mono (SSet.stdSimplex.map (faceSimplexMap D hD) : (Δ[D.card - 1] : SSet.{u}) ⟶ Δ[n]) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun Δ ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  intro x y h
  apply SSet.stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i
  have h1 : (SSet.stdSimplex.objEquiv x ≫ faceSimplexMap D hD).toOrderHom i =
      (SSet.stdSimplex.objEquiv y ≫ faceSimplexMap D hD).toOrderHom i :=
    congrArg (fun φ ↦ φ.toOrderHom i) (congrArg SSet.stdSimplex.objEquiv h)
  exact congrArg Fin.val (faceSimplexMap_injective D hD h1)

private theorem simplex_factor_faceSimplexMap {n m : ℕ} (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
    (σ : (Δ[m] : SSet.{u}) ⟶ Δ[n])
    (hσ : Subcomplex.range σ ≤ SSet.stdSimplex.face D) :
    ∃! f : ⦋m⦌ ⟶ ⦋D.card - 1⦌, SSet.stdSimplex.map f ≫ SSet.stdSimplex.map (faceSimplexMap D hD) = σ := by
  let g : ⦋m⦌ ⟶ ⦋n⦌ := SSet.stdSimplex.objEquiv (SSet.yonedaEquiv σ)
  have hg : SSet.stdSimplex.map g = σ := by
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    change 𝟙 ⦋m⦌ ≫ g = g
    rw [Category.id_comp]
  have hMem (i : Fin (m + 1)) : g.toOrderHom i ∈ D := by
    have h1 : SSet.yonedaEquiv σ ∈ (SSet.stdSimplex.face.{u} D).obj (op ⦋m⦌) :=
      hσ (op ⦋m⦌) ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), rfl⟩
    exact (SSet.stdSimplex.mem_face_iff D _).1 h1 i
  let f : ⦋m⦌ ⟶ ⦋D.card - 1⦌ := SimplexCategory.mkHom
    ⟨fun i ↦ (faceOrderIso D hD).symm ⟨g.toOrderHom i, hMem i⟩,
     fun _ _ hij ↦ (faceOrderIso D hD).symm.monotone (g.toOrderHom.monotone hij)⟩
  have hfComp : f ≫ faceSimplexMap D hD = g := by
    apply SimplexCategory.Hom.ext; ext i
    exact congrArg Fin.val (congrArg Subtype.val ((faceOrderIso D hD).apply_symm_apply _))
  refine ⟨f, ?_, fun f' hf' ↦ ?_⟩
  · dsimp only
    rw [← hg, ← CategoryTheory.Functor.map_comp, hfComp]
  · have hEq : SSet.stdSimplex.map (f' ≫ faceSimplexMap D hD) =
        SSet.stdSimplex.map (f ≫ faceSimplexMap D hD) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hf',
        ← CategoryTheory.Functor.map_comp, hfComp, hg]
    have hEq' : f' ≫ faceSimplexMap D hD = f ≫ faceSimplexMap D hD :=
      SSet.stdSimplex.map_injective hEq
    exact faceSimplexMap_comp_cancel hD hEq'

/-- Explicit face-square diagram `FaceSquareᵒᵖ ⥤ CategoryOfSimplices Δ[n]` built from `faceSimplexMap`,
which is strictly identical on `ordinalProjection` to `faceSquareOpToSpanCone ⋙ spanConeToPSub ⋙ psubToAug`. -/
private def mySquareData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) :
    (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})ᵒᵖ ⥤
      CategoryOfSimplices (Δ[n] : SSet.{u}) where
  obj x :=
    match x.unop with
    | Join.left _ => CategoryOfSimplices.mk (𝟙 (Δ[n] : SSet.{u}))
    | Join.right c =>
      let i := faceCospanOpToSpanIdx.obj (op c)
      CategoryOfSimplices.mk (SSet.stdSimplex.map
        (faceSimplexMap (spanSubset S T s i) (spanSubset_nonempty hS hT i)))
  map {x y} f := by
    obtain ⟨x'⟩ := x
    obtain ⟨y'⟩ := y
    cases x' with
    | left _ =>
      cases y' with
      | left _ => exact 𝟙 _
      | right _ => exact (f.unop : PEmpty).elim
    | right cx =>
      cases y' with
      | left _ =>
        let ix := faceCospanOpToSpanIdx.obj (op cx)
        exact CategoryOfSimplices.homMk
          (SSet.stdSimplex.map (faceSimplexMap (spanSubset S T s ix) (spanSubset_nonempty hS hT ix)))
          (Category.comp_id _)
      | right cy =>
        obtain ⟨g⟩ := f
        let g' : Join.right cy ⟶ Join.right cx := g
        let hfg : faceCospanOpToSpanIdx.obj (op cx) ≤ faceCospanOpToSpanIdx.obj (op cy) :=
          (faceCospanOpToSpanIdx.map ((Join.inclRightFullyFaithful (C := PointCat.{u})
            (D := SimplicialObjectRestriction.FaceCospan.{u})).preimage g').op).down.down
        exact CategoryOfSimplices.homMk
          (SSet.stdSimplex.map (faceInclOfSubset
            (spanSubset_nonempty hS hT _) (spanSubset_nonempty hS hT _)
            (spanSubset_mono hS hT hfg)))
          (by rw [← Functor.map_comp, faceInclOfSubset_comp_faceSimplexMap])
  map_id x := by
    obtain ⟨x'⟩ := x
    cases x' with
    | left _ => rfl
    | right cx =>
      apply CategoryOfSimplices.hom_ext
      change SSet.stdSimplex.map (faceInclOfSubset _ _ _) = 𝟙 _
      rw [faceInclOfSubset_id, CategoryTheory.Functor.map_id]
  map_comp {x y z} f g := by
    obtain ⟨x'⟩ := x; obtain ⟨y'⟩ := y; obtain ⟨z'⟩ := z
    cases x' with
    | left _ =>
      cases y' with
      | left _ =>
        cases z' with
        | left _ => exact (Category.id_comp _).symm
        | right _ => exact (g.unop : PEmpty).elim
      | right _ => exact (f.unop : PEmpty).elim
    | right cx =>
      cases y' with
      | left _ =>
        cases z' with
        | left _ => exact (Category.comp_id _).symm
        | right _ => exact (g.unop : PEmpty).elim
      | right cy =>
        cases z' with
        | left _ =>
          apply CategoryOfSimplices.hom_ext
          change SSet.stdSimplex.map (faceSimplexMap _ _) =
            SSet.stdSimplex.map (faceInclOfSubset _ _ _) ≫ SSet.stdSimplex.map (faceSimplexMap _ _)
          rw [← Functor.map_comp, faceInclOfSubset_comp_faceSimplexMap]
        | right cz =>
          apply CategoryOfSimplices.hom_ext
          change SSet.stdSimplex.map (faceInclOfSubset _ _ _) =
            SSet.stdSimplex.map (faceInclOfSubset _ _ _) ≫ SSet.stdSimplex.map (faceInclOfSubset _ _ _)
          rw [← Functor.map_comp, faceInclOfSubset_comp]

private theorem faceSubset_le_faceWedge {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (i : SpanIdx.{u}) :
    SSet.stdSimplex.face.{u} (spanSubset S T s i) ≤ SimplicialObjectRestriction.faceWedge S T := by
  cases i
  · exact ((SSet.stdSimplex.face_le_face_iff {s} S).2 (Finset.singleton_subset_iff.2 hS)).trans le_sup_left
  · exact le_sup_left
  · exact le_sup_right

private def myCospanData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) :
    SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ ⥤
      CategoryOfSimplices (SimplicialObjectRestriction.faceWedge.{u} S T : SSet.{u}) where
  obj c :=
    let i := faceCospanOpToSpanIdx.obj c
    CategoryOfSimplices.mk ((SimplicialObjectRestriction.faceWedge S T).lift
      (SSet.stdSimplex.map (faceSimplexMap (spanSubset S T s i) (spanSubset_nonempty hS hT i)))
      ((range_faceSimplexMap_le_face _ _).trans (faceSubset_le_faceWedge S T s hS i)))
  map {c₁ c₂} f :=
    CategoryOfSimplices.homMk
      (SSet.stdSimplex.map (faceInclOfSubset
        (spanSubset_nonempty hS hT _) (spanSubset_nonempty hS hT _)
        (spanSubset_mono hS hT (faceCospanOpToSpanIdx.map f).down.down)))
      (by
        apply (cancel_mono (SimplicialObjectRestriction.faceWedge S T).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
          ← Functor.map_comp, faceInclOfSubset_comp_faceSimplexMap])
  map_id _ := by
    apply CategoryOfSimplices.hom_ext
    change SSet.stdSimplex.map (faceInclOfSubset _ _ _) = 𝟙 _
    rw [faceInclOfSubset_id, CategoryTheory.Functor.map_id]
  map_comp _ _ := by
    apply CategoryOfSimplices.hom_ext
    change SSet.stdSimplex.map (faceInclOfSubset _ _ _) =
      SSet.stdSimplex.map (faceInclOfSubset _ _ _) ≫ SSet.stdSimplex.map (faceInclOfSubset _ _ _)
    rw [← Functor.map_comp, faceInclOfSubset_comp]

private theorem myCospanData_obj_simplex_comp {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) (c : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ) :
    ((myCospanData.{u} S T s hS hT).obj c).simplex ≫ (SimplicialObjectRestriction.faceWedge S T).ι =
      SSet.stdSimplex.map (faceSimplexMap (spanSubset S T s (faceCospanOpToSpanIdx.obj c))
        (spanSubset_nonempty hS hT _)) :=
  Subcomplex.lift_ι
    (SSet.stdSimplex.map (faceSimplexMap (spanSubset S T s (faceCospanOpToSpanIdx.obj c))
      (spanSubset_nonempty hS hT _)))
    ((range_faceSimplexMap_le_face _ _).trans (faceSubset_le_faceWedge S T s hS _))

private theorem isCofinal_mySquareData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) :
    IsCofinal (nerveMap (mySquareData.{u} S T s hS hT)) := by
  apply (isCofinal_nerveMap_iff (mySquareData.{u} S T s hS hT)).2
  intro σ
  let topObj : (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})ᵒᵖ :=
    op (Join.left (ULift.up (0 : Fin 1)))
  let a : StructuredArrow σ (mySquareData.{u} S T s hS hT) :=
    StructuredArrow.mk (Y := topObj) (CategoryOfSimplices.homMk σ.simplex (Category.comp_id _))
  have hTerm : IsTerminal a := by
    refine IsTerminal.ofUniqueHom (fun v ↦ ?_) (fun v f ↦ by
      apply StructuredArrow.hom_ext
      exact Subsingleton.elim _ _)
    rcases v with ⟨⟨⟩, vr, vh⟩
    obtain ⟨vr⟩ := vr
    cases vr with
    | left p =>
      have hp : p = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
      subst hp
      refine StructuredArrow.homMk (𝟙 _) ?_
      apply CategoryOfSimplices.hom_ext
      exact CategoryOfSimplices.w vh
    | right c =>
      refine StructuredArrow.homMk (Join.edge (C := PointCat.{u}) (ULift.up (0 : Fin 1)) c).op ?_
      apply CategoryOfSimplices.hom_ext
      exact CategoryOfSimplices.w vh
  exact isWeaklyContractible_nerve_of_isTerminal hTerm

private theorem isCofinal_myCospanData {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) (hInter : S ∩ T = {s}) :
    IsCofinal (nerveMap (myCospanData.{u} S T s hS hT)) := by
  classical
  apply (isCofinal_nerveMap_iff (myCospanData.{u} S T s hS hT)).2
  intro σ
  let A := Subcomplex.range (σ.simplex ≫ (SimplicialObjectRestriction.faceWedge.{u} S T).ι)
  have hRange : A ≤ SimplicialObjectRestriction.faceWedge S T := by
    dsimp only [A]
    rw [Subcomplex.range_comp]
    exact (Subcomplex.image_le_range _ _).trans (Subfunctor.range_ι _).le
  have hInOne : A ≤ SSet.stdSimplex.face S ∨ A ≤ SSet.stdSimplex.face T := by
    have hy : SSet.yonedaEquiv (σ.simplex ≫ (SimplicialObjectRestriction.faceWedge.{u} S T).ι) ∈
        (SimplicialObjectRestriction.faceWedge.{u} S T).obj (op ⦋σ.dim⦌) :=
      hRange (op ⦋σ.dim⦌) ⟨SSet.stdSimplex.objEquiv.symm (𝟙 ⦋σ.dim⦌), rfl⟩
    rcases hy with hyS | hyT
    · left
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
      have hx : x = (Δ[σ.dim] : SSet.{u}).map (SSet.stdSimplex.objEquiv x).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋σ.dim⦌)) := by
        apply SSet.stdSimplex.objEquiv.injective
        change SSet.stdSimplex.objEquiv x = SSet.stdSimplex.objEquiv x ≫ 𝟙 ⦋σ.dim⦌
        rw [Category.comp_id]
      rw [hx, ← ConcreteCategory.comp_apply,
        (σ.simplex ≫ (SimplicialObjectRestriction.faceWedge.{u} S T).ι).naturality,
        ConcreteCategory.comp_apply]
      exact (SSet.stdSimplex.face.{u} S).map (SSet.stdSimplex.objEquiv x).op hyS
    · right
      rintro ⟨⟨k⟩⟩ _ ⟨x, rfl⟩
      have hx : x = (Δ[σ.dim] : SSet.{u}).map (SSet.stdSimplex.objEquiv x).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋σ.dim⦌)) := by
        apply SSet.stdSimplex.objEquiv.injective
        change SSet.stdSimplex.objEquiv x = SSet.stdSimplex.objEquiv x ≫ 𝟙 ⦋σ.dim⦌
        rw [Category.comp_id]
      rw [hx, ← ConcreteCategory.comp_apply,
        (σ.simplex ≫ (SimplicialObjectRestriction.faceWedge.{u} S T).ι).naturality,
        ConcreteCategory.comp_apply]
      exact (SSet.stdSimplex.face.{u} T).map (SSet.stdSimplex.objEquiv x).op hyT
  have hBoth (h1 : A ≤ SSet.stdSimplex.face S) (h2 : A ≤ SSet.stdSimplex.face T) :
      A ≤ SSet.stdSimplex.face ({s} : Finset (Fin (n + 1))) := by
    intro Δ y hy
    rw [SSet.stdSimplex.mem_face_iff]
    intro i
    rw [← hInter, Finset.mem_inter]
    exact ⟨(SSet.stdSimplex.mem_face_iff S _).1 (h1 Δ hy) i, (SSet.stdSimplex.mem_face_iff T _).1 (h2 Δ hy) i⟩
  have hBest : ∃ c : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ,
      A ≤ SSet.stdSimplex.face (spanSubset S T s (faceCospanOpToSpanIdx.obj c)) ∧
      ∀ v : SimplicialObjectRestriction.FaceCospan.{u}ᵒᵖ,
        A ≤ SSet.stdSimplex.face (spanSubset S T s (faceCospanOpToSpanIdx.obj v)) →
        Nonempty (c ⟶ v) := by
    by_cases hc : A ≤ SSet.stdSimplex.face ({s} : Finset (Fin (n + 1)))
    · refine ⟨op (AsSmall.up.obj WalkingCospan.one), hc, fun v _ ↦ ?_⟩
      obtain ⟨⟨v'⟩⟩ := v
      cases v' with
      | none => exact ⟨𝟙 _⟩
      | some p =>
        cases p
        · exact ⟨(AsSmall.up.map WalkingCospan.Hom.inl).op⟩
        · exact ⟨(AsSmall.up.map WalkingCospan.Hom.inr).op⟩
    · rcases hInOne with hAS | hAT
      · refine ⟨op (AsSmall.up.obj WalkingCospan.left), hAS, fun v hv ↦ ?_⟩
        obtain ⟨⟨v'⟩⟩ := v
        rcases v' with _ | (_ | _)
        · exact (hc hv).elim
        · exact ⟨𝟙 _⟩
        · exact (hc (hBoth hAS hv)).elim
      · refine ⟨op (AsSmall.up.obj WalkingCospan.right), hAT, fun v hv ↦ ?_⟩
        obtain ⟨⟨v'⟩⟩ := v
        rcases v' with _ | (_ | _)
        · exact (hc hv).elim
        · exact (hc (hBoth hv hAT)).elim
        · exact ⟨𝟙 _⟩
  obtain ⟨c, hcA, hcLeast⟩ := hBest
  have hFac := simplex_factor_faceSimplexMap (spanSubset S T s (faceCospanOpToSpanIdx.obj c))
    (spanSubset_nonempty hS hT _) (σ.simplex ≫ (SimplicialObjectRestriction.faceWedge S T).ι) hcA
  let a : StructuredArrow σ (myCospanData.{u} S T s hS hT) :=
    StructuredArrow.mk (Y := c) (CategoryOfSimplices.homMk (SSet.stdSimplex.map hFac.choose) (by
      apply (cancel_mono (SimplicialObjectRestriction.faceWedge S T).ι).1
      rw [Category.assoc]
      dsimp only [myCospanData]
      rw [Subcomplex.lift_ι]
      exact hFac.choose_spec.1))
  have hInit : IsInitial a := by
    refine IsInitial.ofUniqueHom (fun v ↦ ?_) ?_
    · have hvA : A ≤ SSet.stdSimplex.face (spanSubset S T s (faceCospanOpToSpanIdx.obj v.right)) := by
        have hw := congrArg (· ≫ (SimplicialObjectRestriction.faceWedge S T).ι) (CategoryOfSimplices.w v.hom)
        rw [Category.assoc] at hw
        dsimp only [myCospanData] at hw
        rw [Subcomplex.lift_ι] at hw
        dsimp only [A]
        rw [← hw, Subcomplex.range_comp]
        exact (Subcomplex.image_le_range _ _).trans (range_faceSimplexMap_le_face _ _)
      refine StructuredArrow.homMk (hcLeast v.right hvA).some ?_
      apply CategoryOfSimplices.hom_ext
      let : Mono ((myCospanData.{u} S T s hS hT).obj v.right).simplex := by
        let : Mono (((myCospanData.{u} S T s hS hT).obj v.right).simplex ≫
            (SimplicialObjectRestriction.faceWedge S T).ι) := by
          rw [myCospanData_obj_simplex_comp]; exact mono_stdSimplex_faceSimplexMap _ _
        exact mono_of_mono ((myCospanData.{u} S T s hS hT).obj v.right).simplex
          (SimplicialObjectRestriction.faceWedge S T).ι
      apply (cancel_mono ((myCospanData.{u} S T s hS hT).obj v.right).simplex).1
      exact (CategoryOfSimplices.w _).trans (CategoryOfSimplices.w _).symm
    · intro v f
      apply StructuredArrow.hom_ext
      exact Subsingleton.elim _ _
  exact isWeaklyContractible_nerve_of_isInitial hInit

private def mySquareIndexMap {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hS : s ∈ S) (hT : s ∈ T) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ⟶
      SimplicialObjectRestriction.index.obj Δ[n] :=
  (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
    nerveMap (opOpEquivalence (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})).inverse ≫
    (nerveOpIso (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})ᵒᵖ).hom ≫
    SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT))

set_option backward.isDefEq.respectTransparency false in
/-- Our explicit `mySquareData` face square is a limit diagram if and only if
`SimplicialObjectRestriction.faceSquareDiagram` is a limit diagram (both detect whether
`restrict U (faceWedge S T).ι` is a categorical equivalence). -/
private theorem isLimitDiagram_mySquare_iff_faceSquareDiagram
    {C : SSet.{u}} [C.Quasicategory] (U : SimplicialObjectIn C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (hInter : S ∩ T = {s})
    (hS : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1)
    (hT : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2) :
    IsLimitDiagram (mySquareIndexMap S T s hS hT ≫ SimplicialObjectRestriction.diagram U Δ[n]) ↔
      IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram U S T s hInter) := by
  rw [← SimplicialObjectRestriction.categoricalEquivalence_restrict_faceWedge_iff_isLimitDiagram U S T s hInter,
    SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  let FaceSq := Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}
  let nerveOpp (J : Type u) [SmallCategory J] : nerve J ≅ (nerve Jᵒᵖ).op :=
    { hom := nerveMap (opOpEquivalence J).inverse ≫ (nerveOpIso Jᵒᵖ).hom
      inv := (nerveOpIso Jᵒᵖ).inv ≫ nerveMap (opOpEquivalence J).functor
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, nerveMap_comp]; rfl
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (nerveMap (opOpEquivalence J).functor),
          nerveMap_comp]
        change (nerveOpIso Jᵒᵖ).inv ≫ nerveMap (𝟭 _) ≫ (nerveOpIso Jᵒᵖ).hom = _
        rw [nerveMap_id, Category.id_comp, Iso.inv_hom_id] }
  let a := mySquareIndexMap.{u} S T s hS hT
  let b : nerve SimplicialObjectRestriction.FaceCospan.{u} ⟶
      SimplicialObjectRestriction.index.obj (SimplicialObjectRestriction.faceWedge.{u} S T : SSet.{u}) :=
    (nerveOpp SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
      SSet.opFunctor.map (nerveMap (myCospanData S T s hS hT))
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u})
  let g := SimplicialObjectRestriction.index.map (SimplicialObjectRestriction.faceWedge.{u} S T).ι
  let p := SimplicialObjectRestriction.diagram U Δ[n]
  let q := SimplicialObjectRestriction.diagram U (SimplicialObjectRestriction.faceWedge S T)
  have hIndex : i ≫ a = b ≫ g := by
    have hInr : i ≫ (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom =
        nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) := by
      dsimp only [i, leftConeNerveIso]
      rw [Iso.trans_hom, ← Category.assoc]
      change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).inv = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
        LeanFormalizations.Quasicategories.nerveJoinIso_inr]
    have hNat : nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) ≫
        (nerveOpp FaceSq).hom =
        (nerveOpp SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
        SSet.opFunctor.map (nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op) := by
      dsimp only [nerveOpp]
      rw [Category.assoc, ← nerveMap_op_comp_nerveOpIso_hom, ← Category.assoc, ← Category.assoc,
        nerveMap_comp, nerveMap_comp]
      rfl
    have hCompData : (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op ⋙
        mySquareData.{u} S T s hS hT =
        myCospanData.{u} S T s hS hT ⋙
          CategoryOfSimplices.map (SimplicialObjectRestriction.faceWedge.{u} S T).ι := by
      refine CategoryTheory.Functor.ext (fun c ↦ ?_) (fun {c₁ c₂} f ↦ ?_)
      · exact congrArg CategoryOfSimplices.mk (myCospanData_obj_simplex_comp S T s hS hT c).symm
      · apply CategoryOfSimplices.hom_ext
        let : Mono ((mySquareData.{u} S T s hS hT).obj (op (Join.right c₂.unop))).simplex :=
          mono_stdSimplex_faceSimplexMap _ _
        apply (cancel_mono ((mySquareData.{u} S T s hS hT).obj (op (Join.right c₂.unop))).simplex).1
        exact (CategoryOfSimplices.w _).trans (CategoryOfSimplices.w _).symm
    dsimp only [a, mySquareIndexMap, b, g]
    rw [← Category.assoc i, hInr, ← Category.assoc (nerveMap _)]
    have hL : (nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) ≫
        nerveMap (opOpEquivalence FaceSq).inverse) ≫ (nerveOpIso FaceSqᵒᵖ).hom ≫
        SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT)) =
        (nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) ≫
          (nerveOpp FaceSq).hom) ≫ SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT)) := by
      dsimp only [nerveOpp]; simp only [Category.assoc]
    rw [hL, hNat, Category.assoc]
    change (nerveOpp SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
      SSet.opFunctor.map (nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op) ≫
      SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT)) =
      ((nerveOpp SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
        SSet.opFunctor.map (nerveMap (myCospanData S T s hS hT))) ≫
        SSet.opFunctor.map (nerveMap (CategoryOfSimplices.map (SimplicialObjectRestriction.faceWedge.{u} S T).ι))
    rw [Category.assoc (nerveOpp SimplicialObjectRestriction.FaceCospan.{u}).hom,
      ← SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp,
      nerveMap_comp, nerveMap_comp, hCompData]
  have hDiag : g ≫ p = q := SimplicialObjectRestriction.diagram_natural U _
  have hleft : SSet.categoricalEquivalences (simplicialOvercategoryRestrict a (p := p) rfl) :=
    SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_of_iso_op_cofinal
      (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u} ≪≫ nerveOpp FaceSq)
      (nerveMap (mySquareData S T s hS hT)) p (isCofinal_mySquareData S T s hS hT)
  have hright : SSet.categoricalEquivalences (simplicialOvercategoryRestrict b (p := q) rfl) :=
    SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_of_iso_op_cofinal
      (nerveOpp SimplicialObjectRestriction.FaceCospan.{u})
      (nerveMap (myCospanData S T s hS hT)) q (isCofinal_myCospanData S T s hS hT hInter)
  exact ((SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_of_square
    i g a b hIndex p q hDiag hleft hright).trans
    (SimplicialObjectRestriction.categoricalEquivalences_overcategoryRestrict_iff_isLimitDiagram (a ≫ p))).symm

/-- Functoriality of `Join · PointCat` in the left argument. -/
private def joinMapLeft {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) :
    Join A PointCat.{u} ⥤ Join B PointCat.{u} where
  obj x :=
    match x with
    | Join.left a => Join.left (F.obj a)
    | Join.right p => Join.right p
  map {x y} f := by
    cases x with
    | left a =>
      cases y with
      | left a' =>
        exact (Join.inclLeft B PointCat.{u}).map (F.map f.down)
      | right p => exact Join.edge (C := B) (D := PointCat.{u}) (F.obj a) p
    | right p =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right p' =>
        have hp : p = p' := ULift.ext (Subsingleton.elim _ _)
        subst hp; exact 𝟙 (Join.right p)
  map_id x := by
    cases x with
    | left a =>
      change (Join.inclLeft B PointCat.{u}).map (F.map (𝟙 a)) = 𝟙 (Join.left (F.obj a))
      rw [F.map_id, (Join.inclLeft B PointCat.{u}).map_id]
      rfl
    | right p => rfl
  map_comp {x y z} f g := by
    cases x with
    | left a =>
      cases y with
      | left a' =>
        cases z with
        | left a'' =>
          change (Join.inclLeft B PointCat.{u}).map (F.map (f.down ≫ g.down)) =
            (Join.inclLeft B PointCat.{u}).map (F.map f.down) ≫ (Join.inclLeft B PointCat.{u}).map (F.map g.down)
          rw [F.map_comp, (Join.inclLeft B PointCat.{u}).map_comp]
        | right p => exact Subsingleton.elim _ _
      | right p =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right p' => exact Subsingleton.elim _ _
    | right p =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right p' =>
        cases z with
        | left _ => exact (g : PEmpty).elim
        | right p'' =>
          have : Subsingleton ((Join.right p : Join B PointCat.{u}) ⟶ Join.right p'') := by
            change Subsingleton (Join.Hom _ _); unfold Join.Hom; infer_instance
          exact Subsingleton.elim _ _

private theorem local_simplicialUndercategoryVertexEquiv_change
    {K' K C D : SSet.{u}} {p : K ⟶ C} {r : K' ⟶ D} (k : K' ⟶ K) (f : C ⟶ D)
    (h : k ≫ p ≫ f = r) (c : (simplicialUndercategory p) _⦋0⦌) :
    (simplicialUndercategoryVertexEquiv r
      ((simplicialUndercategoryChange p k f h).app (op ⦋0⦌) c)).val =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        ((simplicialUndercategoryVertexEquiv p c).val ≫ f) := by
  obtain ⟨⟨pBar, hpBar⟩, rfl⟩ := (simplicialUndercategoryVertexEquiv p).symm.surjective c
  rw [Equiv.apply_symm_apply]
  have hcomp : simplicialJoinInl K' (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ pBar ≫ f = r := by
    rw [← Category.assoc, simplicialJoinInl_naturality,
      Category.assoc, ← Category.assoc (simplicialJoinInl K (Δ[0] : SSet.{u})), hpBar, h]
  have hc : (simplicialUndercategoryChange p k f h).app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm ⟨pBar, hpBar⟩) =
      SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨pBar, hpBar⟩ ≫
        simplicialUndercategoryChange p k f h) := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, SSet.yonedaEquiv_comp]
  have hch : (simplicialUndercategoryHomEquiv p Δ[0]).symm ⟨pBar, hpBar⟩ ≫
      simplicialUndercategoryChange p k f h =
      (simplicialUndercategoryHomEquiv r Δ[0]).symm
        ⟨simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ pBar ≫ f, hcomp⟩ := by
    apply (simplicialUndercategoryHomEquiv r Δ[0]).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, simplicialUndercategoryHomEquiv_change, Equiv.apply_symm_apply]
  rw [hc, hch, simplicialUndercategoryVertexEquiv_apply_val, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem rightConeNerveIso_natural {A B : Type u} [SmallCategory A] [SmallCategory B]
    [Quiver.IsThin B] (F : A ⥤ B) :
    simplicialJoinBifunctor.map (nerveMap F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ (rightConeNerveIso B).hom =
      (rightConeNerveIso A).hom ≫ nerveMap (joinMapLeft F) := by
  let : Quiver.IsThin (Join B PointCat.{u}) := by
    intro x y
    cases x <;> cases y <;> change Subsingleton (Join.Hom _ _) <;> unfold Join.Hom <;> infer_instance
  apply (cancel_epi (rightConeNerveIso A).inv).1
  rw [Iso.inv_hom_id_assoc]
  apply nerve_hom_ext_of_thin; apply ConcreteCategory.hom_ext; intro w
  have hw : w = nerveVertex (w.obj 0) := by
    refine CategoryTheory.Functor.ext (fun i ↦ by have hi := Fin.eq_zero i; subst hi; rfl) (fun {i j} f ↦ ?_)
    have hi := Fin.eq_zero i; have hj := Fin.eq_zero j; subst hi; subst hj
    have hf : f = 𝟙 (0 : Fin 1) := Subsingleton.elim _ _
    subst hf
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (w.map_id (0 : Fin 1)).trans ((nerveVertex (w.obj 0)).map_id (0 : Fin 1)).symm
  have hInl : ∀ (J : Type u) [SmallCategory J],
      simplicialJoinInl (nerve J) (Δ[0] : SSet.{u}) ≫ (rightConeNerveIso J).hom =
      nerveMap (Join.inclLeft J PointCat.{u}) := by
    intro J _
    dsimp only [rightConeNerveIso]
    rw [Iso.trans_hom, ← Category.assoc]
    change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      LeanFormalizations.Quasicategories.nerveJoinIso_inl]
  have hInr : ∀ (J : Type u) [SmallCategory J],
      simplicialJoinInr (nerve J) (Δ[0] : SSet.{u}) ≫ (rightConeNerveIso J).hom =
      SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
    intro J _
    dsimp only [rightConeNerveIso]
    rw [Iso.trans_hom, ← Category.assoc]
    change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
      LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointNerveIso_hom_eq, SSet.const_comp]
    rfl
  rcases h0 : w.obj 0 with x | p
  · have hw' : w = (simplicialJoinInl (nerve A) (Δ[0] : SSet.{u}) ≫ (rightConeNerveIso A).hom).app (op ⦋0⦌)
        (nerveVertex x) := by rw [hInl A, hw, h0]; rfl
    have hInv : (rightConeNerveIso A).inv.app (op ⦋0⦌) w =
        (simplicialJoinInl (nerve A) (Δ[0] : SSet.{u})).app (op ⦋0⦌) (nerveVertex x) := by
      rw [hw']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (rightConeNerveIso A).hom_inv_id (op ⦋0⦌)) _
    have hL2 : simplicialJoinInl (nerve A) (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (nerveMap F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (rightConeNerveIso B).hom =
        nerveMap F ≫ nerveMap (Join.inclLeft B PointCat.{u}) := by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hInl B]
    change (simplicialJoinBifunctor.map (nerveMap F ×ₘ 𝟙 _) ≫ (rightConeNerveIso B).hom).app (op ⦋0⦌)
        ((rightConeNerveIso A).inv.app (op ⦋0⦌) w) = _
    rw [hInv]
    have hLHS := ConcreteCategory.congr_hom (NatTrans.congr_app hL2 (op ⦋0⦌)) (nerveVertex x)
    rw [hw, h0]
    exact hLHS
  · have hp : p = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
    subst hp
    let u₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    have hw' : w = (simplicialJoinInr (nerve A) (Δ[0] : SSet.{u}) ≫ (rightConeNerveIso A).hom).app (op ⦋0⦌) u₀ := by
      rw [hInr A, hw, h0]; rfl
    have hInv : (rightConeNerveIso A).inv.app (op ⦋0⦌) w =
        (simplicialJoinInr (nerve A) (Δ[0] : SSet.{u})).app (op ⦋0⦌) u₀ := by
      rw [hw']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (rightConeNerveIso A).hom_inv_id (op ⦋0⦌)) _
    have hR2 : simplicialJoinInr (nerve A) (Δ[0] : SSet.{u}) ≫
        simplicialJoinBifunctor.map (nerveMap F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (rightConeNerveIso B).hom =
        SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, hInr B]
    change (simplicialJoinBifunctor.map (nerveMap F ×ₘ 𝟙 _) ≫ (rightConeNerveIso B).hom).app (op ⦋0⦌)
        ((rightConeNerveIso A).inv.app (op ⦋0⦌) w) = _
    rw [hInv, hw, h0]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hR2 (op ⦋0⦌)) u₀

set_option backward.isDefEq.respectTransparency false in
/-- Core span-decomposition step of HTT Proposition 6.1.2.11: if `S ∪ T = Finset.univ`,
`S ∩ T = {s}`, and the wide-span cocones at dimensions `|S| - 1` and `|T| - 1` are colimit
diagrams in `Cᵒᵖ`, then the wide-span cocone at dimension `n` is a colimit diagram in `Cᵒᵖ`
if and only if `faceSquareDiagram V.forget S T s hInter` is a pullback square in `C`. -/
private theorem isColimitDiagram_wideSpanCocone_iff_faceSquare
    {C : SSet.{u}} [C.Quasicategory] (V : AugmentedSimplicialObjectIn C)
    {n : ℕ} (S T : Finset (Fin (n + 1))) (s : Fin (n + 1))
    (hUnion : S ∪ T = Finset.univ) (hInter : S ∩ T = {s})
    (hColS : IsColimitDiagram (wideSpanCocone V (S.card - 1)))
    (hColT : IsColimitDiagram (wideSpanCocone V (T.card - 1))) :
    IsColimitDiagram (wideSpanCocone V n) ↔
      IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let hS : s ∈ S := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).1
  let hT : s ∈ T := (Finset.mem_inter.1 (hInter.symm ▸ Finset.mem_singleton_self s)).2
  let hPush := isPushout_wideSpanNerve.{u} S T s hUnion hInter
  let : Mono (nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hT))) :=
    mono_nerveMap_wideSpanMap (fun _ _ h ↦ ULift.ext (Subtype.ext (congrArg (fun z ↦ z.down.val) h)))
  let F := spanDiagram hPush
  let φ := decompositionToPSub.{u} S T s hUnion hInter
  let pAug := psubToAug.{u} S T s hS hT
  let qIndex : DiagramDecomposition.decompositionSSet F ⟶ nerve AugCovCat.{u} :=
    φ ≫ nerveMap (Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u} ⋙ pAug)
  let qConeIndex : simplicialJoin (DiagramDecomposition.decompositionSSet F) (Δ[0] : SSet.{u}) ⟶
      nerve AugCovCat.{u} :=
    simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (rightConeNerveIso (PSubCat.{u} S T s hS hT)).hom ≫ nerveMap pAug
  let q : DiagramDecomposition.decompositionSSet F ⟶ C.op := qIndex ≫ augmentedOpDiag V
  let qCone : simplicialJoin (DiagramDecomposition.decompositionSSet F) (Δ[0] : SSet.{u}) ⟶ C.op :=
    qConeIndex ≫ augmentedOpDiag V
  have hqCone_inl : simplicialJoinInl (DiagramDecomposition.decompositionSSet F) (Δ[0] : SSet.{u}) ≫ qCone = q := by
    dsimp only [qCone, q, qConeIndex, qIndex]
    rw [← Category.assoc (simplicialJoinInl _ _), ← Category.assoc (simplicialJoinInl _ _)]
    congr 1
    dsimp only [rightConeNerveIso]
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    change (((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (φ ×ₘ 𝟙 _)) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv) ≫ nerveMap pAug = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc φ,
      LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
      Category.assoc φ, LeanFormalizations.Quasicategories.nerveJoinIso_inl,
      Category.assoc φ, nerveMap_comp]
  let c : (simplicialUndercategory q) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv q).symm ⟨qCone, hqCone_inl⟩
  -- 1. Identify `prefixInclusion F ≫ φ` and `(prefixInclusion F ⋆ Δ[0]) ≫ qCone = wideSpanCocone V n`.
  let wToPSub : WideSpan (ULift.{u} (Fin (n + 1))) ⥤ PSubCat.{u} S T s hS hT :=
    { obj := fun w ↦
        match w with
        | ⟨none⟩ => ⟨.bot⟩
        | ⟨some ⟨j⟩⟩ => ⟨.vtx j⟩
      map := fun {x y} f ↦ homOfLE (by
        have hle : x.val = none ∨ x.val = y.val := f.down.down
        rcases x with ⟨_ | ⟨j₁⟩⟩ <;> rcases y with ⟨_ | ⟨j₂⟩⟩
        · trivial
        · trivial
        · rcases hle with h | h <;> cases h
        · rcases hle with h | h
          · cases h
          · exact congrArg ULift.down (Option.some.inj h))
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  have hPrefixPhi : DiagramDecomposition.prefixInclusion F ≫ φ = nerveMap wToPSub := by
    apply nerve_hom_ext_of_thin
    apply ConcreteCategory.hom_ext
    intro x
    change φ.app (op ⦋0⦌) ((DiagramDecomposition.prefixInclusion F).app (op ⦋0⦌) x) = _
    dsimp only [φ, decompositionToPSub]
    rw [ssetToThinNerve_app_zero]
    apply nerveMap_to_thin_eq; intro i; have hi := Fin.eq_zero i; subst hi
    rcases hx : x.obj 0 with ⟨_ | ⟨j⟩⟩ <;> rfl
  have hWToAug : joinMapLeft wToPSub ⋙ pAug = wideSpanCoconeToAug n := by
    refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
    · cases x with
      | left w => rcases w with ⟨_ | ⟨j⟩⟩ <;> rfl
      | right _ => rfl
    · cases x with
      | left w₁ =>
        cases y with
        | left w₂ =>
          rcases w₁ with ⟨_ | ⟨j₁⟩⟩ <;> rcases w₂ with ⟨_ | ⟨j₂⟩⟩
          · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
          · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
          · exfalso; rcases f.down.down.down with h | h <;> cases h
          · exact augCovCat_deg_le_zero_thin (by change (0 : ℤ) ≤ 0; omega)
              (by change (0 : ℤ) ≤ 0; omega) _ _
        | right _ =>
          rcases w₁ with ⟨_ | ⟨⟨j⟩⟩⟩
          · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
          · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            apply augCovCat_hom_ext
            have h1 : (pAug.map ((joinMapLeft wToPSub).map f)) =
                AsSmall.up.map (WithInitial.incl.map
                  (faceInclOfSubset (D₁ := {j}) (D₂ := Finset.univ)
                    (Finset.singleton_nonempty j) Finset.univ_nonempty
                    (Finset.subset_univ _))) ≫
                eqToHom (by
                  have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
                    rw [Finset.card_univ (α := Fin (n + 1)), Fintype.card_fin]; omega
                  change AsSmall.up.obj (WithInitial.of ⦋(Finset.univ : Finset (Fin (n + 1))).card - 1⦌) =
                    AsSmall.up.obj (WithInitial.of ⦋n⦌)
                  rw [hc]) := by
              dsimp only [pAug, psubToAug, joinMapLeft, wToPSub]
              have hne : (Join.left (⟨.vtx j⟩ : PSubCat.{u} S T s hS hT) :
                  Join (PSubCat.{u} S T s hS hT) PointCat.{u}) ≠ Join.left ⟨.bot⟩ := by
                intro h; cases h
              simp only [hne, ↓reduceDIte, eqToHom_refl, Category.id_comp]
            change (AsSmall.down).map (pAug.map ((joinMapLeft wToPSub).map f)) =
              WithInitial.incl.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j)
            rw [h1]
            have hMap : faceInclOfSubset (D₁ := {j}) (D₂ := Finset.univ)
                (Finset.singleton_nonempty j) Finset.univ_nonempty
                (Finset.subset_univ _) ≫
                eqToHom (by
                  have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
                    rw [Finset.card_univ (α := Fin (n + 1)), Fintype.card_fin]; omega
                  rw [hc]) = SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by
              rw [← faceSimplexMap_univ n, faceInclOfSubset_comp_faceSimplexMap, faceSimplexMap_singleton]
            rw [← hMap, WithInitial.incl.map_comp, AsSmall.down.map_comp]
            change WithInitial.incl.map _ ≫ (AsSmall.down).map (eqToHom _) =
              WithInitial.incl.map _ ≫ WithInitial.incl.map (eqToHom _)
            congr 1
            have hEq (a b : ℕ) (hab : a = b) :
                (AsSmall.down).map (eqToHom (congrArg (fun k ↦ AsSmall.up.obj (WithInitial.of ⦋k⦌)) hab) :
                  AsSmall.up.obj (WithInitial.of ⦋a⦌) ⟶ AsSmall.up.obj (WithInitial.of ⦋b⦌)) =
                WithInitial.incl.map (eqToHom (congrArg SimplexCategory.mk hab)) := by
              subst hab; rfl
            exact hEq _ _ (by rw [Finset.card_univ (α := Fin (n + 1)), Fintype.card_fin]; omega)
      | right px =>
        cases y with
        | left _ => exact (f : PEmpty).elim
        | right py =>
          have hp : px = py := ULift.ext (Subsingleton.elim _ _)
          subst hp
          have : Subsingleton ((Join.right px : Join (WideSpan (ULift.{u} (Fin (n + 1)))) PointCat.{u}) ⟶ Join.right px) := by
            change Subsingleton (Join.Hom _ _); unfold Join.Hom; infer_instance
          have h1 : f = 𝟙 _ := Subsingleton.elim _ _
          subst h1
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          rfl
  have hPrefixCone : simplicialJoinBifunctor.map (DiagramDecomposition.prefixInclusion F ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      qCone = wideSpanCocone V n := by
    dsimp only [qCone, qConeIndex, wideSpanCocone, wideSpanCoconeIndex]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← CategoryTheory.Functor.map_comp]
    change (simplicialJoinBifunctor.map ((DiagramDecomposition.prefixInclusion F ≫ φ) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫
      (rightConeNerveIso _).hom) ≫ nerveMap pAug = _
    rw [hPrefixPhi, Category.id_comp, rightConeNerveIso_natural, Category.assoc, nerveMap_comp, hWToAug]
  -- 2. Identify the 3 cone restrictions `coneMap F i ≫ q` with `wideSpanCocone V (|subset i| - 1)`.
  have hConeCol (i : SpanIdx.{u}) (hCi : IsColimitDiagram (wideSpanCocone V ((spanSubset S T s i).card - 1))) :
      IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ q) := by
    have hAux (D : Finset (Fin (n + 1))) (hD : D.Nonempty)
        (hEqD : D = spanSubset S T s i)
        (eLeft : nerve (WideSpan (ULift.{u} D)) ≅ (F.obj i).left)
        (hBase : eLeft.hom ≫ (F.obj i).hom = nerveMap (wideSpanSubIncl.{u} D))
        (hCD : IsColimitDiagram (wideSpanCocone V (D.card - 1))) :
        IsColimitDiagram (DiagramDecomposition.coneMap F i ≫ q) := by
      let eD : nerve (WideSpan (ULift.{u} (Fin (D.card - 1 + 1)))) ≅ (F.obj i).left :=
        nerveFunctor.mapIso (wideSpanFinIso D hD) ≪≫ eLeft
      let coneToPSub : Join (WideSpan (ULift.{u} D)) PointCat.{u} ⥤ PSubCat.{u} S T s hS hT :=
        { obj := fun x ↦
            match x with
            | Join.left w =>
              match w with
              | ⟨none⟩ => ⟨.bot⟩
              | ⟨some ⟨d⟩⟩ => ⟨.vtx d.val⟩
            | Join.right _ => ⟨.cone i⟩
          map := fun {x y} f ↦ homOfLE (by
            cases x with
            | left wx =>
              cases y with
              | left wy =>
                have hle : wx.val = none ∨ wx.val = wy.val := f.down.down.down
                rcases wx with ⟨_ | ⟨⟨x₁, hx₁⟩⟩⟩ <;> rcases wy with ⟨_ | ⟨⟨x₂, hx₂⟩⟩⟩
                · trivial
                · trivial
                · rcases hle with h | h <;> cases h
                · rcases hle with h | h
                  · cases h
                  · exact congrArg (fun z : ULift.{u} D ↦ z.down.val) (Option.some.inj h)
              | right _ =>
                rcases wx with ⟨_ | ⟨⟨x₁, hx₁⟩⟩⟩
                · trivial
                · change x₁ ∈ spanSubset S T s i; rw [← hEqD]; exact hx₁
            | right _ =>
              cases y with
              | left _ => exact (f : PEmpty).elim
              | right _ => exact le_rfl)
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      have hConePhi : simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          DiagramDecomposition.coneMap F i ≫ φ =
          (rightConeNerveIso (WideSpan (ULift.{u} D))).hom ≫ nerveMap coneToPSub := by
        apply (cancel_epi (rightConeNerveIso (WideSpan (ULift.{u} D))).inv).1
        rw [Iso.inv_hom_id_assoc]
        apply nerve_hom_ext_of_thin; apply ConcreteCategory.hom_ext; intro w
        have hw : w = nerveVertex (w.obj 0) :=
          nerveMap_to_thin_eq (fun t ↦ by have ht := Fin.eq_zero t; subst ht; rfl)
        have hInlIso : simplicialJoinInl (nerve (WideSpan (ULift.{u} D))) (Δ[0] : SSet.{u}) ≫
            (rightConeNerveIso (WideSpan (ULift.{u} D))).hom =
            nerveMap (Join.inclLeft (WideSpan (ULift.{u} D)) PointCat.{u}) := by
          dsimp only [rightConeNerveIso]
          rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
            LeanFormalizations.Quasicategories.nerveJoinIso_inl]
        have hInrIso : simplicialJoinInr (nerve (WideSpan (ULift.{u} D))) (Δ[0] : SSet.{u}) ≫
            (rightConeNerveIso (WideSpan (ULift.{u} D))).hom =
            SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
          dsimp only [rightConeNerveIso]
          rw [Iso.trans_hom, ← Category.assoc]
          change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
            LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
          rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
            LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointNerveIso_hom_eq, SSet.const_comp]
          rfl
        rcases h0 : w.obj 0 with x | p
        · have hw' : w = (simplicialJoinInl _ _ ≫ (rightConeNerveIso (WideSpan (ULift.{u} D))).hom).app (op ⦋0⦌)
              (nerveVertex x) := by rw [hInlIso, hw, h0]; rfl
          have hInv : (rightConeNerveIso (WideSpan (ULift.{u} D))).inv.app (op ⦋0⦌) w =
              (simplicialJoinInl _ _).app (op ⦋0⦌) (nerveVertex x) := by
            rw [hw']
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (rightConeNerveIso _).hom_inv_id (op ⦋0⦌)) _
          have hLMap : simplicialJoinInl (nerve (WideSpan (ULift.{u} D))) (Δ[0] : SSet.{u}) ≫
              simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              DiagramDecomposition.coneMap F i ≫ φ =
              nerveMap (wideSpanSubIncl.{u} D) ≫ nerveMap wToPSub := by
            rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
              Category.assoc eLeft.hom, ← Category.assoc (simplicialJoinInl _ _)]
            change eLeft.hom ≫ (simplicialRightConeDiagram.app (F.obj i).left ≫
              DiagramDecomposition.coneMap F i) ≫ φ = _
            rw [DiagramDecomposition.simplicialRightConeDiagram_coneMap, Category.assoc,
              ← Category.assoc eLeft.hom, hBase, hPrefixPhi]
          change (simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              DiagramDecomposition.coneMap F i ≫ φ).app (op ⦋0⦌)
              ((rightConeNerveIso (WideSpan (ULift.{u} D))).inv.app (op ⦋0⦌) w) = _
          rw [hInv]
          have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hLMap (op ⦋0⦌)) (nerveVertex x)
          change (simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              DiagramDecomposition.coneMap F i ≫ φ).app (op ⦋0⦌)
              ((simplicialJoinInl (nerve (WideSpan (ULift.{u} D))) (Δ[0] : SSet.{u})).app (op ⦋0⦌) (nerveVertex x)) = _ at hApp
          rw [hApp, hw, h0]
          rcases x with ⟨_ | ⟨⟨x', hx'⟩⟩⟩ <;>
          · apply nerveMap_to_thin_eq; intro t; have ht := Fin.eq_zero t; subst ht; rfl
        · have hp : p = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
          subst hp
          let u₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
          have hw' : w = (simplicialJoinInr _ _ ≫ (rightConeNerveIso (WideSpan (ULift.{u} D))).hom).app (op ⦋0⦌) u₀ := by
            rw [hInrIso, hw, h0]; rfl
          have hInv : (rightConeNerveIso (WideSpan (ULift.{u} D))).inv.app (op ⦋0⦌) w =
              (simplicialJoinInr _ _).app (op ⦋0⦌) u₀ := by
            rw [hw']
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (rightConeNerveIso _).hom_inv_id (op ⦋0⦌)) _
          have hRInr : (simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌)
              ((simplicialJoinInr (nerve (WideSpan (ULift.{u} D))) (Δ[0] : SSet.{u})).app (op ⦋0⦌) u₀) =
              simplicialRightConeVertex (F.obj i).left := by
            exact simplicialRightConeVertex_map eLeft.hom
          change φ.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F i).app (op ⦋0⦌)
              ((simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))).app (op ⦋0⦌)
                ((rightConeNerveIso (WideSpan (ULift.{u} D))).inv.app (op ⦋0⦌) w))) = _
          rw [hInv, hRInr, DiagramDecomposition.coneMap_vertex]
          dsimp only [φ, decompositionToPSub]
          rw [ssetToThinNerve_app_zero, hw, h0]
          rfl
      have hConeToAug : joinMapLeft (wideSpanFinIso D hD).hom.toFunctor ⋙
          coneToPSub ⋙ Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u} ⋙ pAug =
          wideSpanCoconeToAug (D.card - 1) := by
        subst hEqD
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
        · cases x with
          | left w => rcases w with ⟨_ | ⟨t⟩⟩ <;> rfl
          | right _ => rfl
        · cases x with
          | left w₁ =>
            cases y with
            | left w₂ =>
              rcases w₁ with ⟨_ | ⟨t₁⟩⟩ <;> rcases w₂ with ⟨_ | ⟨t₂⟩⟩
              · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
              · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
              · exfalso; rcases f.down.down.down with h | h <;> cases h
              · exact augCovCat_deg_le_zero_thin (by change (0 : ℤ) ≤ 0; omega)
                  (by change (0 : ℤ) ≤ 0; omega) _ _
            | right _ =>
              rcases w₁ with ⟨_ | ⟨t⟩⟩
              · exact augCovCat_hom_ext (WithInitial.starInitial.hom_ext _ _)
              · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                change pAug.map ((Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u}).map
                  (homOfLE (show (⟨.vtx (faceOrderIso (spanSubset S T s i) hD t.down).val⟩ :
                    PSubCat.{u} S T s hS hT) ≤ ⟨.cone i⟩ from
                    (faceOrderIso (spanSubset S T s i) hD t.down).property))) = _
                dsimp only [pAug, psubToAug, Join.inclLeft]
                have hne : (Join.left (⟨.vtx (faceOrderIso (spanSubset S T s i) hD t.down).val⟩ :
                    PSubCat.{u} S T s hS hT) : Join (PSubCat.{u} S T s hS hT) PointCat.{u}) ≠
                    Join.left ⟨.bot⟩ := by intro h; cases h
                simp only [hne, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
                exact congrArg (fun φ ↦ AsSmall.up.map (WithInitial.incl.map φ))
                  (faceInclOfSubset_singleton_eq_const hD t.down)
          | right px =>
            cases y with
            | left _ => exact (f : PEmpty).elim
            | right py =>
              have hp : px = py := ULift.ext (Subsingleton.elim _ _)
              subst hp
              have : Subsingleton ((Join.right px : Join (WideSpan (ULift.{u} (Fin ((spanSubset S T s i).card - 1 + 1)))) PointCat.{u}) ⟶ Join.right px) := by
                change Subsingleton (Join.Hom _ _); unfold Join.Hom; infer_instance
              have h1 : f = 𝟙 _ := Subsingleton.elim _ _
              subst h1
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
              rfl
      have hEqCone : simplicialJoinBifunctor.map (eD.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (DiagramDecomposition.coneMap F i ≫ q) = wideSpanCocone V (D.card - 1) := by
        dsimp only [q, qIndex, wideSpanCocone, wideSpanCoconeIndex, eD]
        rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        congr 1
        have hSplit : simplicialJoinBifunctor.map
            (((nerveFunctor.mapIso (wideSpanFinIso D hD)).hom ≫ eLeft.hom) ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
            simplicialJoinBifunctor.map (nerveMap (wideSpanFinIso D hD).hom.toFunctor ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
          rw [← CategoryTheory.Functor.map_comp]
          congr 1
        rw [hSplit]
        calc
          ((simplicialJoinBifunctor.map (nerveMap (wideSpanFinIso D hD).hom.toFunctor ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
            DiagramDecomposition.coneMap F i) ≫ φ ≫
            nerveMap (Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u} ⋙ pAug)
            = simplicialJoinBifunctor.map (nerveMap (wideSpanFinIso D hD).hom.toFunctor ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                (simplicialJoinBifunctor.map (eLeft.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                  DiagramDecomposition.coneMap F i ≫ φ) ≫
                nerveMap (Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u} ⋙ pAug) := by
              simp only [Category.assoc]
          _ = (simplicialJoinBifunctor.map (nerveMap (wideSpanFinIso D hD).hom.toFunctor ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                (rightConeNerveIso (WideSpan (ULift.{u} D))).hom) ≫
                nerveMap coneToPSub ≫
                nerveMap (Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u} ⋙ pAug) := by
              rw [hConePhi]; simp only [Category.assoc]
          _ = (rightConeNerveIso (WideSpan (ULift.{u} (Fin (D.card - 1 + 1))))).hom ≫
                nerveMap (wideSpanCoconeToAug (D.card - 1)) := by
              let fIso : WideSpan (ULift.{u} (Fin (D.card - 1 + 1))) ⥤ WideSpan (ULift.{u} D) :=
                (wideSpanFinIso D hD).hom.toFunctor
              change (simplicialJoinBifunctor.map (nerveMap fIso ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                (rightConeNerveIso (WideSpan (ULift.{u} D))).hom) ≫
                nerveMap coneToPSub ≫
                nerveMap (Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u} ⋙ pAug) = _
              rw [rightConeNerveIso_natural fIso, Category.assoc, nerveMap_comp, nerveMap_comp, hConeToAug]
      exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso eD.hom) (DiagramDecomposition.coneMap F i ≫ q)).2
        (by rwa [hEqCone])
    cases i with
    | mid =>
      refine hAux {s} (Finset.singleton_nonempty s) rfl (Iso.refl _) ?_ hCi
      rw [Iso.refl_hom, Category.id_comp]
      change nerveMap (wideSpanInclOfSubset.{u} (Finset.singleton_subset_iff.2 hS)) ≫
        nerveMap (wideSpanSubIncl.{u} S) = nerveMap (wideSpanSubIncl.{u} {s})
      rw [nerveMap_comp]; congr 1
      exact CategoryTheory.Functor.ext_of_iso
        (NatIso.ofComponents (fun w ↦ eqToIso (by rcases w with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rfl))
          (fun _ ↦ Subsingleton.elim _ _))
        (fun w ↦ by rcases w with ⟨_ | ⟨⟨x, hx⟩⟩⟩ <;> rfl)
    | left => exact hAux S ⟨s, hS⟩ rfl (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; rfl) hCi
    | right => exact hAux T ⟨s, hT⟩ rfl (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; rfl) hCi
  have hcMid : IsColimitDiagram (DiagramDecomposition.coneMap F .mid ≫ q) :=
    hConeCol .mid (by
      have hcard : (spanSubset S T s .mid).card - 1 = 0 := by simp [spanSubset]
      rw [hcard]; exact isColimitDiagram_wideSpanCocone_zero V)
  have hcLeft : IsColimitDiagram (DiagramDecomposition.coneMap F .left ≫ q) := hConeCol .left hColS
  have hcRight : IsColimitDiagram (DiagramDecomposition.coneMap F .right ≫ q) := hConeCol .right hColT
  -- 3. Apply HTT Proposition 4.4.2.2 (`isInfinityColimit_iff_isPushout_of_spanDecomposition`)!
  have hMain := isInfinityColimit_iff_isPushout_of_spanDecomposition hPush
    (DiagramDecomposition.prefixInclusion F ≫ q) q rfl hcMid hcLeft hcRight c
  have hLHS : IsInfinityColimit (DiagramDecomposition.prefixInclusion F ≫ q)
        ((simplicialUndercategoryChange (r := DiagramDecomposition.prefixInclusion F ≫ q) q
          (DiagramDecomposition.prefixInclusion F) (𝟙 C.op) (by rw [Category.comp_id])).app (op ⦋0⦌) c) ↔
      IsColimitDiagram (wideSpanCocone V n) := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    have hVal : (simplicialUndercategoryVertexEquiv (DiagramDecomposition.prefixInclusion F ≫ q)
        ((simplicialUndercategoryChange (r := DiagramDecomposition.prefixInclusion F ≫ q) q
          (DiagramDecomposition.prefixInclusion F) (𝟙 C.op) (by rw [Category.comp_id])).app (op ⦋0⦌) c)).val =
        wideSpanCocone V n := by
      rw [local_simplicialUndercategoryVertexEquiv_change]
      dsimp only [c]
      rw [Equiv.apply_symm_apply, Category.comp_id]
      exact hPrefixCone
    rw [hVal]
  -- 4. Identify the RHS (`spanHornInclusion hPush ≫ q` with cocone `c`) with `faceSquareDiagram`.
  have hRHS : IsInfinityColimit (spanHornInclusion hPush ≫ q)
        ((simplicialUndercategoryChange (r := spanHornInclusion hPush ≫ q) q
          (spanHornInclusion hPush) (𝟙 C.op) (by simp)).app (op ⦋0⦌) c) ↔
      IsLimitDiagram (SimplicialObjectRestriction.faceSquareDiagram V.forget S T s hInter) := by
    rw [isInfinityColimit_iff_isColimitDiagram,
      ← isLimitDiagram_mySquare_iff_faceSquareDiagram V.forget S T s hInter hS hT,
      isLimitDiagram_iff_isColimitDiagram_opposite]
    have hVal : (simplicialUndercategoryVertexEquiv (spanHornInclusion hPush ≫ q)
        ((simplicialUndercategoryChange (r := spanHornInclusion hPush ≫ q) q
          (spanHornInclusion hPush) (𝟙 C.op) (by simp)).app (op ⦋0⦌) c)).val =
        simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qCone := by
      rw [local_simplicialUndercategoryVertexEquiv_change]
      dsimp only [c]
      rw [Equiv.apply_symm_apply, Category.comp_id]
    rw [hVal]
    let eFC : (nerve SimplicialObjectRestriction.FaceCospan.{u}).op ≅ (Λ[2, 0] : SSet.{u}) :=
      (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).symm ≪≫
        nerveFunctor.mapIso faceCospanOpIsoSpanIdx ≪≫ nerveSpanIsoHorn20
    have hOpSq : oppositeLimitConeDiagram
          (mySquareIndexMap S T s hS hT ≫ SimplicialObjectRestriction.diagram V.forget Δ[n]) =
        simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qCone := by
      let spanToPSub : SpanIdx.{u} ⥤ PSubCat.{u} S T s hS hT :=
        { obj := fun i ↦ ⟨.cone i⟩
          map := fun f ↦ homOfLE f.down.down
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      have hNervePhi : DiagramDecomposition.nerveInclusion F ≫ φ = nerveMap spanToPSub := by
        apply nerve_hom_ext_of_thin; apply ConcreteCategory.hom_ext; intro x
        change φ.app (op ⦋0⦌) ((DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) x) = _
        dsimp only [φ, decompositionToPSub]
        rw [ssetToThinNerve_app_zero]
        apply nerveMap_to_thin_eq; intro t; have ht := Fin.eq_zero t; subst ht; rfl
      let simplexToAugCov : AsSmall.{u} SimplexCategory ⥤ AugCovCat.{u} :=
        AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up
      let H : (Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})ᵒᵖ ⥤ AugCovCat.{u} :=
        mySquareData.{u} S T s hS hT ⋙ SimplicialObjectRestriction.ordinalProjection Δ[n] ⋙ simplexToAugCov
      have hHEq : H = faceSquareOpToSpanCone ⋙ joinMapLeft spanToPSub ⋙ pAug := by
        refine CategoryTheory.Functor.ext (fun x ↦ ?_) (fun {x y} f ↦ ?_)
        · obtain ⟨x'⟩ := x
          cases x' with
          | left _ => rfl
          | right cx => rfl
        · obtain ⟨x'⟩ := x; obtain ⟨y'⟩ := y
          cases x' with
          | left px =>
            cases y' with
            | left py =>
              have hp : px = py := ULift.ext (Subsingleton.elim _ _)
              subst hp
              have hf : f = 𝟙 _ := Subsingleton.elim _ _
              subst hf
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
              rfl
            | right _ => exact (f.unop : PEmpty).elim
          | right cx =>
            cases y' with
            | left px =>
              have hpx : px = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
              subst hpx
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              have hPre : ((CategoryOfSimplices.toComma Δ[n]).map ((mySquareData.{u} S T s hS hT).map f)).left =
                  faceSimplexMap (spanSubset S T s (faceCospanOpToSpanIdx.obj (op cx)))
                    (spanSubset_nonempty hS hT _) := by
                rw [CategoryOfSimplices.toComma_map_left]
                exact SSet.stdSimplex.fullyFaithful.preimage_map _
              change AsSmall.up.map (WithInitial.incl.map
                ((CategoryOfSimplices.toComma Δ[n]).map ((mySquareData.{u} S T s hS hT).map f)).left) =
                pAug.map (Join.edge (C := PSubCat.{u} S T s hS hT) (D := PointCat.{u})
                  ⟨.cone (faceCospanOpToSpanIdx.obj (op cx))⟩ (ULift.up (0 : Fin 1)))
              rw [hPre]
              dsimp only [pAug, psubToAug]
              have hne : (Join.left (⟨.cone (faceCospanOpToSpanIdx.obj (op cx))⟩ : PSubCat.{u} S T s hS hT) :
                  Join (PSubCat.{u} S T s hS hT) PointCat.{u}) ≠ Join.left ⟨.bot⟩ := by
                intro h; cases h
              simp only [hne, ↓reduceDIte, eqToHom_refl, Category.id_comp]
              have hMap : faceInclOfSubset (D₁ := spanSubset S T s (faceCospanOpToSpanIdx.obj (op cx)))
                  (D₂ := Finset.univ)
                  (spanSubset_nonempty hS hT (faceCospanOpToSpanIdx.obj (op cx)))
                  Finset.univ_nonempty (Finset.subset_univ _) ≫
                  eqToHom (by
                    have hc : (Finset.univ : Finset (Fin (n + 1))).card - 1 = n := by
                      rw [Finset.card_univ (α := Fin (n + 1)), Fintype.card_fin]; omega
                    rw [hc]) =
                  faceSimplexMap (spanSubset S T s (faceCospanOpToSpanIdx.obj (op cx)))
                    (spanSubset_nonempty hS hT _) := by
                rw [← faceSimplexMap_univ n, faceInclOfSubset_comp_faceSimplexMap]
              apply augCovCat_hom_ext
              change WithInitial.incl.map _ =
                (AsSmall.down (C := AugmentedSimplexCategory)).map (AsSmall.up.map (WithInitial.incl.map _) ≫ eqToHom _)
              rw [← hMap, WithInitial.incl.map_comp, AsSmall.down.map_comp]
              change WithInitial.incl.map _ ≫ WithInitial.incl.map (eqToHom _) =
                WithInitial.incl.map _ ≫ (AsSmall.down (C := AugmentedSimplexCategory)).map (eqToHom _)
              congr 1
              have hEq (a b : ℕ) (hab : a = b) :
                  WithInitial.incl.map (eqToHom (congrArg SimplexCategory.mk hab)) =
                  (AsSmall.down).map (eqToHom (congrArg (fun k ↦ AsSmall.up.obj (WithInitial.of ⦋k⦌)) hab) :
                    AsSmall.up.obj (WithInitial.of ⦋a⦌) ⟶ AsSmall.up.obj (WithInitial.of ⦋b⦌)) := by
                subst hab; rfl
              exact hEq ((Finset.univ : Finset (Fin (n + 1))).card - 1) n
                (by rw [Finset.card_univ (α := Fin (n + 1)), Fintype.card_fin]; omega)
            | right cy =>
              simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
              have hPre : ((CategoryOfSimplices.toComma Δ[n]).map ((mySquareData.{u} S T s hS hT).map f)).left =
                  faceInclOfSubset (spanSubset_nonempty hS hT (faceCospanOpToSpanIdx.obj (op cx)))
                    (spanSubset_nonempty hS hT (faceCospanOpToSpanIdx.obj (op cy)))
                    (spanSubset_mono hS hT (faceCospanOpToSpanIdx.map f.unop.down.op).down.down) := by
                rw [CategoryOfSimplices.toComma_map_left]
                exact SSet.stdSimplex.fullyFaithful.preimage_map _
              change AsSmall.up.map (WithInitial.incl.map
                ((CategoryOfSimplices.toComma Δ[n]).map ((mySquareData.{u} S T s hS hT).map f)).left) =
                pAug.map ((Join.inclLeft (PSubCat.{u} S T s hS hT) PointCat.{u}).map
                  (homOfLE (show (⟨.cone (faceCospanOpToSpanIdx.obj (op cx))⟩ : PSubCat.{u} S T s hS hT) ≤
                    ⟨.cone (faceCospanOpToSpanIdx.obj (op cy))⟩ from (faceCospanOpToSpanIdx.map f.unop.down.op).down.down)))
              rw [hPre]
              dsimp only [pAug, psubToAug, Join.inclLeft]
              have hne : (Join.left (⟨.cone (faceCospanOpToSpanIdx.obj (op cx))⟩ : PSubCat.{u} S T s hS hT) :
                  Join (PSubCat.{u} S T s hS hT) PointCat.{u}) ≠ Join.left ⟨.bot⟩ := by
                intro h; cases h
              simp only [hne, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
      -- Simplify the LHS using `V.forget = simplicialObjectAugmentationInclusion ≫ V` and `nerveMap_op_comp_nerveOpIso_hom`.
      let FaceSq := Join PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}
      have hSqProj : (nerveOpIso FaceSqᵒᵖ).hom ≫
          SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT)) ≫
          SimplicialObjectRestriction.projection Δ[n] ≫
          simplicialObjectAugmentationInclusion =
          nerveMap H.op := by
        rw [simplicialObjectAugmentationInclusion_eq]
        change (nerveOpIso FaceSqᵒᵖ).hom ≫
          SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT)) ≫
          SSet.opFunctor.map (nerveMap (SimplicialObjectRestriction.ordinalProjection Δ[n])) ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).inv ≫ nerveMap simplexToAugCov.op = _
        rw [← Category.assoc (SSet.opFunctor.map (nerveMap (mySquareData _ _ _ _ _))),
          ← SSet.opFunctor.map_comp, nerveMap_comp, ← Category.assoc (SSet.opFunctor.map _)]
        have hNatInv : SSet.opFunctor.map (nerveMap (mySquareData S T s hS hT ⋙
            SimplicialObjectRestriction.ordinalProjection Δ[n])) ≫
            (nerveOpIso (AsSmall.{u} SimplexCategory)).inv =
            (nerveOpIso FaceSqᵒᵖ).inv ≫
            nerveMap (mySquareData S T s hS hT ⋙ SimplicialObjectRestriction.ordinalProjection Δ[n]).op := by
          rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
        rw [hNatInv, ← Category.assoc (nerveOpIso FaceSqᵒᵖ).hom, Iso.hom_inv_id_assoc, nerveMap_comp]
        rfl
      have hOpIndex : (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
          SSet.opFunctor.map (mySquareIndexMap S T s hS hT ≫
            SimplicialObjectRestriction.projection Δ[n] ≫ simplicialObjectAugmentationInclusion) =
          simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          qConeIndex ≫ augOpIso.inv := by
        dsimp only [mySquareIndexMap]
        rw [Category.assoc, Category.assoc, Category.assoc, hSqProj,
          nerveMap_comp, SSet.opFunctor.map_comp, ← Category.assoc]
        let Fsq : FaceSq ⥤ AugCovCat.{u}ᵒᵖ := (opOpEquivalence FaceSq).inverse ⋙ H.op
        have hFlip : SSet.opFunctor.map (nerveMap Fsq) =
            (nerveOpIso FaceSq).inv ≫ nerveMap H ≫ augOpIso.inv := by
          symm
          rw [← Category.assoc (nerveOpIso FaceSq).inv, Iso.comp_inv_eq]
          have hNatInv : SSet.opFunctor.map (nerveMap Fsq) ≫ (nerveOpIso AugCovCat.{u}ᵒᵖ).inv =
              (nerveOpIso FaceSq).inv ≫ nerveMap Fsq.op := by
            rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
          dsimp only [augOpIso]
          rw [← Category.assoc, hNatInv, Category.assoc, nerveMap_comp]
          rfl
        change (simplicialLeftConeOpIso _).inv ≫
          SSet.opFunctor.map (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
          SSet.opFunctor.map (nerveMap Fsq) = _
        rw [hFlip, hHEq, ← nerveMap_comp, ← nerveMap_comp]
        -- Compare the maps `simplicialJoin (nerve FaceCospan).op Δ[0] ⟶ nerve (Join SpanIdx PointCat)`!
        let eSpan : (nerve SimplicialObjectRestriction.FaceCospan.{u}).op ≅ nerve SpanIdx.{u} :=
          (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).symm ≪≫
            nerveFunctor.mapIso faceCospanOpIsoSpanIdx
        let αL : simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ⟶
            nerve (Join SpanIdx.{u} PointCat.{u}) :=
          (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
            SSet.opFunctor.map (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
            (nerveOpIso FaceSq).inv ≫ nerveMap faceSquareOpToSpanCone
        let αRIso : simplicialJoin (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≅
            nerve (Join SpanIdx.{u} PointCat.{u}) :=
          simplicialJoinBifunctor.mapIso (eSpan.prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫
            rightConeNerveIso SpanIdx.{u}
        have hα : αL = αRIso.hom := by
          have hInlR : simplicialJoinInl _ _ ≫ αRIso.hom =
              eSpan.hom ≫ nerveMap (Join.inclLeft SpanIdx.{u} PointCat.{u}) := by
            dsimp only [αRIso, rightConeNerveIso]
            rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc]
            change ((LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (eSpan.hom ×ₘ 𝟙 _)) ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
            rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc eSpan.hom,
              LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp,
              Category.assoc eSpan.hom, LeanFormalizations.Quasicategories.nerveJoinIso_inl]
          have hInrR : simplicialJoinInr _ _ ≫ αRIso.hom =
              SSet.const (nerveVertex (Join.right (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
            dsimp only [αRIso, rightConeNerveIso]
            rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc]
            change ((LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (eSpan.hom ×ₘ 𝟙 _)) ≫
              LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (stdSimplex.isoNerve.{u} 0).hom)) ≫
              (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
            rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
              LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc,
              LeanFormalizations.Quasicategories.nerveJoinIso_inr, pointNerveIso_hom_eq, SSet.const_comp]
            rfl
          have hInlL : simplicialJoinInl _ _ ≫ αL = simplicialJoinInl _ _ ≫ αRIso.hom := by
            have h1 := simplicialLeftConeOpIso_inv_diagram (nerve SimplicialObjectRestriction.FaceCospan.{u})
            have h2 : simplicialLeftConeDiagram.app (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
                (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom =
                nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}) := by
              dsimp only [leftConeNerveIso]
              rw [Iso.trans_hom, ← Category.assoc]
              change (LeanFormalizations.Quasicategories.simplicialJoinInr _ _ ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
                (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
              rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp,
                LeanFormalizations.Quasicategories.nerveJoinIso_inr]
            dsimp only [αL]
            rw [← Category.assoc (simplicialJoinInl _ _)]
            change (simplicialRightConeDiagram.app (nerve SimplicialObjectRestriction.FaceCospan.{u}).op ≫
              (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv) ≫ _ = _
            rw [h1, ← Category.assoc, ← SSet.opFunctor.map_comp, h2, ← Category.assoc]
            have hNatInv : SSet.opFunctor.map (nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u})) ≫
                (nerveOpIso FaceSq).inv =
                (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
                nerveMap (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op := by
              rw [Iso.comp_inv_eq, Category.assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]
            rw [hNatInv, Category.assoc, hInlR]
            dsimp only [eSpan]
            rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, nerveMap_comp]
            change (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫ _ =
              (nerveOpIso SimplicialObjectRestriction.FaceCospan.{u}).inv ≫
                nerveMap faceCospanOpToSpanIdx ≫ nerveMap (Join.inclLeft _ _)
            rw [nerveMap_comp]
            have hEqF : (Join.inclRight PointCat.{u} SimplicialObjectRestriction.FaceCospan.{u}).op ⋙
                faceSquareOpToSpanCone =
                faceCospanOpToSpanIdx ⋙ Join.inclLeft SpanIdx.{u} PointCat.{u} :=
              CategoryTheory.Functor.ext_of_iso
                (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)) (fun _ ↦ rfl)
            rw [hEqF]
          have hInrL : simplicialJoinInr _ _ ≫ αL = simplicialJoinInr _ _ ≫ αRIso.hom := by
            have h1 : simplicialJoinInr (nerve SimplicialObjectRestriction.FaceCospan.{u}).op (Δ[0] : SSet.{u}) ≫
                (simplicialLeftConeOpIso _).inv =
                (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
                  SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u})) := by
              rw [Iso.comp_inv_eq]
              dsimp only [simplicialLeftConeOpIso]
              rw [Iso.trans_hom, Category.assoc, ← Category.assoc (SSet.opFunctor.map _)]
              change _ = (SSet.stdSimplex.opIso.{u} ⦋0⦌).inv ≫
                (SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl _ _) ≫
                  (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ _).hom) ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.stdSimplex.opIso.{u} ⦋0⦌).hom)
              rw [LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl,
                LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]
              rfl
            have h2 : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve SimplicialObjectRestriction.FaceCospan.{u}) ≫
                (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom =
                SSet.const (nerveVertex (Join.left (ULift.up (0 : Fin 1) : PointCat.{u}))) := by
              dsimp only [leftConeNerveIso]
              rw [Iso.trans_hom, ← Category.assoc]
              change (LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
                LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ 𝟙 _)) ≫
                (LeanFormalizations.Quasicategories.nerveJoinIso.{u, u} _ _).inv = _
              rw [LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc,
                LeanFormalizations.Quasicategories.nerveJoinIso_inl, pointNerveIso_hom_eq, SSet.const_comp]
              rfl
            rw [hInrR]
            dsimp only [αL]
            rw [← Category.assoc (simplicialJoinInr _ _), h1, Category.assoc,
              ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp, h2]
            apply nerve_hom_ext_of_thin; apply ConcreteCategory.hom_ext; intro w
            let v0 : (nerve FaceSq) _⦋0⦌ := nerveVertex (Join.left (ULift.up (0 : Fin 1)))
            have hconst : (SSet.opFunctor.map (SSet.const v0 : (Δ[0] : SSet.{u}) ⟶ _) :
                (Δ[0] : SSet.{u}).op ⟶ _) = SSet.const (SSet.opObjEquiv.symm v0) := by
              apply NatTrans.ext; funext ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro y; rfl
            rw [hconst, SSet.const_comp, SSet.comp_const]
            apply nerveMap_to_thin_eq; intro t; have ht := Fin.eq_zero t; subst ht
            change faceSquareOpToSpanCone.obj (((nerveOpIso FaceSq).inv.app (op ⦋0⦌) (SSet.opObjEquiv.symm v0)).obj 0) = _
            rw [nerveOpIso_inv_app]; rfl
          apply (cancel_epi αRIso.inv).1
          rw [Iso.inv_hom_id]
          apply nerve_hom_ext_of_thin; apply ConcreteCategory.hom_ext; intro w
          have hw : w = nerveVertex (w.obj 0) :=
            nerveMap_to_thin_eq (fun t ↦ by have ht := Fin.eq_zero t; subst ht; rfl)
          rcases h0 : w.obj 0 with x | p
          · have hwL : w = (simplicialJoinInl _ _ ≫ αRIso.hom).app (op ⦋0⦌) (eSpan.inv.app (op ⦋0⦌) (nerveVertex x)) := by
              rw [hInlR]
              change w = (nerveMap (Join.inclLeft _ _)).app (op ⦋0⦌) (eSpan.hom.app (op ⦋0⦌) (eSpan.inv.app (op ⦋0⦌) (nerveVertex x)))
              rw [Iso.inv_hom_id_app_apply, hw, h0]; rfl
            have hInvW : αRIso.inv.app (op ⦋0⦌) w = (simplicialJoinInl _ _).app (op ⦋0⦌) (eSpan.inv.app (op ⦋0⦌) (nerveVertex x)) := by
              rw [hwL]; exact ConcreteCategory.congr_hom (NatTrans.congr_app αRIso.hom_inv_id (op ⦋0⦌)) _
            change αL.app (op ⦋0⦌) (αRIso.inv.app (op ⦋0⦌) w) = w
            rw [hInvW]
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app hInlL (op ⦋0⦌)) _).trans hwL.symm
          · have hp : p = ULift.up (0 : Fin 1) := ULift.ext (Subsingleton.elim _ _)
            subst hp
            let u₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
            have hwR : w = (simplicialJoinInr _ _ ≫ αRIso.hom).app (op ⦋0⦌) u₀ := by
              rw [hInrR, hw, h0]; rfl
            have hInvW : αRIso.inv.app (op ⦋0⦌) w = (simplicialJoinInr _ _).app (op ⦋0⦌) u₀ := by
              rw [hwR]; exact ConcreteCategory.congr_hom (NatTrans.congr_app αRIso.hom_inv_id (op ⦋0⦌)) _
            change αL.app (op ⦋0⦌) (αRIso.inv.app (op ⦋0⦌) w) = w
            rw [hInvW]
            exact (ConcreteCategory.congr_hom (NatTrans.congr_app hInrL (op ⦋0⦌)) u₀).trans hwR.symm
        have hLeftEq : (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
            SSet.opFunctor.map (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
            (nerveOpIso FaceSq).inv ≫
            (nerveMap faceSquareOpToSpanCone ≫ nerveMap (joinMapLeft spanToPSub) ≫ nerveMap pAug) ≫ augOpIso.inv =
            αRIso.hom ≫ nerveMap (joinMapLeft spanToPSub) ≫ nerveMap pAug ≫ augOpIso.inv := by
          dsimp only [αL] at hα
          rw [← hα]
          simp only [Category.assoc]
        change (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
          SSet.opFunctor.map (leftConeNerveIso SimplicialObjectRestriction.FaceCospan.{u}).hom ≫
          (nerveOpIso FaceSq).inv ≫
          (nerveMap faceSquareOpToSpanCone ≫ nerveMap (joinMapLeft spanToPSub) ≫ nerveMap pAug) ≫ augOpIso.inv = _
        rw [hLeftEq]
        have hCancelHorn : eFC.hom ≫ spanHornInclusion hPush ≫ φ = eSpan.hom ≫ nerveMap spanToPSub := by
          dsimp only [eFC, eSpan, spanHornInclusion]
          rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc,
            Iso.hom_inv_id_assoc, hNervePhi, ← Category.assoc]
          rfl
        have hRHSComp : simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
            simplicialJoinBifunctor.map (eSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (nerveMap spanToPSub ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
            ← CategoryTheory.Functor.map_comp]
          congr 1
          exact Prod.ext hCancelHorn (by simp)
        dsimp only [qConeIndex]
        change αRIso.hom ≫ nerveMap (joinMapLeft spanToPSub) ≫ nerveMap pAug ≫ augOpIso.inv =
          simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
            (simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (rightConeNerveIso (PSubCat.{u} S T s hS hT)).hom ≫ nerveMap pAug) ≫ augOpIso.inv
        symm
        calc
          simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
              (simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                (rightConeNerveIso (PSubCat.{u} S T s hS hT)).hom ≫ nerveMap pAug) ≫ augOpIso.inv
            = (simplicialJoinBifunctor.map (eFC.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                simplicialJoinBifunctor.map (spanHornInclusion hPush ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                simplicialJoinBifunctor.map (φ ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫
              (rightConeNerveIso (PSubCat.{u} S T s hS hT)).hom ≫ nerveMap pAug ≫ augOpIso.inv := by
              simp only [Category.assoc]
          _ = simplicialJoinBifunctor.map (eSpan.hom ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                (simplicialJoinBifunctor.map (nerveMap spanToPSub ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
                  (rightConeNerveIso (PSubCat.{u} S T s hS hT)).hom) ≫
                nerveMap pAug ≫ augOpIso.inv := by
              rw [hRHSComp]; simp only [Category.assoc]
          _ = αRIso.hom ≫ nerveMap (joinMapLeft spanToPSub) ≫ nerveMap pAug ≫ augOpIso.inv := by
              rw [rightConeNerveIso_natural spanToPSub]
              dsimp only [αRIso]
              simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
                Category.assoc]
      change (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv ≫
        SSet.opFunctor.map (mySquareIndexMap S T s hS hT ≫
          SimplicialObjectRestriction.projection Δ[n] ≫ V.forget) = _
      rw [AugmentedSimplicialObjectIn.forget_eq, ← Category.assoc (SimplicialObjectRestriction.projection Δ[n]),
        ← Category.assoc (mySquareIndexMap S T s hS hT), SSet.opFunctor.map_comp,
        ← Category.assoc (simplicialLeftConeOpIso (nerve SimplicialObjectRestriction.FaceCospan.{u})).inv, hOpIndex]
      dsimp only [qCone, augmentedOpDiag]
      simp only [Category.assoc]
    rw [hOpSq]
    exact isColimitDiagram_restrict_iff (isCofinal_of_isIso eFC.hom) _
  exact (hLHS.symm.trans hMain).trans hRHS

/-- **HTT Proposition 6.1.2.11.** An augmented simplicial object `V : N(Δ_+)ᵒᵖ ⟶ C` in an
∞-category `C` is a Čech nerve (a pointwise right Kan extension of its restriction to
`N(Δ_+^{≤ 0})ᵒᵖ`) if and only if:
1. its underlying simplicial object `V.forget` is a groupoid object (`IsGroupoidObject V.forget`), and
2. its restriction to the degree-`≤ 1` square `V₁ → V₀, V₀ → V_{-1}` is a pullback square in `C`
   (`IsLimitDiagram (augmentationPullbackSquare V)`). -/
theorem isCechNerve_iff {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) :
    IsCechNerve V ↔
      IsGroupoidObject V.forget ∧ IsLimitDiagram (augmentationPullbackSquare V) := by
  rw [isCechNerve_iff_forall_wideSpanCocone]
  constructor
  · intro hAll
    have hAllZero (m : ℕ) : IsColimitDiagram (wideSpanCocone V m) := by
      cases m with
      | zero => exact isColimitDiagram_wideSpanCocone_zero V
      | succ k => exact hAll (k + 1) (by omega)
    refine ⟨fun n S T s hUnion hInter ↦ ?_,
      (isLimitDiagram_augmentationPullbackSquare_iff V).2 (hAll 1 le_rfl)⟩
    exact (isColimitDiagram_wideSpanCocone_iff_faceSquare V S T s hUnion hInter
      (hAllZero (S.card - 1)) (hAllZero (T.card - 1))).1 (hAllZero n)
  · rintro ⟨hGpd, hSq1⟩ n hn
    induction n with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => exact (isLimitDiagram_augmentationPullbackSquare_iff V).1 hSq1
      | succ m =>
        -- Decompose `[m + 2]` as `S = {0, …, m + 1}` (`|S| - 1 = m + 1`) and
        -- `T = {m + 1, m + 2}` (`|T| - 1 = 1`), intersecting at `s = m + 1`.
        let s : Fin (m + 3) := Fin.castSucc (Fin.last (m + 1))
        let top : Fin (m + 3) := Fin.last (m + 2)
        have hsNe : s ≠ top := Fin.ne_of_lt (Fin.castSucc_lt_last _)
        let S : Finset (Fin (m + 3)) := Finset.univ.erase top
        let T : Finset (Fin (m + 3)) := {s, top}
        have hUnion : S ∪ T = Finset.univ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, iff_true, S, T]
          by_cases hx : x = top
          · right; right; exact hx
          · left; exact hx
        have hInter : S ∩ T = {s} := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, S, T]
          constructor
          · rintro ⟨hxTop, rfl | rfl⟩
            · rfl
            · exact absurd rfl hxTop
          · rintro rfl
            exact ⟨hsNe, Or.inl rfl⟩
        have hCardS : S.card - 1 = m + 1 := by
          have h1 : S.card = m + 2 := by
            dsimp only [S]
            rw [Finset.card_erase_of_mem (Finset.mem_univ top), Finset.card_univ, Fintype.card_fin]
            omega
          omega
        have hCardT : T.card - 1 = 1 := by
          have h1 : T.card = 2 := by
            dsimp only [T]
            rw [Finset.card_pair hsNe]
          omega
        have hColS : IsColimitDiagram (wideSpanCocone V (S.card - 1)) := by
          rw [hCardS]; exact ih (by omega)
        have hColT : IsColimitDiagram (wideSpanCocone V (T.card - 1)) := by
          rw [hCardT]; exact (isLimitDiagram_augmentationPullbackSquare_iff V).1 hSq1
        exact (isColimitDiagram_wideSpanCocone_iff_faceSquare V S T s hUnion hInter hColS hColT).2
          (hGpd (m + 2) S T s hUnion hInter)

/-!
## Remark 6.1.2.13, Definition 6.1.2.14, and Remark 6.1.2.15
-/

/-- Augmented extensions of a simplicial object `U : N(Δ)ᵒᵖ ⟶ C` correspond canonically to
vertices of the undercategory `C_{U/}` via `augmentedSimplicialObjectConeEquiv C`. -/
@[expose] def geometricRealizationVertexEquiv {C : SSet.{u}} (U : SimplicialObjectIn C) :
    { V : AugmentedSimplicialObjectIn C // V.forget = U } ≃ (simplicialUndercategory U) _⦋0⦌ where
  toFun V :=
    (simplicialUndercategoryVertexEquiv U).symm
      ⟨augmentedSimplicialObjectConeEquiv C V.val, by
        rw [augmentedSimplicialObjectConeEquiv_inl, V.property]⟩
  invFun c :=
    ⟨(augmentedSimplicialObjectConeEquiv C).symm (simplicialUndercategoryVertexEquiv U c).val, by
      rw [← augmentedSimplicialObjectConeEquiv_inl, Equiv.apply_symm_apply]
      exact (simplicialUndercategoryVertexEquiv U c).property⟩
  left_inv V := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv c := by
    apply (simplicialUndercategoryVertexEquiv U).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]

/-- Unfolding formula for `geometricRealizationVertexEquiv` in terms of
`simplicialUndercategoryVertexEquiv` and `augmentedSimplicialObjectConeEquiv`. -/
theorem geometricRealizationVertexEquiv_apply {C : SSet.{u}} (U : SimplicialObjectIn C)
    (V : { V : AugmentedSimplicialObjectIn C // V.forget = U }) :
    (simplicialUndercategoryVertexEquiv U (geometricRealizationVertexEquiv U V)).val =
      augmentedSimplicialObjectConeEquiv C V.val := by
  dsimp only [geometricRealizationVertexEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]

/-- Unfolding formula for `(geometricRealizationVertexEquiv U).symm`. -/
theorem geometricRealizationVertexEquiv_symm_apply {C : SSet.{u}} (U : SimplicialObjectIn C)
    (c : (simplicialUndercategory U) _⦋0⦌) :
    ((geometricRealizationVertexEquiv U).symm c).val =
      (augmentedSimplicialObjectConeEquiv C).symm (simplicialUndercategoryVertexEquiv U c).val :=
  rfl

/-- An augmented extension `V` of `U` is a geometric realization (`IsGeometricRealization U V`)
if and only if its corresponding vertex of `C_{U/}` is a colimit of `U`. -/
theorem isGeometricRealization_iff_isInfinityColimit {C : SSet.{u}}
    (U : SimplicialObjectIn C) (V : AugmentedSimplicialObjectIn C) (hV : V.forget = U) :
    IsGeometricRealization U V ↔
      IsInfinityColimit U (geometricRealizationVertexEquiv U ⟨V, hV⟩) := by
  rw [isInfinityColimit_iff_isColimitDiagram]
  dsimp only [geometricRealizationVertexEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hV, h⟩⟩

/-- Existence of a geometric realization of `U` is equivalent to existence of a colimit of `U` in
the undercategory `C_{U/}`. -/
theorem exists_isGeometricRealization_iff_exists_isInfinityColimit {C : SSet.{u}}
    (U : SimplicialObjectIn C) :
    (∃ V : AugmentedSimplicialObjectIn C, IsGeometricRealization U V) ↔
      ∃ c : (simplicialUndercategory U) _⦋0⦌, IsInfinityColimit U c := by
  constructor
  · rintro ⟨V, hReal⟩
    exact ⟨geometricRealizationVertexEquiv U ⟨V, hReal.1⟩,
      (isGeometricRealization_iff_isInfinityColimit U V hReal.1).1 hReal⟩
  · rintro ⟨c, hc⟩
    let V := (geometricRealizationVertexEquiv U).symm c
    refine ⟨V.val, (isGeometricRealization_iff_isInfinityColimit U V.val V.property).2 ?_⟩
    simpa [V] using hc

/-- **HTT Remark 6.1.2.13.** The full subcategory of `C_{U/}` spanned by the geometric
realizations (colimit extensions) of `U : N(Δ)ᵒᵖ ⟶ C`. -/
abbrev geometricRealizations {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (simplicialUndercategory U).Subcomplex :=
  fullSubcategory (simplicialUndercategory U) (infinityColimits U)

/-- **HTT Remark 6.1.2.13.** The simplicial set of geometric realizations of `U` is empty if and
only if `U` admits no geometric realization. -/
theorem geometricRealizations_eq_bot_iff {C : SSet.{u}} (U : SimplicialObjectIn C) :
    geometricRealizations U = ⊥ ↔ ¬ ∃ V : AugmentedSimplicialObjectIn C, IsGeometricRealization U V := by
  rw [geometricRealizations, fullSubcategory_infinityColimits_eq_bot_iff,
    exists_isGeometricRealization_iff_exists_isInfinityColimit]

/-- **HTT Remark 6.1.2.13.** If a simplicial object `U` admits a geometric realization, then its
geometric realization is determined up to contractible ambiguity: `geometricRealizations U` is a
Kan complex whose terminal map is a trivial Kan fibration. -/
theorem geometricRealizations_contractibleKan {C : SSet.{u}} {U : SimplicialObjectIn C}
    (h : ∃ V : AugmentedSimplicialObjectIn C, IsGeometricRealization U V) :
    SSet.KanComplex (geometricRealizations U : SSet.{u}) ∧
      trivialKanFibrations (terminal.from (geometricRealizations U : SSet.{u})) :=
  fullSubcategory_infinityColimits_contractibleKan
    ((exists_isGeometricRealization_iff_exists_isInfinityColimit U).1 h)

/-- **HTT Remark 6.1.2.13.** For any simplicial object `U` in any simplicial set `C`, the space of
geometric realizations of `U` is either empty or a contractible Kan complex. -/
theorem geometricRealizations_eq_bot_or_contractibleKan {C : SSet.{u}}
    (U : SimplicialObjectIn C) :
    geometricRealizations U = ⊥ ∨
      (SSet.KanComplex (geometricRealizations U : SSet.{u}) ∧
        trivialKanFibrations (terminal.from (geometricRealizations U : SSet.{u}))) :=
  fullSubcategory_infinityColimits_eq_bot_or_contractibleKan U

/-- **HTT Definition 6.1.2.14.** A simplicial object `U : N(Δ)ᵒᵖ ⟶ C` is an *effective groupoid*
if it extends to a colimit diagram (geometric realization) `V : N(Δ_+)ᵒᵖ ⟶ C` that is a Čech
nerve. -/
@[expose] def IsEffectiveGroupoid {C : SSet.{u}} (U : SimplicialObjectIn C) : Prop :=
  ∃ V : AugmentedSimplicialObjectIn C, IsGeometricRealization U V ∧ IsCechNerve V

/-- Definitional unfolding of `IsEffectiveGroupoid`. -/
theorem isEffectiveGroupoid_iff {C : SSet.{u}} (U : SimplicialObjectIn C) :
    IsEffectiveGroupoid U ↔
      ∃ V : AugmentedSimplicialObjectIn C, IsGeometricRealization U V ∧ IsCechNerve V :=
  Iff.rfl

/-- **HTT Remark 6.1.2.15.** Every effective groupoid in an ∞-category `C` is a groupoid object,
directly from characterization (2) of HTT Proposition 6.1.2.11 (`isCechNerve_iff`). -/
theorem IsEffectiveGroupoid.isGroupoidObject {C : SSet.{u}} [C.Quasicategory]
    {U : SimplicialObjectIn C} (hU : IsEffectiveGroupoid U) :
    IsGroupoidObject U := by
  rcases hU with ⟨V, ⟨rfl, _⟩, hCech⟩
  exact ((isCechNerve_iff V).1 hCech).1

private theorem isIso_homMk_const_edge {K C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) (e : K _⦋1⦌) :
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' ((SSet.const x : K ⟶ C).app (op ⦋1⦌) e))) := by
  have hMap : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
    ext i; exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  have hDeg : (SSet.const x : K ⟶ C).app (op ⦋1⦌) e = C.σ 0 x := by
    change C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = C.map (SimplexCategory.σ 0).op x
    rw [hMap]
  have hAux : ∀ {y z : C _⦋0⦌} (hy : y = x) (hz : z = x) (ed : SSet.Edge y z),
      ed.edge = C.σ 0 x → IsIso (SSet.HomotopyCategory.homMk ed) := by
    intro y z hy hz ed hed
    subst hy; subst hz
    have hEq : ed = SSet.Edge.id z := by
      ext; exact hed
    rw [hEq, SSet.HomotopyCategory.homMk_id]
    infer_instance
  refine hAux ?_ ?_ _ hDeg
  · rw [hDeg]; exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ (X := C) (i := 0)) x
  · rw [hDeg]; exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self (X := C) (i := 0)) x

/-- Every constant augmented simplicial object in an ∞-category `C` is a Čech nerve. -/
theorem isCechNerve_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsCechNerve (SSet.const x : AugmentedSimplicialObjectIn C) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  rw [isCechNerve_iff_forall_wideSpanCocone]
  intro n _
  have hInit : IsInitial (⟨none⟩ : WideSpan (ULift.{u} (Fin (n + 1)))) :=
    IsInitial.ofUniqueHom (fun _ ↦ homOfLE (Or.inl rfl)) (fun _ _ ↦ Subsingleton.elim _ _)
  have hWC : IsWeaklyContractible (nerve (WideSpan (ULift.{u} (Fin (n + 1))))) :=
    isWeaklyContractible_nerve_of_isInitial hInit
  have hEq : wideSpanCocone (SSet.const x : AugmentedSimplicialObjectIn C) n =
      SSet.const (SSet.opObjEquiv.symm x) := by
    dsimp only [wideSpanCocone, augmentedOpDiag]
    have hOp : SSet.opFunctor.map (SSet.const x : AugmentedSimplicialObjectIn C) =
        SSet.const (SSet.opObjEquiv.symm x) := by
      apply NatTrans.ext; funext ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro _; rfl
    rw [hOp, SSet.comp_const, SSet.comp_const]
  rw [hEq]
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
    (SSet.const (SSet.opObjEquiv.symm x)) (fun e ↦ isIso_homMk_const_edge _ e)
    (SSet.const (SSet.opObjEquiv.symm x)) (SSet.comp_const _ _)).2
    (fun e ↦ isIso_homMk_const_edge _ e)

/-- Every constant simplicial object in an ∞-category `C` is a groupoid object. -/
theorem isGroupoidObject_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsGroupoidObject (SSet.const x : SimplicialObjectIn C) := by
  let V : AugmentedSimplicialObjectIn C := SSet.const x
  have hForget : V.forget = SSet.const x := by
    rw [AugmentedSimplicialObjectIn.forget_eq, SSet.comp_const]
  rw [← hForget]
  exact ((isCechNerve_iff V).1 (isCechNerve_const x)).1

/-- Every constant simplicial object in an ∞-category `C` is an effective groupoid, witnessed by
the constant augmented simplicial object. -/
theorem isEffectiveGroupoid_const {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    IsEffectiveGroupoid (SSet.const x : SimplicialObjectIn C) := by
  let V : AugmentedSimplicialObjectIn C := SSet.const x
  refine ⟨V, ⟨by rw [AugmentedSimplicialObjectIn.forget_eq, SSet.comp_const], ?_⟩,
    isCechNerve_const x⟩
  have hInit : IsInitial (op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    IsInitial.ofUniqueHom
      (fun y ↦ (AsSmall.up.map (SimplexCategory.isTerminalZero.from (AsSmall.down.obj y.unop))).op)
      (fun y f ↦ by
        apply Quiver.Hom.unop_inj
        exact congrArg AsSmall.up.map (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hWCNerve : IsWeaklyContractible (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) :=
    isWeaklyContractible_nerve_of_isInitial hInit
  have hWC : IsWeaklyContractible (simplexCategoryNerve.{u}).op := by
    have hIso : (simplexCategoryNerve.{u}).op ≅ nerve (AsSmall.{u} SimplexCategory)ᵒᵖ :=
      (nerveOpIso (AsSmall.{u} SimplexCategory)).symm
    exact (isWeaklyContractible_iff_of_iso hIso).2 hWCNerve
  rw [augmentedSimplicialObjectConeEquiv_apply, SSet.comp_const]
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hWC
    (SSet.const x) (fun e ↦ isIso_homMk_const_edge x e)
    (SSet.const x) (SSet.comp_const _ _)).2
    (fun e ↦ isIso_homMk_const_edge x e)

end

end HigherToposTheory
