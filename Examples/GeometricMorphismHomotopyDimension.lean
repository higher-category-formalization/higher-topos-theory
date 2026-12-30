module

import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations.TerminalCriterion
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter7.SheafLimits

/-!
# Examples for HTT Definition 7.2.1.6 and Lemma 7.2.1.7

1. The identity of `spaces` has homotopy dimension exactly `0`: at most `0`, and not at most `-1`.
2. The ∞-topos of presheaves on the empty simplicial set is trivial. Its geometric morphism to
   `spaces` has homotopy dimension `≤ -1`. The direct image takes every object to a contractible
   space, so it raises every finite connectivity by one.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheoryExamples.GeometricMorphismHomotopyDimension

noncomputable section

/-- An ∞-category isomorphic to an ∞-category of presheaves is an ∞-topos. -/
theorem isInfinityTopos_of_iso {C : SSet.{0}} [C.Quasicategory] {X : SSet.{1}} [X.Quasicategory]
    (i : printedPresheaves C ≅ X) : IsInfinityTopos.{0, 1} X := by
  let e : PresheafAmbient.presheaves.{0, 1} C ≅ X :=
    (uliftFunctorSelfIso.{1} (printedPresheaves C) : _ ≅ printedPresheaves C) ≪≫ i
  refine ⟨C, inferInstance, e.hom, e.inv, isQuasicategoryLeftAdjoint_of_iso e, ?_,
    isLeftExact_of_isIso e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    let j : PresheafAmbient.presheaves.{0, 1} C ≅ printedPresheaves C := uliftFunctorSelfIso.{1} _
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      obtain ⟨c, hc, hCol⟩ := exists_colimitDiagram_functorSpaces (d ≫ j.hom)
      change simplicialRightCone K ⟶ printedPresheaves C at c
      change simplicialRightConeDiagram.app K ≫ c = d ≫ j.hom at hc
      refine ⟨c ≫ j.inv, ?_, (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso j.inv) c).2 hCol⟩
      rw [← Category.assoc, hc, Category.assoc, j.hom_inv_id, Category.comp_id]
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

/-! ### The identity of `spaces` -/

private local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

private theorem spacesTopos : IsInfinityTopos.{0, 1} spaces.{0} :=
  isInfinityTopos_of_iso presheaves.pointIso

/-- The identity geometric morphism of `spaces`. -/
def identity : GeometricMorphism.{0, 1} spaces.{0} spaces.{0} where
  sourceTopos := spacesTopos
  targetTopos := spacesTopos
  pushforward := 𝟙 _
  inverseImage := 𝟙 _
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{0})
  leftExact := isLeftExact_of_isIso (𝟙 _)

-- The identity of `spaces` has homotopy dimension exactly `0`.
example : identity.HasHomotopyDimensionLE 0 ∧ ¬ identity.HasHomotopyDimensionLE ⊥ := by
  obtain ⟨t, ht⟩ := exists_isFinal_spaces.{0}
  exact ⟨(identity.hasHomotopyDimensionLE_iff ht 0).2 (hasHomotopyDimensionLE_zero_spaces ht),
    fun h ↦ not_hasHomotopyDimensionLE_bot_spaces ht
      ((identity.hasHomotopyDimensionLE_iff ht ⊥).1 h)⟩

/-! ### The trivial ∞-topos -/

/-- The empty simplicial set. -/
abbrev Empty : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

private theorem quasicategory_empty : Empty.Quasicategory :=
  ⟨fun _ i σ₀ h₀ _ ↦
    (((horn.ι i 0 h₀.ne) ≫ σ₀).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).elim⟩

private abbrev EmptyIndex : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Empty.op

/-- Presheaves on the empty simplicial set form a point. -/
private def emptyPresheaves : printedPresheaves Empty ≅ Δ[0] := by
  have h (K : SSet.{1}) (f g : EmptyIndex ⊗ K ⟶ spaces.{0}) : f = g := by
    ext n x
    exact x.1.down.elim
  let d : EmptyIndex ⟶ spaces.{0} :=
    { app := fun n ↦ ↾fun x ↦ x.down.elim
      naturality := fun m _ _ ↦ by ext x; exact x.down.elim }
  exact
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := SSet.const (functionSpaceVertexEquiv EmptyIndex spaces.{0} d)
      hom_inv_id := (ihom.adjunction EmptyIndex).homEquiv _ _ |>.symm.injective (h _ _ _)
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }

private theorem trivialTopos : IsInfinityTopos.{0, 1} (Δ[0] : SSet.{1}) :=
  have := quasicategory_empty
  have := quasicategory_stdSimplex.{1} 0
  isInfinityTopos_of_iso emptyPresheaves

/-- Every cone in the trivial ∞-topos is a limit cone. -/
private theorem isLimitDiagram_point {K : SSet.{1}}
    (q : simplicialJoin (Δ[0] : SSet.{1}) K ⟶ Δ[0]) : IsLimitDiagram q := by
  let : (printedPresheaves Empty).Quasicategory := functorSimplicialSet_quasicategory _ _
  have := quasicategory_stdSimplex.{1} 0
  have h : IsLimitDiagram (q ≫ emptyPresheaves.inv) :=
    isLimitDiagram_functor_of_pointwise _ fun a ↦ a.down.elim
  exact (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso emptyPresheaves.inv) q).1 h

private theorem isFinal_point (x : (Δ[0] : SSet.{1}) _⦋0⦌) : IsFinal (Δ[0] : SSet.{1}) x :=
  have := quasicategory_stdSimplex.{1} 0
  (isFinal_iff_constCone x).2 (isLimitDiagram_point _)

private abbrev toPoint : spaces.{0} ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private abbrev finalSpace : (Δ[0] : SSet.{1}) ⟶ spaces.{0} :=
  SSet.const (spaces.ofKan onePointSpace)

/-- A final object is right adjoint to the projection to the point. -/
private theorem toPoint_leftAdjoint : IsQuasicategoryLeftAdjoint toPoint finalSpace := by
  have := quasicategory_stdSimplex.{1} 0
  have : (Δ[0] : SSet.{1}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hp := MarkedSSet.isCartesianFibration_toPoint spaces.{0}
  let : InnerFibration toPoint := hp.innerFibration
  refine isQuasicategoryLeftAdjoint_of_fiberFinalSection
    ((isCartesianFibration_iff_isCocartesianFibration_of_kanComplex (p := toPoint)).1 hp)
    finalSpace (stdSimplex.isTerminalObj₀.hom_ext _ _) fun x hx ↦ ?_
  let d : (Δ[0] : SSet.{1}) ⟶ Δ[0] := SSet.const x
  let : IsIso d := by
    rw [stdSimplex.isTerminalObj₀.hom_ext d (𝟙 _)]
    infer_instance
  let e := asIso (pullback.fst toPoint d)
  have h := isFinal_onePointSpace.{0}.map_iso e.symm
  have he : e.inv.app (op ⦋0⦌) (spaces.ofKan onePointSpace) =
      strictFiberVertex toPoint (finalSpace.app (op ⦋0⦌) x) hx := by
    apply ((isIso_iff_bijective (e.hom.app (op ⦋0⦌))).1 inferInstance).1
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) _).trans ?_
    exact (strictFiberVertex_fst toPoint _ hx).symm
  exact he ▸ h

/-- The geometric morphism from the trivial ∞-topos to `spaces`. Its direct image is the inclusion
of a final object. -/
def trivial : GeometricMorphism.{0, 1} (Δ[0] : SSet.{1}) spaces.{0} where
  sourceTopos := trivialTopos
  targetTopos := spacesTopos
  pushforward := finalSpace
  inverseImage := toPoint
  adjunction := toPoint_leftAdjoint
  leftExact := by
    have := quasicategory_stdSimplex.{1} 0
    exact isLeftExact_of_preservesFinalObjects_and_pullbackSquares
      (fun K hK p ↦ presheaves.finiteColimits_opSpaces.exists_colimitDiagram
        ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff K).2 hK) p)
      (fun _ _ ↦ isFinal_point _) (fun _ _ ↦ isLimitDiagram_point _)

-- The trivial ∞-topos has homotopy dimension `≤ -1`.
example : trivial.HasHomotopyDimensionLE ⊥ :=
  (trivial.hasHomotopyDimensionLE_iff (isFinal_point (stdSimplex.obj₀Equiv.symm 0)) ⊥).2
    fun x _ _ ↦
      let ⟨p, h₁, h₀⟩ := (isFinal_point x).exists_hom (stdSimplex.obj₀Equiv.symm 0)
      ⟨Edge.mk p h₁ h₀⟩

end

end HigherToposTheoryExamples.GeometricMorphismHomotopyDimension
