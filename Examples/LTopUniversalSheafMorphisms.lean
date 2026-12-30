module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter4.FiniteProductDiagrams
import HigherToposTheory.Chapter5.ClassifiedRightExactness
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ToposShape.PointInitiality

/-!
# Concrete positive and negative witnesses on mounted `LTop` (`LTopUniversalSheafMorphisms`)

This example file uses narrow imports only (never `import HigherToposTheory`) and exercises the
mounted `LTop` / `LargeUniverseToposSheaves` formalization of HTT Notation `6.3.5.19`, Definition
`6.3.5.22`, and Remark `6.3.5.23` at a symbolic universe `u`:

1. **Positive mounted-`LTop` sheaf witness (HTT Notation `6.3.5.19`)**:
   `constFinalLTopFunctor.{u} : LTop.{u} ⟶ spaces.{u + 1}` (constant at `onePointSpace.{u + 1}`)
   satisfies `IsLTopSheaf.{u}` (`isLTopSheaf_constFinal`), lifts to a vertex
   `constFinalLTopSheaf.{u}` of `lTopSheaves.{u}`, and satisfies classifier-choice invariance
   (`example_classifier_invariance`) via `isLTopSheaf_iff_of_classifier`.
2. **Negative mounted-`LTop` sheaf control (HTT Notation `6.3.5.19`)**:
   `constEmptyLTopFunctor.{u} : LTop.{u} ⟶ spaces.{u + 1}` (constant at `discreteKan PEmpty.{u + 2}`)
   fails `IsLTopSheaf.{u}` (`not_isLTopSheaf_constEmpty`) because restricting along
   `etaleSliceFunctor isInfinityTopos_spaces.{u}` fails to preserve the empty limit in
   `(U spaces.{u})ᵒᵖ`.
3. **Moving non-identity geometric morphism and certified base-change comparison (HTT Definition `6.3.5.22`)**:
   We instantiate `etaleSliceFunctor`, `isLTopMorphism_arrowSliceMap`, `etaleSliceComparison`,
   `classifies_etaleSliceComparison`, `areHomotopic_etaleSliceComparison`, `lTopSheafRestriction`,
   `isLeftExact_lTopSheafRestriction`, `lTopDirectImageComparison`, `lTopDirectImageComparison_h_ι`,
   `uncurry_lTopDirectImageComparison_h_ι`, `lTopBaseChangeComparisonHomotopy`,
   `lTopBaseChangeComparison` (`_zero`, `_one`, `_adjunct`),
   `areHomotopic_lTopBaseChangeComparison_of_functorCategory_eq`,
   `isPullbackSquare_inducedLTopSquare_iff_of_areHomotopic`, and `inducedLTopSquare` (`_top`,
   `_bottom`) on both the identity geometric morphism of `spaces.{u}` and the non-identity slice
   geometric morphism `sliceToSpacesGeometricMorphism : spacesOverBool.{u} ⟶ spaces.{u}` obtained
   from `isInfinityTopos_targetEvalFiber` and `IsInfinityTopos.nonempty_geometricMorphism_to_spaces`.
4. **HTT Remark `6.3.5.23` closure witnesses on `lTopSheaves.{u}`**:
   We invoke `isUniversalLTopSheafMorphism_const`, `isUniversalLTopSheafMorphism_of_isEquivalence`,
   `isUniversalLTopSheafMorphism_comp`, `isUniversalLTopSheafMorphism_left_iff_outer_of_right`,
   `isUniversalLTopSheafMorphism_of_comp_right`, `isUniversalLTopSheafMorphism_of_pullback`,
   `isUniversalLTopSheafMorphism_of_pullback_vertical`, and
   `isPullbackStableArrowClass_universalLTopSheafMorphisms`.
5. **Moving non-identity relative Cartesian correspondence witness**:
   For the non-identity slice geometric morphism `sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces`,
   we use `relSlicePhi` (`relSlicePhi_fst`, `relSlicePhi_snd`) and `flipTensorOpIso` and verify
   `isCartesianFibration_relCorrProj`, `relCorrPullbackZeroIso`, `relCorrPullbackOneIso`,
   `relCorrVertexFiberZeroIso`, and `relCorrVertexFiberOneIso`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms
open HigherToposTheory.LTopUniversalSheafMorphisms
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.Examples.LTopUniversalSheafMorphisms

universe u

noncomputable section

/-! ### 1. Positive mounted-`LTop` sheaf witness (HTT Notation 6.3.5.19) -/

/-- The constant functor `LTop.{u} ⟶ spaces.{u + 1}` at the terminal space `onePointSpace`. -/
def constFinalLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan onePointSpace.{u + 1})

/-- `constFinalLTopFunctor` is a sheaf on mounted `LTop.{u}`. -/
theorem isLTopSheaf_constFinal : IsLTopSheaf.{u} constFinalLTopFunctor.{u} := by
  intro i K _ q hq
  dsimp only [restrictToTopos]
  have hcomp : etaleSliceFamily.{u} i ≫ constFinalLTopFunctor.{u} =
      SSet.const (spaces.ofKan onePointSpace.{u + 1}) :=
    SSet.comp_const _ _
  rw [hcomp]
  exact preservesSmallLimits_const_of_isFinal.{u, u + 2}
    (isFinal_onePointSpace.{u + 1}) q hq

/-- The terminal sheaf as an object of `lTopSheaves.{u} = Shv̂(LTopᵒᵖ)`. -/
def constFinalLTopSheaf : (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} constFinalLTopFunctor.{u},
    (mem_lTopSheaves_obj_zero.{u} _).2 (by
      rw [Equiv.symm_apply_apply]
      exact isLTopSheaf_constFinal.{u})⟩

/-- Classifier-choice invariance (`isLTopSheaf_iff_of_classifier`): for any functor
`χ : (U spaces.{u})ᵒᵖ ⟶ LTop.{u}` classifying `targetEval spaces.{u}`, `χ ≫ constFinalLTopFunctor`
preserves `u`-small limits. -/
theorem example_classifier_invariance
    (χ : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).op ⟶ (LTop.{u} : SSet.{u + 2}))
    (hχ : ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (targetEval spaces.{u}))
      (oppositeOfClassifier (χ ≫ LTop.{u}.ι))) :
    UniversalToposSheafMorphisms.PreservesSmallLimits.{u} (χ ≫ constFinalLTopFunctor.{u}) :=
  (isLTopSheaf_iff_of_classifier.{u} constFinalLTopFunctor.{u}).1
    isLTopSheaf_constFinal.{u} spaces.{u} isInfinityTopos_spaces.{u} χ hχ

/-! ### 2. Negative mounted-`LTop` sheaf control (HTT Notation 6.3.5.19) -/

/-- The constant functor `LTop.{u} ⟶ spaces.{u + 1}` at the empty Kan complex `discreteKan PEmpty`. -/
def constEmptyLTopFunctor : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  SSet.const (spaces.ofKan (discreteKan PEmpty.{u + 2}))

private theorem isFinal_of_iso_local {X Y : SSet.{u + 2}} (e : X ≅ Y) {x : X _⦋0⦌}
    (hx : IsFinal X x) : IsFinal Y (e.hom.app (op ⦋0⦌) x) := by
  intro n f hf
  obtain ⟨g, hg⟩ := hx n (f ≫ e.inv) (by
    change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) (boundaryLastVertex n)) = x
    rw [hf]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x)
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Negative control on mounted `LTop.{u}`: `constEmptyLTopFunctor` is **not** an `LTop`-sheaf,
because its restriction to `(U spaces.{u})ᵒᵖ` fails to preserve the empty limit. -/
theorem not_isLTopSheaf_constEmpty : ¬ IsLTopSheaf.{u} constEmptyLTopFunctor.{u} := by
  intro hSheaf
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have hLim : UniversalToposSheafMorphisms.PreservesSmallLimits.{u}
      (etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ constEmptyLTopFunctor.{u}) :=
    hSheaf ⟨spaces.{u}, isInfinityTopos_spaces.{u}⟩
  let K : SSet.{u + 2} := (⊥ : (Δ[0] : SSet.{u + 2}).Subcomplex)
  have hKInit : Limits.IsInitial K := SSet.Subcomplex.isInitialBot
  have hEmptySmall : FunctorToTypes.Small.{u} K := fun d ↦ by
    have : IsEmpty (K.obj d) := ⟨fun x ↦ x.2⟩
    exact Small.mk' (Equiv.equivPEmpty.{u + 1} (K.obj d))
  obtain ⟨y, hy⟩ := exists_isFinal_spaces_op.{u}
  let eOp : U.obj spaces.{u}.op ≅ (U.obj spaces.{u}).op :=
    { hom := { app := fun _ ↦ ↾fun x ↦ opObjEquiv.symm (ULift.up (opObjEquiv x.down)) }
      inv := { app := fun _ ↦ ↾fun x ↦ ULift.up (opObjEquiv.symm (opObjEquiv x).down) }
      hom_inv_id := by ext d ⟨x⟩; rfl
      inv_hom_id := by ext d x; rfl }
  have hyLift : IsFinal (U.obj spaces.{u}.op) (ULift.up y) :=
    (isFinal_ulift_iff.{u + 1, u + 2} (x := y)).2 hy
  have hyU : IsFinal (U.obj spaces.{u}).op (eOp.hom.app (op ⦋0⦌) (ULift.up y)) :=
    isFinal_of_iso_local eOp hyLift
  let q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (U.obj spaces.{u}).op :=
    SSet.const (eOp.hom.app (op ⦋0⦌) (ULift.up y))
  have hq : IsLimitDiagram q :=
    (isLimitDiagram_iff_isFinal_of_isInitial hKInit q).2 (by
      dsimp only [q]
      rw [SSet.comp_const, SSet.yonedaEquiv_const]
      exact hyU)
  have hqImg : IsLimitDiagram
      (q ≫ etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ constEmptyLTopFunctor.{u}) :=
    hLim (K := K) q hq
  have hEmptyFinal : IsFinal spaces.{u + 1} (spaces.ofKan (discreteKan PEmpty.{u + 2})) := by
    have h := (isLimitDiagram_iff_isFinal_of_isInitial hKInit
      (q ≫ etaleSliceFunctor isInfinityTopos_spaces.{u} ≫ constEmptyLTopFunctor.{u})).1 hqImg
    simpa only [constEmptyLTopFunctor, SSet.comp_const, SSet.yonedaEquiv_const] using h
  obtain ⟨iso⟩ := ToposShape.nonempty_iso_of_isFinal (isFinal_onePointSpace.{u + 1}) hEmptyFinal
  obtain ⟨e, -⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom iso.hom
  let φ : onePointSpace.{u + 1}.obj ⟶ (discreteKan PEmpty.{u + 2}).obj :=
    (eqToHom (by
        change onePointSpace.{u + 1} = spaces.vertexEquiv (spaces.ofKan onePointSpace.{u + 1})
        rw [spaces.vertexEquiv_ofKan]) ≫
      spacesHom e ≫
      eqToHom (by
        change spaces.vertexEquiv (spaces.ofKan (discreteKan PEmpty.{u + 2})) =
          discreteKan PEmpty.{u + 2}
        rw [spaces.vertexEquiv_ofKan])).hom
  exact PEmpty.elim (φ.app (op ⦋0⦌) PUnit.unit)

/-! ### 3. Moving non-identity geometric morphism & base-change comparison (HTT Definition 6.3.5.22) -/

/-- The non-trivial slice ∞-topos `spaces_{/Bool}` over `spaces.{u}`. -/
def spacesOverBool : SSet.{u + 1} :=
  fixedTargetArrowFiber (SSet.const (spaces.ofKan (discreteKan (ULift.{u} Bool))))

/-- `spacesOverBool` is an ∞-topos in universe `u` (HTT Prop. 6.3.5.1). -/
theorem isInfinityTopos_spacesOverBool : IsInfinityTopos.{u, u + 1} spacesOverBool.{u} :=
  isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u}
    (spaces.ofKan (discreteKan (ULift.{u} Bool)))

/-- A non-identity geometric morphism `spaces_{/Bool} ⟶ spaces.{u}`. -/
def sliceToSpacesGeometricMorphism :
    GeometricMorphism.{u, u + 1} spacesOverBool.{u} spaces.{u} :=
  (isInfinityTopos_spacesOverBool.{u}.nonempty_geometricMorphism_to_spaces).some

/-- Positive witness exercising `isLTopMorphism_arrowSliceMap` on the non-identity geometric
morphism `sliceToSpacesGeometricMorphism` at the object `onePointSpace`. -/
theorem example_isLTopMorphism_arrowSliceMap :
    IsLTopMorphism.{u}
      (SliceAdjunction.arrowSliceMap
        (SSet.const (spaces.ofKan onePointSpace.{u}))
        sliceToSpacesGeometricMorphism.{u}.inverseImage) :=
  isLTopMorphism_arrowSliceMap sliceToSpacesGeometricMorphism.{u}
    (SSet.const (spaces.ofKan onePointSpace.{u}))

/-- Positive witness exercising `lTopSheafRestriction`, `isLeftExact_lTopSheafRestriction`,
`etaleSliceComparison`, `classifies_etaleSliceComparison`, `areHomotopic_etaleSliceComparison`,
`lTopDirectImageComparison`, `lTopDirectImageComparison_h_ι`,
`uncurry_lTopDirectImageComparison_h_ι`, `lTopBaseChangeComparisonHomotopy`,
`lTopBaseChangeComparison` (`_zero`, `_one`, `_adjunct`),
`areHomotopic_lTopBaseChangeComparison_of_functorCategory_eq`,
`isPullbackSquare_inducedLTopSquare_iff_of_areHomotopic`, and `inducedLTopSquare` (`_top`,
`_bottom`) on both the identity geometric morphism of `spaces.{u}` and the non-identity
geometric morphism `sliceToSpacesGeometricMorphism`. -/
theorem example_mounted_base_change_comparisons :
    let f := sliceToSpacesGeometricMorphism.{u}
    let fId := geometricMorphismId isInfinityTopos_spaces.{u}
    let c := SSet.const constFinalLTopSheaf.{u}
    IsLeftExact (lTopSheafRestriction.{u} isInfinityTopos_spaces.{u}) ∧
    IsLeftExact (lTopSheafRestriction.{u} isInfinityTopos_spacesOverBool.{u}) ∧
    ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (relCorrProj (pullback.snd (targetEval spacesOverBool.{u}) f.inverseImage) (relSlicePhi f)))
      (oppositeOfClassifier
        (((flipTensorOpIso spaces.{u}).inv ≫ (etaleSliceComparison.{u} f).h) ≫ LTop.{u}.ι)) ∧
    AreHomotopic (etaleSliceComparison.{u} f).h (etaleSliceComparison.{u} f).h ∧
    uncurry ((lTopDirectImageComparison.{u} f).h ≫ (largeSheaves.{u} spaces.{u}).ι) =
      lift
        (lift (fst (((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).op)
            ((lTopSheaves.{u} : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2})))
          (snd _ _ ≫ snd _ _) ≫ (etaleSliceComparison.{u} f).h)
        (snd _ _ ≫ fst _ _ ≫ lTopSheaves.{u}.ι) ≫
      (ihom.ev (LTop.{u} : SSet.{u + 2})).app spaces.{u + 1} ∧
    SSet.ι₀ ≫ lTopBaseChangeComparison.{u} fId =
      lTopSheafRestriction.{u} isInfinityTopos_spaces.{u} ≫
        (largeGeometricMorphism.{u} fId).inverseImage ∧
    SSet.ι₁ ≫ lTopBaseChangeComparison.{u} f =
      lTopSheafRestriction.{u} f.sourceTopos ∧
    SSet.ι₀ ≫ inducedLTopSquare.{u} f c =
      c ≫ lTopSheafRestriction.{u} f.targetTopos ≫ (largeGeometricMorphism.{u} f).inverseImage ∧
    SSet.ι₁ ≫ inducedLTopSquare.{u} f c =
      c ≫ lTopSheafRestriction.{u} f.sourceTopos ∧
    (IsPullbackSquare ((c ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ lTopBaseChangeComparison.{u} f) ↔
      IsPullbackSquare ((c ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ (lTopBaseChangeComparisonHomotopy.{u} f).h)) := by
  intro f fId c
  have hCls := classifies_etaleSliceComparison.{u} f
  have hUniq := areHomotopic_etaleSliceComparison.{u} f (etaleSliceComparison.{u} f) hCls
  have _ := lTopDirectImageComparison_h_ι.{u} f
  obtain ⟨ε, hFunEq, -, -⟩ := lTopBaseChangeComparison_adjunct.{u} f
  have hHomθ := areHomotopic_lTopBaseChangeComparison_of_functorCategory_eq.{u} f ε hFunEq hFunEq
  exact ⟨isLeftExact_lTopSheafRestriction.{u} isInfinityTopos_spaces.{u},
   isLeftExact_lTopSheafRestriction.{u} isInfinityTopos_spacesOverBool.{u},
   hCls, hUniq, uncurry_lTopDirectImageComparison_h_ι.{u} f,
   lTopBaseChangeComparison_zero.{u} fId,
   lTopBaseChangeComparison_one.{u} f,
   inducedLTopSquare_top.{u} f c,
   inducedLTopSquare_bottom.{u} f c,
   isPullbackSquare_inducedLTopSquare_iff_of_areHomotopic.{u} hHomθ c⟩

/-! ### 4. HTT Remark 6.3.5.23 closure witnesses on mounted `lTopSheaves.{u}` -/

/-- The identity morphism on `constFinalLTopSheaf` is universal in `Shv̂(LTopᵒᵖ)`, and for every
geometric morphism `f : Y ⟶ X` its induced square `inducedLTopSquare f` is a pullback square in
`largeSheaves Y`. -/
theorem example_constFinal_universal :
    IsUniversalLTopSheafMorphism.{u} (SSet.const constFinalLTopSheaf.{u}) ∧
      ∀ (X Y : SSet.{u + 1}) (f : GeometricMorphism.{u, u + 1} Y X),
        IsPullbackSquare (inducedLTopSquare.{u} f (SSet.const constFinalLTopSheaf.{u})) := by
  have h := isUniversalLTopSheafMorphism_const.{u} constFinalLTopSheaf.{u}
  exact ⟨h, (isUniversalLTopSheafMorphism_iff.{u} _).1 h⟩

/-- Concrete closure witnesses on mounted `lTopSheaves.{u}` for all three clauses of HTT Remark
`6.3.5.23` (equivalences, composition + left cancellation, and pullback stability in both
orientations) plus `IsPullbackStableArrowClass`. -/
theorem example_remark_6_3_5_23_closures
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hα : IsEquivalenceEdge α)
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hfirst : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (2 : Fin 3) ≫ σ))
    (hsecond : IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (0 : Fin 3) ≫ σ))
    (sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (lTopSheaves.{u} : SSet.{u + 2}))
    (hsq : IsPullbackSquare sq)
    (hbot : IsUniversalLTopSheafMorphism.{u} (SSet.ι₁ ≫ sq))
    (hright : IsUniversalLTopSheafMorphism.{u} (leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ sq)) :
    IsUniversalLTopSheafMorphism.{u} α ∧
    IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (1 : Fin 3) ≫ σ) ∧
    IsUniversalLTopSheafMorphism.{u} (stdSimplex.δ (2 : Fin 3) ≫ σ) ∧
    IsUniversalLTopSheafMorphism.{u} (SSet.ι₀ ≫ sq) ∧
    IsUniversalLTopSheafMorphism.{u} (leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ sq) ∧
    IsPullbackStableArrowClass
      (show Set ((Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) from
        {β | IsUniversalLTopSheafMorphism.{u} β}) := by
  have heq := isUniversalLTopSheafMorphism_of_isEquivalence.{u} hα
  have hcomp := isUniversalLTopSheafMorphism_comp.{u} σ hfirst hsecond
  have hleft := isUniversalLTopSheafMorphism_of_comp_right.{u} σ hsecond hcomp
  have _ := (isUniversalLTopSheafMorphism_left_iff_outer_of_right.{u} σ hsecond).2 hcomp
  exact ⟨heq, hcomp, hleft,
    isUniversalLTopSheafMorphism_of_pullback.{u} hsq hbot,
    isUniversalLTopSheafMorphism_of_pullback_vertical.{u} hsq hright,
    isPullbackStableArrowClass_universalLTopSheafMorphisms.{u}⟩

/-! ### 5. Moving non-identity relative Cartesian correspondence witness -/

/-- For the non-identity slice geometric morphism
`f = sliceToSpacesGeometricMorphism : spacesOverBool ⟶ spaces`, the relative correspondence
projection `relCorrProj p₀ (relSlicePhi f)` is a Cartesian fibration over `spaces.{u} ⊗ Δ[1]`
whose pullbacks at `{0}` and `{1}` recover `pullback (targetEval spacesOverBool) f^*` and
`Fun(Δ¹, spaces)`, respectively, with strict fiber isomorphisms at `onePointSpace`. -/
theorem example_moving_relCorrProj :
    let f := sliceToSpacesGeometricMorphism.{u}
    let p₁ := targetEval spaces.{u}
    let p₀ := pullback.snd (targetEval spacesOverBool.{u}) f.inverseImage
    let Φ := relSlicePhi f
    let pt : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const (spaces.ofKan onePointSpace.{u})
    IsCartesianFibration (relCorrProj p₀ Φ) ∧
    Nonempty (pullback (relCorrProj p₀ Φ) (SSet.ι₀ : spaces.{u} ⟶ spaces.{u} ⊗ Δ[1]) ≅
      pullback (targetEval spacesOverBool.{u}) f.inverseImage) ∧
    Nonempty (pullback (relCorrProj p₀ Φ) (SSet.ι₁ : spaces.{u} ⟶ spaces.{u} ⊗ Δ[1]) ≅
      (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}) ∧
    Nonempty (pullback (relCorrProj p₀ Φ) (pt ≫ SSet.ι₀) ≅ pullback p₀ pt) ∧
    Nonempty (pullback (relCorrProj p₀ Φ) (pt ≫ SSet.ι₁) ≅ pullback p₁ pt) := by
  intro f p₁ p₀ Φ pt
  have hΦ : Φ ≫ p₀ = p₁ := relSlicePhi_snd f
  have hp₁ : IsCartesianFibration p₁ := isCartesianFibration_targetEval f.targetTopos
  have hpY : IsCartesianFibration (targetEval spacesOverBool.{u}) :=
    isCartesianFibration_targetEval f.sourceTopos
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback (targetEval spacesOverBool.{u}) f.inverseImage) hpY
  have hCart : ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u},
      IsCartesianEdge p₁ e → IsCartesianEdge p₀ (e ≫ Φ) := by
    intro e he
    refine isCartesianEdge_of_isPullback
      (IsPullback.of_hasPullback (targetEval spacesOverBool.{u}) f.inverseImage) (e ≫ Φ) ?_
    rw [Category.assoc, relSlicePhi_fst]
    rw [isCartesianEdge_targetEval_iff_isPullbackSquare f.targetTopos] at he
    rw [isCartesianEdge_targetEval_iff_isPullbackSquare f.sourceTopos]
    rw [uncurry_natural_right e f.inverseImage]
    exact isPullbackSquare_postcomp_of_isLeftExact f.leftExact he
  exact ⟨isCartesianFibration_relCorrProj Φ hΦ hp₀ hp₁ hCart,
    ⟨relCorrPullbackZeroIso p₀ Φ⟩,
    ⟨relCorrPullbackOneIso p₀ Φ hΦ⟩,
    ⟨relCorrVertexFiberZeroIso p₀ Φ pt⟩,
    ⟨relCorrVertexFiberOneIso p₀ Φ hΦ pt⟩⟩

end

end HigherToposTheory.Examples.LTopUniversalSheafMorphisms
