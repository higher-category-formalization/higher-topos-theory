module

public import HigherToposTheory.Chapter2.RightFibrationSimplexFiber
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

import HigherToposTheory.Chapter6.GiraudAxioms
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import LeanFormalizations.Topology.SimplicialHomologyGluing
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Acyclic-fiber homology for right and Kan fibrations

This module packages the acyclic-fiber quasi-isomorphism theorem for simplicial projections as a
prerequisite for the Wieland coefficient construction in
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 2017, printed pp. 736–737). It establishes only this homological base-change theorem, not
the full warning or its torsion applications.

## Main results

- `quasiIso_chainComplexMap_pullback_skeletonOfMono_succ`: one-step skeletal gluing across the
  pullback of Mathlib's `SSet.relativeCellComplexOfMono.isPushout i d` along an arbitrary
  simplicial map `p : E ⟶ B`, using `LeanFormalizations.Topology.SimplicialHomologyGluing`.
- `quasiIso_chainComplexMap_of_rightFibration_acyclicFibers`: if `p : E ⟶ B` is a right fibration
  whose strict vertex fibers `pullback.snd p b : pullback p b ⟶ Δ[0]` all induce quasi-isomorphisms
  on `SSet.chainComplexMap _ R` (including in degree `0`) for an object `R` of an abelian category
  with `u`-small `AB4` coproducts and `0`-small `AB5` filtered colimits, then
  `SSet.chainComplexMap p R` is a quasi-isomorphism.
- `quasiIso_chainComplexMap_of_kanFibration_acyclicFibers`: specialization to any Kan fibration
  `[HomotopicalAlgebra.Fibration p]` and any fixed module `M : ModuleCat.{u} S` over a ring `S`.

## Provenance and reuse

- Pushout gluing is imported directly from `LeanFormalizations.Topology.SimplicialHomologyGluing`.
- First-vertex deformation retractions over simplices are imported from
  `HigherToposTheory.Chapter2.RightFibrationSimplexFiber`
  (`firstSimplexFiberInclusion_hasSimplicialHomotopyInverse`).
- Universal small colimits for `SSet.{u}` are derived from
  `HigherToposTheory.Chapter6.LeftExactPresheafLocalizations` and
  `HigherToposTheory.Chapter6.GiraudAxioms`.
- The Kan-to-right fibration implication reuses
  `HigherToposTheory.GerbeCohomologyClassification.rightFibrations_of_fibration`.
- The local exact-colimit preservation helpers for `SSet.homologyFunctor` adapt the private
  instances in `HigherToposTheory/Chapter5/SimplicialCoveringHomology.lean` (lines 707–751), and
  the private skeletal-dimension helpers `skeletonOfMono_bot_eq_skeleton` and
  `skeleton_eq_top_of_hasDimensionLT` adapt the private lemmas in
  `HigherToposTheory/Chapter6/ToposSectionSpaces.lean` (lines 387–423).
-/

open CategoryTheory Limits Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open LeanFormalizations.Topology.SimplicialHomologyGluing
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-! ## Section 1: Local universal-colimit providers for `SSet.{u}` -/

section UniversalColimits

private theorem isLeftExactPresheafLocalization_sSet :
    IsLeftExactPresheafLocalization.{u} SSet.{u} := by
  let eCat : SimplexCategory ≌ AsSmall.{u} SimplexCategory := AsSmall.equiv
  let e : SSet.{u} ≌ ((AsSmall.{u} SimplexCategory)ᵒᵖ ⥤ Type u) :=
    eCat.op.congrLeft
  exact ⟨AsSmall.{u} SimplexCategory, inferInstance, e.inverse, e.functor,
    ⟨e.symm.toAdjunction⟩, inferInstance, inferInstance, inferInstance⟩

private theorem hasUniversalOrdinarySmallColimits_sSet :
    HasUniversalOrdinarySmallColimits.{u} SSet.{u} :=
  (satisfiesGiraudAxioms_of_isEquivSheafCategory
    (isEquivSheafCategory_of_isLeftExactPresheafLocalization
      isLeftExactPresheafLocalization_sSet)).universalColimits

private lemma preservesColimitsOfSize_overPullback_sSet {E B : SSet.{u}} (p : E ⟶ B) :
    PreservesColimitsOfSize.{u, u} (Over.pullback p) :=
  preservesColimitsOfSize_overPullback hasUniversalOrdinarySmallColimits_sSet p

private lemma preservesColimitsOfSize_zero_overPullback_sSet {E B : SSet.{u}}
    (p : E ⟶ B) : PreservesColimitsOfSize.{0, 0} (Over.pullback p) := by
  have := preservesColimitsOfSize_overPullback_sSet p
  exact preservesColimitsOfSize_zero_of_size (Over.pullback p)

end UniversalColimits

/-! ## Section 2: Pullback of Mathlib's skeletal attachment square and pushout gluing -/

section SkeletalPullback

variable {A B E : SSet.{u}} (p : E ⟶ B) (i : A ⟶ B) (d : ℕ)

private noncomputable abbrev skeletalBoundaryOver : Over B :=
  Over.mk (SSet.relativeCellComplexOfMono.t i d ≫ (SSet.skeletonOfMono i d).ι)

private noncomputable abbrev skeletalStdSimplexOver : Over B :=
  Over.mk (SSet.relativeCellComplexOfMono.b i d ≫ (SSet.skeletonOfMono i (d + 1)).ι)

private abbrev skeletalStageOver (n : ℕ) : Over B :=
  Over.mk (SSet.skeletonOfMono i n).ι

private noncomputable abbrev skeletalTopOver :
    skeletalBoundaryOver i d ⟶ skeletalStageOver i d :=
  Over.homMk (SSet.relativeCellComplexOfMono.t i d) rfl

private noncomputable abbrev skeletalLeftOver :
    skeletalBoundaryOver i d ⟶ skeletalStdSimplexOver i d :=
  Over.homMk (SSet.relativeCellComplexOfMono.l i d) (by
    dsimp [skeletalBoundaryOver, skeletalStdSimplexOver]
    rw [← Category.assoc, ← SSet.relativeCellComplexOfMono.w i d, Category.assoc]
    simp [SSet.relativeCellComplexOfMono.r])

private abbrev skeletalRightOver :
    skeletalStageOver i d ⟶ skeletalStageOver i (d + 1) :=
  Over.homMk (SSet.relativeCellComplexOfMono.r i d) (by simp)

private noncomputable abbrev skeletalBottomOver :
    skeletalStdSimplexOver i d ⟶ skeletalStageOver i (d + 1) :=
  Over.homMk (SSet.relativeCellComplexOfMono.b i d) rfl

private theorem isPushout_skeletalSquareOver :
    IsPushout (skeletalTopOver i d) (skeletalLeftOver i d)
      (skeletalRightOver i d) (skeletalBottomOver i d) :=
  IsPushout.of_map_of_faithful (Over.forget B) (SSet.relativeCellComplexOfMono.isPushout i d)

private lemma mono_skeletalLeft : Mono (SSet.relativeCellComplexOfMono.l i d) := by
  have hmono : MorphismProperty.monomorphisms SSet.{u} (SSet.relativeCellComplexOfMono.l i d) := by
    have hcoprod : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderCoproducts.{u} :=
      inferInstance
    exact MorphismProperty.colimitsOfShape_le (W := MorphismProperty.monomorphisms SSet.{u})
      (J := Discrete (SSet.relativeCellComplexOfMono.Cell i d)) _
      (MorphismProperty.colimitsOfShape.mk'
        (Discrete.functor fun _ ↦ (∂Δ[d] : SSet.{u}))
        (Discrete.functor fun _ ↦ (Δ[d] : SSet.{u}))
        (colimit.cocone _) (colimit.cocone _)
        (colimit.isColimit _) (colimit.isColimit _)
        (Discrete.natTrans fun _ ↦ ∂Δ[d].ι)
        (fun _ ↦ show Mono ∂Δ[d].ι from inferInstance)
        (SSet.relativeCellComplexOfMono.l i d)
        (fun ⟨c⟩ ↦ by simp [SSet.relativeCellComplexOfMono.l]))
  exact hmono

private theorem isPushout_pullback_skeletalSquare :
    IsPushout
      ((Over.pullback p).map (skeletalTopOver i d)).left
      ((Over.pullback p).map (skeletalLeftOver i d)).left
      ((Over.pullback p).map (skeletalRightOver i d)).left
      ((Over.pullback p).map (skeletalBottomOver i d)).left := by
  have := preservesColimitsOfSize_zero_overPullback_sSet p
  have hOver : IsPushout
      ((Over.pullback p).map (skeletalTopOver i d))
      ((Over.pullback p).map (skeletalLeftOver i d))
      ((Over.pullback p).map (skeletalRightOver i d))
      ((Over.pullback p).map (skeletalBottomOver i d)) :=
    (isPushout_skeletalSquareOver i d).map (Over.pullback p)
  exact hOver.map (Over.forget E)

private lemma mono_pullback_skeletalLeft :
    Mono ((Over.pullback p).map (skeletalLeftOver i d)).left := by
  have : Mono (SSet.relativeCellComplexOfMono.l i d) := mono_skeletalLeft i d
  have : Mono (skeletalLeftOver i d) := Over.mono_of_mono_left (skeletalLeftOver i d)
  have : Mono ((Over.pullback p).map (skeletalLeftOver i d)) := inferInstance
  exact Over.mono_left_of_mono _

/-- One-step skeletal homological gluing across the pullback of Mathlib's skeletal attachment
square `SSet.relativeCellComplexOfMono.isPushout i d` along an arbitrary simplicial map
`p : E ⟶ B`. If the pullback projections induce quasi-isomorphisms on the `d`-boundary coproduct,
the `d`-simplex coproduct, and `skeletonOfMono i d`, then the pullback projection induces a
quasi-isomorphism on `skeletonOfMono i (d + 1)`. -/
public theorem quasiIso_chainComplexMap_pullback_skeletonOfMono_succ
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {A B E : SSet.{u}} (p : E ⟶ B) (i : A ⟶ B) (d : ℕ)
    [hBd : QuasiIso (SSet.chainComplexMap
      (pullback.fst (SSet.relativeCellComplexOfMono.t i d ≫ (SSet.skeletonOfMono i d).ι) p) R)]
    [hStd : QuasiIso (SSet.chainComplexMap
      (pullback.fst (SSet.relativeCellComplexOfMono.b i d ≫ (SSet.skeletonOfMono i (d + 1)).ι) p)
      R)]
    [hStage : QuasiIso (SSet.chainComplexMap (pullback.fst (SSet.skeletonOfMono i d).ι p) R)] :
    QuasiIso (SSet.chainComplexMap (pullback.fst (SSet.skeletonOfMono i (d + 1)).ι p) R) := by
  have : Mono (SSet.relativeCellComplexOfMono.l i d) := mono_skeletalLeft i d
  have : Mono ((Over.pullback p).map (skeletalLeftOver i d)).left :=
    mono_pullback_skeletalLeft p i d
  have : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalBoundaryOver i d).hom p) R) := hBd
  have : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalStdSimplexOver i d).hom p) R) := hStd
  have : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalStageOver i d).hom p) R) := hStage
  exact quasiIso_chainComplexMap_of_isPushout_map R
    (isPushout_pullback_skeletalSquare p i d)
    (SSet.relativeCellComplexOfMono.isPushout i d)
    (pullback.lift_fst _ _ _).symm
    (pullback.lift_fst _ _ _).symm
    (pullback.lift_fst _ _ _).symm
    (pullback.lift_fst _ _ _).symm

end SkeletalPullback

/-! ## Section 3: Exact colimits in `SSet.homologyFunctor` and coproduct/colimit comparisons -/

section ColimitComparison

-- Adapted from the private instances in
-- `HigherToposTheory/Chapter5/SimplicialCoveringHomology.lean` (lines 707–751).
private lemma preservesColimitsOfShape_alternatingFaceMapComplex
    {C : Type*} [Category* C] [Preadditive C]
    {J : Type*} [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (AlgebraicTopology.alternatingFaceMapComplex C) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
      (HomologicalComplex.isColimitOfEval _ _ fun n ↦
        isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (colimit.isColimit F))

private lemma preservesColimitsOfShape_chainComplexFunctorObj
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)] :
    PreservesColimitsOfShape J ((SSet.chainComplexFunctor.{u} C).obj R) := by
  have := preservesColimitsOfShape_alternatingFaceMapComplex (C := C) (J := J)
  have : PreservesColimitsOfShape J
      ((SimplicialObject.whiskering (Type u) C).obj (sigmaConst.obj R)) :=
    { preservesColimit := fun {K} ↦
        preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
          (evaluationJointlyReflectsColimits _ fun n ↦ by
            have : PreservesColimit K ((evaluation _ _).obj n) := inferInstance
            have : PreservesColimit (K ⋙ (evaluation _ _).obj n) (sigmaConst.obj R) :=
              PreservesColimitsOfSize.preservesColimitsOfShape.preservesColimit
            exact isColimitOfPreserves ((evaluation _ _).obj n ⋙ sigmaConst.obj R)
              (colimit.isColimit K)) }
  change PreservesColimitsOfShape J
    (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj R)) ⋙
      AlgebraicTopology.alternatingFaceMapComplex C)
  infer_instance

private lemma preservesColimitsOfShape_homologyFunctor
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C) (k : ℕ)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)]
    [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (SSet.homologyFunctor.{u} R k) := by
  have := preservesColimitsOfShape_chainComplexFunctorObj R (J := J)
  have iso : SSet.homologyFunctor.{u} R k ≅
      (SSet.chainComplexFunctor.{u} C).obj R ⋙
        HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) k ⋙
        ShortComplex.homologyFunctor C :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
      simp [SSet.homologyFunctor, SSet.homologyMap, HomologicalComplex.homologyMap])
  exact preservesColimitsOfShape_of_natIso iso.symm

private theorem quasiIso_of_isColimit_map
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasColimitsOfShape J (Type u)]
    [HasExactColimitsOfShape J C]
    {F₁ F₂ : J ⥤ SSet.{u}} {c₁ : Cocone F₁} {c₂ : Cocone F₂}
    (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)
    (α : F₁ ⟶ F₂) (φ : c₁.pt ⟶ c₂.pt)
    (hφ : ∀ j, c₁.ι.app j ≫ φ = α.app j ≫ c₂.ι.app j)
    (hα : ∀ j, QuasiIso (SSet.chainComplexMap (α.app j) R)) :
    QuasiIso (SSet.chainComplexMap φ R) := by
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := SSet.homologyFunctor.{u} R k
  have : PreservesColimitsOfShape J H := preservesColimitsOfShape_homologyFunctor R k
  have hIso : ∀ j, IsIso (H.map (α.app j)) := fun j ↦ by
    have := hα j
    exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 inferInstance
  exact MorphismProperty.colimitsOfShape_le
    (W := MorphismProperty.isomorphisms C) (J := J) _
    (MorphismProperty.colimitsOfShape.mk' (F₁ ⋙ H) (F₂ ⋙ H)
      (H.mapCocone c₁) (H.mapCocone c₂)
      (isColimitOfPreserves H hc₁) (isColimitOfPreserves H hc₂)
      (Functor.whiskerRight α H) hIso (H.map φ)
      (fun j ↦ by
        dsimp [Functor.mapCocone, Functor.whiskerRight]
        rw [← Functor.map_comp, ← Functor.map_comp, hφ j]))

private theorem quasiIso_pullback_sigma
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] [AB4OfSize.{u} C] (R : C)
    {E B : SSet.{u}} (p : E ⟶ B) {ι : Type u} (X : ι → SSet.{u}) (f : ∀ c, X c ⟶ B)
    (hf : ∀ c, QuasiIso (SSet.chainComplexMap (pullback.fst (f c) p) R)) :
    QuasiIso (SSet.chainComplexMap (pullback.fst (Sigma.desc f) p) R) := by
  have := preservesColimitsOfSize_overPullback_sSet p
  let D : Discrete ι ⥤ Over B := Discrete.functor fun c ↦ Over.mk (f c)
  let cOver : Cocone D :=
    { pt := Over.mk (Sigma.desc f)
      ι := Discrete.natTrans fun c ↦ Over.homMk (Sigma.ι X c.as) (by dsimp [D]; simp) }
  have hcOver : IsColimit cOver := by
    refine isColimitOfReflects (Over.forget B) ?_
    let hcX := coproductIsCoproduct X
    exact
      { desc := fun s ↦ hcX.desc (Cofan.mk s.pt fun c ↦ s.ι.app ⟨c⟩)
        fac := fun s ⟨c⟩ ↦ hcX.fac (Cofan.mk s.pt fun j ↦ s.ι.app ⟨j⟩) ⟨c⟩
        uniq := fun s m hm ↦ hcX.uniq (Cofan.mk s.pt fun j ↦ s.ι.app ⟨j⟩) m (fun ⟨c⟩ ↦ hm ⟨c⟩) }
  have hcPull : IsColimit ((Over.forget E).mapCocone ((Over.pullback p).mapCocone cOver)) :=
    isColimitOfPreserves (Over.forget E) (isColimitOfPreserves (Over.pullback p) hcOver)
  have hcBase : IsColimit ((Over.forget B).mapCocone cOver) :=
    isColimitOfPreserves (Over.forget B) hcOver
  let α : (D ⋙ Over.pullback p ⋙ Over.forget E) ⟶ (D ⋙ Over.forget B) :=
    Discrete.natTrans fun ⟨c⟩ ↦ pullback.fst (f c) p
  exact quasiIso_of_isColimit_map R hcPull hcBase α (pullback.fst (Sigma.desc f) p)
    (fun ⟨c⟩ ↦ pullback.lift_fst _ _ _) (fun ⟨c⟩ ↦ hf c)

end ColimitComparison

/-! ## Section 4: Single-simplex reduction for right fibrations -/

section SimplexReduction

/-- Any map of simplicial sets admitting a simplicial homotopy inverse induces a
quasi-isomorphism on `SSet.chainComplexMap _ R`. -/
public theorem quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {X Y : SSet.{u}} {f : X ⟶ Y} (hf : HasSimplicialHomotopyInverse f) :
    QuasiIso (SSet.chainComplexMap f R) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  rw [quasiIso_iff]
  intro k
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨SSet.homologyMap g R k, ?_, ?_⟩⟩
  · rw [← SSet.homologyMap_comp, H₁.congr_homologyMap R k, SSet.homologyMap_id]
  · rw [← SSet.homologyMap_comp, H₂.congr_homologyMap R k, SSet.homologyMap_id]

private theorem hasSimplicialHomotopyInverse_firstVertex (d : ℕ) :
    HasSimplicialHomotopyInverse
      (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (d + 1))) : (Δ[0] : SSet.{u}) ⟶ Δ[d]) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[d] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let r : (Δ[d] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Δ[d]
  refine ⟨r, ?_, ?_⟩
  · rw [show v ≫ r = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · refine ⟨⟨standardSimplexCylinderCollapse d, ?_,
      (standardSimplexCylinderCollapse_endpoints d).2, ?_⟩⟩
    · rw [(standardSimplexCylinderCollapse_endpoints d).1]
      exact (SSet.comp_const _ _).symm
    · apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      rintro ⟨x, _⟩
      exact x.property.elim

/-- Single-simplex reduction: for a right fibration `p : E ⟶ B` and any simplex `s : Δ[d] ⟶ B`,
if the strict first-vertex fiber
`pullback.snd p (simplexFirstVertex s) : pullback p (simplexFirstVertex s) ⟶ Δ[0]`
induces a quasi-isomorphism with coefficients in `R`, then so does
`pullback.fst s p : pullback s p ⟶ Δ[d]`. -/
public theorem quasiIso_chainComplexMap_pullback_stdSimplex_of_rightFibration
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {E B : SSet.{u}} (p : E ⟶ B) (hp : rightFibrations p) {d : ℕ} (s : (Δ[d] : SSet.{u}) ⟶ B)
    [QuasiIso (SSet.chainComplexMap (pullback.snd p (simplexFirstVertex s)) R)] :
    QuasiIso (SSet.chainComplexMap (pullback.fst s p) R) := by
  let j := firstSimplexFiberInclusion p s
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[d] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have hj : QuasiIso (SSet.chainComplexMap j R) :=
    quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse R
      (firstSimplexFiberInclusion_hasSimplicialHomotopyInverse p hp s)
  have hv : QuasiIso (SSet.chainComplexMap v R) :=
    quasiIso_chainComplexMap_of_hasSimplicialHomotopyInverse R
      (hasSimplicialHomotopyInverse_firstVertex d)
  have hsq : j ≫ pullback.snd p s = pullback.snd p (simplexFirstVertex s) ≫ v :=
    pullback.lift_snd _ _ _
  have hcomp : QuasiIso (SSet.chainComplexMap j R ≫ SSet.chainComplexMap (pullback.snd p s) R) := by
    rw [← Functor.map_comp, hsq, Functor.map_comp]
    infer_instance
  have hsnd : QuasiIso (SSet.chainComplexMap (pullback.snd p s) R) :=
    quasiIso_of_comp_left (SSet.chainComplexMap j R) (SSet.chainComplexMap (pullback.snd p s) R)
  have hsym : (pullbackSymmetry s p).hom ≫ pullback.snd p s = pullback.fst s p :=
    pullbackSymmetry_hom_comp_snd s p
  rw [← hsym]
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map
    ((pullbackSymmetry s p).hom ≫ pullback.snd p s))
  rw [Functor.map_comp]
  infer_instance

end SimplexReduction

/-! ## Section 5: Skeletal induction and filtered colimit (acyclic-fiber theorems) -/

section AcyclicFiberTheorem

-- Adapted from the private lemmas in `HigherToposTheory/Chapter6/ToposSectionSpaces.lean`
-- (lines 387–423).
private lemma skeletonOfMono_bot_eq_skeleton (B : SSet.{u}) (d : ℕ) :
    SSet.skeletonOfMono (⊥ : B.Subcomplex).ι d = B.skeleton d := by
  change Subcomplex.range (⊥ : B.Subcomplex).ι ⊔ B.skeleton d = B.skeleton d
  have hbot : Subcomplex.range (⊥ : B.Subcomplex).ι = ⊥ :=
    le_antisymm (fun _ _ ⟨x, _⟩ ↦ False.elim x.property) bot_le
  rw [hbot, bot_sup_eq]

private lemma skeleton_eq_top_of_hasDimensionLT (K : SSet.{u}) (d : ℕ) [K.HasDimensionLT d] :
    K.skeleton d = ⊤ := by
  apply le_antisymm le_top
  rw [Subcomplex.le_iff_contains_nonDegenerate]
  intro n x _
  by_contra h
  have hge : d ≤ n := by
    by_contra hlt
    exact h (K.mem_skeleton x.1 (Nat.lt_of_not_le hlt))
  have hemp := K.nonDegenerate_eq_empty_of_hasDimensionLT d n hge
  rw [hemp] at x
  exact x.2

private lemma isIso_chainComplexMap_of_isIso
    {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] (R : C)
    {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso (SSet.chainComplexMap f R) :=
  inferInstanceAs (IsIso (((SSet.chainComplexFunctor C).obj R).map f))

private lemma quasiIso_chainComplexMap_of_isIso
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    QuasiIso (SSet.chainComplexMap f R) := by
  have : IsIso (SSet.chainComplexMap f R) := isIso_chainComplexMap_of_isIso R f
  infer_instance

private lemma quasiIso_of_over_iso
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {E B : SSet.{u}} (p : E ⟶ B) {X Y : Over B} (e : X ≅ Y)
    (hX : QuasiIso (SSet.chainComplexMap (pullback.fst X.hom p) R)) :
    QuasiIso (SSet.chainComplexMap (pullback.fst Y.hom p) R) := by
  have h : ((Over.pullback p).map e.hom).left ≫ pullback.fst Y.hom p =
      pullback.fst X.hom p ≫ e.hom.left :=
    pullback.lift_fst _ _ _
  have : IsIso ((Over.pullback p).map e.hom).left :=
    inferInstanceAs (IsIso ((Over.forget E).map ((Over.pullback p).map e.hom)))
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget B).map e.hom))
  have : QuasiIso (SSet.chainComplexMap ((Over.pullback p).map e.hom).left R) :=
    quasiIso_chainComplexMap_of_isIso R _
  have : QuasiIso (SSet.chainComplexMap e.hom.left R) :=
    quasiIso_chainComplexMap_of_isIso R _
  have hcomp : QuasiIso (SSet.chainComplexMap ((Over.pullback p).map e.hom).left R ≫
      SSet.chainComplexMap (pullback.fst Y.hom p) R) := by
    change QuasiIso ((((SSet.chainComplexFunctor C).obj R).map ((Over.pullback p).map e.hom).left) ≫
      (((SSet.chainComplexFunctor C).obj R).map (pullback.fst Y.hom p)))
    rw [← Functor.map_comp, h, Functor.map_comp]
    exact quasiIso_comp (SSet.chainComplexMap (pullback.fst X.hom p) R)
      (SSet.chainComplexMap e.hom.left R)
  exact quasiIso_of_comp_left
    (SSet.chainComplexMap ((Over.pullback p).map e.hom).left R)
    (SSet.chainComplexMap (pullback.fst Y.hom p) R)

private lemma quasiIso_vertexFiber_of_pullback
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {E B K : SSet.{u}} (p : E ⟶ B) (g : K ⟶ B) (b : (Δ[0] : SSet.{u}) ⟶ K)
    [QuasiIso (SSet.chainComplexMap (pullback.snd p (b ≫ g)) R)] :
    QuasiIso (SSet.chainComplexMap (pullback.snd (pullback.fst g p) b) R) := by
  have hpb1 : IsPullback (pullback.fst (pullback.fst g p) b) (pullback.snd (pullback.fst g p) b)
      (pullback.fst g p) b := IsPullback.of_hasPullback _ _
  have hpb2 : IsPullback (pullback.snd g p) (pullback.fst g p) p g :=
    (IsPullback.of_hasPullback g p).flip
  have hpaste : IsPullback (pullback.fst (pullback.fst g p) b ≫ pullback.snd g p)
      (pullback.snd (pullback.fst g p) b) p (b ≫ g) :=
    hpb1.paste_horiz hpb2
  let e : pullback (pullback.fst g p) b ≅ pullback p (b ≫ g) := hpaste.isoPullback
  have he : e.hom ≫ pullback.snd p (b ≫ g) = pullback.snd (pullback.fst g p) b :=
    hpaste.isoPullback_hom_snd
  have : QuasiIso (SSet.chainComplexMap e.hom R) := quasiIso_chainComplexMap_of_isIso R e.hom
  rw [← he]
  change QuasiIso (((SSet.chainComplexFunctor C).obj R).map (e.hom ≫ pullback.snd p (b ≫ g)))
  rw [Functor.map_comp]
  exact quasiIso_comp (SSet.chainComplexMap e.hom R) (SSet.chainComplexMap (pullback.snd p (b ≫ g)) R)

/-- Finite-skeleton acyclic-fiber induction: for every `d : ℕ`, every base `B : SSet.{u}`,
and every right fibration `p : E ⟶ B` whose strict vertex fibers `pullback.snd p b` are all
`R`-acyclic (including in degree `0`, for `R : C` in an abelian category with `u`-small `AB4`
coproducts), the restriction `pullback.fst (B.skeleton d).ι p` induces a quasi-isomorphism on
`SSet.chainComplexMap _ R`. -/
public theorem quasiIso_chainComplexMap_pullback_skeleton_of_rightFibration
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] [AB4OfSize.{u} C] (R : C)
    (d : ℕ) {E B : SSet.{u}} (p : E ⟶ B) (hp : rightFibrations p)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B, QuasiIso (SSet.chainComplexMap (pullback.snd p b) R)) :
    QuasiIso (SSet.chainComplexMap (pullback.fst (B.skeleton d).ι p) R) := by
  induction d generalizing E B with
  | zero =>
    have hInit : IsInitial (B.skeleton 0 : SSet.{u}) := by
      have h0 : B.skeleton 0 = ⊥ := SSet.skeleton_zero B
      refine IsInitial.ofIso ?_ (Subcomplex.eqToIso h0.symm)
      exact IsInitial.ofUniqueHom
        (fun Y ↦ { app := fun _ ↦ ↾fun x ↦ False.elim x.2
                   naturality := fun _ _ _ ↦ by ext x; exact False.elim x.2 })
        (fun Y f ↦ by ext _ x; exact False.elim x.2)
    have : IsIso (pullback.fst (B.skeleton 0).ι p) :=
      isIso_to_isInitial_of_universalColimits hasUniversalOrdinarySmallColimits_sSet hInit _
    exact quasiIso_chainComplexMap_of_isIso R _
  | succ d ih =>
    let i := (⊥ : B.Subcomplex).ι
    have hStage : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalStageOver i d).hom p) R) :=
      quasiIso_of_over_iso R p
        (Over.isoMk (f := Over.mk (B.skeleton d).ι) (g := skeletalStageOver i d)
          (Subcomplex.eqToIso (skeletonOfMono_bot_eq_skeleton B d).symm) (by simp))
        (ih p hp hfib)
    have hStd : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalStdSimplexOver i d).hom p) R) := by
      let fCell : SSet.relativeCellComplexOfMono.Cell i d → ((Δ[d] : SSet.{u}) ⟶ B) :=
        fun c ↦ c.map
      have hEq : (skeletalStdSimplexOver i d).hom = Sigma.desc fCell := by
        apply Sigma.hom_ext
        intro c
        simp [skeletalStdSimplexOver, fCell, SSet.relativeCellComplexOfMono.b]
      have hSig : QuasiIso (SSet.chainComplexMap (pullback.fst (Sigma.desc fCell) p) R) :=
        quasiIso_pullback_sigma R p (fun _ ↦ (Δ[d] : SSet.{u})) fCell fun c ↦ by
          have := hfib (simplexFirstVertex c.map)
          exact quasiIso_chainComplexMap_pullback_stdSimplex_of_rightFibration R p hp c.map
      exact quasiIso_of_over_iso R p
        (Over.isoMk (f := Over.mk (Sigma.desc fCell)) (g := skeletalStdSimplexOver i d)
          (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; exact hEq))
        hSig
    have hBd : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalBoundaryOver i d).hom p) R) := by
      let fBd : SSet.relativeCellComplexOfMono.Cell i d → ((∂Δ[d] : SSet.{u}) ⟶ B) :=
        fun c ↦ ∂Δ[d].ι ≫ c.map
      have hEq : (skeletalBoundaryOver i d).hom = Sigma.desc fBd := by
        apply Sigma.hom_ext
        intro c
        simp [skeletalBoundaryOver, fBd, SSet.relativeCellComplexOfMono.t]
      have hSig : QuasiIso (SSet.chainComplexMap (pullback.fst (Sigma.desc fBd) p) R) :=
        quasiIso_pullback_sigma R p (fun _ ↦ (∂Δ[d] : SSet.{u})) fBd fun c ↦ by
          let g : (∂Δ[d] : SSet.{u}) ⟶ B := ∂Δ[d].ι ≫ c.map
          let p' : pullback g p ⟶ (∂Δ[d] : SSet.{u}) := pullback.fst g p
          have hp' : rightFibrations p' := by
            have hpSnd : rightFibrations (pullback.snd p g) := rightFibrations.pullback_snd p g hp
            have hsym : (pullbackSymmetry g p).hom ≫ pullback.snd p g = p' :=
              pullbackSymmetry_hom_comp_snd g p
            rw [← hsym]
            exact rightFibrations.comp_mem _ _ (MorphismProperty.of_isIso _ _) hpSnd
          have hfib' : ∀ b : (Δ[0] : SSet.{u}) ⟶ ∂Δ[d],
              QuasiIso (SSet.chainComplexMap (pullback.snd p' b) R) := fun b ↦ by
            have := hfib (b ≫ g)
            exact quasiIso_vertexFiber_of_pullback R p g b
          have htop : (∂Δ[d] : SSet.{u}).skeleton d = ⊤ :=
            skeleton_eq_top_of_hasDimensionLT (∂Δ[d] : SSet.{u}) d
          let eTop : ((∂Δ[d] : SSet.{u}).skeleton d : SSet.{u}) ≅ (∂Δ[d] : SSet.{u}) :=
            Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _
          have hIdQI : QuasiIso (SSet.chainComplexMap (pullback.fst (𝟙 (∂Δ[d] : SSet.{u})) p') R) :=
            quasiIso_of_over_iso R p'
              (Over.isoMk (f := Over.mk ((∂Δ[d] : SSet.{u}).skeleton d).ι)
                (g := Over.mk (𝟙 (∂Δ[d] : SSet.{u}))) eTop (by simp [eTop]))
              (ih p' hp' hfib')
          have hId : pullback.snd (𝟙 (∂Δ[d] : SSet.{u})) p' ≫ p' =
              pullback.fst (𝟙 (∂Δ[d] : SSet.{u})) p' := by
            simpa using (pullback.condition (f := 𝟙 (∂Δ[d] : SSet.{u})) (g := p')).symm
          have : IsIso (pullback.snd (𝟙 (∂Δ[d] : SSet.{u})) p') :=
            (IsPullback.of_hasPullback (𝟙 (∂Δ[d] : SSet.{u})) p').isIso_snd_of_isIso
          have : QuasiIso (SSet.chainComplexMap (pullback.snd (𝟙 (∂Δ[d] : SSet.{u})) p') R) :=
            quasiIso_chainComplexMap_of_isIso R _
          have hcomp : QuasiIso (SSet.chainComplexMap (pullback.snd (𝟙 (∂Δ[d] : SSet.{u})) p') R ≫
              SSet.chainComplexMap p' R) := by
            change QuasiIso ((((SSet.chainComplexFunctor C).obj R).map _) ≫
              (((SSet.chainComplexFunctor C).obj R).map p'))
            rw [← Functor.map_comp, hId]
            exact hIdQI
          exact quasiIso_of_comp_left
            (SSet.chainComplexMap (pullback.snd (𝟙 (∂Δ[d] : SSet.{u})) p') R)
            (SSet.chainComplexMap p' R)
      exact quasiIso_of_over_iso R p
        (Over.isoMk (f := Over.mk (Sigma.desc fBd)) (g := skeletalBoundaryOver i d)
          (Iso.refl _) (by rw [Iso.refl_hom, Category.id_comp]; exact hEq))
        hSig
    have : QuasiIso (SSet.chainComplexMap
        (pullback.fst (SSet.relativeCellComplexOfMono.t i d ≫ (SSet.skeletonOfMono i d).ι) p) R) :=
      hBd
    have : QuasiIso (SSet.chainComplexMap
        (pullback.fst (SSet.relativeCellComplexOfMono.b i d ≫ (SSet.skeletonOfMono i (d + 1)).ι) p)
        R) :=
      hStd
    have : QuasiIso (SSet.chainComplexMap (pullback.fst (SSet.skeletonOfMono i d).ι p) R) :=
      hStage
    have hSucc : QuasiIso (SSet.chainComplexMap (pullback.fst (skeletalStageOver i (d + 1)).hom p) R) :=
      quasiIso_chainComplexMap_pullback_skeletonOfMono_succ R p i d
    exact quasiIso_of_over_iso R p
      (Over.isoMk (f := skeletalStageOver i (d + 1)) (g := Over.mk (B.skeleton (d + 1)).ι)
        (Subcomplex.eqToIso (skeletonOfMono_bot_eq_skeleton B (d + 1))) (by simp))
      hSucc

/-- Acyclic-fiber theorem for right fibrations: let `p : E ⟶ B` be a right fibration in `SSet.{u}`
and `R : C` an object of an abelian category with `u`-small `AB4` coproducts and `0`-small `AB5`
filtered colimits. If every strict vertex fiber `pullback.snd p b : pullback p b ⟶ Δ[0]` induces a
quasi-isomorphism on `SSet.chainComplexMap _ R` (including on `H₀`), then `p : E ⟶ B` induces a
quasi-isomorphism on `SSet.chainComplexMap p R`. -/
public theorem quasiIso_chainComplexMap_of_rightFibration_acyclicFibers
    {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] [AB4OfSize.{u} C]
    [HasFilteredColimitsOfSize.{0, 0} C] [AB5OfSize.{0, 0} C] (R : C)
    {E B : SSet.{u}} (p : E ⟶ B) (hp : rightFibrations p)
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B, QuasiIso (SSet.chainComplexMap (pullback.snd p b) R)) :
    QuasiIso (SSet.chainComplexMap p R) := by
  have := preservesColimitsOfSize_zero_overPullback_sSet p
  let D : ℕ ⥤ Over B :=
    { obj := fun d ↦ Over.mk (B.skeleton d).ι
      map := fun {d₁ d₂} h ↦ Over.homMk (Subcomplex.homOfLE (B.skeleton.monotone (leOfHom h))) (by simp)
      map_id := fun _ ↦ by ext1; rfl
      map_comp := fun _ _ ↦ by ext1; rfl }
  let cOver : Cocone D :=
    { pt := Over.mk (𝟙 B)
      ι := { app := fun d ↦ Over.homMk (B.skeleton d).ι (by dsimp [D]; simp)
             naturality := fun _ _ _ ↦ by ext1; simp [D] } }
  have hcOver : IsColimit cOver := by
    refine isColimitOfReflects (Over.forget B) ?_
    have hcSub : IsColimit
        (Subcomplex.toSSetFunctor.mapCocone
          (CompleteLattice.colimitCocone B.skeleton.monotone.functor).cocone) :=
      isColimitOfPreserves Subcomplex.toSSetFunctor
        (CompleteLattice.colimitCocone B.skeleton.monotone.functor).isColimit
    exact hcSub.ofIsoColimit
      (Cocone.ext (Subcomplex.eqToIso (SSet.iSup_skeleton B) ≪≫ Subcomplex.topIso B) fun d ↦ by
        ext n x
        rfl)
  have hcPull : IsColimit ((Over.forget E).mapCocone ((Over.pullback p).mapCocone cOver)) :=
    isColimitOfPreserves (Over.forget E) (isColimitOfPreserves (Over.pullback p) hcOver)
  have hcBase : IsColimit ((Over.forget B).mapCocone cOver) :=
    isColimitOfPreserves (Over.forget B) hcOver
  let α : (D ⋙ Over.pullback p ⋙ Over.forget E) ⟶ (D ⋙ Over.forget B) :=
    { app := fun d ↦ pullback.fst (B.skeleton d).ι p
      naturality := fun _ _ _ ↦ pullback.lift_fst _ _ _ }
  have hId : QuasiIso (SSet.chainComplexMap (pullback.fst (𝟙 B) p) R) :=
    quasiIso_of_isColimit_map R hcPull hcBase α (pullback.fst (𝟙 B) p)
      (fun d ↦ pullback.lift_fst _ _ _)
      (fun d ↦ quasiIso_chainComplexMap_pullback_skeleton_of_rightFibration R d p hp hfib)
  have hcond : pullback.snd (𝟙 B) p ≫ p = pullback.fst (𝟙 B) p := by
    simpa using (pullback.condition (f := 𝟙 B) (g := p)).symm
  have : IsIso (pullback.snd (𝟙 B) p) :=
    (IsPullback.of_hasPullback (𝟙 B) p).isIso_snd_of_isIso
  have : QuasiIso (SSet.chainComplexMap (pullback.snd (𝟙 B) p) R) :=
    quasiIso_chainComplexMap_of_isIso R _
  have hcomp : QuasiIso (SSet.chainComplexMap (pullback.snd (𝟙 B) p) R ≫
      SSet.chainComplexMap p R) := by
    change QuasiIso ((((SSet.chainComplexFunctor C).obj R).map _) ≫
      (((SSet.chainComplexFunctor C).obj R).map p))
    rw [← Functor.map_comp, hcond]
    exact hId
  exact quasiIso_of_comp_left
    (SSet.chainComplexMap (pullback.snd (𝟙 B) p) R)
    (SSet.chainComplexMap p R)

/-- Acyclic-fiber theorem for Kan fibrations with module coefficients: if `p : E ⟶ B` is a Kan
fibration in `SSet.{u}` and `M : ModuleCat.{u} S` is a module over a ring `S` such that every
strict vertex fiber `pullback.snd p b : pullback p b ⟶ Δ[0]` induces a quasi-isomorphism on
`SSet.chainComplexMap _ M` (including on `H₀`), then `p : E ⟶ B` induces a quasi-isomorphism on
`SSet.chainComplexMap p M`. -/
public theorem quasiIso_chainComplexMap_of_kanFibration_acyclicFibers
    {S : Type u} [Ring S] (M : ModuleCat.{u} S)
    {E B : SSet.{u}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (hfib : ∀ b : (Δ[0] : SSet.{u}) ⟶ B, QuasiIso (SSet.chainComplexMap (pullback.snd p b) M)) :
    QuasiIso (SSet.chainComplexMap p M) := by
  have hp : rightFibrations p := GerbeCohomologyClassification.rightFibrations_of_fibration p
  have : AB5OfSize.{0, 0} (ModuleCat.{u} S) := AB5OfSize_shrink (ModuleCat.{u} S)
  exact quasiIso_chainComplexMap_of_rightFibration_acyclicFibers M p hp hfib

end AcyclicFiberTheorem

end HigherToposTheory
