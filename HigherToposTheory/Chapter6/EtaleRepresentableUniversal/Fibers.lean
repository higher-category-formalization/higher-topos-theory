module

public import HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter6.EtaleFiberEssentialSmallness
public import HigherToposTheory.Chapter6.EtaleGeometricMorphisms
public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.LTopEdges
public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.LargeSheafTopoi
public import HigherToposTheory.Chapter6.LargeSheafificationFibers

import HigherToposTheory.Chapter1.CGGeometricRealization
import HigherToposTheory.Chapter1.GeometricEnrichedComparison
import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter1.KanFibrationComponentLifting
import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter1.SingularPointedHomotopyComparison
import HigherToposTheory.Chapter2.CoherentNerveRightMapping
import HigherToposTheory.Chapter2.PathSpaceTruncation
import HigherToposTheory.Chapter2.TopologicalNerveCounit
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
import HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import HigherToposTheory.Chapter5.HomotopyReflection
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter6.SmallSheavesOnTopos
import HigherToposTheory.Chapter5.PresheafColimitAdjunction
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter6.CanonicalSheafProducts
import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import HigherToposTheory.Chapter6.LTopSlicesPreserveColimits
import HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.PullbackSquaresOfColimits
import HigherToposTheory.Chapter6.RepresentableToposSheaves
import HigherToposTheory.Chapter6.SliceMappingSpaces
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SmallColimitDescent
import all HigherToposTheory.Chapter6.ToposRepresentability
import all HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import all HigherToposTheory.Chapter6.YonedaPointClasses
import LeanFormalizations.Quasicategories.MappingSpaceDuality

/-!
# Converse to HTT Lemma 6.3.5.25: étale representable sheaf morphisms are universal (HTT Remark 6.3.5.26)

This module proves [HTT Remark 6.3.5.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 630, PDF p. 648): the converse to
[HTT Lemma 6.3.5.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=648) holds
unconditionally on mounted `Shv̂(LTopᵒᵖ) = LTopUniversalSheafMorphisms.lTopSheaves.{u}`.

Specifically, if `α : Δ[1] ⟶ lTopSheaves.{u}` is a morphism `F ⟶ G` in `Shv̂(LTopᵒᵖ)` represented
by an étale geometric morphism `π : X' ⟶ X` (i.e. `α` is equivalent in `Fun(Δ¹, lTopSheaves.{u})`
to `lTopYoneda` applied to `π^* : X ⟶ X'`), then:
1. `α` is **universal** in the sense of HTT Definition 6.3.5.22
   (`LTopUniversalSheafMorphisms.IsUniversalLTopSheafMorphism α`), and
2. for every ∞-topos `Z` in `SSet.{u + 1}`, every homotopy fiber of the induced map
   `F(Z) ⟶ G(Z)` in `spaces.{u + 1}` is essentially `u`-small (`HasEssentiallySmallFiberAt`).

## Attribution

The mathematical architecture follows the paper-level proof and implementation handoff posted by
**Yonoha** on Hub `#3650`:
<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3650#issuecomment-8019730806>
(using `LargeUniverseToposSheaves.largeSheaves_eq_indObjects`, `largeGeometricMorphism`,
`LTopUniversalSheafMorphisms.IsUniversalLTopSheafMorphism`, slice mapping spaces 6.3.5.5–7,
and universality of colimits in `largeSheaves Q`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.UniversalToposSheafMorphisms
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Local `(u + 1)`-smallness of `LTop` and the Yoneda embedding into `lTopSheaves` -/

private theorem rightMappingSpaceMap_comp_eq_id {A B : SSet.{u + 2}}
    {f : A ⟶ B} {g : B ⟶ A} (hfg : f ≫ g = 𝟙 A) (a b : A _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap f a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap g
        (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b) ≫
      eqToHom (by
        have ha : g.app (op ⦋0⦌) (f.app (op ⦋0⦌) a) = a := by
          have := ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op ⦋0⦌)) a; exact this
        have hb : g.app (op ⦋0⦌) (f.app (op ⦋0⦌) b) = b := by
          have := ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op ⦋0⦌)) b; exact this
        rw [ha, hb]) =
    𝟙 (LeanFormalizations.Quasicategories.rightMappingSpace a b) := by
  have h0 := (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp f g a b).symm
  have h1 : ∀ (k : A ⟶ A) (hk : k = 𝟙 A),
      LeanFormalizations.Quasicategories.rightMappingSpaceMap k a b ≫
        eqToHom (by rw [hk]; rfl) =
      𝟙 (LeanFormalizations.Quasicategories.rightMappingSpace a b) := by
    rintro _ rfl
    simpa using LeanFormalizations.Quasicategories.rightMappingSpaceMap_id a b
  rw [← Category.assoc, h0]
  exact h1 (f ≫ g) hfg

private theorem rightMappingSpace_iso_of_iso {A B : SSet.{u + 2}} (e : A ≅ B)
    (a b : A _⦋0⦌) :
    Nonempty (HigherToposTheory.rightMappingSpace a b ≅
      HigherToposTheory.rightMappingSpace (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)) := by
  have ha : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) a) = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) a
  have hb : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) b) = b :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) b
  let : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b) := by
    refine ⟨LeanFormalizations.Quasicategories.rightMappingSpaceMap e.inv _ _ ≫
      eqToHom (by rw [ha, hb]), rightMappingSpaceMap_comp_eq_id e.hom_inv_id a b, ?_⟩
    have hnat : ∀ {x y x' y' : A _⦋0⦌} (hx : x = x') (hy : y = y'),
        eqToHom (by rw [hx, hy]) ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x' y' =
          LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom x y ≫
            eqToHom (by rw [hx, hy]) := by
      rintro x y _ _ rfl rfl; simp
    rw [Category.assoc, hnat ha hb]
    exact rightMappingSpaceMap_comp_eq_id e.inv_hom_id
      (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)
  exact ⟨rightMappingSpaceIso a b ≪≫
    asIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap e.hom a b) ≪≫
    (rightMappingSpaceIso (e.hom.app (op ⦋0⦌) a) (e.hom.app (op ⦋0⦌) b)).symm⟩

/-- **`LTop.{u}` is locally `(u + 1)`-small.** Every Book right mapping space of `LTop.{u}` is
essentially `(u + 1)`-small, witnessed by `inverseImageCore`. -/
theorem isEssentiallySmallSpace_rightMappingSpace_LTop
    (x y : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u + 1} (HigherToposTheory.rightMappingSpace x y) := by
  let x₀ := lTopNerveIso.{u}.inv.app (op ⦋0⦌) x
  let y₀ := lTopNerveIso.{u}.inv.app (op ⦋0⦌) y
  let X : lTopSimplicial.{u} := coherentNerveVertexEquiv lTopSimplicial.{u} x₀
  let Y : lTopSimplicial.{u} := coherentNerveVertexEquiv lTopSimplicial.{u} y₀
  have hx₀ : (coherentNerveVertexEquiv lTopSimplicial.{u}).symm X = x₀ :=
    Equiv.symm_apply_apply _ _
  have hy₀ : (coherentNerveVertexEquiv lTopSimplicial.{u}).symm Y = y₀ :=
    Equiv.symm_apply_apply _ _
  have hx : lTopNerveIso.{u}.hom.app (op ⦋0⦌) x₀ = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app lTopNerveIso.{u}.inv_hom_id (op ⦋0⦌)) x
  have hy : lTopNerveIso.{u}.hom.app (op ⦋0⦌) y₀ = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app lTopNerveIso.{u}.inv_hom_id (op ⦋0⦌)) y
  obtain ⟨eMap⟩ := rightMappingSpace_iso_of_iso lTopNerveIso.{u} x₀ y₀
  have hKan : (inverseImageCore X.val.1 Y.val.1).KanComplex := by
    have := Y.val.2
    exact kanComplex_inverseImageCore X.val.1 Y.val.1
  let K : SSet.{u + 2} :=
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.val.1 Y.val.1)
  have hKsmall : FunctorToTypes.Small.{u + 1} K := IndAmbient.small_lift _
  have hKkan : K.KanComplex := inferInstance
  let g₁ : K ⟶ (X ⟶[SSet.{u + 2}] Y) := (lTopHomIso X Y).inv
  let g₂ : (X ⟶[SSet.{u + 2}] Y) ⟶ HigherToposTheory.rightMappingSpace
      ((coherentNerveVertexEquiv lTopSimplicial.{u}).symm X)
      ((coherentNerveVertexEquiv lTopSimplicial.{u}).symm Y) :=
    coherentHomToRightMapping X Y
  let g₃ : HigherToposTheory.rightMappingSpace
      ((coherentNerveVertexEquiv lTopSimplicial.{u}).symm X)
      ((coherentNerveVertexEquiv lTopSimplicial.{u}).symm Y) ⟶
      HigherToposTheory.rightMappingSpace x y :=
    eqToHom (by rw [hx₀, hy₀]) ≫ eMap.hom ≫ eqToHom (by rw [hx, hy])
  refine ⟨K, hKsmall, hKkan, g₁ ≫ g₂ ≫ g₃,
    simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (coherentHomToRightMapping_geometric X Y (kanComplex_lTopSimplicial_hom X Y))
        (simplicialGeometricWeakEquivalences.of_isIso _))⟩

/-- **`(LTop.{u})ᵒᵖ` is locally `(u + 1)`-small.** -/
theorem isEssentiallySmallSpace_rightMappingSpace_LTop_op
    (x y : (LTop.{u} : SSet.{u + 2}).op _⦋0⦌) :
    IsEssentiallySmallSpace.{u + 1} (HigherToposTheory.rightMappingSpace x y) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let x' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.opObjEquiv x
  let y' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := SSet.opObjEquiv y
  have hx : x = SSet.opObjEquiv.symm x' := (Equiv.symm_apply_apply _ _).symm
  have hy : y = SSet.opObjEquiv.symm y' := (Equiv.symm_apply_apply _ _).symm
  obtain ⟨K, hKs, hKk, g, hg⟩ := isEssentiallySmallSpace_rightMappingSpace_LTop y' x'
  have h2 := rightMappingSpaceToCylinderMappingFiber_geometricWeakEquivalence y' x'
  obtain ⟨inv3, hinv3L, hinv3R⟩ := hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber y' x'
  have hinv3 : simplicialGeometricWeakEquivalences inv3 :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨_, hinv3R, hinv3L⟩
  have hcomp : simplicialGeometricWeakEquivalences
      (g ≫ rightMappingSpaceCylinderInclusion y' x' ≫ inv3) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ hg
      (simplicialGeometricWeakEquivalences.comp_mem _ _ h2 hinv3)
  let eOp := leftMappingSpaceOpIso y' x'
  have h4 : simplicialGeometricWeakEquivalences
      (SSet.opFunctor.map (g ≫ rightMappingSpaceCylinderInclusion y' x' ≫ inv3) ≫ eOp.hom ≫
        (rightMappingSpaceIso (SSet.opObjEquiv.symm x') (SSet.opObjEquiv.symm y')).inv) :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff _).2 hcomp)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.of_isIso _))
  have hKops : FunctorToTypes.Small.{u + 1} K.op := fun d ↦
    small_of_injective (f := fun s : K.op.obj d ↦ SSet.opObjEquiv s)
      (fun _ _ h ↦ SSet.opObjEquiv.injective h)
  have hKopk : K.op.KanComplex := inferInstance
  rw [hx, hy]
  exact ⟨K.op, hKops, hKopk, _, h4⟩

private def lTopOpOpIso : (LTop.{u}.op : SSet.{u + 2}).op ≅ (LTop.{u} : SSet.{u + 2}) := by
  let f : (LTop.{u}.op : SSet.{u + 2}).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
    Subcomplex.lift
      (SSet.opFunctor.map LTop.{u}.op.ι ≫ (SSet.opFunctorCompOpFunctorIso.app catInfinity.{u + 1}).hom)
      (by rintro ⟨n⟩ _ ⟨x, rfl⟩; exact (SSet.opObjEquiv x).property)
  have hf : ∀ n : SimplexCategoryᵒᵖ, IsIso (f.app n) := fun n ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun a b h ↦ ?_, fun a ↦ ⟨SSet.opObjEquiv.symm ⟨SSet.opObjEquiv.symm a.val, a.property⟩, rfl⟩⟩
    exact SSet.opObjEquiv.injective (Subtype.ext (SSet.opObjEquiv.injective (congrArg Subtype.val h)))
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact asIso f

/-- **HTT Proposition 6.3.5.14 on `etaleSliceFunctor`.** For every ∞-topos `P` in `SSet.{u + 1}`,
`etaleSliceFunctor hP : (U P)ᵒᵖ ⟶ LTop.{u}` preserves `u`-small limits. -/
theorem preservesSmallLimits_etaleSliceFunctor {P : SSet.{u + 1}}
    (hP : IsInfinityTopos.{u, u + 1} P) :
    UniversalToposSheafMorphisms.PreservesSmallLimits.{u} (etaleSliceFunctor.{u} hP) := by
  have : P.Quasicategory := hP.quasicategory
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u}.op : SSet.{u + 2}).Quasicategory := quasicategory_LTopOp
  have : (LTop.{u}.op : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  obtain ⟨G, hG⟩ := hP.exists_isSliceFunctor
  let χ' : (SSet.uliftFunctor.{u + 2, u + 1}).obj P ⟶ (LTop.{u}.op : SSet.{u + 2}) :=
    G ≫ simplicialOvercategoryProjection (SSet.const (toposVertex hP))
  have hχ'_colim : PresheafAmbient.PreservesSmallColimits.{u, u + 2} χ' := by
    intro K _ q hq
    apply isColimitDiagram_LTopOp_of_isColimitDiagram
    have hGcol := ClassifiesCartesianFibration.preservesSmallColimits_of_descent.{u, u + 1}
      hG.classifies hP.admitsSmallColimits (fun _ _ _ h₁ h₂ ↦
        hP.isColimitDiagram_iff_isCartesianTransformation h₁ h₂) q hq
    have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
    have : ambientOppositeCatInfinity.{u + 1}.Quasicategory := inferInstance
    rw [← isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso catInfinity.oppositeIso.{u + 1}.hom)]
    simpa only [χ', Category.assoc] using hGcol
  let χ_op : ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op ⟶ (LTop.{u} : SSet.{u + 2}) :=
    SSet.opFunctor.map χ' ≫ lTopOpOpIso.{u}.hom
  have hχ_op_lim : UniversalToposSheafMorphisms.PreservesSmallLimits.{u} χ_op := by
    intro K _ q hq
    have : FunctorToTypes.Small.{u} K.op := RepresentableToposSheaves.small_op_of_small (K := K)
    let eP := SSet.opFunctorCompOpFunctorIso.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)
    let qOp : simplicialRightCone K.op ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P :=
      oppositeLimitConeDiagram q ≫ eP.hom
    have hqOp_col : IsColimitDiagram qOp := by
      have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).Quasicategory :=
        (quasicategory_ulift_iff P).2 inferInstance
      have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj P).op.Quasicategory := quasicategory_op
      have : ((SSet.opFunctor ⋙ SSet.opFunctor).obj
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)).Quasicategory := quasicategory_op
      have : ((𝟭 SSet).obj ((SSet.uliftFunctor.{u + 2, u + 1}).obj P)).Quasicategory :=
        (quasicategory_ulift_iff P).2 inferInstance
      have h1 : IsColimitDiagram (oppositeLimitConeDiagram q) :=
        (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hq
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eP.hom) _).2 h1
    have hImg : IsColimitDiagram (qOp ≫ χ') := hχ'_colim qOp hqOp_col
    rw [isLimitDiagram_iff_isColimitDiagram_opposite]
    have hComp : oppositeLimitConeDiagram (q ≫ χ_op) = (qOp ≫ χ') ≫
        (SSet.opFunctorCompOpFunctorIso.app (LTop.{u}.op : SSet.{u + 2})).inv ≫
          SSet.opFunctor.map lTopOpOpIso.{u}.hom := by
      have : ∀ (d : SimplexCategoryᵒᵖ) (x : (simplicialRightCone K.op).obj d),
          (oppositeLimitConeDiagram (q ≫ χ_op)).app d x =
          ((qOp ≫ χ') ≫ (SSet.opFunctorCompOpFunctorIso.app (LTop.{u}.op : SSet.{u + 2})).inv ≫
            SSet.opFunctor.map lTopOpOpIso.{u}.hom).app d x := by
        intro d x; rfl
      exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ (this d)
    rw [hComp]
    have : ((𝟭 SSet).obj (LTop.{u}.op : SSet.{u + 2})).Quasicategory := quasicategory_LTopOp
    have : (SSet.opFunctor.obj (LTop.{u} : SSet.{u + 2})).Quasicategory := quasicategory_op
    let eT := (SSet.opFunctorCompOpFunctorIso.app (LTop.{u}.op : SSet.{u + 2})).symm ≪≫
      SSet.opFunctor.mapIso lTopOpOpIso.{u}
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso eT.hom) (qOp ≫ χ')).2 hImg
  have hClass : ClassifiesLargeCartesianFibration
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (EtaleSliceFibration.targetEval P))
      (oppositeOfClassifier (χ_op ≫ LTop.{u}.ι)) := by
    have heq : oppositeOfClassifier (χ_op ≫ LTop.{u}.ι) =
        (χ' ≫ LTop.{u}.op.ι) ≫ catInfinity.oppositeIso.{u + 1}.hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [heq]
    exact ⟨isCartesianFibration_uliftFunctor_map hG.classifies.1, hG.classifies.2⟩
  have hHom : AreHomotopic χ_op (etaleSliceFunctor.{u} hP) :=
    areHomotopic_etaleSliceFunctor hP hClass
  intro K _ q hq
  exact (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left q)).1 (hχ_op_lim q hq)

/-- The locally `(u + 1)`-small Yoneda embedding on `(LTop.{u})ᵒᵖ` landing in
`Fun(LTop.{u}, spaces.{u + 1})`. -/
def lTopYonedaAmbient :
    (LTop.{u} : SSet.{u + 2}).op ⟶
      (ihom (LTop.{u} : SSet.{u + 2})).obj spaces.{u + 1} :=
  letI : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  letI : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  locallySmallYonedaEmbedding (LTop.{u} : SSet.{u + 2}).op
    isEssentiallySmallSpace_rightMappingSpace_LTop_op ≫
    (pre (SSet.opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).inv).app spaces.{u + 1}

/-- The functor `e_x : LTop.{u} ⟶ spaces.{u + 1}` corepresented by a vertex `x` of `LTop.{u}`. -/
@[expose] def lTopCorepresentableFunctor (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
  (SSet.functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1}).symm
    (lTopYonedaAmbient.{u}.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))

/-- **HTT Example 6.3.5.20 on mounted `LTop.{u}`.** Every corepresentable functor `e_x`
preserves all `(u + 1)`-small (and in particular `u`-small) limits. -/
theorem isLimitDiagram_lTopCorepresentableFunctor (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌)
    {K : SSet.{u + 2}} (q : simplicialLeftCone K ⟶ (LTop.{u} : SSet.{u + 2}))
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ lTopCorepresentableFunctor.{u} x) := by
  let U := SSet.uliftFunctor.{u + 3, u + 2}
  let L : SSet.{u + 2} := LTop.{u}
  have : L.Quasicategory := quasicategory_LTop
  have : L.op.Quasicategory := quasicategory_op
  have : L.op.op.Quasicategory := quasicategory_op
  have : (U.obj spaces.{u + 1}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let j := locallySmallYonedaEmbedding L.op isEssentiallySmallSpace_rightMappingSpace_LTop_op
  have hj : IsLocallySmallYonedaEmbedding L.op j :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L.op
      isEssentiallySmallSpace_rightMappingSpace_LTop_op
  let eL : L ≅ L.op.op := (SSet.opFunctorCompOpFunctorIso.app L).symm
  let F₀ : L.op.op ⟶ spaces.{u + 1} :=
    (SSet.functionSpaceVertexEquiv L.op.op spaces.{u + 1}).symm
      (j.app (op ⦋0⦌) (SSet.opObjEquiv.symm x))
  have hF₀ : eL.inv ≫ lTopCorepresentableFunctor.{u} x = F₀ := by
    have hv : lTopYonedaAmbient.{u}.app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
        ((pre eL.hom).app spaces.{u + 1}).app (op ⦋0⦌) (j.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) :=
      rfl
    have hpre : (SSet.functionSpaceVertexEquiv L spaces.{u + 1}).symm
        (((pre eL.hom).app spaces.{u + 1}).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ F₀)) =
        eL.hom ≫ F₀ := by
      apply (SSet.functionSpaceVertexEquiv L spaces.{u + 1}).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      apply uncurry_injective
      rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
      have h1 (A B : SSet.{u + 2}) (g : A ⟶ B) :
          uncurry (SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv A B g)) =
            fst A (Δ[0] : SSet.{u + 2}) ≫ g := by
        change uncurry (curry (fst A (Δ[0] : SSet.{u + 2}) ≫ g)) = _
        rw [uncurry_curry]
      rw [h1, h1, ← Category.assoc, whiskerRight_fst, Category.assoc]
    have hcorep : lTopCorepresentableFunctor.{u} x = eL.hom ≫ F₀ := by
      unfold lTopCorepresentableFunctor
      rw [hv]
      have hjEq : j.app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
          SSet.functionSpaceVertexEquiv L.op.op spaces.{u + 1} F₀ :=
        (Equiv.apply_symm_apply _ _).symm
      rw [hjEq]
      exact hpre
    rw [hcorep, Iso.inv_hom_id_assoc]
  have hValLift : (presheavesValueLift L.op).app (op ⦋0⦌)
      (ULift.up (SSet.functionSpaceVertexEquiv L.op.op spaces.{u + 1} F₀)) =
      SSet.functionSpaceVertexEquiv _ _ (U.map F₀ ≫ spacesValueUniverseLift.{u + 1}) :=
    presheavesValueLift_app_vertex F₀
  have hEq : U.map (eL.inv ≫ lTopCorepresentableFunctor.{u} x) ≫ spacesValueUniverseLift.{u + 1} =
      (SSet.functionSpaceVertexEquiv _ _).symm
        ((U.map j ≫ presheavesValueLift L.op).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x))) := by
    rw [hF₀]
    apply (SSet.functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    change _ = (presheavesValueLift L.op).app (op ⦋0⦌) (ULift.up (j.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)))
    rw [show j.app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
      SSet.functionSpaceVertexEquiv L.op.op spaces.{u + 1} F₀ from (Equiv.apply_symm_apply _ _).symm]
    exact hValLift.symm
  have hHom : AreHomotopic
      (U.map (eL.inv ≫ lTopCorepresentableFunctor.{u} x) ≫ spacesValueUniverseLift.{u + 1})
      (printedYonedaPresheaf (SSet.opObjEquiv.symm x)) := by
    rw [hEq]
    have : (printedPresheaves L.op).Quasicategory := functorSimplicialSet_quasicategory _ _
    obtain ⟨iso⟩ := hj.nonempty_iso_app (ULift.up (SSet.opObjEquiv.symm x))
    rw [AreHomotopic]
    refine ⟨?_⟩
    have h1 : (functorSimplicialSetVertexEquiv _ _).symm
        ((SSet.functionSpaceVertexEquiv _ _).symm
          ((U.map j ≫ presheavesValueLift L.op).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x)))) =
        (U.map j ≫ presheavesValueLift L.op).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x)) := by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
    have h2 : (functorSimplicialSetVertexEquiv _ _).symm
        (printedYonedaPresheaf (SSet.opObjEquiv.symm x)) =
        (printedYonedaEmbedding L.op).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x)) := by
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        ← printedYonedaPresheaf_asVertex]
    rw [h1, h2]
    exact iso
  have hq' : IsLimitDiagram (q ≫ eL.hom) :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso eL.hom) q).2 hq
  have hqL : IsLimitDiagram ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ eL.hom)) :=
    (isLimitDiagram_ulift_iff.{u + 2, u + 3} (q ≫ eL.hom)).2 hq'
  have hPY : IsLimitDiagram (((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ eL.hom)) ≫
      printedYonedaPresheaf (SSet.opObjEquiv.symm x)) :=
    isLimitDiagram_printedYonedaPresheaf _ hqL (SSet.opObjEquiv.symm x)
  have hLiftLim : IsLimitDiagram (((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ eL.hom)) ≫
      (U.map (eL.inv ≫ lTopCorepresentableFunctor.{u} x) ≫ spacesValueUniverseLift.{u + 1})) :=
    (isLimitDiagram_iff_of_areHomotopic (hHom.comp_left _)).2 hPY
  have hReassoc : ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ eL.hom)) ≫
      (U.map (eL.inv ≫ lTopCorepresentableFunctor.{u} x) ≫ spacesValueUniverseLift.{u + 1}) =
      ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ lTopCorepresentableFunctor.{u} x)) ≫
        spacesValueUniverseLift.{u + 1} := by
    rw [Category.assoc, Category.assoc, ← Category.assoc (U.map (q ≫ eL.hom)), ← U.map_comp,
      Category.assoc q, Iso.hom_inv_id_assoc]
  rw [hReassoc] at hLiftLim
  have hULim : IsLimitDiagram
      ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ lTopCorepresentableFunctor.{u} x)) :=
    isLimitDiagram_of_fullyFaithful spacesValueUniverseLift_isFullyFaithful.{u + 1} _ hLiftLim
  exact (isLimitDiagram_ulift_iff.{u + 2, u + 3} (q ≫ lTopCorepresentableFunctor.{u} x)).1 hULim

/-- **HTT Example 6.3.5.20 on mounted `LTop.{u}`.** Every corepresentable functor `e_x`
is a sheaf on `LTop.{u}` (`IsLTopSheaf`). -/
theorem isLTopSheaf_lTopCorepresentableFunctor (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsLTopSheaf.{u} (lTopCorepresentableFunctor.{u} x) := by
  intro i K _ q hq
  rw [UniversalToposSheafMorphisms.restrictToTopos, ← Category.assoc]
  exact isLimitDiagram_lTopCorepresentableFunctor x _
    (preservesSmallLimits_etaleSliceFunctor i.isTopos q hq)

/-- **HTT Example 6.3.5.20 on mounted `LTop.{u}`.** The Yoneda embedding
`lTopYoneda : (LTop.{u})ᵒᵖ ⟶ Shv̂(LTopᵒᵖ) = lTopSheaves.{u}`. -/
def lTopYoneda : (LTop.{u} : SSet.{u + 2}).op ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
  Subcomplex.lift lTopYonedaAmbient.{u} (by
    change Subcomplex.range lTopYonedaAmbient.{u} ≤ fullSubcategory _ _
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : v = SSet.opObjEquiv.symm (SSet.opObjEquiv v) := (Equiv.symm_apply_apply _ _).symm
    rw [hv]
    exact (mem_lTopSheaves_obj_zero.{u} _).1
      (by
        rw [mem_lTopSheaves_obj_zero]
        exact isLTopSheaf_lTopCorepresentableFunctor (SSet.opObjEquiv v)))

@[reassoc (attr := simp)]
theorem lTopYoneda_ι : lTopYoneda.{u} ≫ lTopSheaves.{u}.ι = lTopYonedaAmbient.{u} :=
  Subcomplex.lift_ι _ _

/-- The representable sheaf `e_X ∈ Shv̂(LTopᵒᵖ)` associated to an ∞-topos `X : LTopStrict.{u}`. -/
@[expose] def lTopRepresentable (X : LTopStrict.{u}) :
    (lTopSheaves.{u} : SSet.{u + 2}) _⦋0⦌ :=
  lTopYoneda.{u}.app (op ⦋0⦌) (SSet.opObjEquiv.symm (lTopVertex X))

/-- The morphism `e_Y ⟶ e_X` in `Shv̂(LTopᵒᵖ)` induced by an inverse image functor `f : X ⟶ Y`. -/
@[expose] def lTopRepresentableEdge {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}) :=
  (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
    SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge) ≫ lTopYoneda.{u}

/-- A morphism `α : Δ[1] ⟶ lTopSheaves.{u}` in `Shv̂(LTopᵒᵖ)` is *represented by an étale geometric
morphism* if there exist ∞-topoi `X, Y`, an étale geometric morphism `π : Y ⟶ X`
(`IsEtaleInverseImage π.inverseImage`), and an equivalence in `Fun(Δ¹, lTopSheaves.{u})` between
`α` and `lTopRepresentableEdge (.of_geometricMorphism π)`. -/
@[expose] def IsRepresentableByEtaleMorphism
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) : Prop :=
  ∃ (X Y : SSet.{u + 1}) (π : GeometricMorphism.{u, u + 1} Y X),
    IsEtaleInverseImage π.inverseImage ∧
    AreHomotopic α
      (lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
        (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π))

/-- **Limit preservation of `lTopYoneda`.** Every limit diagram in `(LTop.{u})ᵒᵖ` (in particular,
the opposite of every pushout square in `LTop.{u}`) is carried by `lTopYoneda` to a limit diagram
in `Shv̂(LTopᵒᵖ) = lTopSheaves.{u}`. -/
theorem isLimitDiagram_lTopYoneda {K : SSet.{u + 2}}
    (q : simplicialLeftCone K ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ lTopYoneda.{u}) := by
  let U := SSet.uliftFunctor.{u + 3, u + 2}
  let L : SSet.{u + 2} := LTop.{u}
  have : L.Quasicategory := quasicategory_LTop
  have : L.op.Quasicategory := quasicategory_op
  have : L.op.op.Quasicategory := quasicategory_op
  have : ((ihom L).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : ((ihom L.op.op).obj spaces.{u + 1}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (printedPresheaves L.op).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (U.obj ((ihom L.op.op).obj spaces.{u + 1})).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  -- Limits in `lTopSheaves` are reflected by `lTopSheaves.ι`.
  have hFF_shv : SimplicialMap.IsFullyFaithful (lTopSheaves.{u}.ι) := by
    unfold lTopSheaves sheavesOnLTop
    exact isFullyFaithful_fullSubcategory_ι (C := (ihom L).obj spaces.{u + 1}) _
  refine isLimitDiagram_of_fullyFaithful hFF_shv _ ?_
  rw [Category.assoc, lTopYoneda_ι]
  let j := locallySmallYonedaEmbedding L.op isEssentiallySmallSpace_rightMappingSpace_LTop_op
  let eL : L ≅ L.op.op := (SSet.opFunctorCompOpFunctorIso.app L).symm
  have hpreIso : IsIso ((pre eL.hom).app spaces.{u + 1}) :=
    (preIso eL).isIso_hom
  -- Factor `lTopYonedaAmbient` as `j ≫ (pre eL.hom).app spaces.{u + 1}`.
  change IsLimitDiagram (q ≫ j ≫ (pre eL.hom).app spaces.{u + 1})
  rw [← Category.assoc]
  refine (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso ((pre eL.hom).app spaces.{u + 1})) (q ≫ j)).2 ?_
  -- Lift to `U` and reflect along the fully faithful `presheavesValueLift L.op`.
  refine (isLimitDiagram_ulift_iff.{u + 2, u + 3} (q ≫ j)).1 ?_
  refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_presheavesValueLift L.op) _ ?_
  have hj : IsLocallySmallYonedaEmbedding L.op j :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L.op
      isEssentiallySmallSpace_rightMappingSpace_LTop_op
  have hReassoc : ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map (q ≫ j)) ≫
      presheavesValueLift L.op =
      ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map q) ≫
        (U.map j ≫ presheavesValueLift L.op) := by
    rw [U.map_comp, Category.assoc, Category.assoc, Category.assoc]
  rw [hReassoc]
  refine (isLimitDiagram_iff_of_areHomotopic (hj.comp_left _)).2 ?_
  have hqL : IsLimitDiagram ((uliftLeftConeIso.{u + 2, u + 3} K).inv ≫ U.map q) :=
    (isLimitDiagram_ulift_iff.{u + 2, u + 3} q).2 hq
  exact isLimitDiagram_printedYoneda_of_lifted _ hqL

/-! ### Part 2: Evaluation of `lTopRepresentableEdge` and Condition (2) of HTT Remark 6.3.5.26 -/

private theorem arrowVertex_ext_local {C : SSet.{v}}
    {v w : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌}
    (h : (arrowVertexEdge v).edge = (arrowVertexEdge w).edge) : v = w := by
  apply (arrowVertexEquiv C).injective
  apply SSet.yonedaEquiv.injective
  rw [arrowVertexEdge_edge_eq, arrowVertexEdge_edge_eq] at h
  exact h

private theorem areHomotopic_spacesEdge_of_isoSquare {A B A' B' : KanCat.{u + 1}}
    {f : A ⟶ B} {g : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B')
    (w : f ≫ eB.hom = eA.hom ≫ g) :
    AreHomotopic
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge)
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom g).edge) := by
  have := A.property; have := B.property; have := A'.property; have := B'.property
  have hw : f.hom ≫ eB.hom.hom = eA.hom.hom ≫ g.hom :=
    congrArg (fun k : A ⟶ B' ↦ k.hom) w
  have hs := isSquareWithSides_strictKanSquareNerve f eA.hom eB.hom g hw
  obtain ⟨w₀, w₁, F₂, -, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square hs.left hs.top hs.bottom hs.right
  have hedge {v w : ((ihom (Δ[1] : SSet.{u + 2})).obj spaces.{u + 1}) _⦋0⦌}
      (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint spaces.{u + 1} i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint spaces.{u + 1} i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hiso {x y x' y' : spaces.{u + 1} _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
      (h : e.edge = e'.edge) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
      IsEquivalenceEdge (SSet.yonedaEquiv.symm e'.edge) :=
    isIso_homMk_of_edge_eq e _ (h.trans (Equiv.apply_symm_apply _ _).symm) he
  have hE : IsEquivalenceEdge (SSet.yonedaEquiv.symm F₂.edge) :=
    isEquivalenceEdge_of_arrowEndpoints _
      (by rw [hedge]; exact hiso h₂₁ (isIso_homMk_spacesEdgeOfHom eA.hom
        (hasSimplicialHomotopyInverse_of_isIso eA.hom.hom)))
      (by rw [hedge]; exact hiso h₂₂ (isIso_homMk_spacesEdgeOfHom eB.hom
        (hasSimplicialHomotopyInverse_of_isIso eB.hom.hom)))
  have hw₀ : w₀ = SSet.functionSpaceVertexEquiv _ _
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge) :=
    arrowVertex_ext_local (h₂₀.symm.trans (by
      rw [arrowVertexEdge_edge_eq]
      change (spacesEdgeOfHom f).edge =
        SSet.yonedaEquiv ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge)))
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]))
  have hw₁ : w₁ = SSet.functionSpaceVertexEquiv _ _
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom g).edge) :=
    arrowVertex_ext_local (h₂₃.symm.trans (by
      rw [arrowVertexEdge_edge_eq]
      change (spacesEdgeOfHom g).edge =
        SSet.yonedaEquiv ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm (spacesEdgeOfHom g).edge)))
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]))
  rw [areHomotopic_iff_nonempty_iso]
  let eC := F₂.ofEq hw₀ hw₁
  have : IsIso (SSet.HomotopyCategory.homMk eC) :=
    isIso_homMk_of_edge_eq (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm F₂.edge))) eC
      (by simp [eC]; rfl) hE
  exact ⟨asIso (SSet.HomotopyCategory.homMk eC)⟩

private def lTopOppositeNerveIso :
    (LTop.{u} : SSet.{u + 2}).op ≅
      simplicialNerveFunctor.obj (NativeCoherentOpposite.O lTopSimplicial.{u}) :=
  SSet.opFunctor.mapIso lTopNerveIso.{u}.symm ≪≫ reversedNerveIso lTopSimplicial.{u}

private def lTopTwoVarBase :
    (LTop.{u} : SSet.{u + 2}).op.op ⊗ (LTop.{u} : SSet.{u + 2}).op ⟶
      simplicialNerveFunctor.obj
        (SimplicialCategoryProduct.obj
          (NativeCoherentOpposite.O (NativeCoherentOpposite.O lTopSimplicial.{u}))
          (NativeCoherentOpposite.O lTopSimplicial.{u})) :=
  let B₁ := NativeCoherentOpposite.O lTopSimplicial.{u}
  let u₀ := lTopOppositeNerveIso.{u}.hom
  CartesianMonoidalCategory.lift
    (fst _ _ ≫ SSet.opFunctor.map u₀ ≫ (reversedNerveIso B₁).hom)
    (snd _ _ ≫ u₀) ≫ nerveProductPair (NativeCoherentOpposite.O B₁) B₁

private theorem lTopTwoVarBase_π₁ :
    lTopTwoVarBase.{u} ≫
        simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
      fst _ _ ≫ SSet.opFunctor.map lTopOppositeNerveIso.{u}.hom ≫
        (reversedNerveIso (NativeCoherentOpposite.O lTopSimplicial.{u})).hom := by
  dsimp only [lTopTwoVarBase]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  exact EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

private theorem lTopTwoVarBase_π₂ :
    lTopTwoVarBase.{u} ≫
        simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) =
      snd _ _ ≫ lTopOppositeNerveIso.{u}.hom := by
  dsimp only [lTopTwoVarBase]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
  exact EnrichedFunctor.ext SSet.{u + 2} (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

private abbrev lTopOpCat : SmallSimplicialCategory.{u + 2} :=
  NativeCoherentOpposite.O lTopSimplicial.{u}

private abbrev lTopCospanE : SmallSimplicialCategory.{u + 2} :=
  cgSingularEnrichmentFunctor.{u + 2}.obj (cgRealizationEnrichmentFunctor.{u + 2}.obj lTopOpCat.{u})

private def lTopCospanPhi :
    coherentRealization.{u + 2}.obj (LTop.{u} : SSet.{u + 2}).op ⟶ lTopOpCat.{u} :=
  (coherentRealizationAdjunction.{u + 2}.homEquiv (LTop.{u} : SSet.{u + 2}).op lTopOpCat.{u}).symm
    lTopOppositeNerveIso.{u}.hom

private def lTopCospanPsi :
    realizationSingularCategory (LTop.{u} : SSet.{u + 2}).op ⟶ lTopCospanE.{u} :=
  cgSingularEnrichmentFunctor.{u + 2}.map
    (cgRealizationEnrichmentFunctor.{u + 2}.map lTopCospanPhi.{u})

private def lTopCospanIota : lTopOpCat.{u} ⟶ lTopCospanE.{u} :=
  cgEnrichmentAdjunction.{u + 2}.unit.app lTopOpCat.{u}

private theorem lTopCospan_comm :
    topUnit (LTop.{u} : SSet.{u + 2}).op ≫ simplicialNerveFunctor.map lTopCospanPsi.{u} =
      lTopOppositeNerveIso.{u}.hom ≫ simplicialNerveFunctor.map lTopCospanIota.{u} := by
  have hΦ : coherentRealizationAdjunction.{u + 2}.unit.app (LTop.{u} : SSet.{u + 2}).op ≫
      simplicialNerveFunctor.map lTopCospanPhi.{u} = lTopOppositeNerveIso.{u}.hom :=
    (coherentRealizationAdjunction.{u + 2}.homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have hnat : rsUnit (LTop.{u} : SSet.{u + 2}).op ≫ lTopCospanPsi.{u} =
      lTopCospanPhi.{u} ≫ lTopCospanIota.{u} :=
    (cgEnrichmentAdjunction.{u + 2}.unit.naturality lTopCospanPhi.{u}).symm
  rw [topologicalUnit_eq (LTop.{u} : SSet.{u + 2}).op, Category.assoc,
    ← simplicialNerveFunctor.map_comp, hnat, simplicialNerveFunctor.map_comp,
    ← Category.assoc, hΦ]

set_option backward.isDefEq.respectTransparency false in
private theorem lTop_psi_geometricWeakEquivalences :
    ∀ a b : realizationSingularCategory (LTop.{u} : SSet.{u + 2}).op,
      simplicialGeometricWeakEquivalences (lTopCospanPsi.{u}.map a b) := by
  let L : SSet.{u + 2} := LTop.{u}
  let N₂ := simplicialNerveFunctor.{u + 2}
  have : L.Quasicategory := quasicategory_LTop
  have : L.op.Quasicategory := quasicategory_op
  have hB₁ : ∀ a b : lTopOpCat.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    kanComplex_lTopSimplicial_hom b.unop a.unop
  have hE : ∀ a b : lTopCospanE.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.{u + 2}.obj lTopOpCat.{u}) a b
  have hιGeom : ∀ a b : lTopOpCat.{u},
      simplicialGeometricWeakEquivalences (lTopCospanIota.{u}.map a b) := fun a b ↦
    cgGeometricRealization_unit_weakEquivalence (a ⟶[SSet.{u + 2}] b)
  let : (N₂.obj (realizationSingularCategory L.op)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ (rsKan L.op)
  let : (N₂.obj lTopOpCat.{u}).Quasicategory := nerve_quasicategory_of_locallyKan _ hB₁
  let : (N₂.obj lTopCospanE.{u}).Quasicategory := nerve_quasicategory_of_locallyKan _ hE
  have hu₀ : SSet.categoricalEquivalences lTopOppositeNerveIso.{u}.hom :=
    SSet.categoricalEquivalences.of_isIso _
  have hιFF : ∀ x y : lTopOpCat.{u}, simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N₂.map lTopCospanIota.{u})
        ((coherentNerveVertexEquiv lTopOpCat.{u}).symm x)
        ((coherentNerveVertexEquiv lTopOpCat.{u}).symm y)) := fun x y ↦
    (geometric_bookRightMappingSpaceMap_iff_shared _ _ _).1
      ((geometric_enrichedMap_iff_rightMappingSpaceMap hB₁ hE lTopCospanIota.{u} x y).1 (hιGeom x y))
  have hTop : SSet.categoricalEquivalences (topUnit L.op) :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence L.op).categoricalEquivalences
  intro x y
  obtain ⟨a, ha⟩ := topUnit_surjective_vertices L.op x
  obtain ⟨b, hb⟩ := topUnit_surjective_vertices L.op y
  rw [geometric_enrichedMap_iff_rightMappingSpaceMap (rsKan L.op) hE lTopCospanPsi.{u} x y,
    geometric_bookRightMappingSpaceMap_iff_shared, ← ha, ← hb]
  have : simplicialGeometricWeakEquivalences.{u + 2}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hMapTop : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit L.op) a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hTop).2 a b)
  have hMapu₀ : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap lTopOppositeNerveIso.{u}.hom a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hu₀).2 a b)
  have hMapι : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (N₂.map lTopCospanIota.{u})
        (lTopOppositeNerveIso.{u}.hom.app (op ⦋0⦌) a)
        (lTopOppositeNerveIso.{u}.hom.app (op ⦋0⦌) b)) := by
    obtain ⟨x', hx'⟩ := (coherentNerveVertexEquiv lTopOpCat.{u}).symm.surjective
      (lTopOppositeNerveIso.{u}.hom.app (op ⦋0⦌) a)
    obtain ⟨y', hy'⟩ := (coherentNerveVertexEquiv lTopOpCat.{u}).symm.surjective
      (lTopOppositeNerveIso.{u}.hom.app (op ⦋0⦌) b)
    rw [← hx', ← hy']
    exact hιFF x' y'
  exact geometric_of_cospan_eq lTopCospan_comm a b hMapTop hMapu₀ hMapι

set_option backward.isDefEq.respectTransparency false in
private theorem lTop_twoVarBase_sameE :
    twoVarBase (LTop.{u} : SSet.{u + 2}).op ≫
        simplicialNerveFunctor.map
          (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom lTopCospanPsi.{u})
            lTopCospanPsi.{u}) =
      lTopTwoVarBase.{u} ≫
        simplicialNerveFunctor.map
          (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom lTopCospanIota.{u})
            lTopCospanIota.{u}) := by
  let L : SSet.{u + 2} := LTop.{u}
  let N₂ := simplicialNerveFunctor.{u + 2}
  refine nerve_product_ext ?_ ?_
  · calc
      (twoVarBase L.op ≫ N₂.map (SimplicialCategoryProduct.map
          (NativeCoherentOpposite.opHom lTopCospanPsi.{u}) lTopCospanPsi.{u})) ≫
          N₂.map (SimplicialCategoryProduct.π₁ _ _)
        = (twoVarBase L.op ≫ N₂.map (SimplicialCategoryProduct.π₁ _ _)) ≫
            N₂.map (NativeCoherentOpposite.opHom lTopCospanPsi.{u}) := by
            rw [Category.assoc, ← N₂.map_comp, SimplicialCategoryProduct.map_π₁, N₂.map_comp, ← Category.assoc]
      _ = fst L.op.op L.op ≫
            (SSet.opFunctor.map (topUnit L.op) ≫
              (reversedNerveIso (realizationSingularCategory L.op)).hom) ≫
            N₂.map (NativeCoherentOpposite.opHom lTopCospanPsi.{u}) := by
            rw [twoVarBase_π₁ L.op, Category.assoc, Category.assoc]
      _ = fst L.op.op L.op ≫
            SSet.opFunctor.map (topUnit L.op ≫ N₂.map lTopCospanPsi.{u}) ≫
            (reversedNerveIso lTopCospanE.{u}).hom := by
            rw [Category.assoc (SSet.opFunctor.map _), ← reverseNerve_naturality lTopCospanPsi.{u},
              ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp]
      _ = fst L.op.op L.op ≫
            (SSet.opFunctor.map lTopOppositeNerveIso.{u}.hom ≫ (reversedNerveIso lTopOpCat.{u}).hom) ≫
            N₂.map (NativeCoherentOpposite.opHom lTopCospanIota.{u}) := by
            rw [lTopCospan_comm, SSet.opFunctor.map_comp, Category.assoc,
              reverseNerve_naturality lTopCospanIota.{u}]
            simp only [Category.assoc]
            rfl
      _ = (lTopTwoVarBase.{u} ≫ N₂.map (SimplicialCategoryProduct.map
            (NativeCoherentOpposite.opHom lTopCospanIota.{u}) lTopCospanIota.{u})) ≫
            N₂.map (SimplicialCategoryProduct.π₁ _ _) := by
            rw [Category.assoc lTopTwoVarBase.{u}, ← N₂.map_comp, SimplicialCategoryProduct.map_π₁,
              N₂.map_comp, ← Category.assoc lTopTwoVarBase.{u}, lTopTwoVarBase_π₁]
            simp only [Category.assoc]
            rfl
  · calc
      (twoVarBase L.op ≫ N₂.map (SimplicialCategoryProduct.map
          (NativeCoherentOpposite.opHom lTopCospanPsi.{u}) lTopCospanPsi.{u})) ≫
          N₂.map (SimplicialCategoryProduct.π₂ _ _)
        = (twoVarBase L.op ≫ N₂.map (SimplicialCategoryProduct.π₂ _ _)) ≫
            N₂.map lTopCospanPsi.{u} := by
            rw [Category.assoc, ← N₂.map_comp, SimplicialCategoryProduct.map_π₂, N₂.map_comp, ← Category.assoc]
      _ = snd L.op.op L.op ≫ (topUnit L.op ≫ N₂.map lTopCospanPsi.{u}) := by
            rw [twoVarBase_π₂ L.op, Category.assoc]
      _ = snd L.op.op L.op ≫ (lTopOppositeNerveIso.{u}.hom ≫ N₂.map lTopCospanIota.{u}) := by
            rw [lTopCospan_comm]
      _ = (lTopTwoVarBase.{u} ≫ N₂.map (SimplicialCategoryProduct.map
            (NativeCoherentOpposite.opHom lTopCospanIota.{u}) lTopCospanIota.{u})) ≫
            N₂.map (SimplicialCategoryProduct.π₂ _ _) := by
            rw [Category.assoc lTopTwoVarBase.{u}, ← N₂.map_comp, SimplicialCategoryProduct.map_π₂,
              N₂.map_comp, ← Category.assoc lTopTwoVarBase.{u}, lTopTwoVarBase_π₂]
            simp only [Category.assoc]
            rfl

private theorem liftedSimplicialNerveMap_pulledTwoVariableHom
    {C D : SmallSimplicialCategory.{u + 2}}
    (hD : ∀ a b : D, (a ⟶[SSet.{u + 2}] b).KanComplex) (F : C ⟶ D) :
    liftedSimplicialNerveMap (pulledTwoVariableHom hD F) =
      (SSet.uliftFunctor.{u + 3, u + 2}).map
        (simplicialNerveFunctor.map
          (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom F) F)) ≫
      liftedSimplicialNerveMap (coherentTwoVariableHom D hD) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_printedYonedaMap_lTop :
    AreHomotopic (printedYonedaMap (LTop.{u} : SSet.{u + 2}).op)
      ((SSet.uliftFunctor.{u + 3, u + 2}).map lTopTwoVarBase.{u} ≫
        liftedSimplicialNerveMap (coherentTwoVariableHom
          lTopOpCat.{u} (fun a b ↦ kanComplex_lTopSimplicial_hom b.unop a.unop))) := by
  let L : SSet.{u + 2} := LTop.{u}
  let U := SSet.uliftFunctor.{u + 3, u + 2}
  have hB₁ : ∀ a b : lTopOpCat.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    kanComplex_lTopSimplicial_hom b.unop a.unop
  have hE : ∀ a b : lTopCospanE.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    singularEnrichmentHom_kanComplex (cgRealizationEnrichmentFunctor.{u + 2}.obj lTopOpCat.{u}) a b
  have hιGeom : ∀ a b : lTopOpCat.{u},
      simplicialGeometricWeakEquivalences (lTopCospanIota.{u}.map a b) := fun a b ↦
    cgGeometricRealization_unit_weakEquivalence (a ⟶[SSet.{u + 2}] b)
  have hA : AreHomotopic (printedYonedaMap L.op)
      (U.map (twoVarBase L.op) ≫
        liftedSimplicialNerveMap (pulledTwoVariableHom hE lTopCospanPsi.{u})) := by
    rw [printedYonedaMap_eq_twoVarBase L.op]
    exact (areHomotopic_twoVariableHom (rsKan L.op) hE lTopCospanPsi.{u}
      lTop_psi_geometricWeakEquivalences.{u}).comp_left _
  have hB : AreHomotopic
      (U.map lTopTwoVarBase.{u} ≫ liftedSimplicialNerveMap (coherentTwoVariableHom lTopOpCat.{u} hB₁))
      (U.map lTopTwoVarBase.{u} ≫
        liftedSimplicialNerveMap (pulledTwoVariableHom hE lTopCospanIota.{u})) :=
    (areHomotopic_twoVariableHom hB₁ hE lTopCospanIota.{u} hιGeom).comp_left _
  have hEqMid : U.map (twoVarBase L.op) ≫
        liftedSimplicialNerveMap (pulledTwoVariableHom hE lTopCospanPsi.{u}) =
      U.map lTopTwoVarBase.{u} ≫
        liftedSimplicialNerveMap (pulledTwoVariableHom hE lTopCospanIota.{u}) := by
    rw [liftedSimplicialNerveMap_pulledTwoVariableHom hE lTopCospanPsi.{u},
      liftedSimplicialNerveMap_pulledTwoVariableHom hE lTopCospanIota.{u},
      ← Category.assoc, ← U.map_comp, ← Category.assoc, ← U.map_comp, lTop_twoVarBase_sameE.{u}]
  exact hA.trans (hEqMid ▸ hB.symm)

private theorem eHomEquiv_comp_eHomCongr {C : Type*} [Category C]
    [EnrichedOrdinaryCategory SSet.{u + 2} C]
    {X Y X' Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (f : X ⟶ Y) :
    eHomEquiv SSet.{u + 2} f ≫ (Iso.eHomCongr SSet.{u + 2} eX eY).hom =
      eHomEquiv SSet.{u + 2} (eX.inv ≫ f ≫ eY.hom) := by
  have hPre : ∀ {W A B : C} (g : W ⟶ A) (k : A ⟶ B),
      eHomEquiv SSet.{u + 2} k ≫ eHomWhiskerRight SSet.{u + 2} g B =
        eHomEquiv SSet.{u + 2} (g ≫ k) := by
    intro W A B g k
    rw [eHomEquiv_comp, eHomWhiskerRight, ← Category.assoc, leftUnitor_inv_naturality,
      Category.assoc, ← MonoidalCategory.tensorHom_def'_assoc]
  have hPost : ∀ {A B Z : C} (k : A ⟶ B) (h : B ⟶ Z),
      eHomEquiv SSet.{u + 2} k ≫ eHomWhiskerLeft SSet.{u + 2} A h =
        eHomEquiv SSet.{u + 2} (k ≫ h) := by
    intro A B Z k h
    rw [eHomEquiv_comp, eHomWhiskerLeft, ← Category.assoc, rightUnitor_inv_naturality,
      Category.assoc, ← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.unitors_inv_equal]
  dsimp only [Iso.eHomCongr]
  rw [← Category.assoc, hPre, hPost, Category.assoc]

private theorem homMap_congr_functor
    {A B : SmallSimplicialCategory.{u + 2}}
    {F G : EnrichedFunctor SSet.{u + 2} A B} (h : F = G) {a b : A} {x y : B}
    (ha : F.obj a = x) (hb : F.obj b = y) :
    RightMappingComparison.homMap F ha hb =
      RightMappingComparison.homMap G (h ▸ ha) (h ▸ hb) := by
  subst h; rfl

private theorem enrichedFunctor_map_congr {V : Type*} [Category V] [MonoidalCategory V]
    {A B : Type*} [EnrichedCategory V A] [EnrichedCategory V B]
    {F G : EnrichedFunctor V A B} (h : F = G) {a b : A} {x y : B}
    (ha : F.obj a = x) (hb : F.obj b = y) :
    F.map a b ≫ eqToHom (by rw [ha, hb]) =
      G.map a b ≫ eqToHom (by rw [← h, ha, hb]) := by
  subst h; rfl

private theorem coherentNerveEdge_obj_zero_local {C : SmallSimplicialCategory.{u + 2}} {x y : C}
    (e : CoherentNerveEdge (C := C) x y) : (SSet.yonedaEquiv e.val).obj ⟨⟨0⟩⟩ = x := by
  have h : (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ e.val)).obj ⟨⟨0⟩⟩ = x := by
    have h0 := e.property.1
    rw [coherentNerveVertexEquiv_eval] at h0
    exact h0
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  exact h

private theorem coherentNerveEdge_obj_one_local {C : SmallSimplicialCategory.{u + 2}} {x y : C}
    (e : CoherentNerveEdge (C := C) x y) : (SSet.yonedaEquiv e.val).obj ⟨⟨1⟩⟩ = y := by
  have h : (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ e.val)).obj ⟨⟨0⟩⟩ = y := by
    have h0 := e.property.2
    rw [coherentNerveVertexEquiv_eval] at h0
    exact h0
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem spacesValueUniverseLift_spacesEdgeOfHom {A B : KanCat.{u + 1}} (r : A ⟶ B) :
    (uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 3, u + 2}).map (SSet.yonedaEquiv.symm (spacesEdgeOfHom r).edge) ≫
        spacesValueUniverseLift.{u + 1} =
      SSet.yonedaEquiv.symm
        (spacesEdgeOfHom
          ((liftKanObjIso A).inv ≫
            (ObjectProperty.homMk ((SSet.uliftFunctor.{u + 2, u + 1}).map r.hom) :
              rawKanLift.{u + 1}.obj A ⟶ rawKanLift.{u + 1}.obj B) ≫
            (liftKanObjIso B).hom)).edge := by
  let U := SSet.uliftFunctor.{u + 3, u + 2}
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let r_raw : rawKanLift.{u + 1}.obj A ⟶ rawKanLift.{u + 1}.obj B :=
    ObjectProperty.homMk (L.map r.hom)
  let r_lift : kanValueUniverseLift.{u + 1}.obj A ⟶ kanValueUniverseLift.{u + 1}.obj B :=
    (liftKanObjIso A).inv ≫ r_raw ≫ (liftKanObjIso B).hom
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  unfold spacesValueUniverseLift
  rw [← Category.assoc (U.map _), ← U.map_comp]
  have hobj (C : KanCat.{u + 1}) :
      (coherentNerveVertexEquiv smallKan.{u + 1})
        ((simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv.app (op ⦋0⦌)
          (spaces.ofKan C)) = C := by
    let G := (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv.app (op ⦋0⦌)
      (spaces.ofKan C)
    have htr := nerveSimplexEquiv_transport (C := KanCat.{u + 1}) (op ⦋0⦌) G
    have hG : nerveSimplexEquiv KanCat.{u + 1} (op ⦋0⦌) G = spaces.ofKan C :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv_hom_id
          (op ⦋0⦌)) (spaces.ofKan C)
    rw [hG] at htr
    rw [coherentNerveVertexEquiv_eval]
    exact (congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) htr.symm).trans rfl
  let e_small : CoherentNerveEdge (C := smallKan.{u + 1}) A B :=
    ⟨SSet.yonedaEquiv.symm (spacesEdgeOfHom r).edge ≫
        (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv, by
      constructor
      · change (coherentNerveVertexEquiv smallKan.{u + 1})
          (SSet.yonedaEquiv ((SSet.stdSimplex.δ (1 : Fin 2) ≫
            SSet.yonedaEquiv.symm (spacesEdgeOfHom r).edge) ≫
              (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv)) = A
        rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          (spacesEdgeOfHom r).src_eq]
        exact hobj A
      · change (coherentNerveVertexEquiv smallKan.{u + 1})
          (SSet.yonedaEquiv ((SSet.stdSimplex.δ (0 : Fin 2) ≫
            SSet.yonedaEquiv.symm (spacesEdgeOfHom r).edge) ≫
              (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv)) = B
        rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
          (spacesEdgeOfHom r).tgt_eq]
        exact hobj B⟩
  have hEval : SSet.yonedaEquiv ((uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
      U.map e_small.val ≫ liftedSimplicialNerveMap kanValueUniverseLift.{u + 1}) =
      (liftedSimplicialNerveMap kanValueUniverseLift.{u + 1}).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv e_small.val)) := rfl
  rw [hEval, liftedSimplicialNerveMap_edge]
  congr 1
  refine congrArg spacesEdgeOfHom ?_
  have heq_vert : coherentNerveEdgeEquiv (C := smallKan.{u + 1}) A B e_small =
      ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} r)) := by
    have htr := nerveSimplexEquiv_transport (C := KanCat.{u + 1}) (op ⦋1⦌)
      (SSet.yonedaEquiv e_small.val)
    have hnerve : (nerveSimplexEquiv KanCat.{u + 1} (op ⦋1⦌)) (SSet.yonedaEquiv e_small.val) =
        (spacesEdgeOfHom r).edge := by
      have h1 : SSet.yonedaEquiv e_small.val =
          (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv.app (op ⦋1⦌)
            (spacesEdgeOfHom r).edge := by
        change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (spacesEdgeOfHom r).edge ≫ _) = _
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [h1]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv_hom_id
          (op ⦋1⦌)) (spacesEdgeOfHom r).edge
    rw [hnerve] at htr
    rw [coherentNerveEdgeEquiv_apply]
    have hpi : coherentIntervalPathIso.{u + 2}.hom =
        eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} :=
      SimplicialEnrichedCollage.interval_hom_ext _ _
    rw [hpi]
    have hpath : eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} =
        Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1}) ≫
          (SimplicialThickening.uliftOrdinalHomIso.{u + 1, u + 2} 1 0 1).hom := by
      apply (cancel_mono coherentIntervalPathIso.inv).1
      exact CartesianMonoidalCategory.toUnit_unique _ _
    have h0 : (SSet.yonedaEquiv e_small.val).obj ⟨⟨0⟩⟩ = A :=
      coherentNerveEdge_obj_zero_local e_small
    have h1 : (SSet.yonedaEquiv e_small.val).obj ⟨⟨1⟩⟩ = B :=
      coherentNerveEdge_obj_one_local e_small
    have hStep : eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} ≫
        RightMappingComparison.homMap (SSet.yonedaEquiv e_small.val) h0 h1 =
        Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv SSet.{u + 1} r) := by
      rw [hpath, Category.assoc, Category.assoc]
      let Fcomp := (uliftOrdinalEnrichedFunctor.{u + 1, u + 2} 1).comp SSet.{u + 2}
        (SSet.yonedaEquiv e_small.val)
      have hComp : (SimplicialThickening.uliftOrdinalHomIso.{u + 1, u + 2} 1 0 1).hom ≫
          RightMappingComparison.homMap (SSet.yonedaEquiv e_small.val) h0 h1 =
          Fcomp.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (by rw [show Fcomp.obj ⟨⟨0⟩⟩ = A from h0,
            show Fcomp.obj ⟨⟨1⟩⟩ = B from h1]) := by
        simp only [RightMappingComparison.homMap, Fcomp]; rfl
      rw [hComp, enrichedFunctor_map_congr htr.symm (show Fcomp.obj ⟨⟨0⟩⟩ = A from h0)
        (show Fcomp.obj ⟨⟨1⟩⟩ = B from h1)]
      change Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1}) ≫
        L.map ((spacesEdgeOfHom r).edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫ 𝟙 _ = _
      rw [Category.comp_id, ← L.map_comp]
      have hr : eHomEquiv SSet.{u + 1} thickenedIntervalPath.{u + 1} ≫
          (spacesEdgeOfHom r).edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = eHomEquiv SSet.{u + 1} r :=
        (eHomEquiv_thickeningFunctorHom (C := KanCat.{u + 1}) _ _).symm.trans
          (congrArg (eHomEquiv SSet.{u + 1})
            (simplicialNerveEdgeHom_ordinaryToSimplicialNerve r))
      rw [hr]
    change (eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} ≫
      RightMappingComparison.homMap (SSet.yonedaEquiv e_small.val) h0 h1).app (op ⦋0⦌)
        PUnit.unit = _
    rw [hStep]
    rfl
  rw [heq_vert]
  apply (eHomEquiv SSet.{u + 2}).injective
  apply (SSet.unitHomEquiv _).injective
  simp only [kanHomOfVertex, Equiv.apply_symm_apply]
  have hraw : (rawKanLift.{u + 1}.map A B).app (op ⦋0⦌)
      (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} r))) =
      SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 2} r_raw) :=
    simplicialULiftExpComparison_vertex r.hom
  change ((Iso.eHomCongr SSet.{u + 2} (liftKanObjIso A) (liftKanObjIso B)).hom.app (op ⦋0⦌))
      ((rawKanLift.{u + 1}.map A B).app (op ⦋0⦌)
        (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 1} r)))) =
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u + 2} r_lift)
  rw [hraw]
  exact congrArg (SSet.unitHomEquiv _)
    (eHomEquiv_comp_eHomCongr (liftKanObjIso A) (liftKanObjIso B) r_raw)

set_option backward.isDefEq.respectTransparency false in
private theorem lTopTwoVarBase_eval_eq
    {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f)
    (Z : LTopStrict.{u}) :
    let L : SSet.{u + 2} := LTop.{u}
    let U := SSet.uliftFunctor.{u + 3, u + 2}
    let B₁ : SmallSimplicialCategory.{u + 2} := NativeCoherentOpposite.O lTopSimplicial.{u}
    let hB₁ : ∀ a b : B₁, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
      kanComplex_lTopSimplicial_hom b.unop a.unop
    let eL : L ≅ L.op.op := (SSet.opFunctorCompOpFunctorIso.app L).symm
    let e_op : (Δ[1] : SSet.{u + 2}) ⟶ L.op :=
      (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
        SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge)
    let z' : L.op.op _⦋0⦌ := eL.hom.app (op ⦋0⦌) (lTopVertex Z)
    let preMap : (Y ⟶[SSet.{u + 2}] Z) ⟶ (X ⟶[SSet.{u + 2}] Z) :=
      (λ_ _).inv ≫ lTopArrow hf ▷ _ ≫ eComp SSet.{u + 2} X Y Z
    let A_B₁ : KanCat.{u + 2} := ⟨Y ⟶[SSet.{u + 2}] Z, kanComplex_lTopSimplicial_hom Y Z⟩
    let B_B₁ : KanCat.{u + 2} := ⟨X ⟶[SSet.{u + 2}] Z, kanComplex_lTopSimplicial_hom X Z⟩
    (uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
      U.map (lift (SSet.const z') e_op ≫ lTopTwoVarBase.{u}) ≫
        liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁) =
      SSet.yonedaEquiv.symm
        (spacesEdgeOfHom (X := A_B₁) (Y := B_B₁) (ObjectProperty.homMk preMap)).edge := by
  intro L U B₁ hB₁ eL e_op z' preMap A_B₁ B_B₁
  have hVertZ : simplicialNerveVertex Z = (coherentNerveVertexEquiv lTopSimplicial.{u}).symm Z := by
    apply (coherentNerveVertexEquiv lTopSimplicial.{u}).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  let e_nerve : CoherentNerveEdge (C := lTopSimplicial.{u}) X Y :=
    ⟨SSet.yonedaEquiv.symm (simplicialNerveEdge (LTopStrict.hom hf)).edge, by
      constructor
      · change (coherentNerveVertexEquiv lTopSimplicial.{u})
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫
            SSet.yonedaEquiv.symm (simplicialNerveEdge (LTopStrict.hom hf)).edge)) = X
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        change (coherentNerveVertexEquiv lTopSimplicial.{u})
          ((SimplicialNerve LTopStrict.{u}).δ 1 (simplicialNerveEdge (LTopStrict.hom hf)).edge) = X
        rw [(simplicialNerveEdge (LTopStrict.hom hf)).src_eq]
        rw [show simplicialNerveVertex X = (coherentNerveVertexEquiv lTopSimplicial.{u}).symm X by
          apply (coherentNerveVertexEquiv lTopSimplicial.{u}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl]
        exact Equiv.apply_symm_apply _ _
      · change (coherentNerveVertexEquiv lTopSimplicial.{u})
          (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫
            SSet.yonedaEquiv.symm (simplicialNerveEdge (LTopStrict.hom hf)).edge)) = Y
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        change (coherentNerveVertexEquiv lTopSimplicial.{u})
          ((SimplicialNerve LTopStrict.{u}).δ 0 (simplicialNerveEdge (LTopStrict.hom hf)).edge) = Y
        rw [(simplicialNerveEdge (LTopStrict.hom hf)).tgt_eq]
        rw [show simplicialNerveVertex Y = (coherentNerveVertexEquiv lTopSimplicial.{u}).symm Y by
          apply (coherentNerveVertexEquiv lTopSimplicial.{u}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl]
        exact Equiv.apply_symm_apply _ _⟩
  have he_op_eq : e_op ≫ lTopOppositeNerveIso.{u}.hom = e_nerve.op.val := by
    dsimp only [e_op, lTopOppositeNerveIso]
    rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ← Category.assoc (SSet.opFunctor.map _), ← SSet.opFunctor.map_comp]
    have hinv : SSet.yonedaEquiv.symm (lTopEdge hf).edge ≫ lTopNerveIso.{u}.inv =
        e_nerve.val := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app lTopNerveIso.{u}.hom_inv_id (op ⦋1⦌))
        (simplicialNerveEdge (LTopStrict.hom hf)).edge
    rw [hinv]; rfl
  have hz'_eq : (SSet.const z' : (Δ[1] : SSet.{u + 2}) ⟶ L.op.op) ≫
      SSet.opFunctor.map lTopOppositeNerveIso.{u}.hom ≫ (reversedNerveIso B₁).hom =
      SSet.const ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B₁)).symm (op (op Z))) := by
    rw [SSet.const_comp]
    congr 1
    dsimp only [z', eL, lTopOppositeNerveIso]
    have hRevObj : ∀ (C' : SmallSimplicialCategory.{u + 2}) (c : C'),
        (reversedNerveIso C').hom.app (op ⦋0⦌)
          (SSet.opObjEquiv.symm ((coherentNerveVertexEquiv C').symm c)) =
          (coherentNerveVertexEquiv (NativeCoherentOpposite.O C')).symm (op c) := by
      intro C' c
      apply (coherentNerveVertexEquiv (NativeCoherentOpposite.O C')).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
      have h0 : ((coherentNerveVertexEquiv C').symm c).obj ⟨0⟩ = c :=
        (coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)
      change op (((coherentNerveVertexEquiv C').symm c).obj ⟨0⟩) = op c
      exact congrArg op h0
    have h1 : (SSet.opFunctor.map lTopNerveIso.{u}.inv).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (lTopVertex Z)) =
        SSet.opObjEquiv.symm (simplicialNerveVertex Z) := by
      change SSet.opObjEquiv.symm (lTopNerveIso.{u}.inv.app (op ⦋0⦌) (lTopVertex Z)) = _
      congr 1
      exact ConcreteCategory.congr_hom (NatTrans.congr_app lTopNerveIso.{u}.hom_inv_id (op ⦋0⦌))
        (simplicialNerveVertex Z)
    have h2 : (reversedNerveIso lTopSimplicial.{u}).hom.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (simplicialNerveVertex Z)) =
        (coherentNerveVertexEquiv B₁).symm (op Z) := by
      rw [hVertZ]; exact hRevObj lTopSimplicial.{u} Z
    have h3 : (SSet.opFunctor.map
        (SSet.opFunctor.map lTopNerveIso.{u}.inv ≫ (reversedNerveIso lTopSimplicial.{u}).hom)).app
        (op ⦋0⦌) ((SSet.opFunctorCompOpFunctorIso.app L).inv.app (op ⦋0⦌) (lTopVertex Z)) =
        SSet.opObjEquiv.symm ((coherentNerveVertexEquiv B₁).symm (op Z)) := by
      change SSet.opObjEquiv.symm ((reversedNerveIso lTopSimplicial.{u}).hom.app (op ⦋0⦌)
        ((SSet.opFunctor.map lTopNerveIso.{u}.inv).app (op ⦋0⦌)
          (SSet.opObjEquiv.symm (lTopVertex Z)))) = _
      rw [h1]
      exact congrArg SSet.opObjEquiv.symm h2
    change (reversedNerveIso B₁).hom.app (op ⦋0⦌)
      ((SSet.opFunctor.map (SSet.opFunctor.map lTopNerveIso.{u}.inv ≫
        (reversedNerveIso lTopSimplicial.{u}).hom)).app (op ⦋0⦌)
          ((SSet.opFunctorCompOpFunctorIso.app L).inv.app (op ⦋0⦌) (lTopVertex Z))) = _
    rw [h3]
    exact hRevObj B₁ (op Z)
  have hBasePair : lift (SSet.const z') e_op ≫ lTopTwoVarBase.{u} =
      lift (SSet.const ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B₁)).symm (op (op Z))))
        e_nerve.op.val ≫ nerveProductPair (NativeCoherentOpposite.O B₁) B₁ := by
    dsimp only [lTopTwoVarBase]
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst_assoc, hz'_eq]
    · rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd_assoc, he_op_eq]
  have he_nerve_eq : coherentNerveEdgeEquiv (C := B₁) (op Y) (op X) e_nerve.op =
      SSet.unitHomEquiv _ (lTopArrow hf) := by
    rw [coherentNerveEdgeEquiv_op, coherentNerveEdgeEquiv_apply]
    have hpath : coherentIntervalPathIso.{u + 2}.hom =
        eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} :=
      SimplicialEnrichedCollage.interval_hom_ext _ _
    rw [hpath]
    change SSet.unitHomEquiv _
      (eHomEquiv SSet.{u + 2} thickenedIntervalPath.{u + 2} ≫
        RightMappingComparison.homMap (SSet.yonedaEquiv e_nerve.val)
          (coherentNerveEdge_obj_zero_local e_nerve)
          (coherentNerveEdge_obj_one_local e_nerve)) = _
    have hev : SSet.yonedaEquiv e_nerve.val = (simplicialNerveEdge (LTopStrict.hom hf)).edge :=
      Equiv.apply_symm_apply _ _
    let I1 : SmallSimplicialCategory.{u + 2} :=
      EnrichedCat.of SSet.{u + 2} (SimplicialThickening (ULift.{u + 2} (Fin 2)))
    rw [homMap_congr_functor (A := I1) (B := lTopSimplicial.{u}) hev]
    simp only [RightMappingComparison.homMap, eqToHom_refl, Category.comp_id]
    exact congrArg (SSet.unitHomEquiv _) (thickenedIntervalPath_lTopEdge hf)
  have hPreEq : (ρ_ _).inv ≫ _ ◁ lTopArrow hf ≫ eComp SSet.{u + 2} (op Z : B₁) (op Y) (op X) =
      preMap := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, hBasePair]
  change (nerveHomDiagram hB₁
      (SSet.const ((coherentNerveVertexEquiv (NativeCoherentOpposite.O B₁)).symm (op (op Z))))
      e_nerve.op.val).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _))) = _
  rw [nerveHomDiagram_edge_postcompose hB₁ e_nerve.op (lTopArrow hf) he_nerve_eq]
  exact congrArg (fun g ↦ (spacesEdgeOfHom (X := A_B₁) (Y := B_B₁)
    (ObjectProperty.homMk g)).edge) hPreEq

set_option backward.isDefEq.respectTransparency false in
/-- **Evaluation of `lTopRepresentableEdge` at an ∞-topos `Z`.**
For any inverse image functor `f : X ⟶ Y` between ∞-topoi `X, Y : LTopStrict.{u}` and any
∞-topos `Z : LTopStrict.{u}`, evaluating `lTopRepresentableEdge hf : Δ[1] ⟶ lTopSheaves.{u}` at
`lTopVertex Z` yields an edge of `spaces.{u + 1}` which is homotopic in `Fun(Δ¹, spaces.{u + 1})`
to the edge corresponding to `inverseImageCoreRestriction hf Z.val.1`. -/
theorem areHomotopic_lTopRepresentableEdge_eval
    {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f)
    (Z : LTopStrict.{u}) :
    letI : Z.val.1.Quasicategory := Z.val.2
    letI : (inverseImageCore Y.val.1 Z.val.1).KanComplex := kanComplex_inverseImageCore Y.val.1 Z.val.1
    letI : (inverseImageCore X.val.1 Z.val.1).KanComplex := kanComplex_inverseImageCore X.val.1 Z.val.1
    AreHomotopic
      (lTopRepresentableEdge hf ≫ lTopSheaves.{u}.ι ≫
        evalAtVertex (lTopVertex Z) spaces.{u + 1})
      (SSet.yonedaEquiv.symm
        (spacesEdgeOfHom
          (X := KanCat.of (inverseImageCore Y.val.1 Z.val.1))
          (Y := KanCat.of (inverseImageCore X.val.1 Z.val.1))
          (ObjectProperty.homMk (inverseImageCoreRestriction hf Z.val.1))).edge) := by
  let : Z.val.1.Quasicategory := Z.val.2
  let : (inverseImageCore Y.val.1 Z.val.1).KanComplex := kanComplex_inverseImageCore Y.val.1 Z.val.1
  let : (inverseImageCore X.val.1 Z.val.1).KanComplex := kanComplex_inverseImageCore X.val.1 Z.val.1
  let L : SSet.{u + 2} := LTop.{u}
  let U := SSet.uliftFunctor.{u + 3, u + 2}
  let B₁ : SmallSimplicialCategory.{u + 2} := NativeCoherentOpposite.O lTopSimplicial.{u}
  have hB₁ : ∀ a b : B₁, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    kanComplex_lTopSimplicial_hom b.unop a.unop
  have : L.Quasicategory := quasicategory_LTop
  have : L.op.Quasicategory := quasicategory_op
  have : L.op.op.Quasicategory := quasicategory_op
  have : (U.obj spaces.{u + 1}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply AreHomotopic.of_uliftFunctor_map
  apply AreHomotopic.of_comp_isFullyFaithful spacesValueUniverseLift_isFullyFaithful.{u + 1}
  let eL : L ≅ L.op.op := (SSet.opFunctorCompOpFunctorIso.app L).symm
  let j := locallySmallYonedaEmbedding L.op isEssentiallySmallSpace_rightMappingSpace_LTop_op
  have hj : IsLocallySmallYonedaEmbedding L.op j :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L.op
      isEssentiallySmallSpace_rightMappingSpace_LTop_op
  let e_op : (Δ[1] : SSet.{u + 2}) ⟶ L.op :=
    (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm (lTopEdge hf).edge)
  let z' : L.op.op _⦋0⦌ := eL.hom.app (op ⦋0⦌) (lTopVertex Z)
  have hpre_eval : (pre eL.hom).app spaces.{u + 1} ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1} =
      evalAtVertex z' spaces.{u + 1} := by
    rw [comp_evalAtVertex, ← Category.id_comp ((pre eL.hom).app spaces.{u + 1}), uncurry_pre_app,
      uncurry_id_eq_ev, ← Category.assoc]
    change (lift (SSet.const (lTopVertex Z)) (𝟙 _) ≫ (eL.hom ▷ _)) ≫
        (ihom.ev L.op.op).app spaces.{u + 1} =
      lift (SSet.const z') (𝟙 _) ≫ (ihom.ev L.op.op).app spaces.{u + 1}
    congr 1
  have hLHS_eq : lTopRepresentableEdge hf ≫ lTopSheaves.{u}.ι ≫
      evalAtVertex (lTopVertex Z) spaces.{u + 1} =
      e_op ≫ j ≫ evalAtVertex z' spaces.{u + 1} := by
    unfold lTopRepresentableEdge
    rw [Category.assoc, Category.assoc, lTopYoneda_ι_assoc]
    change e_op ≫ (j ≫ (pre eL.hom).app spaces.{u + 1}) ≫
      evalAtVertex (lTopVertex Z) spaces.{u + 1} = _
    rw [Category.assoc j, hpre_eval]
  have hEvalLift : U.map (evalAtVertex z' spaces.{u + 1}) ≫ spacesValueUniverseLift.{u + 1} =
      presheavesValueLift L.op ≫ evalAtVertex (ULift.up z') spaces.{u + 2} := by
    unfold presheavesValueLift
    rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
    congr 1
    rw [comp_evalAtVertex, simplicialULiftExpComparison, MonoidalClosed.uncurry_curry]
    apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s'
    change (U.map (evalAtVertex z' spaces.{u + 1})).app d' s' =
      (U.map ((ihom.ev L.op.op).app spaces.{u + 1})).app d'
        ((Functor.LaxMonoidal.μ U L.op.op ((ihom L.op.op).obj spaces.{u + 1})).app d'
          ((SSet.const (ULift.up z') : U.obj ((ihom L.op.op).obj spaces.{u + 1}) ⟶ _).app d' s', s'))
    rw [ulift_μ_app]; rfl
  have hLHS_hom : AreHomotopic
      (U.map (lTopRepresentableEdge hf ≫ lTopSheaves.{u}.ι ≫
        evalAtVertex (lTopVertex Z) spaces.{u + 1}) ≫ spacesValueUniverseLift.{u + 1})
      (U.map (lift (SSet.const z') e_op ≫ lTopTwoVarBase.{u}) ≫
        liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁)) := by
    rw [hLHS_eq, U.map_comp e_op, U.map_comp j, Category.assoc, Category.assoc, hEvalLift,
      ← Category.assoc (U.map j)]
    have h1 : AreHomotopic
        (U.map e_op ≫ (U.map j ≫ presheavesValueLift L.op) ≫
          evalAtVertex (ULift.up z') spaces.{u + 2})
        (U.map e_op ≫ printedYonedaEmbedding L.op ≫
          evalAtVertex (ULift.up z') spaces.{u + 2}) :=
      ((hj.comp_right _).comp_left _)
    have h2 : U.map e_op ≫ printedYonedaEmbedding L.op ≫
        evalAtVertex (ULift.up z') spaces.{u + 2} =
        U.map (lift (SSet.const z') e_op) ≫ printedYonedaMap L.op := by
      rw [comp_evalAtVertex, printedYonedaEmbedding, MonoidalClosed.uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      change (Functor.LaxMonoidal.μ U L.op.op L.op).app d
          ((SSet.const (ULift.up z') : U.obj L.op ⟶ _).app d (ULift.up (e_op.app d x.down)),
            ULift.up (e_op.app d x.down)) = _
      rw [ulift_μ_app]; rfl
    rw [h2] at h1
    have h3 : AreHomotopic (U.map (lift (SSet.const z') e_op) ≫ printedYonedaMap L.op)
        (U.map (lift (SSet.const z') e_op ≫ lTopTwoVarBase.{u}) ≫
          liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁)) := by
      rw [U.map_comp, Category.assoc]
      exact areHomotopic_printedYonedaMap_lTop.comp_left _
    exact h1.trans h3
  let preMap : (Y ⟶[SSet.{u + 2}] Z) ⟶ (X ⟶[SSet.{u + 2}] Z) :=
    (λ_ _).inv ≫ lTopArrow hf ▷ _ ≫ eComp SSet.{u + 2} X Y Z
  let A_B₁ : KanCat.{u + 2} := ⟨Y ⟶[SSet.{u + 2}] Z, kanComplex_lTopSimplicial_hom Y Z⟩
  let B_B₁ : KanCat.{u + 2} := ⟨X ⟶[SSet.{u + 2}] Z, kanComplex_lTopSimplicial_hom X Z⟩
  let A_small : KanCat.{u + 1} := KanCat.of (inverseImageCore Y.val.1 Z.val.1)
  let B_small : KanCat.{u + 1} := KanCat.of (inverseImageCore X.val.1 Z.val.1)
  let r_small : A_small ⟶ B_small := ObjectProperty.homMk (inverseImageCoreRestriction hf Z.val.1)
  let r_raw : rawKanLift.{u + 1}.obj A_small ⟶ rawKanLift.{u + 1}.obj B_small :=
    ObjectProperty.homMk ((SSet.uliftFunctor.{u + 2, u + 1}).map (inverseImageCoreRestriction hf Z.val.1))
  let r_lift : kanValueUniverseLift.{u + 1}.obj A_small ⟶ kanValueUniverseLift.{u + 1}.obj B_small :=
    (liftKanObjIso A_small).inv ≫ r_raw ≫ (liftKanObjIso B_small).hom
  let isoY : A_B₁ ≅ kanValueUniverseLift.{u + 1}.obj A_small :=
    { hom := ObjectProperty.homMk (lTopHomIso Y Z).hom ≫ (liftKanObjIso A_small).hom
      inv := (liftKanObjIso A_small).inv ≫ ObjectProperty.homMk (lTopHomIso Y Z).inv
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        apply ObjectProperty.hom_ext; exact (lTopHomIso Y Z).hom_inv_id
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (ObjectProperty.homMk _)]
        have h : (ObjectProperty.homMk (lTopHomIso Y Z).inv : rawKanLift.{u + 1}.obj A_small ⟶ A_B₁) ≫
            ObjectProperty.homMk (lTopHomIso Y Z).hom = 𝟙 _ := by
          apply ObjectProperty.hom_ext; exact (lTopHomIso Y Z).inv_hom_id
        rw [h, Category.id_comp, Iso.inv_hom_id] }
  let isoX : B_B₁ ≅ kanValueUniverseLift.{u + 1}.obj B_small :=
    { hom := ObjectProperty.homMk (lTopHomIso X Z).hom ≫ (liftKanObjIso B_small).hom
      inv := (liftKanObjIso B_small).inv ≫ ObjectProperty.homMk (lTopHomIso X Z).inv
      hom_inv_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc]
        apply ObjectProperty.hom_ext; exact (lTopHomIso X Z).hom_inv_id
      inv_hom_id := by
        rw [Category.assoc, ← Category.assoc (ObjectProperty.homMk _)]
        have h : (ObjectProperty.homMk (lTopHomIso X Z).inv : rawKanLift.{u + 1}.obj B_small ⟶ B_B₁) ≫
            ObjectProperty.homMk (lTopHomIso X Z).hom = 𝟙 _ := by
          apply ObjectProperty.hom_ext; exact (lTopHomIso X Z).inv_hom_id
        rw [h, Category.id_comp, Iso.inv_hom_id] }
  have hSqComm : (ObjectProperty.homMk preMap : A_B₁ ⟶ B_B₁) ≫ isoX.hom = isoY.hom ≫ r_lift := by
    apply ObjectProperty.hom_ext
    have hcomp : preMap ≫ (lTopHomIso X Z).hom =
        (lTopHomIso Y Z).hom ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
          (inverseImageCoreRestriction hf Z.val.1) := lTopArrow_eComp_lTopHomIso hf Z
    change (preMap ≫ (lTopHomIso X Z).hom) ≫ (liftKanObjIso B_small).hom.hom =
      (((lTopHomIso Y Z).hom ≫ (liftKanObjIso A_small).hom.hom) ≫
        (liftKanObjIso A_small).inv.hom) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (inverseImageCoreRestriction hf Z.val.1) ≫
        (liftKanObjIso B_small).hom.hom
    have hcancel : (liftKanObjIso A_small).hom.hom ≫ (liftKanObjIso A_small).inv.hom = 𝟙 _ :=
      congrArg (fun k : rawKanLift.{u + 1}.obj A_small ⟶ rawKanLift.{u + 1}.obj A_small ↦ k.hom)
        (liftKanObjIso A_small).hom_inv_id
    rw [Category.assoc (lTopHomIso Y Z).hom, hcancel]
    erw [Category.comp_id]
    rw [hcomp, Category.assoc]
  have hMidToRHS : AreHomotopic
      ((uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
        U.map (lift (SSet.const z') e_op ≫ lTopTwoVarBase.{u}) ≫
          liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁))
      ((uliftStdIso.{u + 2, u + 3} ⦋1⦌).inv ≫
        U.map (SSet.yonedaEquiv.symm (spacesEdgeOfHom r_small).edge) ≫
          spacesValueUniverseLift.{u + 1}) := by
    rw [lTopTwoVarBase_eval_eq hf Z, spacesValueUniverseLift_spacesEdgeOfHom r_small]
    exact areHomotopic_spacesEdge_of_isoSquare isoY isoX hSqComm
  have hMidToRHS' : AreHomotopic
      (U.map (lift (SSet.const z') e_op ≫ lTopTwoVarBase.{u}) ≫
        liftedSimplicialNerveMap (coherentTwoVariableHom B₁ hB₁))
      (U.map (SSet.yonedaEquiv.symm (spacesEdgeOfHom r_small).edge) ≫
        spacesValueUniverseLift.{u + 1}) := by
    have h := hMidToRHS.comp_left (uliftStdIso.{u + 2, u + 3} ⦋1⦌).hom
    simpa only [Iso.hom_inv_id_assoc] using h
  exact hLHS_hom.trans hMidToRHS'

private theorem spacesHom_comp_homotopy_of_homMk_square
    {x y : spaces.{u + 1} _⦋0⦌} {A' B' : KanCat.{u + 1}}
    (e : spaces.{u + 1}.Edge x y)
    (a : spaces.{u + 1}.Edge x (spaces.ofKan A'))
    (b : spaces.{u + 1}.Edge y (spaces.ofKan B'))
    (r : A' ⟶ B')
    (hComm : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk b =
      SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk (spacesEdgeOfHom r)) :
    Nonempty (SSet.Homotopy
      ((spacesHom e).hom ≫ (spacesHom b).hom)
      ((spacesHom a).hom ≫ r.hom)) := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ : ∃ f : X ⟶ Y, e = spacesEdgeOfHom f := ⟨_, (spacesEdgeOfHom_spacesHom e).symm⟩
  obtain ⟨fa, rfl⟩ : ∃ fa : X ⟶ A', a = spacesEdgeOfHom fa := ⟨_, (spacesEdgeOfHom_spacesHom a).symm⟩
  obtain ⟨fb, rfl⟩ : ∃ fb : Y ⟶ B', b = spacesEdgeOfHom fb := ⟨_, (spacesEdgeOfHom_spacesHom b).symm⟩
  simp only [spacesHom_spacesEdgeOfHom]
  exact (homMk_spacesEdgeOfHom_eq_iff_homotopy (f ≫ fb) (fa ≫ r)).1 (by
    rw [homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp]; exact hComm)

/-- **Homotopy-square form of evaluating `lTopRepresentableEdge` at `Z`.**
For any inverse image functor `f : X ⟶ Y` and any `Z : LTopStrict.{u}`, the Kan complex map
`(spacesHom (ev_Z(lTopRepresentableEdge hf))).hom` fits in a homotopy-commutative square with
`inverseImageCoreRestriction hf Z.val.1` whose horizontal maps are homotopy equivalences. -/
theorem exists_homotopySquare_lTopRepresentableEdge_eval
    {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f)
    (Z : LTopStrict.{u}) :
    letI : Z.val.1.Quasicategory := Z.val.2
    let e := (SSet.Edge.mk' (SSet.yonedaEquiv
      (lTopRepresentableEdge hf ≫ lTopSheaves.{u}.ι ≫
        evalAtVertex (lTopVertex Z) spaces.{u + 1})))
    ∃ (a : (spaces.vertexEquiv _).obj ⟶ inverseImageCore Y.val.1 Z.val.1)
      (b : (spaces.vertexEquiv _).obj ⟶ inverseImageCore X.val.1 Z.val.1),
      HasSimplicialHomotopyInverse a ∧ HasSimplicialHomotopyInverse b ∧
      Nonempty (SSet.Homotopy
        ((spacesHom e).hom ≫ b)
        (a ≫ inverseImageCoreRestriction hf Z.val.1)) := by
  let : Z.val.1.Quasicategory := Z.val.2
  let : (inverseImageCore Y.val.1 Z.val.1).KanComplex := kanComplex_inverseImageCore Y.val.1 Z.val.1
  let : (inverseImageCore X.val.1 Z.val.1).KanComplex := kanComplex_inverseImageCore X.val.1 Z.val.1
  let eL := lTopRepresentableEdge hf ≫ lTopSheaves.{u}.ι ≫
    evalAtVertex (lTopVertex Z) spaces.{u + 1}
  let e := SSet.Edge.mk' (SSet.yonedaEquiv eL)
  let rKan : KanCat.of (inverseImageCore Y.val.1 Z.val.1) ⟶
      KanCat.of (inverseImageCore X.val.1 Z.val.1) :=
    ObjectProperty.homMk (inverseImageCoreRestriction hf Z.val.1)
  have hHom : AreHomotopic eL (SSet.yonedaEquiv.symm (spacesEdgeOfHom rKan).edge) :=
    areHomotopic_lTopRepresentableEdge_eval hf Z
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom
  obtain ⟨edgeSq, hedgeSq⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have hIsoSq : IsIso (SSet.HomotopyCategory.homMk edgeSq) := hedgeSq ▸ iso.isIso_hom
  let sq : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ spaces.{u + 1} :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm edgeSq.edge)
  have h0 : IsIso (SSet.HomotopyCategory.homMk (edgeSq.map (arrowEndpoint spaces.{u + 1} 0))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 1} 0))
      (SSet.HomotopyCategory.homMk edgeSq)
  have h1 : IsIso (SSet.HomotopyCategory.homMk (edgeSq.map (arrowEndpoint spaces.{u + 1} 1))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 1} 1))
      (SSet.HomotopyCategory.homMk edgeSq)
  have hEvalZero (g : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}) :
      (arrowEndpoint spaces.{u + 1} 0).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ g) =
        spaces.{u + 1}.δ 1 (SSet.yonedaEquiv g) := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u + 1}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ g) = _
    rw [evalAtVertex_functionSpaceVertexEquiv, ← SSet.stdSimplex.yonedaEquiv_δ_comp g 1,
      stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  have hEvalOne (g : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}) :
      (arrowEndpoint spaces.{u + 1} 1).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ g) =
        spaces.{u + 1}.δ 0 (SSet.yonedaEquiv g) := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u + 1}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ g) = _
    rw [evalAtVertex_functionSpaceVertexEquiv, ← SSet.stdSimplex.yonedaEquiv_δ_comp g 0,
      stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  let aEdge : spaces.{u + 1}.Edge (spaces.{u + 1}.δ 1 (SSet.yonedaEquiv eL))
      (spaces.ofKan (KanCat.of (inverseImageCore Y.val.1 Z.val.1))) :=
    (edgeSq.map (arrowEndpoint spaces.{u + 1} 0)).ofEq
      (hEvalZero eL)
      ((hEvalZero _).trans (by rw [Equiv.apply_symm_apply]; exact (spacesEdgeOfHom rKan).src_eq))
  let bEdge : spaces.{u + 1}.Edge (spaces.{u + 1}.δ 0 (SSet.yonedaEquiv eL))
      (spaces.ofKan (KanCat.of (inverseImageCore X.val.1 Z.val.1))) :=
    (edgeSq.map (arrowEndpoint spaces.{u + 1} 1)).ofEq
      (hEvalOne eL)
      ((hEvalOne _).trans (by rw [Equiv.apply_symm_apply]; exact (spacesEdgeOfHom rKan).tgt_eq))
  have haIso : IsIso (SSet.HomotopyCategory.homMk aEdge) :=
    isIso_homMk_of_edge_eq (edgeSq.map (arrowEndpoint spaces.{u + 1} 0)) aEdge rfl h0
  have hbIso : IsIso (SSet.HomotopyCategory.homMk bEdge) :=
    isIso_homMk_of_edge_eq (edgeSq.map (arrowEndpoint spaces.{u + 1} 1)) bEdge rfl h1
  have hEdgeHom {x y : spaces.{u + 1} _⦋0⦌} (ed : spaces.{u + 1}.Edge x y) :
      (spacesEdgeOfHom (spacesHom ed)).edge = ed.edge := by
    obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
    obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
    exact congrArg SSet.Edge.edge (spacesEdgeOfHom_spacesHom ed)
  have haInv : HasSimplicialHomotopyInverse (spacesHom aEdge).hom := by
    have hA : (spacesEdgeOfHom (spacesHom aEdge)).edge = aEdge.edge := hEdgeHom aEdge
    have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom (spacesHom aEdge))) :=
      isIso_homMk_of_edge_eq aEdge _ hA.symm haIso
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact this
  have hbInv : HasSimplicialHomotopyInverse (spacesHom bEdge).hom := by
    have hB : (spacesEdgeOfHom (spacesHom bEdge)).edge = bEdge.edge := hEdgeHom bEdge
    have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom (spacesHom bEdge))) :=
      isIso_homMk_of_edge_eq bEdge _ hB.symm hbIso
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact this
  have hComm : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk bEdge =
      SSet.HomotopyCategory.homMk aEdge ≫ SSet.HomotopyCategory.homMk (spacesEdgeOfHom rKan) := by
    exact comp_eq_comp_ofEq edgeSq
      (by
        change e.edge = (arrowVertexEdge (SSet.functionSpaceVertexEquiv _ _ eL)).edge
        rw [arrowVertexEdge_edge_eq]
        change e.edge = SSet.yonedaEquiv ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ eL))
        rw [Equiv.symm_apply_apply]; rfl)
      rfl rfl
      (by
        change (spacesEdgeOfHom rKan).edge = (arrowVertexEdge (SSet.functionSpaceVertexEquiv _ _
          (SSet.yonedaEquiv.symm (spacesEdgeOfHom rKan).edge))).edge
        rw [arrowVertexEdge_edge_eq]
        change (spacesEdgeOfHom rKan).edge = SSet.yonedaEquiv ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm (spacesEdgeOfHom rKan).edge)))
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply])
  refine ⟨(spacesHom aEdge).hom, (spacesHom bEdge).hom, haInv, hbInv,
    spacesHom_comp_homotopy_of_homMk_square e aEdge bEdge rKan hComm⟩

/-- **Condition (2) of HTT Remark 6.3.5.26 (for a slice étale morphism).**
For any étale slice geometric morphism `π : X_{/U} ⟶ X` and any ∞-topos `Z : LTopStrict.{u}`,
every homotopy fiber of `lTopRepresentableEdge (.of_geometricMorphism π)` evaluated at `lTopVertex Z`
is essentially `u`-small (`HasEssentiallySmallFiberAt`). -/
theorem hasEssentiallySmallFiberAt_lTopRepresentableEdge_slice
    {X : SSet.{u + 1}} {U : X _⦋0⦌}
    [(simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (π : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (Z : LTopStrict.{u})
    (y : (spaces.vertexEquiv _).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt
      (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
        (lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
          (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π) ≫
          lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y := by
  let : Z.val.1.Quasicategory := Z.val.2
  let : (inverseImageCore (LTopStrict.of π.sourceTopos).val.1 Z.val.1).KanComplex :=
    kanComplex_inverseImageCore _ _
  let : (inverseImageCore (LTopStrict.of π.targetTopos).val.1 Z.val.1).KanComplex :=
    kanComplex_inverseImageCore _ _
  let : (inverseImageCore (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X))
      Z.val.1).KanComplex :=
    kanComplex_inverseImageCore _ _
  let : (inverseImageCore X Z.val.1).KanComplex := kanComplex_inverseImageCore _ _
  let eL := lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
      (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π) ≫
    lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1}
  obtain ⟨a, b, ha, hb, hsq⟩ :=
    exists_homotopySquare_lTopRepresentableEdge_eval
      (X := LTopStrict.of π.targetTopos) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π) Z
  have := (spaces.vertexEquiv (spaces.{u + 1}.δ 1 (SSet.yonedaEquiv eL))).property
  have := (spaces.vertexEquiv (spaces.{u + 1}.δ 0 (SSet.yonedaEquiv eL))).property
  rw [hasEssentiallySmallFiberAt_iff_of_homotopySquare ha hb hsq y]
  obtain ⟨E, c, q, hc, hq, hfac, hfib⟩ :=
    exists_fibration_inverseImageCoreRestriction_slice π hπ Z.property
  have : HomotopicalAlgebra.Fibration q := hq
  have : E.KanComplex := kanComplex_of_fibration_to_kan q
  have hcInv : HasSimplicialHomotopyInverse c :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan c).1 hc
  let R : KanFibrationReplacement (inverseImageCoreRestriction (.of_geometricMorphism π) Z.val.1) :=
    ⟨E, c, q, hfac, hq, hcInv⟩
  rw [hasEssentiallySmallFiberAt_iff_of_replacement R]
  let φv : (inverseImageCore X Z.val.1) _⦋0⦌ := b.app (op ⦋0⦌) y
  let φ : X ⟶ Z.val.1 := (SSet.functionSpaceVertexEquiv X Z.val.1).symm φv.1.1
  have hφ : IsInverseImageFunctor φ := mem_inverseImageFunctors.1 φv.1.2
  have hφEq : inverseImageCoreVertex hφ = φv := by
    apply Subtype.ext; apply Subtype.ext
    rw [inverseImageCoreVertex_val]
    exact (inverseImageVertex_val hφ).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨t, ht⟩ := Z.property.connectivityAmbient.exists_isFinal
  obtain ⟨d, hd⟩ := hfib hφ t ht
  change IsEssentiallySmallSpace.{u} (pullback R.p (SSet.const φv))
  rw [← hφEq]
  have : (cylinderMappingFiber t (φ.app (op ⦋0⦌) U)).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex _ _
  have : (pullback q (SSet.const (inverseImageCoreVertex hφ) : (Δ[0] : SSet.{u + 1}) ⟶ _)).KanComplex := by
    have : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
    have : HomotopicalAlgebra.Fibration (pullback.snd q (SSet.const (inverseImageCoreVertex hφ) :
        (Δ[0] : SSet.{u + 1}) ⟶ _)) := kanFibration_pullback_snd q _
    exact kanComplex_of_fibration_to_kan (pullback.snd q _)
  exact (isEssentiallySmallSpace_cylinderMappingFiber_of_isInfinityTopos Z.property t
    (φ.app (op ⦋0⦌) U)).of_we
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan d).1 hd))

/-! ### Part 2b: Full Condition (2) of HTT Remark 6.3.5.26 for arbitrary étale representable morphisms -/

private theorem spacesHom_comp_homotopy_of_homMk_square_edges
    {x y x' y' : spaces.{u + 1} _⦋0⦌}
    (e₁ : spaces.{u + 1}.Edge x y)
    (a : spaces.{u + 1}.Edge x x')
    (b : spaces.{u + 1}.Edge y y')
    (e₂ : spaces.{u + 1}.Edge x' y')
    (hComm : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk b =
      SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk e₂) :
    Nonempty (SSet.Homotopy
      ((spacesHom e₁).hom ≫ (spacesHom b).hom)
      ((spacesHom a).hom ≫ (spacesHom e₂).hom)) := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨X', rfl⟩ := spaces.vertexEquiv.symm.surjective x'
  obtain ⟨Y', rfl⟩ := spaces.vertexEquiv.symm.surjective y'
  obtain ⟨f₁, rfl⟩ : ∃ f₁ : X ⟶ Y, e₁ = spacesEdgeOfHom f₁ := ⟨_, (spacesEdgeOfHom_spacesHom e₁).symm⟩
  obtain ⟨fa, rfl⟩ : ∃ fa : X ⟶ X', a = spacesEdgeOfHom fa := ⟨_, (spacesEdgeOfHom_spacesHom a).symm⟩
  obtain ⟨fb, rfl⟩ : ∃ fb : Y ⟶ Y', b = spacesEdgeOfHom fb := ⟨_, (spacesEdgeOfHom_spacesHom b).symm⟩
  obtain ⟨f₂, rfl⟩ : ∃ f₂ : X' ⟶ Y', e₂ = spacesEdgeOfHom f₂ := ⟨_, (spacesEdgeOfHom_spacesHom e₂).symm⟩
  simp only [spacesHom_spacesEdgeOfHom]
  exact (homMk_spacesEdgeOfHom_eq_iff_homotopy (f₁ ≫ fb) (fa ≫ f₂)).1 (by
    rw [homMk_spacesEdgeOfHom_comp, homMk_spacesEdgeOfHom_comp]; exact hComm)

theorem exists_homotopySquare_of_areHomotopic_spacesEdge
    {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}} (hHom : AreHomotopic e₁ e₂) :
    let ed₁ := SSet.Edge.mk' (SSet.yonedaEquiv e₁)
    let ed₂ := SSet.Edge.mk' (SSet.yonedaEquiv e₂)
    ∃ (a : (spaces.vertexEquiv _).obj ⟶ (spaces.vertexEquiv _).obj)
      (b : (spaces.vertexEquiv _).obj ⟶ (spaces.vertexEquiv _).obj),
      HasSimplicialHomotopyInverse a ∧ HasSimplicialHomotopyInverse b ∧
      Nonempty (SSet.Homotopy
        ((spacesHom ed₁).hom ≫ b)
        (a ≫ (spacesHom ed₂).hom)) := by
  let ed₁ := SSet.Edge.mk' (SSet.yonedaEquiv e₁)
  let ed₂ := SSet.Edge.mk' (SSet.yonedaEquiv e₂)
  obtain ⟨iso⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hHom
  obtain ⟨edgeSq, hedgeSq⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have hIsoSq : IsIso (SSet.HomotopyCategory.homMk edgeSq) := hedgeSq ▸ iso.isIso_hom
  have h0 : IsIso (SSet.HomotopyCategory.homMk (edgeSq.map (arrowEndpoint spaces.{u + 1} 0))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 1} 0))
      (SSet.HomotopyCategory.homMk edgeSq)
  have h1 : IsIso (SSet.HomotopyCategory.homMk (edgeSq.map (arrowEndpoint spaces.{u + 1} 1))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (arrowEndpoint spaces.{u + 1} 1))
      (SSet.HomotopyCategory.homMk edgeSq)
  have hEvalZero (g : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}) :
      (arrowEndpoint spaces.{u + 1} 0).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ g) =
        spaces.{u + 1}.δ 1 (SSet.yonedaEquiv g) := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u + 1}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ g) = _
    rw [evalAtVertex_functionSpaceVertexEquiv, ← SSet.stdSimplex.yonedaEquiv_δ_comp g 1,
      stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  have hEvalOne (g : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}) :
      (arrowEndpoint spaces.{u + 1} 1).app (op ⦋0⦌) (SSet.functionSpaceVertexEquiv _ _ g) =
        spaces.{u + 1}.δ 0 (SSet.yonedaEquiv g) := by
    change (evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u + 1}).app (op ⦋0⦌)
      (SSet.functionSpaceVertexEquiv _ _ g) = _
    rw [evalAtVertex_functionSpaceVertexEquiv, ← SSet.stdSimplex.yonedaEquiv_δ_comp g 0,
      stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const]
  let aEdge : spaces.{u + 1}.Edge (spaces.{u + 1}.δ 1 (SSet.yonedaEquiv e₁))
      (spaces.{u + 1}.δ 1 (SSet.yonedaEquiv e₂)) :=
    (edgeSq.map (arrowEndpoint spaces.{u + 1} 0)).ofEq (hEvalZero e₁) (hEvalZero e₂)
  let bEdge : spaces.{u + 1}.Edge (spaces.{u + 1}.δ 0 (SSet.yonedaEquiv e₁))
      (spaces.{u + 1}.δ 0 (SSet.yonedaEquiv e₂)) :=
    (edgeSq.map (arrowEndpoint spaces.{u + 1} 1)).ofEq (hEvalOne e₁) (hEvalOne e₂)
  have haIso : IsIso (SSet.HomotopyCategory.homMk aEdge) :=
    isIso_homMk_of_edge_eq (edgeSq.map (arrowEndpoint spaces.{u + 1} 0)) aEdge rfl h0
  have hbIso : IsIso (SSet.HomotopyCategory.homMk bEdge) :=
    isIso_homMk_of_edge_eq (edgeSq.map (arrowEndpoint spaces.{u + 1} 1)) bEdge rfl h1
  have hEdgeHom {x y : spaces.{u + 1} _⦋0⦌} (ed : spaces.{u + 1}.Edge x y) :
      (spacesEdgeOfHom (spacesHom ed)).edge = ed.edge := by
    obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
    obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
    exact congrArg SSet.Edge.edge (spacesEdgeOfHom_spacesHom ed)
  have haInv : HasSimplicialHomotopyInverse (spacesHom aEdge).hom := by
    have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom (spacesHom aEdge))) :=
      isIso_homMk_of_edge_eq aEdge _ (hEdgeHom aEdge).symm haIso
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact this
  have hbInv : HasSimplicialHomotopyInverse (spacesHom bEdge).hom := by
    have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom (spacesHom bEdge))) :=
      isIso_homMk_of_edge_eq bEdge _ (hEdgeHom bEdge).symm hbIso
    rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
      spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
    exact this
  have hComm : SSet.HomotopyCategory.homMk ed₁ ≫ SSet.HomotopyCategory.homMk bEdge =
      SSet.HomotopyCategory.homMk aEdge ≫ SSet.HomotopyCategory.homMk ed₂ := by
    exact comp_eq_comp_ofEq edgeSq
      (by
        change ed₁.edge = (arrowVertexEdge (SSet.functionSpaceVertexEquiv _ _ e₁)).edge
        rw [arrowVertexEdge_edge_eq]
        change ed₁.edge = SSet.yonedaEquiv ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ e₁))
        rw [Equiv.symm_apply_apply]; rfl)
      rfl rfl
      (by
        change ed₂.edge = (arrowVertexEdge (SSet.functionSpaceVertexEquiv _ _ e₂)).edge
        rw [arrowVertexEdge_edge_eq]
        change ed₂.edge = SSet.yonedaEquiv ((SSet.functionSpaceVertexEquiv _ _).symm
          (SSet.functionSpaceVertexEquiv _ _ e₂))
        rw [Equiv.symm_apply_apply]; rfl)
  exact ⟨(spacesHom aEdge).hom, (spacesHom bEdge).hom, haInv, hbInv,
    spacesHom_comp_homotopy_of_homMk_square_edges ed₁ aEdge bEdge ed₂ hComm⟩

private theorem homIsoULiftEquivalenceCore_app_zero_local {C D : SmallQuasicategory.{u + 1}}
    (x : (C ⟶[SSet.{u + 2}] D) _⦋0⦌) :
    ((SSet.equivalenceCore ((ihom C.1).obj D.1)).ι.app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x).down) =
      SSet.functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x) := by
  let φ := simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have : IsIso φ := isIso_simplicialULiftExpComparison.{u + 1, u + 2} C.1 D.1
  have hComp := catInfinity.homIsoULiftEquivalenceCore_hom_comp C D
  have hFun : ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (SSet.equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x) =
      ULift.up (SSet.functionSpaceVertexEquiv C.1 D.1 (catInfinity.homVertexEquiv C D x)) := by
    apply ((mono_iff_injective (φ.app (op ⦋0⦌))).1 ((NatTrans.mono_iff_mono_app φ).1 inferInstance _))
    have hL : φ.app (op ⦋0⦌) (((SSet.uliftFunctor.{u + 2, u + 1}).map
        (SSet.equivalenceCore ((ihom C.1).obj D.1)).ι).app (op ⦋0⦌)
        ((catInfinity.homIsoULiftEquivalenceCore C D).hom.app (op ⦋0⦌) x)) =
        (catInfinity.homInclusion C D).app (op ⦋0⦌) x := by
      simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using
        ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) x
    rw [hL, catInfinity.homInclusion_app_vertex x]
    exact (simplicialULiftExpComparison_vertex (catInfinity.homVertexEquiv C D x)).symm
  exact congrArg ULift.down hFun

/-- Homotopic inverse image functors `f, g : X ⟶ Y` represent the same morphism in the homotopy
category of `LTop.{u}`. -/
theorem homMk_lTopEdge_eq_of_areHomotopic {X Y : LTopStrict.{u}} {f g : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g) (h : AreHomotopic f g) :
    SSet.HomotopyCategory.homMk (lTopEdge (X := X) (Y := Y) hf) =
      SSet.HomotopyCategory.homMk (lTopEdge (X := X) (Y := Y) hg) := by
  let : X.val.1.Quasicategory := X.val.2
  let : Y.val.1.Quasicategory := Y.val.2
  let : (functorSimplicialSet X.val.1 Y.val.1).Quasicategory :=
    functorSimplicialSet_quasicategory X.val.1 Y.val.1
  let : ((ihom X.val.1).obj Y.val.1).Quasicategory :=
    functorSimplicialSet_quasicategory X.val.1 Y.val.1
  obtain ⟨iso⟩ := h
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  have hMemCore : e.edge ∈ (SSet.equivalenceCore ((ihom X.val.1).obj Y.val.1)).obj (op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk e).2 (he ▸ inferInstance)
  let eUp : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (SSet.equivalenceCore ((ihom X.val.1).obj Y.val.1) : SSet.{u + 1})) _⦋1⦌ :=
    ULift.up ⟨e.edge, hMemCore⟩
  let s := (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv.app (op ⦋1⦌) eUp
  have hEnd (u : (X.val ⟶[SSet.{u + 2}] Y.val) _⦋0⦌) (k : X.val.1 ⟶ Y.val.1)
      (heq : ((catInfinity.homIsoULiftEquivalenceCore X.val Y.val).hom.app (op ⦋0⦌) u).down.val =
        SSet.functionSpaceVertexEquiv X.val.1 Y.val.1 k) :
      u = (catInfinity.homVertexEquiv X.val Y.val).symm k := by
    apply (catInfinity.homVertexEquiv X.val Y.val).injective
    rw [Equiv.apply_symm_apply]
    apply (SSet.functionSpaceVertexEquiv X.val.1 Y.val.1).injective
    rw [← heq, ← homIsoULiftEquivalenceCore_app_zero_local u]; rfl
  have hs1 : (X.val ⟶[SSet.{u + 2}] Y.val).δ 1 s =
      (catInfinity.homVertexEquiv X.val Y.val).symm f := by
    apply hEnd _ f
    have h2 := NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv
      (SimplexCategory.δ (n := 0) 1).op eUp
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv_hom_id (op ⦋0⦌))
      (((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (SSet.equivalenceCore ((ihom X.val.1).obj Y.val.1) : SSet.{u + 1})).δ 1 eUp)
    change ((catInfinity.homIsoULiftEquivalenceCore X.val Y.val).hom.app (op ⦋0⦌)
      ((X.val ⟶[SSet.{u + 2}] Y.val).δ 1 s)).down.val = _
    rw [show (X.val ⟶[SSet.{u + 2}] Y.val).δ 1 s =
        (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv.app (op ⦋0⦌)
          (((SSet.uliftFunctor.{u + 2, u + 1}).obj
            (SSet.equivalenceCore ((ihom X.val.1).obj Y.val.1) : SSet.{u + 1})).δ 1 eUp) from h2.symm,
      show (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).hom.app (op ⦋0⦌)
          ((catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv.app (op ⦋0⦌) _) = _ from h1]
    exact e.src_eq
  have hs0 : (X.val ⟶[SSet.{u + 2}] Y.val).δ 0 s =
      (catInfinity.homVertexEquiv X.val Y.val).symm g := by
    apply hEnd _ g
    have h2 := NatTrans.naturality_apply (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv
      (SimplexCategory.δ (n := 0) 0).op eUp
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv_hom_id (op ⦋0⦌))
      (((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (SSet.equivalenceCore ((ihom X.val.1).obj Y.val.1) : SSet.{u + 1})).δ 0 eUp)
    change ((catInfinity.homIsoULiftEquivalenceCore X.val Y.val).hom.app (op ⦋0⦌)
      ((X.val ⟶[SSet.{u + 2}] Y.val).δ 0 s)).down.val = _
    rw [show (X.val ⟶[SSet.{u + 2}] Y.val).δ 0 s =
        (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv.app (op ⦋0⦌)
          (((SSet.uliftFunctor.{u + 2, u + 1}).obj
            (SSet.equivalenceCore ((ihom X.val.1).obj Y.val.1) : SSet.{u + 1})).δ 0 eUp) from h2.symm,
      show (catInfinity.homIsoULiftEquivalenceCore X.val Y.val).hom.app (op ⦋0⦌)
          ((catInfinity.homIsoULiftEquivalenceCore X.val Y.val).inv.app (op ⦋0⦌) _) = _ from h1]
    exact e.tgt_eq
  have hsMem : s ∈ (lTopSubcategory.{u}.hom X.val Y.val).obj (op ⦋1⦌) := by
    intro a
    have ha : a = SimplexCategory.δ (1 : Fin 2) ∨ a = SimplexCategory.δ (0 : Fin 2) := by
      match h0 : a.toOrderHom 0 with
      | ⟨0, _⟩ =>
        left; apply SimplexCategory.Hom.ext; ext i; fin_cases i
        exact congrArg Fin.val h0
      | ⟨1, _⟩ =>
        right; apply SimplexCategory.Hom.ext; ext i; fin_cases i
        exact congrArg Fin.val h0
    rcases ha with rfl | rfl
    · change IsLTopMorphism.{u} (catInfinity.homVertexEquiv X.val Y.val
        ((X.val ⟶[SSet.{u + 2}] Y.val).δ 1 s))
      rw [hs1, Equiv.apply_symm_apply]
      exact (isInverseImageFunctor_iff_isLTopMorphism X.property f).1 hf
    · change IsLTopMorphism.{u} (catInfinity.homVertexEquiv X.val Y.val
        ((X.val ⟶[SSet.{u + 2}] Y.val).δ 0 s))
      rw [hs0, Equiv.apply_symm_apply]
      exact (isInverseImageFunctor_iff_isLTopMorphism X.property g).1 hg
  have hPt {k : X.val.1 ⟶ Y.val.1} (hk : IsInverseImageFunctor k) :
      ((eHomEquiv SSet.{u + 2} (LTopStrict.hom (X := X) (Y := Y) hk)).app (op ⦋0⦌) PUnit.unit).val =
        (catInfinity.homVertexEquiv X.val Y.val).symm k := by
    rw [LTopStrict.eHomEquiv_hom]
    have hι := ConcreteCategory.congr_hom (NatTrans.congr_app (lTopArrow_ι (X := X) (Y := Y) hk) (op ⦋0⦌))
      PUnit.unit
    change ((lTopArrow (X := X) (Y := Y) hk).app (op ⦋0⦌) PUnit.unit).val =
      (catInfinity.homPointEquiv X.val Y.val k).app (op ⦋0⦌) PUnit.unit at hι
    exact hι
  let eL : (X ⟶[SSet.{u + 2}] Y).Edge
      ((eHomEquiv SSet.{u + 2} (LTopStrict.hom (X := X) (Y := Y) hf)).app (op ⦋0⦌) PUnit.unit)
      ((eHomEquiv SSet.{u + 2} (LTopStrict.hom (X := X) (Y := Y) hg)).app (op ⦋0⦌) PUnit.unit) :=
    SSet.Edge.mk ⟨s, hsMem⟩
      (Subtype.ext (hs1.trans (hPt hf).symm))
      (Subtype.ext (hs0.trans (hPt hg).symm))
  have hNerve := homMk_simplicialNerveEdge_eq_of_edge eL
  have hMap := congrArg (SSet.mapHomotopyCategory lTopNerveIso.{u}.hom).map hNerve
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk] at hMap
  exact hMap

/-- A categorical equivalence between ∞-topoi gives an isomorphism in the homotopy category of
`LTop.{u}`. -/
theorem isIso_homMk_lTopEdge_of_categoricalEquivalence {X Y : LTopStrict.{u}}
    {e : X.val.1 ⟶ Y.val.1} (he : categoricalEquivalences e) (heInv : IsInverseImageFunctor e) :
    IsIso (SSet.HomotopyCategory.homMk (lTopEdge (X := X) (Y := Y) heInv)) := by
  let : X.val.1.Quasicategory := X.val.2
  let : Y.val.1.Quasicategory := Y.val.2
  obtain ⟨e', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have he' : categoricalEquivalences e' :=
    (categoricalEquivalences_iff_exists_inverse e').2 ⟨e, h₂, h₁⟩
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at h₁ h₂
  have he'Inv : IsInverseImageFunctor e' :=
    (isInverseImageFunctor_iff_isLTopMorphism Y.property e').2
      (isLTopMorphism_of_categoricalEquivalence he')
  have hIdX : IsInverseImageFunctor (𝟙 X.val.1) :=
    (isInverseImageFunctor_iff_isLTopMorphism X.property (𝟙 X.val.1)).2
      (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.id_mem _))
  have hIdY : IsInverseImageFunctor (𝟙 Y.val.1) :=
    (isInverseImageFunctor_iff_isLTopMorphism Y.property (𝟙 Y.val.1)).2
      (isLTopMorphism_of_categoricalEquivalence (categoricalEquivalences.id_mem _))
  have hIdEdge (Z : LTopStrict.{u}) (hId : IsInverseImageFunctor (𝟙 Z.val.1)) :
      SSet.HomotopyCategory.homMk (lTopEdge (X := Z) (Y := Z) hId) = 𝟙 _ := by
    unfold lTopEdge
    rw [LTopStrict.hom_id Z hId, simplicialNerveEdge_id]
    have hmap := (SSet.mapHomotopyCategory lTopNerveIso.{u}.hom).map_id
      (SSet.HomotopyCategory.mk (simplicialNerveVertex Z))
    rwa [← SSet.HomotopyCategory.homMk_id, SSet.mapHomotopyCategory_map_homMk] at hmap
  refine ⟨SSet.HomotopyCategory.homMk (lTopEdge (X := Y) (Y := X) he'Inv), ?_, ?_⟩
  · rw [homMk_lTopEdge_comp, homMk_lTopEdge_eq_of_areHomotopic _ hIdX h₁, hIdEdge]
  · rw [homMk_lTopEdge_comp, homMk_lTopEdge_eq_of_areHomotopic _ hIdY h₂, hIdEdge]

private theorem opEdgeMap_stdSimplex_δ (k : Fin 3) :
    stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
      (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
  ext ⟨⟨n⟩⟩ f
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext1; funext i
  change Fin.rev ((SimplexCategory.δ k).toOrderHom ((stdSimplex.objEquiv f).toOrderHom i.rev)) =
    (SimplexCategory.δ k.rev).toOrderHom (Fin.rev ((stdSimplex.objEquiv f).toOrderHom i.rev))
  generalize (stdSimplex.objEquiv f).toOrderHom i.rev = a
  fin_cases k <;> fin_cases a <;> rfl

private theorem opEdgeMap_stdSimplex_δ_one (k : Fin 2) :
    stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv =
      (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
  ext ⟨⟨n⟩⟩ f
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext1; funext i
  change Fin.rev ((SimplexCategory.δ k).toOrderHom ((stdSimplex.objEquiv f).toOrderHom i.rev)) =
    (SimplexCategory.δ k.rev).toOrderHom (Fin.rev ((stdSimplex.objEquiv f).toOrderHom i.rev))
  generalize (stdSimplex.objEquiv f).toOrderHom i.rev = a
  fin_cases k <;> fin_cases a <;> rfl

private theorem yonedaEquiv_opIso_zero {C : SSet.{u + 2}} (x : C _⦋0⦌) :
    SSet.yonedaEquiv ((stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.yonedaEquiv.symm x)) = SSet.opObjEquiv.symm x := by
  have h : (stdSimplex.opIso.{u + 2} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm x) =
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm x) := by
    ext ⟨⟨n⟩⟩ f
    change C.map _ x = C.map _ x
    congr 1
  rw [h, Equiv.apply_symm_apply]

private theorem isIso_homMk_opEdgeMap {C : SSet.{u + 2}} [C.Quasicategory]
    {a b : C _⦋0⦌} (e : C.Edge a b) (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm e.edge))))) := by
  let : C.op.Quasicategory := quasicategory_op
  obtain ⟨e', he'⟩ := exists_edge_of_homotopyCategory_hom (inv (SSet.HomotopyCategory.homMk e))
  have h1 : SSet.HomotopyCategory.homMk e ≫ SSet.HomotopyCategory.homMk e' =
      SSet.HomotopyCategory.homMk (SSet.Edge.id a) := by
    rw [he', IsIso.hom_inv_id, SSet.HomotopyCategory.homMk_id]
  have h2 : SSet.HomotopyCategory.homMk e' ≫ SSet.HomotopyCategory.homMk e =
      SSet.HomotopyCategory.homMk (SSet.Edge.id b) := by
    rw [he', IsIso.inv_hom_id, SSet.HomotopyCategory.homMk_id]; rfl
  have hOpComp {x y z : C _⦋0⦌} (f : C.Edge x y) (g : C.Edge y z) (fg : C.Edge x z)
      (h : SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g =
        SSet.HomotopyCategory.homMk fg) :
      ∃ σ : (Δ[2] : SSet.{u + 2}) ⟶ C.op,
        stdSimplex.δ (2 : Fin 3) ≫ σ = opEdgeMap (SSet.yonedaEquiv.symm g.edge) ∧
        stdSimplex.δ (0 : Fin 3) ≫ σ = opEdgeMap (SSet.yonedaEquiv.symm f.edge) ∧
        stdSimplex.δ (1 : Fin 3) ≫ σ = opEdgeMap (SSet.yonedaEquiv.symm fg.edge) := by
    obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    let τ : (Δ[2] : SSet.{u + 2}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
    let σ : (Δ[2] : SSet.{u + 2}) ⟶ C.op := (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫ SSet.opFunctor.map τ
    have hFace (k : Fin 3) (ed : C _⦋1⦌) (hk : C.δ k t.simplex = ed) :
        stdSimplex.δ k ≫ τ = SSet.yonedaEquiv.symm ed := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hk
    refine ⟨σ, ?_, ?_, ?_⟩
    · dsimp only [σ, opEdgeMap]
      rw [← Category.assoc, opEdgeMap_stdSimplex_δ 2, Category.assoc, ← Functor.map_comp,
        show (2 : Fin 3).rev = 0 by decide, hFace 0 _ t.d₀]
    · dsimp only [σ, opEdgeMap]
      rw [← Category.assoc, opEdgeMap_stdSimplex_δ 0, Category.assoc, ← Functor.map_comp,
        show (0 : Fin 3).rev = 2 by decide, hFace 2 _ t.d₂]
    · dsimp only [σ, opEdgeMap]
      rw [← Category.assoc, opEdgeMap_stdSimplex_δ 1, Category.assoc, ← Functor.map_comp,
        show (1 : Fin 3).rev = 1 by decide, hFace 1 _ t.d₁]
  have hOpId (x : C _⦋0⦌) :
      SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm (SSet.Edge.id x).edge)) =
        (SSet.Edge.id (SSet.opObjEquiv.symm x)).edge := by
    have hσ : SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
        stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]; rfl
    rw [hσ]; dsimp only [opEdgeMap]
    have hmap : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.σ (0 : Fin 1)) =
        stdSimplex.σ (0 : Fin 1) ≫ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv := by
      ext ⟨⟨n⟩⟩ f; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact Subsingleton.elim (α := Fin 1) _ _
    rw [Functor.map_comp, ← Category.assoc, hmap, Category.assoc, stdSimplex.yonedaEquiv_σ_comp,
      yonedaEquiv_opIso_zero]; rfl
  obtain ⟨σ₁, hσ₁2, hσ₁0, hσ₁1⟩ := hOpComp e e' (SSet.Edge.id a) h1
  obtain ⟨σ₂, hσ₂2, hσ₂0, hσ₂1⟩ := hOpComp e' e (SSet.Edge.id b) h2
  have hEdgeComp (σ : (Δ[2] : SSet.{u + 2}) ⟶ C.op) (x y z : C.op _⦋0⦌)
      (f : C.op.Edge x y) (g : C.op.Edge y z) (fg : C.op.Edge x z)
      (hf : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm f.edge)
      (hg : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm g.edge)
      (hfg : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm fg.edge) :
      SSet.HomotopyCategory.homMk f ≫ SSet.HomotopyCategory.homMk g =
        SSet.HomotopyCategory.homMk fg := by
    refine SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv σ) ?_ ?_ ?_)
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hf, Equiv.apply_symm_apply]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hg, Equiv.apply_symm_apply]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hfg, Equiv.apply_symm_apply]
  have hOpEnd {x y : C _⦋0⦌} (ed : C.Edge x y) :
      C.op.δ 1 (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm ed.edge))) = SSet.opObjEquiv.symm y ∧
      C.op.δ 0 (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm ed.edge))) = SSet.opObjEquiv.symm x := by
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm ed.edge = SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ed.src_eq
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm ed.edge = SSet.yonedaEquiv.symm y := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact ed.tgt_eq
    constructor
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; dsimp only [opEdgeMap]
      rw [← Category.assoc, opEdgeMap_stdSimplex_δ_one 1, Category.assoc, ← Functor.map_comp,
        show (1 : Fin 2).rev = 0 by decide, hTgt, yonedaEquiv_opIso_zero]
    · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]; dsimp only [opEdgeMap]
      rw [← Category.assoc, opEdgeMap_stdSimplex_δ_one 0, Category.assoc, ← Functor.map_comp,
        show (0 : Fin 2).rev = 1 by decide, hSrc, yonedaEquiv_opIso_zero]
  let fOp : C.op.Edge (SSet.opObjEquiv.symm b) (SSet.opObjEquiv.symm a) :=
    SSet.Edge.mk (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm e.edge))) (hOpEnd e).1 (hOpEnd e).2
  let gOp : C.op.Edge (SSet.opObjEquiv.symm a) (SSet.opObjEquiv.symm b) :=
    SSet.Edge.mk (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm e'.edge))) (hOpEnd e').1 (hOpEnd e').2
  have hfg : SSet.HomotopyCategory.homMk fOp ≫ SSet.HomotopyCategory.homMk gOp = 𝟙 _ := by
    rw [← SSet.HomotopyCategory.homMk_id]
    exact hEdgeComp σ₂ _ _ _ fOp gOp (SSet.Edge.id _)
      (hσ₂2.trans (Equiv.symm_apply_apply _ _).symm)
      (hσ₂0.trans (Equiv.symm_apply_apply _ _).symm)
      (hσ₂1.trans (by rw [← hOpId b, Equiv.symm_apply_apply]))
  have hgf : SSet.HomotopyCategory.homMk gOp ≫ SSet.HomotopyCategory.homMk fOp = 𝟙 _ := by
    rw [← SSet.HomotopyCategory.homMk_id]
    exact hEdgeComp σ₁ _ _ _ gOp fOp (SSet.Edge.id _)
      (hσ₁2.trans (Equiv.symm_apply_apply _ _).symm)
      (hσ₁0.trans (Equiv.symm_apply_apply _ _).symm)
      (hσ₁1.trans (by rw [← hOpId a, Equiv.symm_apply_apply]))
  exact isIso_homMk_of_edge_eq fOp _ rfl ⟨SSet.HomotopyCategory.homMk gOp, hfg, hgf⟩

private theorem exists_lTopSheaves_triangle_of_lTop_comp
    {a b c : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    (e₁ : (LTop.{u} : SSet.{u + 2}).Edge a b)
    (e₂ : (LTop.{u} : SSet.{u + 2}).Edge b c)
    (e₃ : (LTop.{u} : SSet.{u + 2}).Edge a c)
    (hComp : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk e₂ =
      SSet.HomotopyCategory.homMk e₃)
    (hIso2 : IsIso (SSet.HomotopyCategory.homMk e₂)) :
    ∃ σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}),
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = opEdgeMap (SSet.yonedaEquiv.symm e₁.edge) ≫ lTopYoneda.{u} ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = opEdgeMap (SSet.yonedaEquiv.symm e₃.edge) ≫ lTopYoneda.{u} := by
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    hComp
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm t.simplex
  let σOp : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op :=
    (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫ SSet.opFunctor.map τ
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}) := σOp ≫ lTopYoneda.{u}
  have hFace (k : Fin 3) (ed : (LTop.{u} : SSet.{u + 2}) _⦋1⦌)
      (hk : (LTop.{u} : SSet.{u + 2}).δ k t.simplex = ed) :
      stdSimplex.δ k ≫ τ = SSet.yonedaEquiv.symm ed := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hk
  have hδ2 : stdSimplex.δ (2 : Fin 3) ≫ σOp = opEdgeMap (SSet.yonedaEquiv.symm e₂.edge) := by
    dsimp only [σOp, opEdgeMap]
    rw [← Category.assoc, opEdgeMap_stdSimplex_δ 2, Category.assoc, ← Functor.map_comp,
      show (2 : Fin 3).rev = 0 by decide, hFace 0 _ t.d₀]
  have hδ0 : stdSimplex.δ (0 : Fin 3) ≫ σOp = opEdgeMap (SSet.yonedaEquiv.symm e₁.edge) := by
    dsimp only [σOp, opEdgeMap]
    rw [← Category.assoc, opEdgeMap_stdSimplex_δ 0, Category.assoc, ← Functor.map_comp,
      show (0 : Fin 3).rev = 2 by decide, hFace 2 _ t.d₂]
  have hδ1 : stdSimplex.δ (1 : Fin 3) ≫ σOp = opEdgeMap (SSet.yonedaEquiv.symm e₃.edge) := by
    dsimp only [σOp, opEdgeMap]
    rw [← Category.assoc, opEdgeMap_stdSimplex_δ 1, Category.assoc, ← Functor.map_comp,
      show (1 : Fin 3).rev = 1 by decide, hFace 1 _ t.d₁]
  refine ⟨σ, ?_, by dsimp only [σ]; rw [← Category.assoc, hδ0],
    by dsimp only [σ]; rw [← Category.assoc, hδ1]⟩
  have : IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm e₂.edge))))) :=
    isIso_homMk_opEdgeMap e₂ hIso2
  have hMapIso := Functor.map_isIso (SSet.mapHomotopyCategory lTopYoneda.{u})
    (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (opEdgeMap (SSet.yonedaEquiv.symm e₂.edge)))))
  rw [SSet.mapHomotopyCategory_map_homMk] at hMapIso
  change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv
    (stdSimplex.δ (2 : Fin 3) ≫ σ))))
  exact isIso_homMk_of_edge_eq _ _ (by
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
    dsimp only [σ]; rw [← Category.assoc, hδ2]) hMapIso

private theorem lTopRepresentableEdge_eq {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    lTopRepresentableEdge (X := X) (Y := Y) hf =
      opEdgeMap (SSet.yonedaEquiv.symm (lTopEdge (X := X) (Y := Y) hf).edge) ≫ lTopYoneda.{u} :=
  rfl

private theorem exists_lTopSheaves_triangle_of_equiv_comp
    {X Y S : LTopStrict.{u}}
    {f : X.val.1 ⟶ Y.val.1} {e : Y.val.1 ⟶ S.val.1} {g : X.val.1 ⟶ S.val.1}
    (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g)
    (he : categoricalEquivalences e) (hInv : AreHomotopic (f ≫ e) g) :
    ∃ σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2}),
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ = lTopRepresentableEdge (X := X) (Y := Y) hf ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ = lTopRepresentableEdge (X := X) (Y := S) hg := by
  let : X.val.1.Quasicategory := X.val.2
  let : Y.val.1.Quasicategory := Y.val.2
  let : S.val.1.Quasicategory := S.val.2
  have heInv : IsInverseImageFunctor e :=
    (isInverseImageFunctor_iff_isLTopMorphism Y.property e).2
      (isLTopMorphism_of_categoricalEquivalence he)
  have hCompL : SSet.HomotopyCategory.homMk (lTopEdge (X := X) (Y := Y) hf) ≫
      SSet.HomotopyCategory.homMk (lTopEdge (X := Y) (Y := S) heInv) =
      SSet.HomotopyCategory.homMk (lTopEdge (X := X) (Y := S) hg) := by
    rw [homMk_lTopEdge_comp]
    exact homMk_lTopEdge_eq_of_areHomotopic _ _ hInv
  have hIsoE : IsIso (SSet.HomotopyCategory.homMk (lTopEdge (X := Y) (Y := S) heInv)) :=
    isIso_homMk_lTopEdge_of_categoricalEquivalence he heInv
  obtain ⟨σ, hIso2, hδ0, hδ1⟩ := exists_lTopSheaves_triangle_of_lTop_comp
    (lTopEdge (X := X) (Y := Y) hf)
    (lTopEdge (X := Y) (Y := S) heInv)
    (lTopEdge (X := X) (Y := S) hg) hCompL hIsoE
  exact ⟨σ, hIso2, hδ0.trans (lTopRepresentableEdge_eq hf).symm,
    hδ1.trans (lTopRepresentableEdge_eq hg).symm⟩

/-- Every étale geometric morphism `π : Y ⟶ X` fits into a 2-simplex `σ : Δ[2] ⟶ lTopSheaves.{u}`
whose first edge `δ 2 σ` is an equivalence edge, whose second edge `δ 0 σ` is
`lTopRepresentableEdge (.of_geometricMorphism π)`, and whose composite edge `δ 1 σ` is
`lTopRepresentableEdge (.of_geometricMorphism π_slice)` for a slice geometric morphism
`π_slice : X_{/U} ⟶ X` with `π_! ⊣ π_slice^*`. -/
theorem exists_etale_slice_triangle {X Y : LTopStrict.{u}}
    (π : GeometricMorphism.{u, u + 1} Y.val.1 X.val.1) (hπ : π.IsEtale) :
    ∃ (U : X.val.1 _⦋0⦌)
      (π_slice : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1)) X.val.1)
      (σ : (Δ[2] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})),
      IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const U : (Δ[0] : SSet.{u + 1}) ⟶ X.val.1))
        π_slice.inverseImage ∧
      IsEquivalenceEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) ∧
      stdSimplex.δ (0 : Fin 3) ≫ σ =
        lTopRepresentableEdge (X := X) (Y := Y) (.of_geometricMorphism π) ∧
      stdSimplex.δ (1 : Fin 3) ≫ σ =
        lTopRepresentableEdge (X := X) (Y := LTopStrict.of π_slice.sourceTopos)
          (.of_geometricMorphism π_slice) := by
  obtain ⟨U, π_slice, e, hπ_slice, he, hInv, -⟩ :=
    EtaleSliceFibration.exists_sliceEquivalence_of_isEtale π hπ
  obtain ⟨σ, hIso2, hδ0, hδ1⟩ := exists_lTopSheaves_triangle_of_equiv_comp
    (X := X) (Y := Y) (S := LTopStrict.of π_slice.sourceTopos)
    (.of_geometricMorphism π) (.of_geometricMorphism π_slice) he hInv
  exact ⟨U, π_slice, σ, hπ_slice, hIso2, hδ0, hδ1⟩

private theorem spaces_triangle_faces (s : spaces.{u + 1} _⦋2⦌) :
    spaces.{u + 1}.δ 1 (spaces.{u + 1}.δ 1 s) = spaces.{u + 1}.δ 1 (spaces.{u + 1}.δ 2 s) ∧
    spaces.{u + 1}.δ 1 (spaces.{u + 1}.δ 0 s) = spaces.{u + 1}.δ 0 (spaces.{u + 1}.δ 2 s) ∧
    spaces.{u + 1}.δ 0 (spaces.{u + 1}.δ 1 s) = spaces.{u + 1}.δ 0 (spaces.{u + 1}.δ 0 s) := by
  have hrel (i₁ j₁ i₂ j₂ : Nat) (a : ⦋0⦌ ⟶ ⦋1⦌) (b : ⦋1⦌ ⟶ ⦋2⦌) (c : ⦋0⦌ ⟶ ⦋1⦌) (d : ⦋1⦌ ⟶ ⦋2⦌)
      (h : a ≫ b = c ≫ d) :
      spaces.{u + 1}.map a.op (spaces.{u + 1}.map b.op s) =
        spaces.{u + 1}.map c.op (spaces.{u + 1}.map d.op s) := by
    change (spaces.{u + 1}.map b.op ≫ spaces.{u + 1}.map a.op) s =
      (spaces.{u + 1}.map d.op ≫ spaces.{u + 1}.map c.op) s
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  refine ⟨hrel 1 1 1 2 (SimplexCategory.δ 1) (SimplexCategory.δ 1)
      (SimplexCategory.δ 1) (SimplexCategory.δ 2) (by ext i; fin_cases i; rfl),
    hrel 1 0 0 2 (SimplexCategory.δ 1) (SimplexCategory.δ 0)
      (SimplexCategory.δ 0) (SimplexCategory.δ 2) (by ext i; fin_cases i; rfl),
    hrel 0 1 0 0 (SimplexCategory.δ 0) (SimplexCategory.δ 1)
      (SimplexCategory.δ 0) (SimplexCategory.δ 0) (by ext i; fin_cases i; rfl)⟩

private theorem hasSimplicialHomotopyInverse_spacesHom_of_isIso
    {x y : spaces.{u + 1} _⦋0⦌} (e : spaces.{u + 1}.Edge x y)
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    HasSimplicialHomotopyInverse (spacesHom e).hom := by
  have hEdgeHom : (spacesEdgeOfHom (spacesHom e)).edge = e.edge := by
    obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
    obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
    exact congrArg SSet.Edge.edge (spacesEdgeOfHom_spacesHom e)
  have : IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom (spacesHom e))) :=
    isIso_homMk_of_edge_eq e _ hEdgeHom.symm he
  rw [← isTruncatedKanMap_neg_two_iff, ← isTruncatedMorphism_spacesEdge_iff,
    spacesEdge_eq_spacesEdgeOfHom, isTruncatedMorphism_neg_two_iff_isIso]
  exact this

private theorem exists_spaces_idEdge (x : spaces.{u + 1} _⦋0⦌) :
    ∃ idEdge : spaces.{u + 1}.Edge x x,
      SSet.HomotopyCategory.homMk idEdge = 𝟙 _ ∧
      (spacesHom idEdge).hom = 𝟙 (spaces.vertexEquiv x).obj := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  refine ⟨spacesEdgeOfHom (𝟙 A), homMk_spacesEdgeOfHom_id A, ?_⟩
  exact congrArg (fun f : A ⟶ A ↦ f.hom) (spacesHom_spacesEdgeOfHom (𝟙 A))

private theorem hasEssentiallySmallFiberAt_of_spaces_triangle
    (σ : (Δ[2] : SSet.{u + 2}) ⟶ spaces.{u + 1})
    (hIso2 : IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)))))
    (h1 : ∀ y, HasEssentiallySmallFiberAt
      (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)))).hom y)
    (y : (spaces.vertexEquiv _).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt
      (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)))).hom y := by
  let s := SSet.yonedaEquiv σ
  have hFace (k : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ k ≫ σ) = spaces.{u + 1}.δ k s :=
    SSet.stdSimplex.yonedaEquiv_δ_comp σ k
  obtain ⟨hf11, hf10, hf01⟩ := spaces_triangle_faces s
  let x₀ := spaces.{u + 1}.δ 1 (spaces.{u + 1}.δ 2 s)
  let x₁ := spaces.{u + 1}.δ 0 (spaces.{u + 1}.δ 2 s)
  let x₂ := spaces.{u + 1}.δ 0 (spaces.{u + 1}.δ 0 s)
  let e₂ : spaces.{u + 1}.Edge x₀ x₁ := SSet.Edge.mk (spaces.{u + 1}.δ 2 s) rfl rfl
  let e₀ : spaces.{u + 1}.Edge x₁ x₂ := SSet.Edge.mk (spaces.{u + 1}.δ 0 s) hf10 rfl
  let e₁ : spaces.{u + 1}.Edge x₀ x₂ := SSet.Edge.mk (spaces.{u + 1}.δ 1 s) hf11 hf01
  have hComp : SSet.HomotopyCategory.homMk e₂ ≫ SSet.HomotopyCategory.homMk e₀ =
      SSet.HomotopyCategory.homMk e₁ :=
    SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk s rfl rfl rfl)
  have hIso2' : IsIso (SSet.HomotopyCategory.homMk e₂) :=
    isIso_homMk_of_edge_eq _ e₂ (by rw [SSet.Edge.mk'_edge, hFace 2]; rfl) hIso2
  have haInv : HasSimplicialHomotopyInverse (spacesHom e₂).hom :=
    hasSimplicialHomotopyInverse_spacesHom_of_isIso e₂ hIso2'
  obtain ⟨idEdge, hIdHomMk, hIdHom⟩ := exists_spaces_idEdge x₂
  have hbInv : HasSimplicialHomotopyInverse (spacesHom idEdge).hom := by
    rw [hIdHom]; exact hasSimplicialHomotopyInverse_of_isIso _
  have hSqComm : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk idEdge =
      SSet.HomotopyCategory.homMk e₂ ≫ SSet.HomotopyCategory.homMk e₀ := by
    rw [hIdHomMk, Category.comp_id, hComp]
  have hSq := spacesHom_comp_homotopy_of_homMk_square_edges e₁ e₂ idEdge e₀ hSqComm
  have : (spaces.vertexEquiv x₀).obj.KanComplex := (spaces.vertexEquiv x₀).property
  have : (spaces.vertexEquiv x₁).obj.KanComplex := (spaces.vertexEquiv x₁).property
  have : (spaces.vertexEquiv x₂).obj.KanComplex := (spaces.vertexEquiv x₂).property
  have hTransfer {a b a' b' : spaces.{u + 1} _⦋0⦌}
      (ed₁ : spaces.{u + 1}.Edge a b) (ed₂ : spaces.{u + 1}.Edge a' b')
      (hed : ed₁.edge = ed₂.edge)
      (h : ∀ z, HasEssentiallySmallFiberAt (spacesHom ed₁).hom z) :
      ∀ z, HasEssentiallySmallFiberAt (spacesHom ed₂).hom z := by
    obtain rfl : a = a' := by rw [← ed₁.src_eq, hed, ed₂.src_eq]
    obtain rfl : b = b' := by rw [← ed₁.tgt_eq, hed, ed₂.tgt_eq]
    obtain rfl : ed₁ = ed₂ := SSet.Edge.ext hed
    exact h
  have h1' : ∀ z, HasEssentiallySmallFiberAt (spacesHom e₁).hom z :=
    hTransfer _ e₁ (by rw [SSet.Edge.mk'_edge, hFace 1]; rfl) h1
  have h0' : ∀ z, HasEssentiallySmallFiberAt (spacesHom e₀).hom z := by
    intro z
    have hIff := hasEssentiallySmallFiberAt_iff_of_homotopySquare haInv hbInv hSq z
    have hid : (spacesHom idEdge).hom.app (op ⦋0⦌) z = z := by
      rw [hIdHom]; rfl
    rw [hid] at hIff
    exact hIff.1 (h1' z)
  exact hTransfer e₀ _ (by rw [SSet.Edge.mk'_edge, hFace 0]; rfl) h0' y

/-- **Condition (2) of HTT Remark 6.3.5.26 (for any étale geometric morphism).**
For any étale geometric morphism `π : Y ⟶ X` between ∞-topoi in `SSet.{u + 1}` and any
∞-topos `Z : LTopStrict.{u}`, every homotopy fiber of `lTopRepresentableEdge (.of_geometricMorphism π)`
evaluated at `lTopVertex Z` is essentially `u`-small. -/
theorem hasEssentiallySmallFiberAt_lTopRepresentableEdge_of_isEtale
    {X Y : LTopStrict.{u}} (π : GeometricMorphism.{u, u + 1} Y.val.1 X.val.1)
    (hπ : π.IsEtale) (Z : LTopStrict.{u})
    (y : (spaces.vertexEquiv _).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt
      (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
        (lTopRepresentableEdge (X := X) (Y := Y) (.of_geometricMorphism π) ≫
          lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y := by
  let : X.val.1.Quasicategory := X.val.2
  let : Y.val.1.Quasicategory := Y.val.2
  obtain ⟨U, π_slice, σ, hπ_slice, hIso2, hδ0, hδ1⟩ := exists_etale_slice_triangle π hπ
  let ev : (lTopSheaves.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1} :=
    lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1}
  let σZ : (Δ[2] : SSet.{u + 2}) ⟶ spaces.{u + 1} := σ ≫ ev
  have hIso2Z : IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σZ)))) := by
    have : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv
        (stdSimplex.δ (2 : Fin 3) ≫ σ)))) := hIso2
    have hF := Functor.map_isIso (SSet.mapHomotopyCategory ev)
      (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv
        (stdSimplex.δ (2 : Fin 3) ≫ σ))))
    rw [SSet.mapHomotopyCategory_map_homMk] at hF
    exact isIso_homMk_of_edge_eq _ _ (by
      rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp,
        Category.assoc]) hF
  have h1Eq : stdSimplex.δ (1 : Fin 3) ≫ σZ =
      lTopRepresentableEdge (X := X) (Y := LTopStrict.of π_slice.sourceTopos)
        (.of_geometricMorphism π_slice) ≫ ev := by
    dsimp only [σZ]; rw [← Category.assoc, hδ1]
  have h0Eq : stdSimplex.δ (0 : Fin 3) ≫ σZ =
      lTopRepresentableEdge (X := X) (Y := Y) (.of_geometricMorphism π) ≫ ev := by
    dsimp only [σZ]; rw [← Category.assoc, hδ0]
  have h1 : ∀ z, HasEssentiallySmallFiberAt
      (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σZ)))).hom z := by
    have hSlice := hasEssentiallySmallFiberAt_lTopRepresentableEdge_slice π_slice hπ_slice Z
    have hCast : ∀ {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}} (_ : e₁ = e₂),
        (∀ z, HasEssentiallySmallFiberAt (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv e₁))).hom z) →
        ∀ z, HasEssentiallySmallFiberAt (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv e₂))).hom z := by
      rintro e _ rfl h; exact h
    exact hCast h1Eq.symm hSlice
  have h0 := hasEssentiallySmallFiberAt_of_spaces_triangle σZ hIso2Z h1
  have hCast : ∀ {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}} (_ : e₁ = e₂),
      (∀ z, HasEssentiallySmallFiberAt (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv e₁))).hom z) →
      ∀ z, HasEssentiallySmallFiberAt (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv e₂))).hom z := by
    rintro e _ rfl h; exact h
  exact hCast h0Eq h0 y

/-- **Condition (2) of HTT Remark 6.3.5.26 (full unconditional statement on `lTopSheaves`).**
If `α : Δ[1] ⟶ lTopSheaves.{u}` is represented by an étale geometric morphism of ∞-topoi
(`IsRepresentableByEtaleMorphism α`), then for every ∞-topos `Z : LTopStrict.{u}` and every vertex
`y` of the target space `G(Z)`, the homotopy fiber of `α(Z) : F(Z) ⟶ G(Z)` over `y` is essentially
`u`-small (`HasEssentiallySmallFiberAt`). -/
theorem hasEssentiallySmallFiberAt_of_isRepresentableByEtaleMorphism
    {α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})}
    (hα : IsRepresentableByEtaleMorphism α) (Z : LTopStrict.{u})
    (y : (spaces.vertexEquiv _).obj _⦋0⦌) :
    HasEssentiallySmallFiberAt
      (spacesHom (SSet.Edge.mk' (SSet.yonedaEquiv
        (α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})))).hom y := by
  obtain ⟨X, Y, π, hπ, hHom⟩ := hα
  let e₁ := α ≫ lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1}
  let e₂ := lTopRepresentableEdge (X := LTopStrict.of π.targetTopos)
      (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π) ≫
    lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1}
  have hHomEv : AreHomotopic e₁ e₂ :=
    hHom.comp_right (lTopSheaves.{u}.ι ≫ evalAtVertex (lTopVertex Z) spaces.{u + 1})
  obtain ⟨a, b, ha, hb, hsq⟩ := exists_homotopySquare_of_areHomotopic_spacesEdge hHomEv
  have := (spaces.vertexEquiv (spaces.{u + 1}.δ 1 (SSet.yonedaEquiv e₁))).property
  have := (spaces.vertexEquiv (spaces.{u + 1}.δ 0 (SSet.yonedaEquiv e₁))).property
  have := (spaces.vertexEquiv (spaces.{u + 1}.δ 1 (SSet.yonedaEquiv e₂))).property
  have := (spaces.vertexEquiv (spaces.{u + 1}.δ 0 (SSet.yonedaEquiv e₂))).property
  rw [hasEssentiallySmallFiberAt_iff_of_homotopySquare ha hb hsq y]
  exact hasEssentiallySmallFiberAt_lTopRepresentableEdge_of_isEtale
    (X := LTopStrict.of π.targetTopos) (Y := LTopStrict.of π.sourceTopos) π hπ Z
    (b.app (op ⦋0⦌) y)

/-! ### Part 3a: Fibration-`π₀` detection lemma -/

private theorem pullback_lift_fst_app {X Y Z W : SSet.{u + 1}}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : W ⟶ X) (k : W ⟶ Y) (w : h ≫ f = k ≫ g)
    (x : W _⦋0⦌) :
    (pullback.fst f g).app (op ⦋0⦌) ((pullback.lift h k w).app (op ⦋0⦌) x) =
      h.app (op ⦋0⦌) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst h k w) (op ⦋0⦌)) x

private theorem path_of_piZero_eq {K : SSet.{u + 1}} [K.KanComplex] {a b : K _⦋0⦌}
    (h : π₀.mk a = π₀.mk b) : Nonempty (SSet.Edge a b) := by
  let : IsGroupoid K.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid K).1 inferInstance).2
  have path : Nonempty (SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b) := by
    have chain := (π₀.mk_eq_mk_iff a b).1 h
    clear h
    induction chain with
    | rel _ _ e => exact ⟨SSet.HomotopyCategory.homMk e.some⟩
    | refl => exact ⟨𝟙 _⟩
    | symm _ _ _ ih => exact ⟨inv ih.some⟩
    | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≫ ih₂.some⟩
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom path.some
  exact ⟨e⟩

private theorem pullback_const_ext_zero {X Y : SSet.{u + 1}} (p : X ⟶ Y) (c : Y _⦋0⦌)
    {x y : (pullback p (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    (h : (pullback.fst p _).app (op ⦋0⦌) x = (pullback.fst p _).app (op ⦋0⦌) y) : x = y := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem piZero_eq_in_fiber_of_edge {A B C : SSet.{u + 1}}
    {pA : A ⟶ C} {pB : B ⟶ C} {f : A ⟶ B} (hf : f ≫ pB = pA)
    {a₁' a₂ : A _⦋0⦌} {c : C _⦋0⦌} (ha₁' : pA.app (op ⦋0⦌) a₁' = c) (ha₂ : pA.app (op ⦋0⦌) a₂ = c)
    (hB : B.Edge (f.app (op ⦋0⦌) a₁') (f.app (op ⦋0⦌) a₂))
    (hhB_const : SSet.yonedaEquiv.symm hB.edge ≫ pB =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C))
    (hfib : Function.Injective
      (mapπ₀ (pullback.lift
        (pullback.fst pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ≫ f)
        (pullback.snd pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C))
        (by rw [Category.assoc, hf, pullback.condition]) :
        pullback pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ⟶
          pullback pB (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C)))) :
    π₀.mk a₁' = π₀.mk a₂ := by
  let constC : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const c
  let hFib : (Δ[1] : SSet.{u + 1}) ⟶ pullback pB constC :=
    pullback.lift (SSet.yonedaEquiv.symm hB.edge)
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) hhB_const
  let a₁'_map : (Δ[0] : SSet.{u + 1}) ⟶ pullback pA constC :=
    pullback.lift (SSet.yonedaEquiv.symm a₁') (𝟙 (Δ[0] : SSet.{u + 1})) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp, SSet.yonedaEquiv_const]
      exact ha₁')
  let a₁'_fib : (pullback pA constC) _⦋0⦌ := SSet.yonedaEquiv a₁'_map
  let a₂_map : (Δ[0] : SSet.{u + 1}) ⟶ pullback pA constC :=
    pullback.lift (SSet.yonedaEquiv.symm a₂) (𝟙 (Δ[0] : SSet.{u + 1})) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp, SSet.yonedaEquiv_const]
      exact ha₂)
  let a₂_fib : (pullback pA constC) _⦋0⦌ := SSet.yonedaEquiv a₂_map
  let f_c : pullback pA constC ⟶ pullback pB constC :=
    pullback.lift (pullback.fst pA constC ≫ f) (pullback.snd pA constC)
      (by rw [Category.assoc, hf, pullback.condition])
  have ha₁'_val : (pullback.fst pA constC).app (op ⦋0⦌) a₁'_fib = a₁' := by
    dsimp only [a₁'_fib]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have ha₂_val : (pullback.fst pA constC).app (op ⦋0⦌) a₂_fib = a₂ := by
    dsimp only [a₂_fib]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hFib_fst : (pullback.fst pB constC).app (op ⦋1⦌) (SSet.yonedaEquiv hFib) = hB.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsrc_fib : (pullback pB constC).δ 1 (SSet.yonedaEquiv hFib) = f_c.app (op ⦋0⦌) a₁'_fib := by
    apply pullback_const_ext_zero pB c
    have hnat := ConcreteCategory.congr_hom
      ((pullback.fst pB constC).naturality (SimplexCategory.δ (1 : Fin 2)).op) (SSet.yonedaEquiv hFib)
    change (pullback.fst pB constC).app (op ⦋0⦌) ((pullback pB constC).δ 1 (SSet.yonedaEquiv hFib)) =
      B.δ 1 ((pullback.fst pB constC).app (op ⦋1⦌) (SSet.yonedaEquiv hFib)) at hnat
    rw [hnat, hFib_fst, hB.src_eq, pullback_lift_fst_app]
    exact congrArg (f.app (op ⦋0⦌)) ha₁'_val.symm
  have htgt_fib : (pullback pB constC).δ 0 (SSet.yonedaEquiv hFib) = f_c.app (op ⦋0⦌) a₂_fib := by
    apply pullback_const_ext_zero pB c
    have hnat := ConcreteCategory.congr_hom
      ((pullback.fst pB constC).naturality (SimplexCategory.δ (0 : Fin 2)).op) (SSet.yonedaEquiv hFib)
    change (pullback.fst pB constC).app (op ⦋0⦌) ((pullback pB constC).δ 0 (SSet.yonedaEquiv hFib)) =
      B.δ 0 ((pullback.fst pB constC).app (op ⦋1⦌) (SSet.yonedaEquiv hFib)) at hnat
    rw [hnat, hFib_fst, hB.tgt_eq, pullback_lift_fst_app]
    exact congrArg (f.app (op ⦋0⦌)) ha₂_val.symm
  have hFib_eq : mapπ₀ f_c (π₀.mk a₁'_fib) = mapπ₀ f_c (π₀.mk a₂_fib) :=
    π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv hFib) hsrc_fib htgt_fib)
  have hA_fib : π₀.mk a₁'_fib = π₀.mk a₂_fib := hfib hFib_eq
  have hA_eq := congrArg (mapπ₀ (pullback.fst pA constC)) hA_fib
  change π₀.mk ((pullback.fst pA constC).app (op ⦋0⦌) a₁'_fib) =
    π₀.mk ((pullback.fst pA constC).app (op ⦋0⦌) a₂_fib) at hA_eq
  rwa [ha₁'_val, ha₂_val] at hA_eq

open HomotopicalAlgebra in
private theorem injective_mapπ₀_of_fiber_injective {A B C : SSet.{u + 1}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {pA : A ⟶ C} {pB : B ⟶ C} [Fibration pA] [Fibration pB]
    {f : A ⟶ B} (hf : f ≫ pB = pA)
    (hfib : ∀ c : C _⦋0⦌,
      Function.Injective
        (mapπ₀ (pullback.lift
          (pullback.fst pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ≫ f)
          (pullback.snd pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C))
          (by rw [Category.assoc, hf, pullback.condition]) :
          pullback pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ⟶
            pullback pB (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C)))) :
    Function.Injective (mapπ₀ f) := by
  have face {Z : SSet.{u + 1}} (k : Fin 2) (t : (Δ[1] : SSet.{u + 1}) ⟶ Z) :
      SSet.yonedaEquiv (stdSimplex.δ k ≫ t) = Z.δ k (SSet.yonedaEquiv t) :=
    SSet.stdSimplex.yonedaEquiv_δ_comp t k
  intro x₁ x₂ hx
  obtain ⟨a₁, rfl⟩ := π₀.mk_surjective x₁
  obtain ⟨a₂, rfl⟩ := π₀.mk_surjective x₂
  have hEqB : π₀.mk (f.app (op ⦋0⦌) a₁) = π₀.mk (f.app (op ⦋0⦌) a₂) := hx
  obtain ⟨γ⟩ := path_of_piZero_eq hEqB
  let eC : (Δ[1] : SSet.{u + 1}) ⟶ C := SSet.yonedaEquiv.symm (γ.map pB).edge
  have hsrc : pA.app (op ⦋0⦌) a₁ = C.δ 1 (γ.map pB).edge := by
    have h1 : C.δ 1 (γ.map pB).edge = pB.app (op ⦋0⦌) (f.app (op ⦋0⦌) a₁) := (γ.map pB).src_eq
    rw [h1]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a₁).symm
  let sqLift : CommSq (SSet.yonedaEquiv.symm a₁ : (Δ[0] : SSet.{u + 1}) ⟶ A)
      (stdSimplex.δ (1 : Fin 2)) pA eC := ⟨by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, face]
    simpa only [eC, Equiv.apply_symm_apply] using hsrc⟩
  have hlA := (leftAnodyneExtensions_le_anodyneExtensions _
    leftAnodyneExtensions_initialEndpoint) pA (HomotopicalAlgebra.mem_fibrations pA)
  obtain ⟨lA⟩ := (hlA.sq_hasLift sqLift).exists_lift
  let α : A.Edge a₁ (A.δ 0 (SSet.yonedaEquiv lA.l)) :=
    SSet.Edge.mk (SSet.yonedaEquiv lA.l) (by
      rw [← face 1, lA.fac_left, Equiv.apply_symm_apply]) rfl
  let a₁' : A _⦋0⦌ := A.δ 0 (SSet.yonedaEquiv lA.l)
  have hα_pA : (α.map pA).edge = (γ.map pB).edge := by
    have h := congrArg SSet.yonedaEquiv lA.fac_right
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  let c : C _⦋0⦌ := pA.app (op ⦋0⦌) a₂
  have ha₁'_c : pA.app (op ⦋0⦌) a₁' = c := by
    have h1 : C.δ 0 (α.map pA).edge = pA.app (op ⦋0⦌) a₁' := (α.map pA).tgt_eq
    have h2 : C.δ 0 (γ.map pB).edge = pB.app (op ⦋0⦌) (f.app (op ⦋0⦌) a₂) := (γ.map pB).tgt_eq
    rw [← h1, hα_pA, h2]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a₂
  have hfa₁'_c : pB.app (op ⦋0⦌) (f.app (op ⦋0⦌) a₁') = c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a₁').trans ha₁'_c
  have hfa₂_c : pB.app (op ⦋0⦌) (f.app (op ⦋0⦌) a₂) = c :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a₂
  let fα : B.Edge (f.app (op ⦋0⦌) a₁) (f.app (op ⦋0⦌) a₁') := α.map f
  have hfα_pB : (fα.map pB).edge = (γ.map pB).edge := by
    rw [← hα_pA]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋1⦌)) α.edge
  let kC : C.Edge (pB.app (op ⦋0⦌) (f.app (op ⦋0⦌) a₁'))
      (pB.app (op ⦋0⦌) (f.app (op ⦋0⦌) a₂)) :=
    SSet.Edge.mk (C.σ 0 c)
      (by
        have h1 : C.δ 1 (C.σ 0 c) = c := by
          have := ConcreteCategory.congr_hom (C.δ_comp_σ_succ (i := (0 : Fin 1))) c
          simpa using this
        rw [h1, hfa₁'_c])
      (by
        have h0 : C.δ 0 (C.σ 0 c) = c := by
          have := ConcreteCategory.congr_hom (C.δ_comp_σ_self (i := (0 : Fin 1))) c
          simpa using this
        rw [h0, hfa₂_c])
  let triC : SSet.Edge.CompStruct (fα.map pB) kC (γ.map pB) :=
    SSet.Edge.CompStruct.mk (C.σ (1 : Fin 2) (γ.map pB).edge)
      (by
        have := ConcreteCategory.congr_hom (C.δ_comp_σ_succ (i := (1 : Fin 2))) (γ.map pB).edge
        simpa [hfα_pB] using this)
      (by
        have hrel : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
            SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
          ext i; fin_cases i <;> rfl
        have h1 : C.δ (0 : Fin 3) (C.σ (1 : Fin 2) (γ.map pB).edge) =
            C.σ (0 : Fin 1) (C.δ (0 : Fin 2) (γ.map pB).edge) := by
          change (C.σ 1 ≫ C.δ 0) (γ.map pB).edge = (C.δ 0 ≫ C.σ 0) (γ.map pB).edge
          simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp, ← op_comp, hrel]
        rw [h1]
        exact congrArg (C.σ 0) ((γ.map pB).tgt_eq.trans hfa₂_c))
      (by
        have := ConcreteCategory.congr_hom (C.δ_comp_σ_self (i := (1 : Fin 2))) (γ.map pB).edge
        simpa using this)
  have hLift2 : HasLiftingProperty (Λ[2, 0].ι : (Λ[2, 0] : SSet.{u + 1}) ⟶ Δ[2]) pB :=
    (modelCategoryQuillen.fibration_iff pB).1 inferInstance _
      (modelCategoryQuillen.horn_ι_mem_J 2 0)
  obtain ⟨hB, hhB_pB, -⟩ := exists_edge_lift_of_leftTwoHorn pB hLift2 fα γ kC triC
  have hhB_const : SSet.yonedaEquiv.symm hB.edge ≫ pB =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) := by
    rw [SSet.yonedaEquiv_symm_comp, show pB.app (op ⦋1⦌) hB.edge = (hB.map pB).edge from rfl,
      hhB_pB]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.comp_const]
    change C.σ 0 c = C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c
    have : SimplexCategory.σ (0 : Fin 1) = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := by
      ext i; fin_cases i <;> rfl
    rw [← this]; rfl
  exact (π₀.sound α).trans (piZero_eq_in_fiber_of_edge hf ha₁'_c rfl hB hhB_const (hfib c))

private theorem surjective_mapπ₀_of_fiber_surjective {A B C : SSet.{u + 1}}
    {pA : A ⟶ C} {pB : B ⟶ C} {f : A ⟶ B} (hf : f ≫ pB = pA)
    (hfib : ∀ c : C _⦋0⦌,
      Function.Surjective
        (mapπ₀ (pullback.lift
          (pullback.fst pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ≫ f)
          (pullback.snd pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C))
          (by rw [Category.assoc, hf, pullback.condition]) :
          pullback pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ⟶
            pullback pB (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C)))) :
    Function.Surjective (mapπ₀ f) := by
  intro y
  obtain ⟨b, rfl⟩ := π₀.mk_surjective y
  let c : C _⦋0⦌ := pB.app (op ⦋0⦌) b
  let constC : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const c
  let b_fib_map : (Δ[0] : SSet.{u + 1}) ⟶ pullback pB constC :=
    pullback.lift (SSet.yonedaEquiv.symm b) (𝟙 (Δ[0] : SSet.{u + 1})) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp, SSet.yonedaEquiv_const])
  let b_fib : (pullback pB constC) _⦋0⦌ := SSet.yonedaEquiv b_fib_map
  let f_c : pullback pA constC ⟶ pullback pB constC :=
    pullback.lift (pullback.fst pA constC ≫ f) (pullback.snd pA constC)
      (by rw [Category.assoc, hf, pullback.condition])
  obtain ⟨x_fib, hx_fib⟩ := hfib c (π₀.mk b_fib)
  obtain ⟨a_fib, rfl⟩ := π₀.mk_surjective x_fib
  refine ⟨π₀.mk ((pullback.fst pA constC).app (op ⦋0⦌) a_fib), ?_⟩
  have h := congrArg (mapπ₀ (pullback.fst pB constC)) hx_fib
  have hb_val : (pullback.fst pB constC).app (op ⦋0⦌) b_fib = b := by
    dsimp only [b_fib]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hf_val : (pullback.fst pB constC).app (op ⦋0⦌) (f_c.app (op ⦋0⦌) a_fib) =
      f.app (op ⦋0⦌) ((pullback.fst pA constC).app (op ⦋0⦌) a_fib) :=
    pullback_lift_fst_app _ _ _ a_fib
  change π₀.mk ((pullback.fst pB constC).app (op ⦋0⦌) (f_c.app (op ⦋0⦌) a_fib)) =
    π₀.mk ((pullback.fst pB constC).app (op ⦋0⦌) b_fib) at h
  rw [hf_val, hb_val] at h
  exact h

open HomotopicalAlgebra in
/-- **Fibration-`π₀` bijection criterion.** Let `pA : A ⟶ C` and `pB : B ⟶ C` be Kan fibrations
between Kan complexes, and let `f : A ⟶ B` satisfy `f ≫ pB = pA`. If for every vertex `c : C _⦋0⦌`
the induced map on strict fibers `pullback pA (const c) ⟶ pullback pB (const c)` induces a
bijection on `π₀`, then `mapπ₀ f : π₀ A ⟶ π₀ B` is bijective. -/
theorem bijective_mapπ₀_of_fiber_bijective {A B C : SSet.{u + 1}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {pA : A ⟶ C} {pB : B ⟶ C} [Fibration pA] [Fibration pB]
    {f : A ⟶ B} (hf : f ≫ pB = pA)
    (hfib : ∀ c : C _⦋0⦌,
      Function.Bijective
        (mapπ₀ (pullback.lift
          (pullback.fst pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ≫ f)
          (pullback.snd pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C))
          (by rw [Category.assoc, hf, pullback.condition]) :
          pullback pA (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C) ⟶
            pullback pB (SSet.const c : (Δ[0] : SSet.{u + 1}) ⟶ C)))) :
    Function.Bijective (mapπ₀ f) :=
  ⟨injective_mapπ₀_of_fiber_injective hf fun c ↦ (hfib c).1,
   surjective_mapπ₀_of_fiber_surjective hf fun c ↦ (hfib c).2⟩

/-! ### Part 3b: `π₀`-Yoneda equivalence detection in `largeSheaves` -/

private theorem isIso_spacesπ₀_of_edge_eq {x₁ y₁ x₂ y₂ : spaces.{u + 1} _⦋0⦌}
    (e₁ : spaces.{u + 1}.Edge x₁ y₁) (e₂ : spaces.{u + 1}.Edge x₂ y₂)
    (he : e₁.edge = e₂.edge)
    (h : Function.Bijective (mapπ₀ (spacesHom e₁).hom)) :
    IsIso (spacesπ₀.map (SSet.HomotopyCategory.homMk e₂)) := by
  obtain rfl : x₁ = x₂ := by rw [← e₁.src_eq, he, e₂.src_eq]
  obtain rfl : y₁ = y₂ := by rw [← e₁.tgt_eq, he, e₂.tgt_eq]
  obtain rfl : e₁ = e₂ := SSet.Edge.ext he
  rw [isIso_iff_bijective]
  have hfun : (spacesπ₀.map (SSet.HomotopyCategory.homMk e₁)) =
      ↾(mapπ₀ (spacesHom e₁).hom) := by
    ext c; exact spacesπ₀_map_homMk e₁ c
  rw [hfun]
  exact h

private theorem bijective_mapπ₀_of_spacesEdge_eq {A B : KanCat.{u + 1}} (f : A ⟶ B)
    {x y : spaces.{u + 1} _⦋0⦌} (e : spaces.{u + 1}.Edge x y)
    (he : (spacesEdgeOfHom f).edge = e.edge)
    (h : IsIso (spacesπ₀.map (SSet.HomotopyCategory.homMk e))) :
    Function.Bijective (mapπ₀ f.hom) := by
  obtain rfl : spaces.ofKan A = x := by rw [← (spacesEdgeOfHom f).src_eq, he, e.src_eq]
  obtain rfl : spaces.ofKan B = y := by rw [← (spacesEdgeOfHom f).tgt_eq, he, e.tgt_eq]
  obtain rfl : spacesEdgeOfHom f = e := SSet.Edge.ext he
  have hbij := (isIso_iff_bijective _).1 h
  have hfun : (spacesπ₀.map (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f))) =
      ↾(mapπ₀ (spacesHom (spacesEdgeOfHom f)).hom) := by
    ext c; exact spacesπ₀_map_homMk (spacesEdgeOfHom f) c
  rw [hfun] at hbij
  change Function.Bijective (mapπ₀ (spacesHom (spacesEdgeOfHom f)).hom) at hbij
  rwa [spacesHom_spacesEdgeOfHom] at hbij

private theorem uliftOpIso_inv_app_vertex {Q : SSet.{u + 1}} (W : Q _⦋0⦌) :
    (ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv.app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (ULift.up W)) =
      printedYonedaEvaluationVertex W := rfl

private theorem preservesSmallLimits_uliftOpIso_comp
    {Q : SSet.{u + 1}} [Q.Quasicategory] (B : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌) :
    LargeUniverseToposSheaves.PreservesSmallLimits.{u, u + 2}
      ((ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv ≫
        (SSet.functionSpaceVertexEquiv _ _).symm B.1) := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).Quasicategory :=
    (quasicategory_ulift_iff Q).2 inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q.op).Quasicategory :=
    (quasicategory_ulift_iff Q.op).2 quasicategory_op
  intro K _ q hq
  have h1 : LargeUniverseToposSheaves.PreservesSmallLimits.{u, u + 2}
      (LargeUniverseToposSheaves.presheafMap Q B.1) :=
    (LargeUniverseToposSheaves.mem_largeSheaves_obj_zero Q B.1).1 B.2
  have heq : q ≫ ((ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv ≫
        (SSet.functionSpaceVertexEquiv _ _).symm B.1) =
      (q ≫ (ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv) ≫
        LargeUniverseToposSheaves.presheafMap Q B.1 := (Category.assoc _ _ _).symm
  rw [heq]
  exact h1 _ ((isLimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso
      (ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv) q).2 hq)

theorem exists_iso_printedYonedaVertex_of_essentiallySmall
    {Q : SSet.{u + 1}} [Q.Quasicategory] (hQ : IsInfinityTopos.{u, u + 1} Q)
    (B : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌)
    (hSmall : ∀ W : Q _⦋0⦌,
      IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv (((SSet.functionSpaceVertexEquiv _ _).symm B.1).app (op ⦋0⦌)
          (printedYonedaEvaluationVertex W))).obj) :
    ∃ R : Q _⦋0⦌, Nonempty (SSet.HomotopyCategory.mk (X := printedPresheaves Q) B.1 ≅
      SSet.HomotopyCategory.mk (X := printedPresheaves Q) (printedYonedaVertex R)) := by
  have : (printedPresheaves Q).Quasicategory := functorSimplicialSet_quasicategory _ _
  let Bfun : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).op ⟶ spaces.{u + 1} :=
    (ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv ≫
      (SSet.functionSpaceVertexEquiv _ _).symm B.1
  have hBLim : LargeUniverseToposSheaves.PreservesSmallLimits.{u, u + 2} Bfun :=
    preservesSmallLimits_uliftOpIso_comp B
  obtain ⟨R, hR⟩ := exists_representingObject_largeSpaceSheaf_of_essentiallySmall hQ Bfun hBLim
    (fun W ↦ by
      have hv : Bfun.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up W)) =
          ((SSet.functionSpaceVertexEquiv _ _).symm B.1).app (op ⦋0⦌)
            (printedYonedaEvaluationVertex W) := by
        change ((SSet.functionSpaceVertexEquiv _ _).symm B.1).app (op ⦋0⦌)
          ((ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).inv.app (op ⦋0⦌)
            (SSet.opObjEquiv.symm (ULift.up W))) = _
        rw [uliftOpIso_inv_app_vertex]
      rw [hv]
      exact hSmall W)
  have hBRep : AreHomotopic ((SSet.functionSpaceVertexEquiv _ _).symm B.1)
      (printedYonedaPresheaf R) := by
    have h1 : (ToposRepresentability.uliftOpIso.{u + 1, u + 2} Q).hom ≫ Bfun =
        (SSet.functionSpaceVertexEquiv _ _).symm B.1 := by
      dsimp only [Bfun]; rw [Iso.hom_inv_id_assoc]
    rw [h1] at hR
    exact hR.trans (areHomotopic_printedCovariantYonedaRestriction_printedYonedaPresheaf R)
  obtain ⟨isoB⟩ := (areHomotopic_iff_nonempty_iso _ _).1 hBRep
  rw [Equiv.apply_symm_apply, ← printedYonedaPresheaf_asVertex] at isoB
  exact ⟨R, ⟨isoB⟩⟩

private theorem isIso_homMk_of_bijective_kanValueMap
    {Q : SSet.{u + 1}} [Q.Quasicategory] {T' R : Q _⦋0⦌}
    (fEdge : (printedPresheaves Q).Edge (printedYonedaVertex T') (printedYonedaVertex R))
    (hfBij : ∀ W : Q _⦋0⦌,
      Function.Bijective (mapπ₀ (presheaves.kanValueMap (C := Q) fEdge W).hom)) :
    IsIso (SSet.HomotopyCategory.homMk fEdge) := by
  have : (printedPresheaves Q).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hPostBij : ∀ W : Q _⦋0⦌,
      Function.Bijective (fun η : SSet.HomotopyCategory.mk (X := printedPresheaves Q)
          (printedYonedaVertex W) ⟶ SSet.HomotopyCategory.mk (printedYonedaVertex T') ↦
        η ≫ SSet.HomotopyCategory.homMk fEdge) := by
    intro W
    have hEq : presheaves.yonedaClass (c := W) (F := printedYonedaVertex R) ∘
        (fun η ↦ η ≫ SSet.HomotopyCategory.homMk fEdge) =
        mapπ₀ (presheaves.kanValueMap (C := Q) fEdge W).hom ∘
          presheaves.yonedaClass (c := W) (F := printedYonedaVertex T') := by
      funext η; exact presheaves.yonedaClass_comp η fEdge
    have hCompBij : Function.Bijective
        (presheaves.yonedaClass (c := W) (F := printedYonedaVertex R) ∘
          (fun η ↦ η ≫ SSet.HomotopyCategory.homMk fEdge)) :=
      hEq ▸ (hfBij W).comp (presheaves.bijective_yonedaClass W (printedYonedaVertex T'))
    exact (Function.Bijective.of_comp_iff'
      (presheaves.bijective_yonedaClass W (printedYonedaVertex R)) _).1 hCompBij
  obtain ⟨r, hr⟩ := (hPostBij R).2 (𝟙 _)
  dsimp only at hr
  have hl : SSet.HomotopyCategory.homMk fEdge ≫ r = 𝟙 _ :=
    (hPostBij T').1 (by dsimp only; rw [Category.assoc, hr, Category.comp_id, Category.id_comp])
  exact ⟨r, hl, hr⟩

private theorem isIso_homMk_largeSheaves_of_ι {Q : SSet.{u + 1}}
    {A B : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌}
    (φ : (largeSheaves.{u} Q : SSet.{u + 2}).Edge A B)
    (h : IsIso (SSet.HomotopyCategory.homMk (φ.map (largeSheaves.{u} Q).ι))) :
    IsIso (SSet.HomotopyCategory.homMk φ) := by
  have : (printedPresheaves Q).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact SliceClassification.isIso_homMk_of_fullSubcategory_ι
    ⟨fun F ↦ LargeUniverseToposSheaves.PreservesSmallLimits.{u}
      (LargeUniverseToposSheaves.presheafMap Q (SSet.HomotopyCategory.objEquiv F)), rfl⟩ φ h

private theorem bijective_kanValueMap_of_eval_bijective
    {Q : SSet.{u + 1}} [Q.Quasicategory] {T' R : Q _⦋0⦌}
    {B : (printedPresheaves Q) _⦋0⦌}
    (φP : (printedPresheaves Q).Edge (printedYonedaVertex T') B)
    (isoB : SSet.HomotopyCategory.mk (X := printedPresheaves Q) B ≅
      SSet.HomotopyCategory.mk (X := printedPresheaves Q) (printedYonedaVertex R))
    (fEdge : (printedPresheaves Q).Edge (printedYonedaVertex T') (printedYonedaVertex R))
    (hfEdge : SSet.HomotopyCategory.homMk fEdge = SSet.HomotopyCategory.homMk φP ≫ isoB.hom)
    (W : Q _⦋0⦌)
    (hW : Function.Bijective
      (mapπ₀ (spacesHom (φP.map (evalAtVertex (printedYonedaEvaluationVertex W)
        spaces.{u + 1}))).hom)) :
    Function.Bijective (mapπ₀ (presheaves.kanValueMap (C := Q) fEdge W).hom) := by
  have : (printedPresheaves Q).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ev := evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}
  have hEqF : (SSet.mapHomotopyCategory ev).map (SSet.HomotopyCategory.homMk fEdge) =
      (SSet.mapHomotopyCategory ev).map (SSet.HomotopyCategory.homMk φP) ≫
        (SSet.mapHomotopyCategory ev).map isoB.hom := by
    rw [← Functor.map_comp, hfEdge]
  have hIsoB : IsIso (spacesπ₀.map ((SSet.mapHomotopyCategory ev).map isoB.hom)) :=
    Functor.map_isIso spacesπ₀ ((SSet.mapHomotopyCategory ev).mapIso isoB).hom
  have hIsoφ : IsIso (spacesπ₀.map ((SSet.mapHomotopyCategory ev).map
      (SSet.HomotopyCategory.homMk φP))) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact isIso_spacesπ₀_of_edge_eq (φP.map ev) (φP.map ev) rfl hW
  have hIsoF : IsIso (spacesπ₀.map ((SSet.mapHomotopyCategory ev).map
      (SSet.HomotopyCategory.homMk fEdge))) := by
    rw [hEqF, Functor.map_comp]
    infer_instance
  rw [SSet.mapHomotopyCategory_map_homMk] at hIsoF
  exact bijective_mapπ₀_of_spacesEdge_eq (presheaves.kanValueMap (C := Q) fEdge W)
    (fEdge.map ev) (presheaves.spacesEdgeOfHom_kanValueMap fEdge W) hIsoF

private theorem bijective_mapπ₀_spacesHom_of_edge_eq {x₁ y₁ x₂ y₂ : spaces.{u + 1} _⦋0⦌}
    (e₁ : spaces.{u + 1}.Edge x₁ y₁) (e₂ : spaces.{u + 1}.Edge x₂ y₂)
    (he : e₁.edge = e₂.edge)
    (h : Function.Bijective (mapπ₀ (spacesHom e₁).hom)) :
    Function.Bijective (mapπ₀ (spacesHom e₂).hom) := by
  obtain rfl : x₁ = x₂ := by rw [← e₁.src_eq, he, e₂.src_eq]
  obtain rfl : y₁ = y₂ := by rw [← e₁.tgt_eq, he, e₂.tgt_eq]
  obtain rfl : e₁ = e₂ := SSet.Edge.ext he
  exact h

private theorem isIso_homMk_of_bijective_mapπ₀_printedPresheaves
    {Q : SSet.{u + 1}} [Q.Quasicategory] {T' R : Q _⦋0⦌}
    {B : (printedPresheaves Q) _⦋0⦌}
    (isoB : SSet.HomotopyCategory.mk (X := printedPresheaves Q) B ≅
      SSet.HomotopyCategory.mk (X := printedPresheaves Q) (printedYonedaVertex R))
    (φP : (printedPresheaves Q).Edge (printedYonedaVertex T') B)
    (hπ₀ : ∀ W : Q _⦋0⦌,
      Function.Bijective
        (mapπ₀ (spacesHom (φP.map
          (evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}))).hom)) :
    IsIso (SSet.HomotopyCategory.homMk φP) := by
  have : (printedPresheaves Q).Quasicategory := functorSimplicialSet_quasicategory _ _
  let fHom : SSet.HomotopyCategory.mk (X := printedPresheaves Q) (printedYonedaVertex T') ⟶
      SSet.HomotopyCategory.mk (X := printedPresheaves Q) (printedYonedaVertex R) :=
    SSet.HomotopyCategory.homMk φP ≫ isoB.hom
  obtain ⟨fEdge, hfEdge⟩ := exists_edge_of_homotopyCategory_hom fHom
  have hIsoF : IsIso fHom := by
    rw [← hfEdge]
    exact isIso_homMk_of_bijective_kanValueMap fEdge fun W ↦
      bijective_kanValueMap_of_eval_bijective φP isoB fEdge hfEdge W (hπ₀ W)
  exact ⟨isoB.hom ≫ inv fHom,
    by rw [← Category.assoc]; exact IsIso.hom_inv_id fHom,
    by
      rw [← cancel_mono isoB.hom, Category.assoc, Category.assoc, Category.id_comp]
      change isoB.hom ≫ inv fHom ≫ fHom = isoB.hom
      rw [IsIso.inv_hom_id, Category.comp_id]⟩

/-- **Representable `π₀`-Yoneda equivalence detection in `largeSheaves`.**
Let `Q` be an ∞-topos in `SSet.{u + 1}`, `A ∈ largeSheaves Q` representable by `T' : Q _⦋0⦌`
(`A.1 = printedYonedaVertex T'`), and `B ∈ largeSheaves Q` a sheaf whose values at every
`W : Q _⦋0⦌` are essentially `u`-small. A morphism `φ : A ⟶ B` in `largeSheaves Q` is an
equivalence (`IsIso (homMk φ)`) if for every `W : Q _⦋0⦌`, evaluation at `W` induces a bijection
on `π₀`. -/
theorem isIso_homMk_of_bijective_mapπ₀_representable
    {Q : SSet.{u + 1}} [Q.Quasicategory] (hQ : IsInfinityTopos.{u, u + 1} Q)
    (T' : Q _⦋0⦌) (A B : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌)
    (hA : A.1 = printedYonedaVertex T')
    (hSmall : ∀ W : Q _⦋0⦌,
      IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv (((SSet.functionSpaceVertexEquiv _ _).symm B.1).app (op ⦋0⦌)
          (printedYonedaEvaluationVertex W))).obj)
    (φ : (largeSheaves.{u} Q : SSet.{u + 2}).Edge A B)
    (hπ₀ : ∀ W : Q _⦋0⦌,
      Function.Bijective
        (mapπ₀ (spacesHom ((φ.map (largeSheaves.{u} Q).ι).map
          (evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}))).hom)) :
    IsIso (SSet.HomotopyCategory.homMk φ) := by
  obtain ⟨R, ⟨isoB⟩⟩ := exists_iso_printedYonedaVertex_of_essentiallySmall hQ B hSmall
  let φP : (printedPresheaves Q).Edge (printedYonedaVertex T') B.1 :=
    (φ.map (largeSheaves.{u} Q).ι).ofEq hA rfl
  have hIsoφP : IsIso (SSet.HomotopyCategory.homMk φP) :=
    isIso_homMk_of_bijective_mapπ₀_printedPresheaves isoB φP fun W ↦
      bijective_mapπ₀_spacesHom_of_edge_eq
        ((φ.map (largeSheaves.{u} Q).ι).map
          (evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}))
        (φP.map (evalAtVertex (printedYonedaEvaluationVertex W) spaces.{u + 1}))
        rfl (hπ₀ W)
  exact isIso_homMk_largeSheaves_of_ι φ
    (isIso_homMk_of_edge_eq φP (φ.map (largeSheaves.{u} Q).ι) rfl hIsoφP)

end

end HigherToposTheory.EtaleRepresentableUniversal
