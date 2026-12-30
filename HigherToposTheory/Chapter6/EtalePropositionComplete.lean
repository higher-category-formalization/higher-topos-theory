module

public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.Filtered
public import HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms
public import HigherToposTheory.Chapter6.EtaleToposSubcategory
public import HigherToposTheory.Chapter7.GeometricMorphismImageTopos
public import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailure
public import HigherToposTheory.Chapter7.RTopMappingSpaces
public import HigherToposTheory.Chapter7.RTopMonomorphisms

import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter2.FiberInitialSections
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter6.TruncatedArrowSubcategories
import all HigherToposTheory.Chapter7.CoherentNerveMonomorphisms
import all HigherToposTheory.Chapter7.GeometricMorphismClasses
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.RTopMonomorphisms

import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter2.FinalVertexSubcategory
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.CompactArrowObjects
import HigherToposTheory.Chapter5.FiniteCoproductObjects
import HigherToposTheory.Chapter5.ProductAdjunctions
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter6.OrthogonalityPrecomposition
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.PosetColocalization
import HigherToposTheory.Chapter7.ReflectiveTopos
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Complete Proof of HTT Proposition 6.3.6.4 (Algebraic Geometric Morphisms)

This module completes the formalization of
[HTT Proposition 6.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654)
(April 9, 2017 IAS edition, printed pp. 636–637, PDF pp. 654–655):

1. Every étale geometric morphism between ∞-topoi is algebraic
   (proved in `HigherToposTheory.Chapter6.AlgebraicGeometricMorphisms` as
   `GeometricMorphism.IsEtale.isAlgebraic`, and packaged here for edges of `rTopEt` as
   `ProperGeometricMorphisms.mem_rTopAlgebraicEdges_of_mem_rTopEt`).
2. The collection of algebraic geometric morphisms of ∞-topoi is stable under filtered limits
   in `Fun(Δ¹, RTop)` (in fact, under arbitrary limits in `Fun(Δ¹, RTop)`).

## Proof strategy

Rather than passing through Theorem 6.3.3.1 (which shows `RTop ⊆ Cat̂∞` preserves filtered limits)
and Lemma 6.3.3.7, we establish the exact orthogonality characterization of algebraic morphisms
directly inside `rTop.{u}` (using the image factorization of HTT Proposition 6.3.6.2 in
`HigherToposTheory.Chapter7.GeometricMorphismImageTopos`):

1. **Colocalization epimorphisms in `rTop.{u}`**: if `g : X ⟶ Y` is a geometric morphism whose
   inverse image `g^* : Y ⟶ X` is fully faithful, then precomposition with `g_*` is fully faithful
   on `Fun(Y, Z) ⟶ Fun(X, Z)` (`isFullyFaithful_pre_of_leftAdjoint`). Passing to maximal Kan
   complexes and using the opposite coherent-nerve comparison together with the coherent-nerve
   monomorphism criterion, `edgeOp g` is a monomorphism in `rTop.{u}.op`.
2. **Orthogonality characterization (`rTopAlgebraicEdges_eq_rightOrthogonal`)**: using
   `isOrthogonal_op_iff` and `isOrthogonal_iff_forall_isIso_nativePrecomposition`, an edge
   `h : X ⟶ Y` of `rTop.{u}` is right orthogonal to every geometric morphism with fully faithful
   inverse image if and only if `h` is algebraic.
3. **Pointwise limit preservation on `Fun(Δ¹, rTop.{u})`**:
   - Source evaluation `arrowEndpoint C 0 : Fun(Δ¹, C) ⟶ C` has the constant-arrow functor as a
     left adjoint (`isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero`) and
     therefore preserves all limits in every quasicategory `C` (`isLimitDiagram_arrowEndpoint_zero`).
   - Target evaluation `arrowEndpoint C 1 : Fun(Δ¹, C) ⟶ C` preserves all limits whenever `C` has
     an initial object (`isLimitDiagram_arrowEndpoint_one_of_exists_isInitial`), proved directly by
     skeletal cell extension (`hasLift_of_fiberInitial_cellVertices`).
   - The trivial ∞-topos `Δ[0]` (`ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos`) is an
     initial object of `rTop.{u}` (`isInitial_trivialToposRTopVertex`), since its mapping space
     into any ∞-topos `Y` is the contractible Kan complex of final objects of `Y`.
4. **Closure under limits**: combining the evaluation-limit form of HTT Proposition 5.2.8.6(8)
   (`isOrthogonal_of_isLimitDiagram_right_of_eval`) with steps (2)–(3), `rTopAlgebraicEdges.{u}`
   is closed under arbitrary limits in `Fun(Δ¹, rTop.{u})`
   (`mem_rTopAlgebraicEdges_of_isLimitDiagram`), and in particular under filtered limits
   (`mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram`, `proposition_6_3_6_4`).

## Main declarations

* `HigherToposTheory.ProperGeometricMorphisms.rTopAlgebraicEdges`: the set of edges of `rTop.{u}`
  representing algebraic geometric morphisms.
* `HigherToposTheory.ProperGeometricMorphisms.rTopFullyFaithfulInverseImageEdges`: the set of
  edges of `rTop.{u}` whose inverse image is fully faithful.
* `HigherToposTheory.ProperGeometricMorphisms.trivialToposRTopVertex`,
  `HigherToposTheory.ProperGeometricMorphisms.isInitial_trivialToposRTopVertex`: the trivial
  ∞-topos `Δ[0]` is an initial object of `rTop.{u}`.
* `HigherToposTheory.isLimitDiagram_arrowEndpoint_zero`,
  `HigherToposTheory.isLimitDiagram_arrowEndpoint_one_of_exists_isInitial`: limit preservation
  by arrow source/target evaluation.
* `HigherToposTheory.ProperGeometricMorphisms.rTopAlgebraicEdges_eq_rightOrthogonal`:
  algebraic edges in `rTop.{u}` are precisely the edges right orthogonal to
  `rTopFullyFaithfulInverseImageEdges.{u}`.
* `HigherToposTheory.ProperGeometricMorphisms.mem_rTopAlgebraicEdges_of_isLimitDiagram`,
  `HigherToposTheory.ProperGeometricMorphisms.mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram`:
  stability of algebraic geometric morphisms under arbitrary and filtered limits in `Fun(Δ¹, RTop)`.
* `HigherToposTheory.ProperGeometricMorphisms.proposition_6_3_6_4`: combined statement of
  HTT Proposition 6.3.6.4 (Parts (1) and (2)).
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal IsInitial arrowEndpoint curry_arrowEndpoint
    isInitial_iff_boundary isInitial_iff_rlp_monomorphisms_rightMappingSpace
    kanComplex_standardPoint leftCylinderEndpoint quasicategory_op rightMappingSpace
    rightMappingSpace_kanComplex rightMappingSpaceMap
    rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map
    toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Right orthogonality along arrow limits via endpoint limits -/

/-- **Pointwise-limit form of HTT Proposition 5.2.8.6(8).** If `q : Δ⁰ ⋆ K ⟶ Fun(Δ¹, C)` is a
cone whose source and target evaluations `q ≫ arrowEndpoint C 0` and `q ≫ arrowEndpoint C 1` are
limit diagrams in `C`, and every diagram vertex `q(x)` (`x ∈ K₀`) is right orthogonal to `f`, then
the cone-point edge `q(0)` is also right orthogonal to `f`. -/
theorem isOrthogonal_of_isLimitDiagram_right_of_eval {K C : SSet.{u}} [C.Quasicategory]
    {f : (Δ[1] : SSet.{u}) ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq0 : IsLimitDiagram (q ≫ arrowEndpoint C 0))
    (hq1 : IsLimitDiagram (q ≫ arrowEndpoint C 1))
    (hg : ∀ x : K _⦋0⦌, IsOrthogonal f
      (edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)))) :
    IsOrthogonal f
      (edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
  open LeanFormalizations.Quasicategories in
  let U := simplicialUndercategory (SSet.const (edgeSource f) : (Δ[0] : SSet.{u}) ⟶ C)
  let πU : U ⟶ C := simplicialUndercategoryProjection _
  let bU : (Δ[0] : SSet.{u}) ⟶ U := SSet.const (edgeToUndercategoryVertex f)
  have : U.Quasicategory := quasicategory_simplicialUndercategory _
  have : ((ihom (Δ[1] : SSet.{u})).obj U).Quasicategory := quasicategory_ihom Δ[1] U
  have hLF : IsLeftFibration ((ihom (Δ[1] : SSet.{u})).map πU) :=
    isLeftFibration_ihom_map Δ[1] πU (isLeftFibration_simplicialUndercategoryProjection _)
  rw [isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop]
  dsimp only
  intro gInfU hgInfU
  have hSq : CommSq (SSet.const (arrowVertex gInfU) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj U)
      (simplicialJoinInl (Δ[0] : SSet.{u}) K) ((ihom (Δ[1] : SSet.{u})).map πU) q := by
    refine ⟨?_⟩
    rw [SSet.const_comp, arrowVertex_map, hgInfU, arrowVertex_edgeOfArrowVertex]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
    congr 1
    exact congrArg ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌))
      (by apply stdSimplex.ext; intro i; fin_cases i; rfl)
  have hLift : HasLiftingProperty (simplicialJoinInl (Δ[0] : SSet.{u}) K)
      ((ihom (Δ[1] : SSet.{u})).map πU) :=
    (leftAnodyneExtensions_simplicialJoinInl_point K) _
      ((isLeftFibration_iff_leftFibrations _).1 hLF)
  obtain ⟨⟨qU, hqU_inl, hqU_proj⟩⟩ := hLift.sq_hasLift hSq
  have hqU_ev : ∀ i : Fin 2, IsLimitDiagram (qU ≫ arrowEndpoint U i) := fun i ↦ by
    have hProj : (qU ≫ arrowEndpoint U i) ≫ πU = q ≫ arrowEndpoint C i := by
      rw [← MonoidalClosed.curry_uncurry qU, curry_arrowEndpoint, ← MonoidalClosed.curry_uncurry q,
        curry_arrowEndpoint, Category.assoc, ← MonoidalClosed.uncurry_natural_right, hqU_proj]
    have hqi : IsLimitDiagram (q ≫ arrowEndpoint C i) := by
      fin_cases i
      · exact hq0
      · exact hq1
    exact isLimitDiagram_of_isLimitDiagram_comp_undercategoryProjection _ (qU ≫ arrowEndpoint U i)
      (hProj.symm ▸ hqi)
  have hqU0 : IsLimitDiagram (qU ≫ arrowEndpoint U 0) := hqU_ev 0
  have hqU1 : IsLimitDiagram (qU ≫ arrowEndpoint U 1) := hqU_ev 1
  let qU' : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj U := qU
  let HU : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) ⟶ U :=
    (Chapter5.ArrowLimits.intervalProdConeIso K).hom ≫ MonoidalClosed.uncurry qU'
  have hHU : IsLimitDiagram
      (HU : simplicialJoin (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) ⟶ U) :=
    (Chapter5.ArrowLimits.isLimitDiagram_intervalCone_iff qU' hqU1).2 hqU0
  let dU : Chapter5.ArrowLimits.coneCylBase K ⟶ U :=
    Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) ≫ HU
  let pU : (Δ[1] : SSet.{u}) ⊗ K ⟶ U :=
    MonoidalClosed.uncurry (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K ≫ qU')
  let q1U : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) K ⟶ U := qU' ≫ arrowEndpoint U 1
  let p1U : K ⟶ U := Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K ≫ q1U
  let inlC : (Δ[1] : SSet.{u}) ⊗ K ⟶ Chapter5.ArrowLimits.coneCylBase K :=
    pushout.inl (leftCylinderEndpoint 1 K) (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K)
  let inrC : Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) K ⟶ Chapter5.ArrowLimits.coneCylBase K :=
    pushout.inr (leftCylinderEndpoint 1 K) (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K)
  have hdU_inl : inlC ≫ dU = pU := by
    dsimp only [inlC, dU, HU, pU]
    have h := congrArg (pushout.inl (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (Chapter5.ArrowLimits.intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inl_desc] at h
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pushout.inl _ _), h,
      MonoidalClosed.uncurry_natural_left]
  have hdU_inr : inrC ≫ dU = q1U := by
    dsimp only [inrC, dU, HU, q1U]
    have h := congrArg (pushout.inr (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (Chapter5.ArrowLimits.intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h
    rw [← Category.assoc, ← Category.assoc, Category.assoc (pushout.inr _ _), h,
      ← curry_arrowEndpoint, MonoidalClosed.curry_uncurry]
  have hpU_one : leftCylinderEndpoint 1 K ≫ pU = p1U := by
    rw [← hdU_inl, ← Category.assoc, pushout.condition, Category.assoc, hdU_inr]
  let ePt : (Δ[1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u}) :=
    { hom := lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1])
      inv := fst (Δ[1] : SSet.{u}) Δ[0]
      hom_inv_id := lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hPt1 : leftCylinderEndpoint 1 (Δ[0] : SSet.{u}) = stdSimplex.δ (0 : Fin 2) ≫ ePt.hom := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, leftCylinderEndpoint, lift_fst]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hq1U_inl : Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ q1U =
      stdSimplex.δ (0 : Fin 2) ≫ gInfU := by
    dsimp only [q1U]
    rw [← Category.assoc]
    have hqU'_inl : Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ qU' =
        SSet.const (arrowVertex gInfU) := hqU_inl
    rw [hqU'_inl, ← MonoidalClosed.curry_uncurry (SSet.const (arrowVertex gInfU) : (Δ[0] : SSet.{u}) ⟶ _),
      curry_arrowEndpoint, hPt1, Category.assoc]
    have hEv : ePt.hom ≫ MonoidalClosed.uncurry (SSet.const (arrowVertex gInfU) : (Δ[0] : SSet.{u}) ⟶ _) =
        gInfU := by
      rw [← SSet.yonedaEquiv_symm_zero (X := (ihom (Δ[1] : SSet.{u})).obj U)]
      exact edgeOfArrowVertex_arrowVertex gInfU
    rw [hEv]
  let ιg : (Δ[1] : SSet.{u}) ⟶ Chapter5.ArrowLimits.sJoin (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) :=
    ePt.hom ≫ ((Δ[1] : SSet.{u}) ◁ Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K) ≫
      (Chapter5.ArrowLimits.intervalProdConeIso K).inv
  have hιg_HU : ιg ≫ HU = gInfU := by
    dsimp only [ιg, HU]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalClosed.uncurry_natural_left]
    have hqU'_inl : Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ qU' =
        SSet.const (arrowVertex gInfU) := hqU_inl
    rw [hqU'_inl, ← SSet.yonedaEquiv_symm_zero (X := (ihom (Δ[1] : SSet.{u})).obj U)]
    exact edgeOfArrowVertex_arrowVertex gInfU
  have hιg_d0 : stdSimplex.δ (0 : Fin 2) ≫ ιg =
      Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K ≫ inrC ≫
        Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K) := by
    apply (cancel_mono (Chapter5.ArrowLimits.intervalProdConeIso K).hom).1
    dsimp only [ιg, inrC]
    rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, Category.assoc]
    have h := congrArg (pushout.inr (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) ≫ ·)
      (Chapter5.ArrowLimits.intervalProdConeIso_hom_inr_comp K)
    rw [pushout.inr_desc] at h
    rw [h, ← Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, hPt1, Category.assoc]
  have h1_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := HU) (r := dU)
        (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K)) rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_isLimitDiagram HU hHU bU
  have h4_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := q1U) (r := p1U)
        (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) rfl bU) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_isLimitDiagram q1U hqU1 bU
  have h2_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := dU) (r := pU) inlC hdU_inl bU) := by
    have hPo := IsPushout.of_hasPushout (leftCylinderEndpoint 1 K)
      (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K)
    have hPb := isPullback_simplicialOvercategoryFiberRestrict_of_isPushout hPo
      (p := dU) (pB := pU) (pD := q1U) (pA := p1U) hdU_inl hdU_inr hpU_one rfl bU
    exact trivialKanFibrations.of_isPullback hPb.flip h4_tkf
  have h3_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := pU) (r := p1U)
        (leftCylinderEndpoint 1 K) hpU_one bU) := by
    have hRaw := Chapter5.ArrowLimits.trivialKanFibrations_fiberIntervalRestrict bU pU (by
      intro x
      let gxU : (Δ[1] : SSet.{u}) ⟶ U :=
        edgeOfArrowVertex (qU.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x))
      have hgxU_proj : gxU ≫ πU =
          edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) := by
        have hV : ((ihom (Δ[1] : SSet.{u})).map πU).app (op ⦋0⦌)
            (qU.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) =
            q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hqU_proj (op ⦋0⦌))
            ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)
        rw [← hV]
        dsimp only [gxU, edgeOfArrowVertex]
        rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
      have hOrth : trivialKanFibrations (cartesianEdgeFiberSquareTop gxU bU) :=
        (isOrthogonal_iff_trivialKanFibrations_cartesianEdgeFiberSquareTop.1 (hg x)) gxU hgxU_proj
      have hComp : ePt.hom ≫ ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ pU = gxU := by
        dsimp only [pU, gxU, edgeOfArrowVertex]
        rw [← MonoidalClosed.uncurry_natural_left]
        have hConst : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫
            Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K ≫ qU' =
            SSet.const (qU.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) x)) := by
          rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
          rfl
        rw [hConst, SSet.yonedaEquiv_symm_zero]
      let eTop : simplicialOvercategoryFiber (((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ pU) bU ≅
          simplicialOvercategoryFiber gxU bU :=
        { hom := simplicialOvercategoryFiberRestrict ePt.hom hComp bU
          inv := simplicialOvercategoryFiberRestrict ePt.inv
            (by rw [← hComp, Iso.inv_hom_id_assoc]) bU
          hom_inv_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp _ _ hComp
              (by rw [← hComp, Iso.inv_hom_id_assoc]) (by rw [Iso.inv_hom_id, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr ePt.inv_hom_id _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU)
          inv_hom_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp _ _ (by rw [← hComp, Iso.inv_hom_id_assoc]) hComp
              (by rw [Iso.hom_inv_id, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr ePt.hom_inv_id _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU) }
      have hBotEq : SSet.const x ≫ leftCylinderEndpoint 1 K ≫ pU =
          stdSimplex.δ (0 : Fin 2) ≫ gxU := by
        rw [← hComp, ← Category.assoc (stdSimplex.δ (0 : Fin 2)), ← hPt1, ← Category.assoc,
          ← Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc]
      let eBot : simplicialOvercategoryFiber (SSet.const x ≫ leftCylinderEndpoint 1 K ≫ pU) bU ≅
          simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gxU) bU :=
        { hom := simplicialOvercategoryFiberRestrict (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp, hBotEq]) bU
          inv := simplicialOvercategoryFiberRestrict (𝟙 (Δ[0] : SSet.{u}))
            (by rw [Category.id_comp, ← hBotEq]) bU
          hom_inv_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp (𝟙 _) (𝟙 _) _ _ (by rw [Category.id_comp, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr (Category.id_comp _) _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU)
          inv_hom_id := by
            rw [Chapter5.ArrowLimits.fiberRestrict_comp (𝟙 _) (𝟙 _) _ _ (by rw [Category.id_comp, Category.id_comp]) bU]
            exact (Chapter5.ArrowLimits.fiberRestrict_congr (Category.id_comp _) _ (Category.id_comp _) bU).trans
              (Chapter5.ArrowLimits.fiberRestrict_id _ bU) }
      have hSqIso : Arrow.mk (simplicialOvercategoryFiberRestrict
            (p := ((Δ[1] : SSet.{u}) ◁ SSet.const x) ≫ pU)
            (r := SSet.const x ≫ leftCylinderEndpoint 1 K ≫ pU)
            (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
            (by rw [← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc]) bU) ≅
          Arrow.mk (cartesianEdgeFiberSquareTop gxU bU) := by
        refine Arrow.isoMk eTop eBot ?_
        dsimp only [eTop, eBot, cartesianEdgeFiberSquareTop, Arrow.mk_hom]
        rw [Chapter5.ArrowLimits.fiberRestrict_comp (stdSimplex.δ (0 : Fin 2)) ePt.hom hComp rfl
            (by rw [Category.assoc, hComp]) bU,
          Chapter5.ArrowLimits.fiberRestrict_comp (𝟙 _) (leftCylinderEndpoint 1 (Δ[0] : SSet.{u}))
            (by rw [← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc])
            (by rw [Category.id_comp, hBotEq])
            (by rw [Category.id_comp, ← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality,
              Category.assoc, hBotEq]) bU]
        exact Chapter5.ArrowLimits.fiberRestrict_congr (by rw [Category.id_comp, hPt1]) _ _ bU
      exact (trivialKanFibrations.arrow_mk_iso_iff hSqIso).2 hOrth)
    exact Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_congr rfl hpU_one rfl rfl hpU_one bU hRaw
  have h5_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := q1U) (r := stdSimplex.δ (0 : Fin 2) ≫ gInfU)
        (Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K) hq1U_inl bU) :=
    Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_simplicialJoinInl_point K) hq1U_inl bU
  have h6_tkf : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := HU) (r := gInfU) ιg hιg_HU bU) := by
    apply Chapter5.ArrowLimits.trivialKanFibrations_fiberRestrict_of_leftAnodyne _ _ hιg_HU bU
    have : IsIso ePt.hom := Iso.isIso_hom ePt
    refine leftFibrations.llp.comp_mem _ _ (fun _ _ _ _ ↦ inferInstance) ?_
    refine leftFibrations.llp.comp_mem _ _ ?_ (fun _ _ _ _ ↦ inferInstance)
    intro _ _ p hp
    exact isLeftAnodyne_whiskerLeft (Δ[1] : SSet.{u}) (simplicialJoinInl (Δ[0] : SSet.{u}) K)
      (fun _ _ q hq ↦ leftAnodyneExtensions_simplicialJoinInl_point K q
        ((isLeftFibration_iff_leftFibrations q).1 hq))
      p ((isLeftFibration_iff_leftFibrations p).2 hp)
  have : (simplicialOvercategoryFiber HU bU).KanComplex := kanComplex_simplicialOvercategoryFiber HU bU
  have : (simplicialOvercategoryFiber dU bU).KanComplex := kanComplex_simplicialOvercategoryFiber dU bU
  have : (simplicialOvercategoryFiber pU bU).KanComplex := kanComplex_simplicialOvercategoryFiber pU bU
  have : (simplicialOvercategoryFiber q1U bU).KanComplex := kanComplex_simplicialOvercategoryFiber q1U bU
  have : (simplicialOvercategoryFiber p1U bU).KanComplex := kanComplex_simplicialOvercategoryFiber p1U bU
  have : (simplicialOvercategoryFiber gInfU bU).KanComplex := kanComplex_simplicialOvercategoryFiber gInfU bU
  have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gInfU) bU).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ gInfU) bU
  have mkIso : ∀ {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (m : X ⟶ Y),
      trivialKanFibrations m → IsIso (toKanHomotopyCategory.map m) := fun m hm ↦ by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hm
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan m).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms m hm)
  let f1 := simplicialOvercategoryFiberRestrict (p := HU) (r := dU)
    (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K)) rfl bU
  let f2 := simplicialOvercategoryFiberRestrict (p := dU) (r := pU) inlC hdU_inl bU
  let f3 := simplicialOvercategoryFiberRestrict (p := pU) (r := p1U)
    (leftCylinderEndpoint 1 K) hpU_one bU
  let f4 := simplicialOvercategoryFiberRestrict (p := q1U) (r := p1U)
    (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) K) rfl bU
  let f5 := simplicialOvercategoryFiberRestrict (p := q1U) (r := stdSimplex.δ (0 : Fin 2) ≫ gInfU)
    (Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K) hq1U_inl bU
  let f6 := simplicialOvercategoryFiberRestrict (p := HU) (r := gInfU) ιg hιg_HU bU
  let fInr := simplicialOvercategoryFiberRestrict (p := dU) (r := q1U) inrC hdU_inr bU
  have : IsIso (toKanHomotopyCategory.map f1) := mkIso f1 h1_tkf
  have : IsIso (toKanHomotopyCategory.map f2) := mkIso f2 h2_tkf
  have : IsIso (toKanHomotopyCategory.map f3) := mkIso f3 h3_tkf
  have : IsIso (toKanHomotopyCategory.map f4) := mkIso f4 h4_tkf
  have : IsIso (toKanHomotopyCategory.map f5) := mkIso f5 h5_tkf
  have : IsIso (toKanHomotopyCategory.map f6) := mkIso f6 h6_tkf
  have hSqBot : f2 ≫ f3 = fInr ≫ f4 := by
    dsimp only [f2, f3, fInr, f4, inlC, inrC]
    rw [Chapter5.ArrowLimits.fiberRestrict_comp _ _ hdU_inl hpU_one (by rw [Category.assoc, hdU_inl, hpU_one]) bU,
      Chapter5.ArrowLimits.fiberRestrict_comp _ _ hdU_inr rfl (by rw [Category.assoc, hdU_inr]) bU]
    exact Chapter5.ArrowLimits.fiberRestrict_congr pushout.condition _ _ bU
  have : IsIso (toKanHomotopyCategory.map fInr) := by
    have hComp : IsIso (toKanHomotopyCategory.map fInr ≫ toKanHomotopyCategory.map f4) := by
      rw [← toKanHomotopyCategory.map_comp, ← hSqBot, toKanHomotopyCategory.map_comp]
      exact inferInstance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map f4)
  have hSqTop : f6 ≫ cartesianEdgeFiberSquareTop gInfU bU = f1 ≫ fInr ≫ f5 := by
    dsimp only [f6, f1, fInr, f5, cartesianEdgeFiberSquareTop]
    rw [Chapter5.ArrowLimits.fiberRestrict_comp (stdSimplex.δ (0 : Fin 2)) ιg hιg_HU rfl
        (by rw [Category.assoc, hιg_HU]) bU,
      Chapter5.ArrowLimits.fiberRestrict_comp (Chapter5.ArrowLimits.sJoinInl (Δ[0] : SSet.{u}) K)
        inrC hdU_inr hq1U_inl (by rw [Category.assoc, hdU_inr, hq1U_inl]) bU,
      Chapter5.ArrowLimits.fiberRestrict_comp _
        (Chapter5.ArrowLimits.sJoinInr (Δ[0] : SSet.{u}) (Chapter5.ArrowLimits.coneCylBase K))
        rfl (by rw [Category.assoc, hdU_inr, hq1U_inl])
        (by rw [Category.assoc, Category.assoc, hdU_inr, hq1U_inl]) bU]
    exact Chapter5.ArrowLimits.fiberRestrict_congr (by rw [hιg_d0, Category.assoc]) _ _ bU
  have hTopIso : IsIso (toKanHomotopyCategory.map (cartesianEdgeFiberSquareTop gInfU bU)) := by
    have hComp : IsIso (toKanHomotopyCategory.map f6 ≫
        toKanHomotopyCategory.map (cartesianEdgeFiberSquareTop gInfU bU)) := by
      rw [← toKanHomotopyCategory.map_comp, hSqTop, toKanHomotopyCategory.map_comp,
        toKanHomotopyCategory.map_comp]
      exact inferInstance
    exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f6) _
  have : Fibration (cartesianEdgeFiberSquareTop gInfU bU) :=
    fibration_of_rightFibrations_of_kanComplex
      (cartesianEdgeFiberSquareTop gInfU bU)
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) rfl bU))
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map
    (cartesianEdgeFiberSquareTop gInfU bU) hTopIso

/-! ### Section 2: Limit preservation by arrow source and target evaluation -/

/-- The constant-arrow (diagonal) functor `C ⟶ Fun(Δ¹, C)` sending an object to its identity. -/
@[expose] def constantArrowFunctor (C : SSet.{u}) : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  curry (snd (Δ[1] : SSet.{u}) C)

@[simp]
theorem constantArrowFunctor_arrowEndpoint (C : SSet.{u}) (i : Fin 2) :
    constantArrowFunctor C ≫ arrowEndpoint C i = 𝟙 C := by
  rw [constantArrowFunctor, curry_arrowEndpoint]
  exact CartesianMonoidalCategory.lift_snd _ _

/-- In any quasicategory `C`, the target evaluation `arrowEndpoint C 1 : Fun(Δ¹, C) ⟶ C` is left
adjoint to the constant-arrow functor `constantArrowFunctor C`. -/
theorem isQuasicategoryLeftAdjoint_arrowEndpoint_one_constantArrowFunctor (C : SSet.{u})
    [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (arrowEndpoint C 1) (constantArrowFunctor C) := by
  refine isQuasicategoryLeftAdjoint_of_fiberFinalSection (isCocartesianFibration_arrowEndpoint_one C)
    (constantArrowFunctor C) (constantArrowFunctor_arrowEndpoint C 1) fun x hx ↦ ?_
  have := quasicategory_arrowTargetFiber x
  have hv : (constantArrowFunctor C).app (op ⦋0⦌) x =
      (arrowVertexEquiv C).symm (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) := by
    apply (arrowVertexEquiv C).injective
    rw [Equiv.apply_symm_apply]
    dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, MonoidalClosed.uncurry']
    have hcomp : (SSet.unitHomEquiv _).symm ((constantArrowFunctor C).app (op ⦋0⦌) x) =
        (SSet.unitHomEquiv C).symm x ≫ constantArrowFunctor C := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change (constantArrowFunctor C).app (op ⦋0⦌) x =
        (constantArrowFunctor C).app (op ⦋0⦌) ((SSet.unitHomEquiv C) ((SSet.unitHomEquiv C).symm x))
      rw [Equiv.apply_symm_apply]
    have hconst : (SSet.unitHomEquiv C).symm x = SSet.const x := by
      ext d ⟨⟩
      rfl
    rw [hcomp, constantArrowFunctor, ← curry_natural_left, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd, hconst, SSet.comp_const, SSet.comp_const]
  have hconst : SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) = C.σ 0 x := by
    rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
  have hmem : (constantArrowFunctor C).app (op ⦋0⦌) x ∈
      (truncatedArrowFullSubcategory C 0).obj (op ⦋0⦌) := by
    rw [hv, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from Nat.cast_zero.symm,
      mem_truncatedArrowFullSubcategory_coe_zero,
      isTruncatedMorphism_congr_edge _ (Edge.id x)
        (by rw [arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, hconst, Edge.id_edge]),
      Nat.cast_zero, zero_sub, isTruncatedMorphism_neg_two_iff_isIso,
      SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact (isFiberFinal_iff (arrowEndpoint C 1) hx).1
    ((mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal _).1 hmem)

private noncomputable def myOppositeTensorLeftIso (A : SSet.{u}) :
    (curriedTensor SSet.{u}).obj A.op ⋙ SSet.opFunctor ≅
      SSet.opFunctor ⋙ (curriedTensor SSet.{u}).obj A := by
  letI : PreservesLimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  exact CartesianMonoidalCategory.prodComparisonNatIso SSet.opFunctor A.op ≪≫
    CategoryTheory.Functor.isoWhiskerLeft SSet.opFunctor
      ((curriedTensor SSet.{u}).mapIso (SSet.opFunctorCompOpFunctorIso.app A))

private noncomputable def myFunctorOpIso (A D : SSet.{u}) :
    ((ihom A).obj D).op ≅ (ihom A.op).obj D.op :=
  (conjugateIsoEquiv (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction A))
    ((ihom.adjunction A.op).comp SSet.opEquivalence.toAdjunction) (myOppositeTensorLeftIso A)).app D

set_option backward.isDefEq.respectTransparency false in
private theorem myFunctorOpIso_uncurry (A D : SSet.{u}) :
    SSet.opFunctor.map (uncurry (myFunctorOpIso A D).hom) ≫
        (SSet.opFunctorCompOpFunctorIso.app D).hom =
      CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op ((ihom A).obj D).op ≫
        ((SSet.opFunctorCompOpFunctorIso.app A).hom ▷ ((ihom A).obj D).op.op) ≫
        (A ◁ (SSet.opFunctorCompOpFunctorIso.app ((ihom A).obj D)).hom) ≫
        (ihom.ev A).app D := by
  let X := (ihom A).obj D
  let j := SSet.opFunctorCompOpFunctorIso
  have hMate := conjugateEquiv_counit
    (SSet.opEquivalence.toAdjunction.comp (ihom.adjunction A))
    ((ihom.adjunction A.op).comp SSet.opEquivalence.toAdjunction)
    (myOppositeTensorLeftIso A).hom D
  rw [uncurry_eq, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [Adjunction.comp_counit_app, Adjunction.comp_counit_app] at hMate
  change SSet.opFunctor.map (A.op ◁ (myFunctorOpIso A D).hom) ≫
      SSet.opFunctor.map ((ihom.ev A.op).app D.op) ≫ (j.app D).hom =
      (CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op X.op ≫
      ((j.app A).hom ▷ X.op.op)) ≫ (A ◁ (j.app X).hom) ≫ (ihom.ev A).app D at hMate
  simpa only [Category.assoc] using hMate

set_option backward.isDefEq.respectTransparency false in
private theorem myFunctorOpIso_hom_evalAtVertex {A : SSet.{u}} (a : A _⦋0⦌) (D : SSet.{u}) :
    (myFunctorOpIso A D).hom ≫ evalAtVertex (opObjEquiv.symm a) D.op =
      SSet.opFunctor.map (evalAtVertex a D) := by
  let X := (ihom A).obj D
  let j := SSet.opFunctorCompOpFunctorIso
  let t := lift (SSet.const (opObjEquiv.symm a)) (𝟙 X.op)
  have hConst : SSet.opFunctor.map (SSet.const (opObjEquiv.symm a) : X.op ⟶ A.op) ≫
      (j.app A).hom = (j.app X).hom ≫ SSet.const a := by
    ext n x; rfl
  have hPoint : SSet.opFunctor.map t ≫ CartesianMonoidalCategory.prodComparison SSet.opFunctor A.op X.op ≫
      ((j.app A).hom ▷ X.op.op) ≫ (A ◁ (j.app X).hom) =
        (j.app X).hom ≫ lift (SSet.const a) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · simpa [t, ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp] using hConst
    · simp [t, ← CategoryTheory.Functor.map_comp_assoc]
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (j.app D).hom).1
  change SSet.opFunctor.map ((myFunctorOpIso A D).hom ≫ evalAtVertex (opObjEquiv.symm a) D.op) ≫
      (j.app D).hom = SSet.opFunctor.map (SSet.opFunctor.map (evalAtVertex a D)) ≫ (j.app D).hom
  rw [comp_evalAtVertex, CategoryTheory.Functor.map_comp, Category.assoc, myFunctorOpIso_uncurry,
    reassoc_of% hPoint, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]
  exact (j.hom.naturality (evalAtVertex a D)).symm

/-- The opposite of the arrow quasicategory `Fun(Δ¹, C)` is isomorphic to `Fun(Δ¹, C.op)` via
`myFunctorOpIso` composed with reversal on `Δ¹`. -/
private noncomputable def myArrowOpIso (C : SSet.{u}) :
    ((ihom (Δ[1] : SSet.{u})).obj C).op ≅ (ihom (Δ[1] : SSet.{u})).obj C.op :=
  myFunctorOpIso (Δ[1] : SSet.{u}) C ≪≫
    { hom := (pre (stdSimplex.opIso ⦋1⦌).inv).app C.op
      inv := (pre (stdSimplex.opIso ⦋1⦌).hom).app C.op
      hom_inv_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← uncurry_eq, uncurry_pre, uncurry_id_eq_ev, ← Category.assoc, ← comp_whiskerRight,
          (stdSimplex.opIso ⦋1⦌).hom_inv_id, id_whiskerRight, Category.id_comp]
      inv_hom_id := by
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
          ← uncurry_eq, uncurry_pre, uncurry_id_eq_ev, ← Category.assoc, ← comp_whiskerRight,
          (stdSimplex.opIso ⦋1⦌).inv_hom_id, id_whiskerRight, Category.id_comp] }

/-- Compatibility of `myArrowOpIso C` with `arrowEndpoint C 0` and `arrowEndpoint C.op 1`. -/
private theorem myArrowOpIso_hom_arrowEndpoint_one (C : SSet.{u}) :
    (myArrowOpIso C).hom ≫ arrowEndpoint C.op 1 = SSet.opFunctor.map (arrowEndpoint C 0) := by
  have hv0 : stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 0) =
      (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) := by
    apply stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
  have hv1 : stdSimplex.objEquiv.symm (⦋0⦌.const ⦋1⦌ 1) =
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) := by
    apply stdSimplex.objEquiv.injective; ext k; fin_cases k; rfl
  have h1 := myFunctorOpIso_hom_evalAtVertex (A := (Δ[1] : SSet.{u}))
    (stdSimplex.obj₀Equiv.symm 0) C
  have h2 : (pre (stdSimplex.opIso ⦋1⦌).inv).app C.op ≫ arrowEndpoint C.op 1 =
      evalAtVertex (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) C.op := by
    rw [arrowEndpoint_eq_evalAtVertex, hv1, comp_evalAtVertex, uncurry_pre, ← Category.assoc]
    have hpt : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
          (𝟙 ((ihom (Δ[1] : SSet.{u}).op).obj C.op)) ≫
        ((stdSimplex.opIso ⦋1⦌).inv ▷ ((ihom (Δ[1] : SSet.{u}).op).obj C.op)) =
        lift (SSet.const (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)))
          (𝟙 ((ihom (Δ[1] : SSet.{u}).op).obj C.op)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          SSet.const_comp]
        rfl
      · simp
    rw [hpt, ← uncurry_id_eq_ev]
    exact (comp_evalAtVertex (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)).symm.trans
      (Category.id_comp _)
  change ((myFunctorOpIso (Δ[1] : SSet.{u}) C).hom ≫
    (pre (stdSimplex.opIso ⦋1⦌).inv).app C.op) ≫ arrowEndpoint C.op 1 = _
  rw [Category.assoc, h2, h1, arrowEndpoint_eq_evalAtVertex, hv0]

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `myArrowOpIso C` with `constantArrowFunctor`. -/
private theorem op_constantArrowFunctor_comp_myArrowOpIso (C : SSet.{u}) :
    SSet.opFunctor.map (constantArrowFunctor C) ≫ (myArrowOpIso C).hom = constantArrowFunctor C.op := by
  let j := SSet.opFunctorCompOpFunctorIso
  apply uncurry_injective
  change uncurry (SSet.opFunctor.map (constantArrowFunctor C) ≫ (myArrowOpIso C).hom) =
    uncurry (curry (snd (Δ[1] : SSet.{u}) C.op))
  rw [uncurry_curry]
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  apply (cancel_mono (j.app C).hom).1
  have harrow : uncurry (SSet.opFunctor.map (constantArrowFunctor C) ≫ (myArrowOpIso C).hom) =
      ((stdSimplex.opIso ⦋1⦌).inv ⊗ₘ SSet.opFunctor.map (constantArrowFunctor C)) ≫
        uncurry (myFunctorOpIso (Δ[1] : SSet.{u}) C).hom := by
    change uncurry ((SSet.opFunctor.map (constantArrowFunctor C) ≫
      (myFunctorOpIso (Δ[1] : SSet.{u}) C).hom) ≫
      (pre (stdSimplex.opIso ⦋1⦌).inv).app C.op) = _
    rw [uncurry_natural_left, uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
      ← uncurry_eq, uncurry_natural_left, ← Category.assoc, ← tensorHom_def]
  change SSet.opFunctor.map _ ≫ (j.app C).hom = SSet.opFunctor.map _ ≫ (j.app C).hom
  rw [harrow, CategoryTheory.Functor.map_comp, Category.assoc, myFunctorOpIso_uncurry]
  have hprod : SSet.opFunctor.map ((stdSimplex.opIso ⦋1⦌).inv ⊗ₘ
      SSet.opFunctor.map (constantArrowFunctor C)) ≫
      CartesianMonoidalCategory.prodComparison SSet.opFunctor _ _ =
      CartesianMonoidalCategory.prodComparison SSet.opFunctor (Δ[1] : SSet.{u}) C.op ≫
        (SSet.opFunctor.map (stdSimplex.opIso ⦋1⦌).inv ⊗ₘ
          SSet.opFunctor.map (SSet.opFunctor.map (constantArrowFunctor C))) :=
    (CartesianMonoidalCategory.prodComparison_natural SSet.opFunctor
      (stdSimplex.opIso ⦋1⦌).inv (SSet.opFunctor.map (constantArrowFunctor C))).symm
  rw [reassoc_of% hprod]
  have hmid : (SSet.opFunctor.map (stdSimplex.opIso ⦋1⦌).inv ⊗ₘ
      SSet.opFunctor.map (SSet.opFunctor.map (constantArrowFunctor C))) ≫
      ((j.app (Δ[1] : SSet.{u})).hom ▷ _) ≫
      ((Δ[1] : SSet.{u}) ◁ (j.app ((ihom (Δ[1] : SSet.{u})).obj C)).hom) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app C =
      snd _ _ ≫ (j.app C).hom := by
    have hnat : SSet.opFunctor.map (SSet.opFunctor.map (constantArrowFunctor C)) ≫
        (j.app ((ihom (Δ[1] : SSet.{u})).obj C)).hom =
        (j.app C).hom ≫ constantArrowFunctor C :=
      j.hom.naturality (constantArrowFunctor C)
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id]
    rw [hnat, ← tensorHom_comp_tensorHom_assoc]
    have h1 : (𝟙 (Δ[1] : SSet.{u}) ⊗ₘ constantArrowFunctor C) ≫ (ihom.ev (Δ[1] : SSet.{u})).app C =
        snd (Δ[1] : SSet.{u}) C := by
      rw [id_tensorHom, ← uncurry_eq, constantArrowFunctor, uncurry_curry]
    change (_ ⊗ₘ _) ≫ ((𝟙 (Δ[1] : SSet.{u}) ⊗ₘ constantArrowFunctor C) ≫
      (ihom.ev (Δ[1] : SSet.{u})).app C) = _
    rw [h1]
    exact CartesianMonoidalCategory.tensorHom_snd _ _
  rw [hmid]
  have hsnd : CartesianMonoidalCategory.prodComparison SSet.opFunctor (Δ[1] : SSet.{u}) C.op ≫
      snd (SSet.opFunctor.obj (Δ[1] : SSet.{u})) ((SSet.opFunctor ⋙ SSet.opFunctor).obj C) =
      SSet.opFunctor.map (snd (Δ[1] : SSet.{u}) C.op) := by
    simp [CartesianMonoidalCategory.prodComparison]
  rw [← Category.assoc, hsnd]

/-- In any quasicategory `C`, the constant-arrow functor `constantArrowFunctor C` is left adjoint
to the source evaluation `arrowEndpoint C 0 : Fun(Δ¹, C) ⟶ C`. -/
theorem isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero (C : SSet.{u})
    [C.Quasicategory] :
    IsQuasicategoryLeftAdjoint (constantArrowFunctor C) (arrowEndpoint C 0) := by
  have : C.op.Quasicategory := quasicategory_op
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ _
  have : ((ihom (Δ[1] : SSet.{u})).obj C).op.Quasicategory := quasicategory_op
  have : ((ihom (Δ[1] : SSet.{u})).obj C.op).Quasicategory := quasicategory_ihom _ _
  apply isQuasicategoryLeftAdjoint_of_op
  have h := isQuasicategoryLeftAdjoint_arrowEndpoint_one_constantArrowFunctor C.op
  refine h.of_endpointIso (myArrowOpIso C) (Iso.refl C.op) ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, ← myArrowOpIso_hom_arrowEndpoint_one C]
  · rw [Iso.refl_hom, Category.id_comp]
    exact (op_constantArrowFunctor_comp_myArrowOpIso C).symm

/-- **Source evaluation preserves all limits** in `Fun(Δ¹, C)` for every quasicategory `C`. -/
theorem isLimitDiagram_arrowEndpoint_zero {K C : SSet.{u}} [C.Quasicategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ arrowEndpoint C 0) :=
  (isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero C).isLimitDiagram_comp q hq

/-- Transport `IsInitial` along an isomorphism of simplicial sets. -/
private theorem isInitial_of_iso {X Y : SSet.{u}} (e : X ≅ Y) {x : X _⦋0⦌} (hx : IsInitial X x) :
    IsInitial Y (e.hom.app (op ⦋0⦌) x) := by
  rw [isInitial_iff_boundary] at hx ⊢
  intro n f hf
  have hf' : (f ≫ e.inv).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.boundaryFirstVertex n) = x := by
    change e.inv.app (op ⦋0⦌) (f.app (op ⦋0⦌) _) = x
    rw [hf]
    exact ConcreteCategory.congr_hom (congr_app e.hom_inv_id (op ⦋0⦌)) x
  obtain ⟨g, hg⟩ := hx n (f ≫ e.inv) hf'
  refine ⟨g ≫ e.hom, ?_⟩
  rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Extension of a map from a subcomplex `A ≤ B` containing all vertices of `B` into a
quasicategory `C`, when the 0-th vertex of every simplex outside `A` maps to an initial object. -/
private theorem exists_extension_of_isInitial_subcomplex {B C : SSet.{u}} [C.Quasicategory]
    {e : C _⦋0⦌} (he : IsInitial C e) (A : B.Subcomplex) (f : (A : SSet.{u}) ⟶ C)
    (h0 : ∀ x : B _⦋0⦌, x ∈ A.obj (op ⦋0⦌))
    (hFirst : ∀ (d : ℕ) (σ : B _⦋d + 1⦌), σ ∉ A.obj (op ⦋d + 1⦌) →
      f.app (op ⦋0⦌) ⟨B.map (⦋0⦌.const ⦋d + 1⦌ 0).op σ, h0 _⟩ = e) :
    ∃ g : B ⟶ C, A.ι ≫ g = f := by
  let p : C ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from C
  have hp : IsCartesianFibration p := MarkedSSet.isCartesianFibration_toPoint C
  have heFib : IsFiberInitial p e := by
    let b := p.app (op ⦋0⦌) e
    let iso : C ≅ pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :=
      ⟨pullback.lift (𝟙 C) p (stdSimplex.isTerminalObj₀.hom_ext _ _), pullback.fst _ _,
        pullback.lift_fst _ _ _, by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have hpt : iso.hom.app (op ⦋0⦌) e = strictFiberVertex p e rfl := by
      have h : SSet.const e ≫ iso.hom = pullback.lift (SSet.const e) (𝟙 _)
          (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [strictFiberVertex, ← h, SSet.const_comp, SSet.yonedaEquiv_const]
    refine (isFiberInitial_iff p (x := e) rfl).2 ?_
    rw [← hpt]
    exact isInitial_of_iso iso he
  let sq : CommSq f A.ι p (stdSimplex.isTerminalObj₀.from B) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hSurj : Function.Surjective (A.ι.app (op ⦋0⦌)) := fun x ↦ ⟨⟨x, h0 x⟩, rfl⟩
  have hCells : ∀ (d : ℕ) (c : SSet.relativeCellComplexOfMono.Cell A.ι (d + 1)),
      ∃ a : (A : SSet.{u}) _⦋0⦌,
        A.ι.app (op ⦋0⦌) a =
          ((boundary (d + 1)).ι ≫ c.map).app (op ⦋0⦌)
            (LeanFormalizations.Quasicategories.boundaryFirstVertex d) ∧
        IsFiberInitial p (f.app (op ⦋0⦌) a) := by
    intro d c
    have hnot : c.simplex ∉ A.obj (op ⦋d + 1⦌) := by
      intro hmem
      exact c.notMem ⟨⟨c.simplex, hmem⟩, rfl⟩
    let v0 : B _⦋0⦌ := B.map (⦋0⦌.const ⦋d + 1⦌ 0).op c.simplex
    refine ⟨⟨v0, h0 v0⟩, ?_, (hFirst d c.simplex hnot).symm ▸ heFib⟩
    change v0 = c.map.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    have hmap : c.map = SSet.yonedaEquiv.symm c.simplex := rfl
    rw [hmap]
    change B.map (⦋0⦌.const ⦋d + 1⦌ 0).op c.simplex =
      B.map (stdSimplex.objEquiv.{u} (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (d + 2)))).op c.simplex
    congr 2
  obtain ⟨fill⟩ := (hasLift_of_fiberInitial_cellVertices hp sq hSurj hCells).exists_lift
  exact ⟨fill.l, fill.fac_left⟩

/-- A map on the union of three subcomplexes `S₁, S₂, S₃ ≤ B` defined from compatible maps on
each piece. -/
private noncomputable def glueThreeSubcomplexes {B C : SSet.{u}} {S₁ S₂ S₃ : B.Subcomplex}
    (f₁ : (S₁ : SSet.{u}) ⟶ C) (f₂ : (S₂ : SSet.{u}) ⟶ C) (f₃ : (S₃ : SSet.{u}) ⟶ C)
    (h₁₂ : ∀ n (x : B.obj n) (h₁ : x ∈ S₁.obj n) (h₂ : x ∈ S₂.obj n),
      f₁.app n ⟨x, h₁⟩ = f₂.app n ⟨x, h₂⟩)
    (h₁₃ : ∀ n (x : B.obj n) (h₁ : x ∈ S₁.obj n) (h₃ : x ∈ S₃.obj n),
      f₁.app n ⟨x, h₁⟩ = f₃.app n ⟨x, h₃⟩)
    (h₂₃ : ∀ n (x : B.obj n) (h₂ : x ∈ S₂.obj n) (h₃ : x ∈ S₃.obj n),
      f₂.app n ⟨x, h₂⟩ = f₃.app n ⟨x, h₃⟩) :
    ((S₁ ⊔ S₂ ⊔ S₃ : B.Subcomplex) : SSet.{u}) ⟶ C := by
  classical
  refine
    { app := fun n ↦ ↾fun x ↦
        if h₁ : x.1 ∈ S₁.obj n then f₁.app n ⟨x.1, h₁⟩
        else if h₂ : x.1 ∈ S₂.obj n then f₂.app n ⟨x.1, h₂⟩
        else f₃.app n ⟨x.1, by
          rcases x.2 with (h | h) | h
          · exact (h₁ h).elim
          · exact (h₂ h).elim
          · exact h⟩
      naturality := fun {m n} α ↦ ?_ }
  apply ConcreteCategory.hom_ext
  intro x
  change (if h₁' : B.map α x.1 ∈ S₁.obj n then f₁.app n ⟨B.map α x.1, h₁'⟩
      else if h₂' : B.map α x.1 ∈ S₂.obj n then f₂.app n ⟨B.map α x.1, h₂'⟩
      else f₃.app n ⟨B.map α x.1, _⟩) =
    C.map α (if h₁ : x.1 ∈ S₁.obj m then f₁.app m ⟨x.1, h₁⟩
      else if h₂ : x.1 ∈ S₂.obj m then f₂.app m ⟨x.1, h₂⟩
      else f₃.app m ⟨x.1, _⟩)
  by_cases h₁ : x.1 ∈ S₁.obj m
  · have h₁' : B.map α x.1 ∈ S₁.obj n := S₁.map α h₁
    simp only [h₁, h₁', ↓reduceDIte]
    exact NatTrans.naturality_apply f₁ α ⟨x.1, h₁⟩
  · by_cases h₂ : x.1 ∈ S₂.obj m
    · have h₂' : B.map α x.1 ∈ S₂.obj n := S₂.map α h₂
      simp only [h₁, h₂, ↓reduceDIte]
      by_cases h₁' : B.map α x.1 ∈ S₁.obj n
      · simp only [h₁', ↓reduceDIte]
        exact (h₁₂ n _ h₁' h₂').trans (NatTrans.naturality_apply f₂ α ⟨x.1, h₂⟩)
      · simp only [h₁', h₂', ↓reduceDIte]
        exact NatTrans.naturality_apply f₂ α ⟨x.1, h₂⟩
    · have h₃ : x.1 ∈ S₃.obj m := by
        rcases x.2 with (h | h) | h
        · exact (h₁ h).elim
        · exact (h₂ h).elim
        · exact h
      have h₃' : B.map α x.1 ∈ S₃.obj n := S₃.map α h₃
      simp only [h₁, h₂, ↓reduceDIte]
      by_cases h₁' : B.map α x.1 ∈ S₁.obj n
      · simp only [h₁', ↓reduceDIte]
        exact (h₁₃ n _ h₁' h₃').trans (NatTrans.naturality_apply f₃ α ⟨x.1, h₃⟩)
      · by_cases h₂' : B.map α x.1 ∈ S₂.obj n
        · simp only [h₁', h₂', ↓reduceDIte]
          exact (h₂₃ n _ h₂' h₃').trans (NatTrans.naturality_apply f₃ α ⟨x.1, h₃⟩)
        · simp only [h₁', h₂', ↓reduceDIte]
          exact NatTrans.naturality_apply f₃ α ⟨x.1, h₃⟩

private theorem glueThreeSubcomplexes_apply_one {B C : SSet.{u}} {S₁ S₂ S₃ : B.Subcomplex}
    {f₁ : (S₁ : SSet.{u}) ⟶ C} {f₂ : (S₂ : SSet.{u}) ⟶ C} {f₃ : (S₃ : SSet.{u}) ⟶ C}
    {h₁₂ h₁₃ h₂₃} {n : SimplexCategoryᵒᵖ} {x : B.obj n}
    (hx : x ∈ (S₁ ⊔ S₂ ⊔ S₃).obj n) (h₁ : x ∈ S₁.obj n) :
    (glueThreeSubcomplexes f₁ f₂ f₃ h₁₂ h₁₃ h₂₃).app n ⟨x, hx⟩ = f₁.app n ⟨x, h₁⟩ := by
  classical
  change (if h : x ∈ S₁.obj n then f₁.app n ⟨x, h⟩ else _) = _
  simp only [h₁, ↓reduceDIte]

private theorem glueThreeSubcomplexes_apply_two {B C : SSet.{u}} {S₁ S₂ S₃ : B.Subcomplex}
    {f₁ : (S₁ : SSet.{u}) ⟶ C} {f₂ : (S₂ : SSet.{u}) ⟶ C} {f₃ : (S₃ : SSet.{u}) ⟶ C}
    {h₁₂ h₁₃ h₂₃} {n : SimplexCategoryᵒᵖ} {x : B.obj n}
    (hx : x ∈ (S₁ ⊔ S₂ ⊔ S₃).obj n) (h₂ : x ∈ S₂.obj n) :
    (glueThreeSubcomplexes f₁ f₂ f₃ h₁₂ h₁₃ h₂₃).app n ⟨x, hx⟩ = f₂.app n ⟨x, h₂⟩ := by
  classical
  change (if h₁ : x ∈ S₁.obj n then f₁.app n ⟨x, h₁⟩
      else if h : x ∈ S₂.obj n then f₂.app n ⟨x, h⟩ else _) = _
  by_cases h₁ : x ∈ S₁.obj n
  · simp only [h₁, ↓reduceDIte]
    exact h₁₂ n x h₁ h₂
  · simp only [h₁, h₂, ↓reduceDIte]

private theorem glueThreeSubcomplexes_apply_three {B C : SSet.{u}} {S₁ S₂ S₃ : B.Subcomplex}
    {f₁ : (S₁ : SSet.{u}) ⟶ C} {f₂ : (S₂ : SSet.{u}) ⟶ C} {f₃ : (S₃ : SSet.{u}) ⟶ C}
    {h₁₂ h₁₃ h₂₃} {n : SimplexCategoryᵒᵖ} {x : B.obj n}
    (hx : x ∈ (S₁ ⊔ S₂ ⊔ S₃).obj n) (h₃ : x ∈ S₃.obj n) :
    (glueThreeSubcomplexes f₁ f₂ f₃ h₁₂ h₁₃ h₂₃).app n ⟨x, hx⟩ = f₃.app n ⟨x, h₃⟩ := by
  classical
  change (if h₁ : x ∈ S₁.obj n then f₁.app n ⟨x, h₁⟩
      else if h₂ : x ∈ S₂.obj n then f₂.app n ⟨x, h₂⟩ else f₃.app n ⟨x, _⟩) = _
  by_cases h₁ : x ∈ S₁.obj n
  · simp only [h₁, ↓reduceDIte]
    exact h₁₃ n x h₁ h₃
  · by_cases h₂ : x ∈ S₂.obj n
    · simp only [h₁, h₂, ↓reduceDIte]
      exact h₂₃ n x h₂ h₃
    · simp only [h₁, h₂, ↓reduceDIte]

private theorem simplicialJoinInl_ne_simplicialJoinInr' {L R : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    {x : L.obj d} {y : R.obj d}
    (h : (simplicialJoinInl L R).app d x = (simplicialJoinInr L R).app d y) : False := by
  have h1 := congrArg ((LeanFormalizations.Quasicategories.simplicialJoinColor L R).app d) h
  change (LeanFormalizations.Quasicategories.simplicialJoinInl L R ≫
      LeanFormalizations.Quasicategories.simplicialJoinColor L R).app d x =
    (LeanFormalizations.Quasicategories.simplicialJoinInr L R ≫
      LeanFormalizations.Quasicategories.simplicialJoinColor L R).app d y at h1
  rw [LeanFormalizations.Quasicategories.simplicialJoinInl_color,
    LeanFormalizations.Quasicategories.simplicialJoinInr_color,
    stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const,
    SSet.comp_const, SSet.comp_const] at h1
  have h0 : ((stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : L ⟶ Δ[1]).app d x)).toOrderHom
        (0 : Fin (d.unop.len + 1))).val =
      ((stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : R ⟶ Δ[1]).app d y)).toOrderHom
        (0 : Fin (d.unop.len + 1))).val :=
    congrArg (fun s : (Δ[1] : SSet.{u}).obj d ↦
      ((stdSimplex.objEquiv s).toOrderHom (0 : Fin (d.unop.len + 1))).val) h1
  have hL : ((stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : L ⟶ Δ[1]).app d x)).toOrderHom
      (0 : Fin (d.unop.len + 1))).val = 0 := rfl
  have hR : ((stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : R ⟶ Δ[1]).app d y)).toOrderHom
      (0 : Fin (d.unop.len + 1))).val = 1 := rfl
  rw [hL, hR] at h0
  exact Nat.zero_ne_one h0

/-- If a simplex `σ` of `L ⋆ R` is NOT in the range of `simplicialJoinInr L R`, its 0-th vertex
lies in the range of `simplicialJoinInl L R`. -/
private theorem join_zero_vertex_mem_inl_of_notMem_inr {L R : SSet.{u}} {n : ℕ}
    (σ : (simplicialJoin L R) _⦋n⦌)
    (h : σ ∉ (Subcomplex.range (simplicialJoinInr L R)).obj (op ⦋n⦌)) :
    (simplicialJoin L R).map (⦋0⦌.const ⦋n⦌ 0).op σ ∈
      (Subcomplex.range (simplicialJoinInl L R)).obj (op ⦋0⦌) := by
  let f : (Δ[n] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin L R :=
    SSet.yonedaEquiv.symm σ
  let c : (Δ[n] : SSet.{u}) ⟶ Δ[1] := f ≫ LeanFormalizations.Quasicategories.simplicialJoinColor L R
  let cHom : ⦋n⦌ ⟶ ⦋1⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv c)
  have hval : cHom.toOrderHom 0 = 0 := by
    by_contra hne
    have h1 : cHom.toOrderHom 0 = 1 := by
      have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      exact (hcases (cHom.toOrderHom 0)).resolve_left hne
    have hall : ∀ i : Fin (n + 1), cHom.toOrderHom i = 1 := fun i ↦ by
      have hle : cHom.toOrderHom 0 ≤ cHom.toOrderHom i := cHom.toOrderHom.monotone (Fin.zero_le i)
      rw [h1] at hle
      exact le_antisymm (Nat.le_of_lt_succ (cHom.toOrderHom i).isLt) hle
    have hc : c = stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.objEquiv.injective
      ext i
      rw [hall i]
      rfl
    obtain ⟨g, hg, -⟩ := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color L R).exists_lift
      f (stdSimplex.isTerminalObj₀.from _) hc
    refine h ⟨SSet.yonedaEquiv g, ?_⟩
    change (LeanFormalizations.Quasicategories.simplicialJoinInr L R).app (op ⦋n⦌) (SSet.yonedaEquiv g) = σ
    rw [← SSet.yonedaEquiv_comp, hg]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv σ
  have hc0 : (stdSimplex.map (⦋0⦌.const ⦋n⦌ 0) ≫ f) ≫
      LeanFormalizations.Quasicategories.simplicialJoinColor L R =
      stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) ≫ stdSimplex.δ (1 : Fin 2) := by
    rw [Category.assoc]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    have hcomp : SSet.yonedaEquiv (stdSimplex.map (⦋0⦌.const ⦋n⦌ 0) ≫ c) =
        (Δ[1] : SSet.{u}).map (⦋0⦌.const ⦋n⦌ 0).op (SSet.yonedaEquiv c) := by
      rw [SSet.yonedaEquiv_comp]
      change c.app (op ⦋0⦌) ((Δ[n] : SSet.{u}).map (⦋0⦌.const ⦋n⦌ 0).op (SSet.yonedaEquiv (𝟙 Δ[n]))) = _
      rw [NatTrans.naturality_apply]
      rfl
    change ((stdSimplex.objEquiv (SSet.yonedaEquiv (stdSimplex.map (⦋0⦌.const ⦋n⦌ 0) ≫ c))).toOrderHom 0).val = 0
    rw [hcomp]
    change (cHom.toOrderHom 0).val = 0
    rw [hval]; rfl
  obtain ⟨g, hg, -⟩ := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color L R).exists_lift
    (stdSimplex.map (⦋0⦌.const ⦋n⦌ 0) ≫ f) (stdSimplex.isTerminalObj₀.from _) hc0
  refine ⟨SSet.yonedaEquiv g, ?_⟩
  change (LeanFormalizations.Quasicategories.simplicialJoinInl L R).app (op ⦋0⦌) (SSet.yonedaEquiv g) = _
  rw [← SSet.yonedaEquiv_comp, hg, SSet.yonedaEquiv_comp]
  have hmap : f.app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.map (⦋0⦌.const ⦋n⦌ 0))) =
      (LeanFormalizations.Quasicategories.simplicialJoin L R).map (⦋0⦌.const ⦋n⦌ 0).op (SSet.yonedaEquiv f) := by
    change f.app (op ⦋0⦌) ((Δ[n] : SSet.{u}).map (⦋0⦌.const ⦋n⦌ 0).op (SSet.yonedaEquiv (𝟙 Δ[n]))) = _
    rw [NatTrans.naturality_apply]
    rfl
  exact hmap.trans (congrArg ((LeanFormalizations.Quasicategories.simplicialJoin L R).map (⦋0⦌.const ⦋n⦌ 0).op)
    (Equiv.apply_symm_apply _ σ))

/-- If a simplex `a` of `L ⋆ R` maps under `f ⋆ id` to `simplicialJoinInl L' R c`,
then `a` lies in the range of `simplicialJoinInl L R`. -/
private theorem mem_inl_of_map_eq_inl {L L' R : SSet.{u}} (f : L ⟶ L') {d : SimplexCategoryᵒᵖ}
    {a : (simplicialJoin L R).obj d} {c : L'.obj d}
    (h : (simplicialJoinBifunctor.map (f ×ₘ 𝟙 R)).app d a = (simplicialJoinInl L' R).app d c) :
    ∃ l : L.obj d, (simplicialJoinInl L R).app d l = a := by
  let fa : (Δ[d.unop.len] : SSet.{u}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin L R :=
    SSet.yonedaEquiv.symm a
  let fc : (Δ[d.unop.len] : SSet.{u}) ⟶ L' := SSet.yonedaEquiv.symm c
  have hcomp : fa ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 R) =
      fc ≫ LeanFormalizations.Quasicategories.simplicialJoinInl L' R := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (simplicialJoinBifunctor.map (f ×ₘ 𝟙 R)).app d (SSet.yonedaEquiv (SSet.yonedaEquiv.symm a)) =
      (simplicialJoinInl L' R).app d (SSet.yonedaEquiv (SSet.yonedaEquiv.symm c))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  have hc : fa ≫ LeanFormalizations.Quasicategories.simplicialJoinColor L R =
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
    have hnat := LeanFormalizations.Quasicategories.simplicialJoinColor_naturality (X := L) (Y := R) f (𝟙 R)
    calc fa ≫ LeanFormalizations.Quasicategories.simplicialJoinColor L R
        = fa ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 R) ≫
            LeanFormalizations.Quasicategories.simplicialJoinColor L' R := by rw [hnat]
      _ = fc ≫ LeanFormalizations.Quasicategories.simplicialJoinInl L' R ≫
            LeanFormalizations.Quasicategories.simplicialJoinColor L' R := by
            rw [← Category.assoc, hcomp, Category.assoc]
      _ = (fc ≫ stdSimplex.isTerminalObj₀.from L') ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [LeanFormalizations.Quasicategories.simplicialJoinInl_color, ← Category.assoc]
      _ = stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [stdSimplex.isTerminalObj₀.hom_ext (fc ≫ stdSimplex.isTerminalObj₀.from L') _]
  obtain ⟨g, hg, -⟩ := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color L R).exists_lift
    fa (stdSimplex.isTerminalObj₀.from _) hc
  refine ⟨SSet.yonedaEquiv g, ?_⟩
  change (LeanFormalizations.Quasicategories.simplicialJoinInl L R).app d (SSet.yonedaEquiv g) = a
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hg).trans (Equiv.apply_symm_apply SSet.yonedaEquiv a))

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_iff_trivialKanFibrations_restrict_local {K C : SSet.{u}}
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram f ↔
      trivialKanFibrations
        (simplicialOvercategoryRestrict (p := f) (r := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f)
          (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl) :=
  HigherToposTheory.Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict f

/-- **Target evaluation preserves all limits** in `Fun(Δ¹, C)` whenever `C` has an initial object.
Given any boundary lifting problem for `C_{/q₁} ⟶ C_{/p₁}`, we extend both maps to `Δ[1] ⊗ -`
sending the `{0}`-side over `Δ[m]` to the initial object `e` via skeletal induction, lift against
the limit diagram `q` in `Fun(Δ¹, C)`, and restrict back to `{1}`. -/
theorem isLimitDiagram_arrowEndpoint_one_of_exists_isInitial {K C : SSet.{u}} [C.Quasicategory]
    (hInit : ∃ e : C _⦋0⦌, IsInitial C e)
    {q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ arrowEndpoint C 1) := by
  obtain ⟨e, he⟩ := hInit
  have hq' : trivialKanFibrations (simplicialOvercategoryRestrict
      (p := q) (r := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q)
      (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl) :=
    (isLimitDiagram_iff_trivialKanFibrations_restrict_local q).1 hq
  rw [trivialKanFibrations_iff] at hq'
  refine (isLimitDiagram_iff_trivialKanFibrations_restrict_local
    (q ≫ arrowEndpoint C 1)).2 ?_
  rw [trivialKanFibrations_iff]
  have hq := hq'
  intro m
  constructor
  intro u v sq
  let J := simplicialJoin (Δ[0] : SSet.{u}) K
  let p : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q
  let q₁ : J ⟶ C := q ≫ arrowEndpoint C 1
  let p₁ : K ⟶ C := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ q₁
  let uJ := (simplicialOvercategoryHomEquiv q₁ (∂Δ[m] : SSet.{u}) u)
  let vJ := (simplicialOvercategoryHomEquiv p₁ (Δ[m] : SSet.{u}) v)
  have huv : simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K) ≫ vJ.val =
      simplicialJoinBifunctor.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K) ≫
        uJ.val := by
    have h1 := simplicialOvercategoryHomEquiv_naturality p₁ (boundary m).ι v
    have h2 := simplicialOvercategoryHomEquiv_restrict (p := q₁) (r := p₁) (i := simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl u
    have h3 : (boundary m).ι ≫ v = u ≫
        simplicialOvercategoryRestrict (p := q₁) (r := p₁) (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl :=
      sq.w.symm
    calc simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K) ≫ vJ.val
        = (simplicialOvercategoryHomEquiv p₁ (∂Δ[m] : SSet.{u}) ((boundary m).ι ≫ v)).val := h1.symm
      _ = (simplicialOvercategoryHomEquiv p₁ (∂Δ[m] : SSet.{u})
            (u ≫ simplicialOvercategoryRestrict (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl)).val := by
          rw [h3]
      _ = simplicialJoinBifunctor.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K) ≫
            uJ.val := h2
  have hCyl01 : ∀ {X Y : SSet.{u}} {d : SimplexCategoryᵒᵖ} (b : X.obj d) (c : Y.obj d),
      ((leftCylinderEndpoint 0 Y).app d c).1 ≠ ((leftCylinderEndpoint 1 X).app d b).1 := by
    intro X Y d b c hEq
    have h0 := congrArg (fun s : (Δ[1] : SSet.{u}).obj d ↦
      ((stdSimplex.objEquiv s).toOrderHom (0 : Fin (d.unop.len + 1))).val) hEq
    have hL : ((stdSimplex.objEquiv ((leftCylinderEndpoint 0 Y).app d c).1).toOrderHom
        (0 : Fin (d.unop.len + 1))).val = 0 := rfl
    have hR : ((stdSimplex.objEquiv ((leftCylinderEndpoint 1 X).app d b).1).toOrderHom
        (0 : Fin (d.unop.len + 1))).val = 1 := rfl
    rw [hL, hR] at h0
    exact Nat.zero_ne_one h0
  -- Step 1: Build `U' : Δ[1] ⊗ (∂Δ[m] ⋆ J) ⟶ C` extending `uncurry q` on `Δ[1] ⊗ J`,
  -- `uJ.val` on `{1} ⊗ (∂Δ[m] ⋆ J)`, and `const e` on `{0} ⊗ ∂Δ[m]`.
  let B₁ : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ simplicialJoin (∂Δ[m] : SSet.{u}) J
  let i₁₁ : (Δ[1] : SSet.{u}) ⊗ J ⟶ B₁ := (Δ[1] : SSet.{u}) ◁ simplicialJoinInr (∂Δ[m] : SSet.{u}) J
  let i₁₂ : simplicialJoin (∂Δ[m] : SSet.{u}) J ⟶ B₁ := leftCylinderEndpoint 1 _
  let i₁₃ : (∂Δ[m] : SSet.{u}) ⟶ B₁ :=
    simplicialJoinInl (∂Δ[m] : SSet.{u}) J ≫ leftCylinderEndpoint 0 _
  have : Mono (simplicialJoinInr (∂Δ[m] : SSet.{u}) J) := by
    let E := ⊥_ SSet.{u}
    have : IsIso (simplicialJoinInr E J) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial J
    have h : simplicialJoinInr (∂Δ[m] : SSet.{u}) J =
        simplicialJoinInr E J ≫ simplicialJoinBifunctor.map (initial.to (∂Δ[m] : SSet.{u}) ×ₘ 𝟙 J) := by
      have hnat := simplicialJoinInr_naturality (initial.to (∂Δ[m] : SSet.{u})) (𝟙 J)
      rw [Category.id_comp] at hnat
      exact hnat.symm
    have : Mono (simplicialJoinBifunctor.map (initial.to (∂Δ[m] : SSet.{u}) ×ₘ 𝟙 J)) :=
      simplicialJoin_map_mono _ _
    rw [h]; exact mono_comp _ _
  have : Mono (simplicialJoinInl (∂Δ[m] : SSet.{u}) J) := by
    let E := ⊥_ SSet.{u}
    have : IsIso (simplicialJoinInl (∂Δ[m] : SSet.{u}) E) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial _
    have h : simplicialJoinInl (∂Δ[m] : SSet.{u}) J =
        simplicialJoinInl (∂Δ[m] : SSet.{u}) E ≫
          simplicialJoinBifunctor.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ initial.to J) := by
      have hnat := simplicialJoinInl_naturality (𝟙 (∂Δ[m] : SSet.{u})) (initial.to J)
      rw [Category.id_comp] at hnat
      exact hnat.symm
    have : Mono (simplicialJoinBifunctor.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ initial.to J)) :=
      simplicialJoin_map_mono _ _
    rw [h]; exact mono_comp _ _
  have : Mono i₁₁ := inferInstanceAs (Mono ((tensorLeft (Δ[1] : SSet.{u})).map _))
  have : Mono i₁₂ := mono_of_mono_fac (CartesianMonoidalCategory.lift_snd _ _)
  have : Mono i₁₃ :=
    have : Mono (leftCylinderEndpoint 0 (simplicialJoin (∂Δ[m] : SSet.{u}) J)) :=
      mono_of_mono_fac (CartesianMonoidalCategory.lift_snd _ _)
    mono_comp _ _
  let S₁₁ : B₁.Subcomplex := Subcomplex.range i₁₁
  let S₁₂ : B₁.Subcomplex := Subcomplex.range i₁₂
  let S₁₃ : B₁.Subcomplex := Subcomplex.range i₁₃
  let f₁₁ : (S₁₁ : SSet.{u}) ⟶ C := inv (Subcomplex.toRange i₁₁) ≫ uncurry q
  let f₁₂ : (S₁₂ : SSet.{u}) ⟶ C := inv (Subcomplex.toRange i₁₂) ≫ uJ.val
  let f₁₃ : (S₁₃ : SSet.{u}) ⟶ C := SSet.const e
  have hf₁₁ : ∀ n (x : ((Δ[1] : SSet.{u}) ⊗ J).obj n),
      f₁₁.app n ⟨i₁₁.app n x, ⟨x, rfl⟩⟩ = (uncurry q).app n x := fun n x ↦
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id_assoc (Subcomplex.toRange i₁₁) (uncurry q)) n) x
  have hf₁₂ : ∀ n (x : (simplicialJoin (∂Δ[m] : SSet.{u}) J).obj n),
      f₁₂.app n ⟨i₁₂.app n x, ⟨x, rfl⟩⟩ = uJ.val.app n x := fun n x ↦
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id_assoc (Subcomplex.toRange i₁₂) uJ.val) n) x
  let f₁ := glueThreeSubcomplexes f₁₁ f₁₂ f₁₃
    (by
      rintro n _ ⟨a, rfl⟩ ⟨b, hb⟩
      rw [hf₁₁]
      have hf2' : f₁₂.app n ⟨i₁₁.app n a, ⟨b, hb⟩⟩ = uJ.val.app n b := by
        have hsub : (⟨i₁₁.app n a, ⟨b, hb⟩⟩ : (S₁₂ : SSet.{u}).obj n) = ⟨i₁₂.app n b, ⟨b, rfl⟩⟩ :=
          Subtype.ext hb.symm
        rw [hsub, hf₁₂]
      rw [hf2']
      have hfst : a.1 = ((leftCylinderEndpoint 1 (simplicialJoin (∂Δ[m] : SSet.{u}) J)).app n b).1 :=
        (congrArg Prod.fst hb).symm
      have hsnd : (simplicialJoinInr (∂Δ[m] : SSet.{u}) J).app n a.2 = b :=
        (congrArg Prod.snd hb).symm
      rw [← hsnd]
      have hcomm : (uncurry q).app n a = q₁.app n a.2 := by
        have h1 : a = (leftCylinderEndpoint 1 J).app n a.2 := Prod.ext hfst rfl
        rw [h1]
        change (leftCylinderEndpoint 1 J ≫ uncurry q).app n a.2 = (q ≫ arrowEndpoint C 1).app n a.2
        rw [← curry_arrowEndpoint, curry_uncurry]
      rw [hcomm]
      exact (ConcreteCategory.congr_hom (congr_app uJ.property n) a.2).symm)
    (by
      rintro n _ ⟨a, rfl⟩ ⟨c, hc⟩
      have hsnd : (simplicialJoinInr (∂Δ[m] : SSet.{u}) J).app n a.2 =
          (simplicialJoinInl (∂Δ[m] : SSet.{u}) J).app n c :=
        (congrArg Prod.snd hc).symm
      exact (simplicialJoinInl_ne_simplicialJoinInr' hsnd.symm).elim)
    (by
      rintro n _ ⟨b, rfl⟩ ⟨c, hc⟩
      exact (hCyl01 b ((simplicialJoinInl (∂Δ[m] : SSet.{u}) J).app n c)
        (congrArg Prod.fst hc)).elim)
  have h0₁ : ∀ x : B₁ _⦋0⦌, x ∈ (S₁₁ ⊔ S₁₂ ⊔ S₁₃).obj (op ⦋0⦌) := by
    rintro ⟨i, y⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · rcases simplicialJoin_vertex_mem_range (∂Δ[m] : SSet.{u}) J y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl (Or.inl ⟨(stdSimplex.obj₀Equiv.symm 0, b), rfl⟩)
    · exact Or.inl (Or.inr ⟨y, rfl⟩)
  have hFirst₁ : ∀ (d : ℕ) (σ : B₁ _⦋d + 1⦌), σ ∉ (S₁₁ ⊔ S₁₂ ⊔ S₁₃).obj (op ⦋d + 1⦌) →
      f₁.app (op ⦋0⦌) ⟨B₁.map (⦋0⦌.const ⦋d + 1⦌ 0).op σ, h0₁ _⟩ = e := by
    rintro d ⟨σ₁, σ₂⟩ hnot
    have hσ₁ : (stdSimplex.objEquiv σ₁).toOrderHom 0 = 0 := by
      by_contra hne
      have h0 : (stdSimplex.objEquiv σ₁).toOrderHom 0 = 1 := by
        have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        exact (hcases _).resolve_left hne
      have h1 : ∀ k : Fin (d + 2), (stdSimplex.objEquiv σ₁).toOrderHom k = 1 := fun k ↦
        le_antisymm (Nat.le_of_lt_succ ((stdSimplex.objEquiv σ₁).toOrderHom k).isLt)
          (h0 ▸ (stdSimplex.objEquiv σ₁).toOrderHom.monotone (Fin.zero_le k))
      refine hnot (Or.inl (Or.inr ⟨σ₂, Prod.ext ?_ rfl⟩))
      apply stdSimplex.objEquiv.injective; ext k
      exact congrArg Fin.val (h1 k).symm
    have hσ₂ : σ₂ ∉ (Subcomplex.range (simplicialJoinInr (∂Δ[m] : SSet.{u}) J)).obj (op ⦋d + 1⦌) := by
      rintro ⟨r, rfl⟩
      exact hnot (Or.inl (Or.inl ⟨(σ₁, r), rfl⟩))
    obtain ⟨a, ha⟩ := join_zero_vertex_mem_inl_of_notMem_inr σ₂ hσ₂
    have hv : B₁.map (⦋0⦌.const ⦋d + 1⦌ 0).op (σ₁, σ₂) = i₁₃.app (op ⦋0⦌) a := by
      refine Prod.ext ?_ ha.symm
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k
      exact congrArg Fin.val hσ₁
    have ha3 : B₁.map (⦋0⦌.const ⦋d + 1⦌ 0).op (σ₁, σ₂) ∈ S₁₃.obj (op ⦋0⦌) := ⟨a, hv.symm⟩
    rw [glueThreeSubcomplexes_apply_three (h₃ := ha3)]
    simp [f₁₃, SimplexCategory.const_eq_id]
  obtain ⟨U', hU'⟩ := exists_extension_of_isInitial_subcomplex he (S₁₁ ⊔ S₁₂ ⊔ S₁₃) f₁ h0₁ hFirst₁
  have hU'₁ : i₁₁ ≫ U' = uncurry q := by
    ext d x
    have hx : i₁₁.app d x ∈ S₁₁.obj d := ⟨x, rfl⟩
    have h1 := ConcreteCategory.congr_hom (congr_app hU' d) ⟨i₁₁.app d x, Or.inl (Or.inl hx)⟩
    exact h1.trans ((glueThreeSubcomplexes_apply_one _ hx).trans (hf₁₁ d x))
  have hU'₂ : i₁₂ ≫ U' = uJ.val := by
    ext d x
    have hx : i₁₂.app d x ∈ S₁₂.obj d := ⟨x, rfl⟩
    have h1 := ConcreteCategory.congr_hom (congr_app hU' d) ⟨i₁₂.app d x, Or.inl (Or.inr hx)⟩
    exact h1.trans ((glueThreeSubcomplexes_apply_two _ hx).trans (hf₁₂ d x))
  have hU'₃ : i₁₃ ≫ U' = SSet.const e := by
    ext d x
    have hx : i₁₃.app d x ∈ S₁₃.obj d := ⟨x, rfl⟩
    have h1 := ConcreteCategory.congr_hom (congr_app hU' d) ⟨i₁₃.app d x, Or.inr hx⟩
    exact h1.trans (glueThreeSubcomplexes_apply_three _ hx)
  -- Step 2: Build `V' : Δ[1] ⊗ (Δ[m] ⋆ K) ⟶ C` extending `U'` on `Δ[1] ⊗ (∂Δ[m] ⋆ K)`,
  -- `vJ.val` on `{1} ⊗ (Δ[m] ⋆ K)`, and `const e` on `{0} ⊗ Δ[m]`.
  let U'_base : (Δ[1] : SSet.{u}) ⊗ simplicialJoin (∂Δ[m] : SSet.{u}) K ⟶ C :=
    ((Δ[1] : SSet.{u}) ◁ simplicialJoinBifunctor.map
      (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K)) ≫ U'
  let B₂ : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ simplicialJoin (Δ[m] : SSet.{u}) K
  let i₂₁ : (Δ[1] : SSet.{u}) ⊗ simplicialJoin (∂Δ[m] : SSet.{u}) K ⟶ B₂ :=
    (Δ[1] : SSet.{u}) ◁ simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K)
  let i₂₂ : simplicialJoin (Δ[m] : SSet.{u}) K ⟶ B₂ := leftCylinderEndpoint 1 _
  let i₂₃ : (Δ[m] : SSet.{u}) ⟶ B₂ :=
    simplicialJoinInl (Δ[m] : SSet.{u}) K ≫ leftCylinderEndpoint 0 _
  have : Mono (simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K)) := simplicialJoin_map_mono _ _
  have : Mono (simplicialJoinInl (Δ[m] : SSet.{u}) K) := by
    let E := ⊥_ SSet.{u}
    have : IsIso (simplicialJoinInl (Δ[m] : SSet.{u}) E) :=
      LeanFormalizations.Quasicategories.isIso_simplicialJoinInl_initial _
    have h : simplicialJoinInl (Δ[m] : SSet.{u}) K =
        simplicialJoinInl (Δ[m] : SSet.{u}) E ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ initial.to K) := by
      have hnat := simplicialJoinInl_naturality (𝟙 (Δ[m] : SSet.{u})) (initial.to K)
      rw [Category.id_comp] at hnat
      exact hnat.symm
    have : Mono (simplicialJoinBifunctor.map (𝟙 (Δ[m] : SSet.{u}) ×ₘ initial.to K)) :=
      simplicialJoin_map_mono _ _
    rw [h]; exact mono_comp _ _
  have : Mono i₂₁ := inferInstanceAs (Mono ((tensorLeft (Δ[1] : SSet.{u})).map _))
  have : Mono i₂₂ := mono_of_mono_fac (CartesianMonoidalCategory.lift_snd _ _)
  have : Mono i₂₃ :=
    have : Mono (leftCylinderEndpoint 0 (simplicialJoin (Δ[m] : SSet.{u}) K)) :=
      mono_of_mono_fac (CartesianMonoidalCategory.lift_snd _ _)
    mono_comp _ _
  let S₂₁ : B₂.Subcomplex := Subcomplex.range i₂₁
  let S₂₂ : B₂.Subcomplex := Subcomplex.range i₂₂
  let S₂₃ : B₂.Subcomplex := Subcomplex.range i₂₃
  let f₂₁ : (S₂₁ : SSet.{u}) ⟶ C := inv (Subcomplex.toRange i₂₁) ≫ U'_base
  let f₂₂ : (S₂₂ : SSet.{u}) ⟶ C := inv (Subcomplex.toRange i₂₂) ≫ vJ.val
  let f₂₃ : (S₂₃ : SSet.{u}) ⟶ C := SSet.const e
  have hf₂₁ : ∀ n (x : ((Δ[1] : SSet.{u}) ⊗ simplicialJoin (∂Δ[m] : SSet.{u}) K).obj n),
      f₂₁.app n ⟨i₂₁.app n x, ⟨x, rfl⟩⟩ = U'_base.app n x := fun n x ↦
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id_assoc (Subcomplex.toRange i₂₁) U'_base) n) x
  have hf₂₂ : ∀ n (x : (simplicialJoin (Δ[m] : SSet.{u}) K).obj n),
      f₂₂.app n ⟨i₂₂.app n x, ⟨x, rfl⟩⟩ = vJ.val.app n x := fun n x ↦
    ConcreteCategory.congr_hom (congr_app (IsIso.hom_inv_id_assoc (Subcomplex.toRange i₂₂) vJ.val) n) x
  let f₂ := glueThreeSubcomplexes f₂₁ f₂₂ f₂₃
    (by
      rintro n _ ⟨a, rfl⟩ ⟨b, hb⟩
      rw [hf₂₁]
      have hsub : (⟨i₂₁.app n a, ⟨b, hb⟩⟩ : (S₂₂ : SSet.{u}).obj n) = ⟨i₂₂.app n b, ⟨b, rfl⟩⟩ :=
        Subtype.ext hb.symm
      rw [hsub, hf₂₂]
      have hfst : a.1 = (i₂₂.app n b).1 := (congrArg Prod.fst hb).symm
      have hsnd : (simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K)).app n a.2 = b :=
        (congrArg Prod.snd hb).symm
      rw [← hsnd]
      have hpair : a = (leftCylinderEndpoint 1 (simplicialJoin (∂Δ[m] : SSet.{u}) K)).app n a.2 :=
        Prod.ext hfst rfl
      rw [hpair]
      have hcomm : (leftCylinderEndpoint 1 (simplicialJoin (∂Δ[m] : SSet.{u}) K) ≫ U'_base).app n a.2 =
          (simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K) ≫ vJ.val).app n a.2 := by
        rw [huv]
        dsimp only [U'_base]
        rw [← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc]
        exact congrArg (fun g : _ ⟶ C ↦ g.app n a.2) (congrArg (_ ≫ ·) hU'₂)
      exact hcomm)
    (by
      rintro n _ ⟨a, rfl⟩ ⟨c, hc⟩
      rw [hf₂₁]
      have hfst : a.1 = (i₂₃.app n c).1 := (congrArg Prod.fst hc).symm
      have hsnd : (simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K)).app n a.2 =
          (simplicialJoinInl (Δ[m] : SSet.{u}) K).app n c :=
        (congrArg Prod.snd hc).symm
      obtain ⟨c', hc'⟩ := mem_inl_of_map_eq_inl (boundary m).ι hsnd
      have hpair : a = (simplicialJoinInl (∂Δ[m] : SSet.{u}) K ≫
          leftCylinderEndpoint 0 _).app n c' := Prod.ext hfst hc'.symm
      have hcomm : (simplicialJoinInl (∂Δ[m] : SSet.{u}) K ≫ leftCylinderEndpoint 0 _ ≫ U'_base) =
          SSet.const e := by
        dsimp only [U'_base]
        rw [← Category.assoc (leftCylinderEndpoint 0 _),
          Chapter5.ArrowLimits.leftCylinderEndpoint_naturality, Category.assoc,
          ← Category.assoc (simplicialJoinInl _ _),
          simplicialJoinInl_naturality, Category.id_comp]
        exact hU'₃
      exact (congrArg (U'_base.app n) hpair).trans (ConcreteCategory.congr_hom (congr_app hcomm n) c'))
    (by
      rintro n _ ⟨b, rfl⟩ ⟨c, hc⟩
      exact (hCyl01 b ((simplicialJoinInl (Δ[m] : SSet.{u}) K).app n c)
        (congrArg Prod.fst hc)).elim)
  have h0₂ : ∀ x : B₂ _⦋0⦌, x ∈ (S₂₁ ⊔ S₂₂ ⊔ S₂₃).obj (op ⦋0⦌) := by
    rintro ⟨i, y⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · rcases simplicialJoin_vertex_mem_range (Δ[m] : SSet.{u}) K y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
      · refine Or.inl (Or.inl ⟨(stdSimplex.obj₀Equiv.symm 0,
          (simplicialJoinInr (∂Δ[m] : SSet.{u}) K).app (op ⦋0⦌) b), Prod.ext rfl ?_⟩)
        exact ConcreteCategory.congr_hom
          (congr_app (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
            (boundary m).ι (𝟙 K)) (op ⦋0⦌)) b
    · exact Or.inl (Or.inr ⟨y, rfl⟩)
  have hFirst₂ : ∀ (d : ℕ) (σ : B₂ _⦋d + 1⦌), σ ∉ (S₂₁ ⊔ S₂₂ ⊔ S₂₃).obj (op ⦋d + 1⦌) →
      f₂.app (op ⦋0⦌) ⟨B₂.map (⦋0⦌.const ⦋d + 1⦌ 0).op σ, h0₂ _⟩ = e := by
    rintro d ⟨σ₁, σ₂⟩ hnot
    have hσ₁ : (stdSimplex.objEquiv σ₁).toOrderHom 0 = 0 := by
      by_contra hne
      have h0 : (stdSimplex.objEquiv σ₁).toOrderHom 0 = 1 := by
        have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        exact (hcases _).resolve_left hne
      have h1 : ∀ k : Fin (d + 2), (stdSimplex.objEquiv σ₁).toOrderHom k = 1 := fun k ↦
        le_antisymm (Nat.le_of_lt_succ ((stdSimplex.objEquiv σ₁).toOrderHom k).isLt)
          (h0 ▸ (stdSimplex.objEquiv σ₁).toOrderHom.monotone (Fin.zero_le k))
      refine hnot (Or.inl (Or.inr ⟨σ₂, Prod.ext ?_ rfl⟩))
      apply stdSimplex.objEquiv.injective; ext k
      exact congrArg Fin.val (h1 k).symm
    have hσ₂ : σ₂ ∉ (Subcomplex.range (simplicialJoinInr (Δ[m] : SSet.{u}) K)).obj (op ⦋d + 1⦌) := by
      rintro ⟨r, rfl⟩
      refine hnot (Or.inl (Or.inl ⟨(σ₁, (simplicialJoinInr (∂Δ[m] : SSet.{u}) K).app (op ⦋d + 1⦌) r),
        Prod.ext rfl ?_⟩))
      exact ConcreteCategory.congr_hom
        (congr_app (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
          (boundary m).ι (𝟙 K)) (op ⦋d + 1⦌)) r
    obtain ⟨a, ha⟩ := join_zero_vertex_mem_inl_of_notMem_inr σ₂ hσ₂
    have hv : B₂.map (⦋0⦌.const ⦋d + 1⦌ 0).op (σ₁, σ₂) = i₂₃.app (op ⦋0⦌) a := by
      refine Prod.ext ?_ ha.symm
      apply stdSimplex.objEquiv.injective; ext k; fin_cases k
      exact congrArg Fin.val hσ₁
    have ha3 : B₂.map (⦋0⦌.const ⦋d + 1⦌ 0).op (σ₁, σ₂) ∈ S₂₃.obj (op ⦋0⦌) := ⟨a, hv.symm⟩
    rw [glueThreeSubcomplexes_apply_three (h₃ := ha3)]
    simp [f₂₃, SimplexCategory.const_eq_id]
  obtain ⟨V', hV'⟩ := exists_extension_of_isInitial_subcomplex he (S₂₁ ⊔ S₂₂ ⊔ S₂₃) f₂ h0₂ hFirst₂
  have hV'₁ : i₂₁ ≫ V' = U'_base := by
    ext d x
    have hx : i₂₁.app d x ∈ S₂₁.obj d := ⟨x, rfl⟩
    have h1 := ConcreteCategory.congr_hom (congr_app hV' d) ⟨i₂₁.app d x, Or.inl (Or.inl hx)⟩
    exact h1.trans ((glueThreeSubcomplexes_apply_one _ hx).trans (hf₂₁ d x))
  have hV'₂ : i₂₂ ≫ V' = vJ.val := by
    ext d x
    have hx : i₂₂.app d x ∈ S₂₂.obj d := ⟨x, rfl⟩
    have h1 := ConcreteCategory.congr_hom (congr_app hV' d) ⟨i₂₂.app d x, Or.inl (Or.inr hx)⟩
    exact h1.trans ((glueThreeSubcomplexes_apply_two _ hx).trans (hf₂₂ d x))
  -- Step 3: Curry `U'` and `V'` into `Fun(Δ¹, C)`, solve the lifting problem for `q`, and restrict to `1`.
  let uTil : (∂Δ[m] : SSet.{u}) ⟶ simplicialOvercategory q :=
    (simplicialOvercategoryHomEquiv q (∂Δ[m] : SSet.{u})).symm ⟨curry U', by
      rw [← curry_natural_left, hU'₁, curry_uncurry]⟩
  let vTil : (Δ[m] : SSet.{u}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p (Δ[m] : SSet.{u})).symm ⟨curry V', by
      have hK : ((Δ[1] : SSet.{u}) ◁ simplicialJoinInr (Δ[m] : SSet.{u}) K) ≫ V' = uncurry p := by
        have hnat : simplicialJoinInr (Δ[m] : SSet.{u}) K =
            simplicialJoinInr (∂Δ[m] : SSet.{u}) K ≫
              simplicialJoinBifunctor.map ((boundary m).ι ×ₘ 𝟙 K) :=
          (Category.id_comp _).symm.trans
            (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (boundary m).ι (𝟙 K)).symm
        have hnat2 : simplicialJoinInr (∂Δ[m] : SSet.{u}) K ≫
            simplicialJoinBifunctor.map (𝟙 (∂Δ[m] : SSet.{u}) ×ₘ simplicialJoinInr (Δ[0] : SSet.{u}) K) =
            simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ simplicialJoinInr (∂Δ[m] : SSet.{u}) J :=
          LeanFormalizations.Quasicategories.simplicialJoinInr_naturality
            (𝟙 (∂Δ[m] : SSet.{u})) (simplicialJoinInr (Δ[0] : SSet.{u}) K)
        rw [hnat, whiskerLeft_comp, Category.assoc, hV'₁]
        dsimp only [U'_base]
        rw [← Category.assoc, ← whiskerLeft_comp, hnat2, whiskerLeft_comp, Category.assoc,
          hU'₁, ← uncurry_natural_left]
      rw [← curry_natural_left, hK, curry_uncurry]⟩
  have hsqTil : CommSq uTil (boundary m).ι
      (simplicialOvercategoryRestrict (p := q) (r := p) (simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl)
      vTil := by
    refine ⟨(simplicialOvercategoryHomEquiv p (∂Δ[m] : SSet.{u})).injective (Subtype.ext ?_)⟩
    rw [simplicialOvercategoryHomEquiv_restrict (p := q) (r := p) (i := simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl uTil,
      simplicialOvercategoryHomEquiv_naturality]
    dsimp only [uTil, vTil]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← curry_natural_left, ← curry_natural_left]
    exact congrArg curry hV'₁.symm
  obtain ⟨⟨wTil, hwLeft, hwRight⟩⟩ := (hq m).sq_hasLift hsqTil
  let w : (Δ[m] : SSet.{u}) ⟶ simplicialOvercategory q₁ :=
    wTil ≫ simplicialOvercategoryPostcomp q (arrowEndpoint C 1)
  refine ⟨⟨w, ?_, ?_⟩⟩
  · apply (simplicialOvercategoryHomEquiv q₁ (∂Δ[m] : SSet.{u})).injective
    apply Subtype.ext
    dsimp only [w]
    rw [← Category.assoc, hwLeft, simplicialOvercategoryHomEquiv_postcomp]
    dsimp only [uTil]
    rw [Equiv.apply_symm_apply, curry_arrowEndpoint]
    exact hU'₂
  · apply (simplicialOvercategoryHomEquiv p₁ (Δ[m] : SSet.{u})).injective
    apply Subtype.ext
    dsimp only [w]
    rw [simplicialOvercategoryHomEquiv_restrict (p := q₁) (r := p₁)
        (i := simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl,
      simplicialOvercategoryHomEquiv_postcomp, ← Category.assoc,
      ← simplicialOvercategoryHomEquiv_restrict (p := q) (r := p)
        (i := simplicialJoinInr (Δ[0] : SSet.{u}) K) rfl,
      hwRight]
    dsimp only [vTil]
    rw [Equiv.apply_symm_apply, curry_arrowEndpoint]
    exact hV'₂

/-! ### Section 3: The trivial ∞-topos `Δ[0]` is initial in `rTop.{u}` -/

private def uliftHomotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    SSet.Homotopy ((SSet.uliftFunctor.{u + 1, u}).map f)
      ((SSet.uliftFunctor.{u + 1, u}).map g) := by
  let eProd : (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (A ⊗ (Δ[1] : SSet.{u})) :=
    { app := fun _ ↦ TypeCat.ofHom fun p ↦ ULift.up (p.1.down, ULift.up p.2.down)
      naturality := by intros; rfl }
  refine
    { h := eProd ≫ (SSet.uliftFunctor.{u + 1, u}).map H.h
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · ext d ⟨a⟩
    exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app H.h₀ d) a)
  · ext d ⟨a⟩
    exact congrArg ULift.up (ConcreteCategory.congr_hom (congr_app H.h₁ d) a)
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

private theorem hasSimplicialHomotopyInverse_uliftFunctor_map {A B : SSet.{u}} {f : A ⟶ B}
    (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse ((SSet.uliftFunctor.{u + 1, u}).map f) := by
  obtain ⟨t, ⟨h1⟩, ⟨h2⟩⟩ := hf
  refine ⟨(SSet.uliftFunctor.{u + 1, u}).map t, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, ← (SSet.uliftFunctor.{u + 1, u}).map_id]
    exact uliftHomotopy h1
  · rw [← (SSet.uliftFunctor.{u + 1, u}).map_comp, ← (SSet.uliftFunctor.{u + 1, u}).map_id]
    exact uliftHomotopy h2

private theorem hasSimplicialHomotopyInverse_comp_of_kan {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  have : IsIso (toKanHomotopyCategory.map f) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  have : IsIso (toKanHomotopyCategory.map g) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan (f ≫ g),
    toKanHomotopyCategory.map_comp]
  infer_instance

private theorem isFinal_map_of_isRightAdjoint {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g) {y : D _⦋0⦌}
    (hy : IsFinal D y) : IsFinal C (g.app (op ⦋0⦌) y) := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  rw [isFinal_iff_isInitial_op] at hy ⊢
  let c : simplicialJoin (⊥_ SSet.{u}) (Δ[0] : SSet.{u}) ⟶ D.op := SSet.const (opObjEquiv.symm y)
  have hc : IsColimitDiagram c := by
    refine (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u})) c).2 ?_
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
    exact hy
  have hfc : IsColimitDiagram (c ≫ SSet.opFunctor.map g) := adj.op.isColimitDiagram_comp c hc
  have hpt : SSet.yonedaEquiv (simplicialJoinInr (⊥_ SSet.{u}) Δ[0] ≫ (c ≫ SSet.opFunctor.map g)) =
      opObjEquiv.symm (g.app (op ⦋0⦌) y) := by
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  exact hpt ▸ (isColimitDiagram_iff_isInitial_of_isInitial (initialIsInitial (C := SSet.{u}))
    (c ≫ SSet.opFunctor.map g)).1 hfc

namespace ProperGeometricMorphisms

/-- The vertex of `rTop.{u}` representing the trivial ∞-topos `Δ[0]`. -/
@[expose] def trivialToposRTopVertex : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.{u + 1}.symm
      (toSmallQuasicategory ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{u}),
   by
     refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
     · have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
       rw [h, sset_map_id_apply, vertexCarrier, Equiv.apply_symm_apply]
       exact ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{u}
     · have h : α = SimplexCategory.σ (0 : Fin 1) ≫ 𝟙 ⦋0⦌ := by
         ext k; fin_cases k <;> exact (Nat.lt_one_iff.mp (α.toOrderHom _).isLt)
       rw [h, ← sset_map_comp_apply, sset_map_id_apply]
       exact isGeometricMorphismEdge_degenerate (by
         rw [vertexCarrier, Equiv.apply_symm_apply]
         exact ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{u})⟩

/-- The unique functor from any ∞-topos to `Δ[0]` is left exact. -/
private theorem isLeftExact_to_trivialTopos {Y : SSet.{u + 1}} (hY : IsInfinityTopos.{u, u + 1} Y) :
    IsLeftExact (stdSimplex.isTerminalObj₀.from Y) := by
  have := hY.quasicategory_ambient
  let e : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}) ≅ (Δ[0] : SSet.{u + 1}) :=
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := Pi.lift fun i ↦ i.elim
      hom_inv_id := Pi.hom_ext _ _ fun i ↦ i.elim
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : (∏ᶜ fun _ : PEmpty.{u + 2} ↦ spaces.{u}).Quasicategory :=
    quasicategory_pi_of_factors fun i ↦ i.elim
  have hEq : stdSimplex.isTerminalObj₀.from Y =
      (Pi.lift fun i : PEmpty.{u + 2} ↦ i.elim) ≫ e.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hEq]
  have hL : IsLeftExact (Pi.lift fun i : PEmpty.{u + 2} ↦ (i.elim : Y ⟶ spaces.{u})) :=
    (isLeftExact_pi_iff (fun i : PEmpty.{u + 2} ↦ i.elim) hY.admitsFiniteColimits_op _).2
      fun i ↦ i.elim
  have : IsIso e.hom := e.isIso_hom
  exact hL.comp (isLeftExact_of_isCategoricalEquivalence (.of_isIso e.hom))

/-- A functor `Δ[0] ⟶ Y` into an ∞-topos `Y` is the pushforward of a geometric morphism if and
only if its image vertex is final in `Y`. -/
private theorem isRightGeometricMorphism_from_trivialTopos_iff {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) (f : (Δ[0] : SSet.{u + 1}) ⟶ Y) :
    EtaleSliceFibration.IsRightGeometricMorphism.{u, u + 1} f ↔
      IsFinal Y (SSet.yonedaEquiv f) := by
  have := hY.quasicategory_ambient
  have hf : f = SSet.const (SSet.yonedaEquiv f) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  constructor
  · rintro ⟨φ, hφ⟩
    have hinv : φ.inverseImage = stdSimplex.isTerminalObj₀.from Y :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hadj : IsQuasicategoryLeftAdjoint (stdSimplex.isTerminalObj₀.from Y)
        (SSet.const (SSet.yonedaEquiv f)) := by
      rw [← hinv, ← hf, ← hφ]
      exact φ.adjunction
    have ht : IsFinal (Δ[0] : SSet.{u + 1}) (stdSimplex.obj₀Equiv.symm 0) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).2 (by
        rw [trivialKanFibrations_iff]
        intro n
        constructor
        intro u v _
        refine ⟨⟨(simplicialOvercategoryHomEquiv _ _).symm
          ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩,
          (simplicialOvercategoryHomEquiv _ _).injective (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)),
          stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩)
    have hmap := isFinal_map_of_isRightAdjoint hadj ht
    have hpt : (SSet.const (SSet.yonedaEquiv f) : (Δ[0] : SSet.{u + 1}) ⟶ Y).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) = SSet.yonedaEquiv f := by
      simp [SimplexCategory.const_eq_id]
    rwa [hpt] at hmap
  · intro hfin
    refine ⟨⟨ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{u}, hY, f,
      stdSimplex.isTerminalObj₀.from Y, ?_, isLeftExact_to_trivialTopos hY⟩, rfl⟩
    rw [hf]
    exact isQuasicategoryLeftAdjoint_const_of_isFinal hfin

/-- The evaluation `(ihom Δ[0]).obj Y ⟶ Y` at the unique vertex of `Δ[0]` is an isomorphism. -/
private def pointEvalIso (Y : SSet.{u + 1}) : (ihom (Δ[0] : SSet.{u + 1})).obj Y ≅ Y where
  hom := evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y
  inv := curry (snd (Δ[0] : SSet.{u + 1}) Y)
  hom_inv_id := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      ← Category.id_comp (evalAtVertex _ _), comp_evalAtVertex, ← Category.assoc]
    have h2 : snd (Δ[0] : SSet.{u + 1}) ((ihom (Δ[0] : SSet.{u + 1})).obj Y) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom (Δ[0] : SSet.{u + 1})).obj Y)) =
        𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [h2, Category.id_comp]
  inv_hom_id := by
    rw [comp_evalAtVertex, uncurry_curry, CartesianMonoidalCategory.lift_snd]

/-- For any ∞-topos `Y`, the maximal Kan complex `geometricMorphismCore Δ[0] Y` is weakly
contractible (isomorphic to the contractible Kan complex of final objects of `Y`). -/
private theorem trivialKanFibrations_geometricMorphismCore_trivialTopos {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y) :
    trivialKanFibrations (stdSimplex.isTerminalObj₀.from
      (geometricMorphismCore (Δ[0] : SSet.{u + 1}) Y)) := by
  have := hY.quasicategory_ambient
  let e := pointEvalIso Y
  have hmem_iff (v : ((ihom (Δ[0] : SSet.{u + 1})).obj Y) _⦋0⦌) :
      v ∈ (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y).obj (op ⦋0⦌) ↔
        e.hom.app (op ⦋0⦌) v ∈ (fullSubcategory Y (stronglyFinal Y)).obj (op ⦋0⦌) := by
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) Y).surjective v
    rw [mem_geometricMorphisms_iff ProSpaceShapeCounitFailure.isInfinityTopos_trivialTopos.{u} hY f,
      isRightGeometricMorphism_from_trivialTopos_iff hY f, mem_fullSubcategory_obj_zero,
      stronglyFinal_iff_isFinal]
    have hpt : e.hom.app (op ⦋0⦌) (functionSpaceVertexEquiv (Δ[0] : SSet.{u + 1}) Y f) =
        SSet.yonedaEquiv f := by
      dsimp only [e, pointEvalIso]
      rw [evalAtVertex_app_functionSpaceVertexEquiv]
      have h0 : (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u + 1}) _⦋0⦌) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) :=
        stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      rw [h0, ← SSet.yonedaEquiv_comp, Category.id_comp]
    rw [hpt]
    rfl
  have hG_to_F : Subcomplex.range ((ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y).ι ≫ e.hom) ≤
      fullSubcategory Y (stronglyFinal Y) :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦
      (mem_fullSubcategory_obj_zero (stronglyFinal Y) _).1
        (show e.hom.app (op ⦋0⦌) v.1 ∈ (fullSubcategory Y (stronglyFinal Y)).obj (op ⦋0⦌) from
          (hmem_iff v.1).1 v.2)
  have hF_to_G : Subcomplex.range ((fullSubcategory Y (stronglyFinal Y)).ι ≫ e.inv) ≤
      ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y :=
    range_le_fullSubcategory_of_vertices _ _ fun v ↦ by
      refine (mem_fullSubcategory_obj_zero _ _).1
        (show e.inv.app (op ⦋0⦌) v.1 ∈ (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y).obj (op ⦋0⦌) from
          (hmem_iff _).2 ?_)
      have h1 := ConcreteCategory.congr_hom (congr_app e.inv_hom_id (op ⦋0⦌)) v.1
      change e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) v.1) = v.1 at h1
      rw [h1]
      exact v.2
  have hG_iso_F : (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y : SSet.{u + 1}) ≅
      (fullSubcategory Y (stronglyFinal Y) : SSet.{u + 1}) :=
    { hom := Subcomplex.lift _ hG_to_F
      inv := Subcomplex.lift _ hF_to_G
      hom_inv_id := by
        apply (cancel_mono (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (fullSubcategory Y (stronglyFinal Y)).ι).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι,
          Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp] }
  obtain ⟨t, ht⟩ := hY.connectivityAmbient.exists_isFinal
  obtain ⟨hFKan, hFTriv⟩ := fullSubcategory_stronglyFinal_contractibleKan
    ⟨HomotopyCategory.mk t, (stronglyFinal_iff_isFinal _).2 ht⟩
  have hGKan : (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y : SSet.{u + 1}).KanComplex := by
    have : Fibration hG_iso_F.hom := (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _)
    exact isFibrant_of_fibration hG_iso_F.hom
  have hCoreIso : geometricMorphismCore (Δ[0] : SSet.{u + 1}) Y ≅
      (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y : SSet.{u + 1}) :=
    Subcomplex.eqToIso (eq_top_iff.2 fun d σ _ ↦ fun α ↦ by
      have : (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y : SSet.{u + 1}).Quasicategory :=
        inferInstance
      exact (isIso_homMk_iff_nonempty_invStruct _).1
        ((homotopyCategory_isGroupoid_of_kanComplex
          (X := (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) Y : SSet.{u + 1}))).all_isIso _)) ≪≫
    Subcomplex.topIso _
  let eTot := hCoreIso ≪≫ hG_iso_F
  let eTerm : (⊤_ SSet.{u + 1}) ≅ (Δ[0] : SSet.{u + 1}) :=
    terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
  have hfac : stdSimplex.isTerminalObj₀.from (geometricMorphismCore (Δ[0] : SSet.{u + 1}) Y) =
      eTot.hom ≫ terminal.from (fullSubcategory Y (stronglyFinal Y) : SSet.{u + 1}) ≫ eTerm.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfac]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ hFTriv (trivialKanFibrations.of_isIso _))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def rightMappingSpaceIsoShared {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) :
    rightMappingSpace x y ≅ LeanFormalizations.Quasicategories.rightMappingSpace x y where
  hom := pullback.lift
    (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (SSet.const y)).hom)
    (pullback.snd _ _)
    (by rw [Category.assoc, simplicialOvercategoryIsoShared_projection]; exact pullback.condition)
  inv := pullback.lift
    (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (SSet.const y)).inv)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, ← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
      exact pullback.condition)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

/-- **The trivial ∞-topos `Δ[0]` is an initial object of `rTop.{u}`.** -/
theorem isInitial_trivialToposRTopVertex :
    IsInitial (rTop.{u} : SSet.{u + 2}) trivialToposRTopVertex.{u} := by
  rw [isInitial_iff_rlp_monomorphisms_rightMappingSpace]
  intro w
  obtain ⟨c, hc, -⟩ := exists_equivalence_geometricMorphismCore_rightMappingSpace
    trivialToposRTopVertex.{u} w
  have hcarrier : vertexCarrier trivialToposRTopVertex.{u}.1 = (Δ[0] : SSet.{u + 1}) := by
    simp [trivialToposRTopVertex, vertexCarrier, toSmallQuasicategory]
  have htriv := trivialKanFibrations_geometricMorphismCore_trivialTopos.{u}
    (isInfinityTopos_of_mem_rTop w)
  have : ((ihom (Δ[0] : SSet.{u + 1})).obj (vertexCarrier w.1)).Quasicategory := quasicategory_ihom _ _
  have : (ClosedComplementSubtopos.geometricMorphisms (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1) :
      SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hK : (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1)).KanComplex :=
    equivalenceCore_kanComplex _
  have : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))).KanComplex := inferInstance
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[0] : SSet.{u + 1})).KanComplex := inferInstance
  have : (rightMappingSpace trivialToposRTopVertex.{u} w).KanComplex :=
    rightMappingSpace_kanComplex _ _
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have hConst0 : IsConstantSSet (Δ[0] : SSet.{u + 1}) := fun _ _ _ _ _ ↦
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have : Fibration (stdSimplex.isTerminalObj₀.from
      (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))) :=
    fibration_of_isConstantSSet hConst0 _
  have htrivU : trivialKanFibrations (stdSimplex.isTerminalObj₀.from
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1)))) := by
    have hu := SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2}
      (stdSimplex.isTerminalObj₀.from (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1)))
    have hweq : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from
        (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))) := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
      exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htriv
    have hweqU : HasSimplicialHomotopyInverse ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1)))) :=
      hasSimplicialHomotopyInverse_uliftFunctor_map hweq
    have hcomp : (SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))) ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom =
        stdSimplex.isTerminalObj₀.from _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hcomp]
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have : Fibration ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))) ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom) := inferInstance
    have hInv : HasSimplicialHomotopyInverse ((SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))) ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u + 1, u + 2} ⦋0⦌).hom) :=
      hasSimplicialHomotopyInverse_comp_of_kan hweqU (hasSimplicialHomotopyInverse_of_isIso _)
    exact rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map _
      ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hInv)
  have hIsoU : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj
        (geometricMorphismCore (Δ[0] : SSet.{u + 1}) (vertexCarrier w.1))))) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htrivU
    exact (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ htrivU)
  have hIsoW : IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from
      (rightMappingSpace trivialToposRTopVertex.{u} w))) := by
    have key : ∀ (X : SSet.{u + 1}) (hX : X = (Δ[0] : SSet.{u + 1}))
        (c' : (SSet.uliftFunctor.{u + 2, u + 1}).obj (geometricMorphismCore X (vertexCarrier w.1)) ⟶
          rightMappingSpace trivialToposRTopVertex.{u} w),
        HasSimplicialHomotopyInverse c' →
        IsIso (toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from
          (rightMappingSpace trivialToposRTopVertex.{u} w))) := by
      rintro _ rfl c' hc'
      have hIsoC : IsIso (toKanHomotopyCategory.map c') :=
        (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan c').2 hc'
      have hfac : c' ≫ stdSimplex.isTerminalObj₀.from (rightMappingSpace trivialToposRTopVertex.{u} w) =
          stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
      have hcomp : IsIso (toKanHomotopyCategory.map c' ≫
          toKanHomotopyCategory.map (stdSimplex.isTerminalObj₀.from
            (rightMappingSpace trivialToposRTopVertex.{u} w))) := by
        rw [← toKanHomotopyCategory.map_comp, hfac]
        exact hIsoU
      exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map c') _
    exact key _ hcarrier c hc
  have hConst0' : IsConstantSSet (Δ[0] : SSet.{u + 2}) := fun _ _ _ _ _ ↦
    stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have : Fibration (stdSimplex.isTerminalObj₀.from (rightMappingSpace trivialToposRTopVertex.{u} w)) :=
    fibration_of_isConstantSSet hConst0' _
  have hrlp := rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map _ hIsoW
  let eTerm : (Δ[0] : SSet.{u + 2}) ≅ (⊤_ SSet.{u + 2}) :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  let eFib := rightMappingSpaceIsoShared trivialToposRTopVertex.{u} w
  have hfac : terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
      trivialToposRTopVertex.{u} w) =
      eFib.inv ≫ stdSimplex.isTerminalObj₀.from (rightMappingSpace trivialToposRTopVertex.{u} w) ≫
        eTerm.hom :=
    terminal.hom_ext _ _
  rw [hfac, ← trivialKanFibrations_eq_rlp_monomorphisms]
  rw [← trivialKanFibrations_eq_rlp_monomorphisms] at hrlp
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    (trivialKanFibrations.comp_mem _ _ hrlp (trivialKanFibrations.of_isIso _))

/-! ### Section 4: Fully faithful inverse images are epimorphisms in `rTop.{u}` -/

/-- Generalization of `isMonomorphism_of_coherentNerveEdgeOfPoint`: if postcomposition with
`u : b ⟶ c` factors for every `a` as a simplicial homotopy equivalence followed by a monomorphic
Kan fibration, then `u` is a monomorphism in the coherent nerve of `C`. -/
private theorem isMonomorphism_of_coherentNerveEdgeOfPoint_factor
    {C : SmallSimplicialCategory.{u}} [(simplicialNerveFunctor.obj C).Quasicategory]
    (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex) {b c : C}
    (u : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c))
    (hfac : ∀ a : C, ∃ (W : SSet.{u}) (_ : W.KanComplex)
      (e : (a ⟶[SSet.{u}] b) ⟶ W) (j : W ⟶ (a ⟶[SSet.{u}] c)),
      e ≫ j = enrichedHomPostcompose a u ∧
      HasSimplicialHomotopyInverse e ∧ Mono j ∧ HomotopicalAlgebra.Fibration j)
    {x y : (simplicialNerveFunctor.obj C) _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = (coherentNerveEdgeOfPoint u).val) :
    IsMonomorphism e := by
  let E : Cat.{u, u} := Cat.of (LeanFormalizations.Quasicategories.SimplicialComponents.ComponentCategory.{u} C)
  let F : C ⟶ discreteSimplicialCategory E := componentsToDiscreteSimplicial (𝟭 _)
  have hF (x y : C) : HomotopicalAlgebra.Fibration (F.map x y) :=
    have := hC x y
    fibration_of_isConstantSSet (isConstantSSet_discreteSimplicialHom _ _) _
  obtain ⟨-, hN', hp⟩ := simplicialNerveMap_innerFibration_between_quasicategories F hC
    kanComplex_discreteSimplicialHom hF
  have hval {x y : C} (v : (x ⟶[SSet.{u}] y) _⦋0⦌) :
      (F.map x y).app (op ⦋0⦌) v = π₀.mk v := by
    change π₀.mk ((x ⟶[SSet.{u}] y).map (⦋0⦌.const ⦋0⦌ 0).op v) = π₀.mk v
    rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have hsq_cart_and_inj (a : C) :
      IsHomotopyCartesian (enrichedHomPostcompose a u) (F.map a b) (F.map a c)
        (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) ∧
      ∀ p q : (a ⟶[SSet.{u}] b) _⦋0⦌,
        π₀.mk ((enrichedHomPostcompose a u).app (op ⦋0⦌) p) =
          π₀.mk ((enrichedHomPostcompose a u).app (op ⦋0⦌) q) →
        π₀.mk p = π₀.mk q := by
    obtain ⟨W, hWK, k, j, hkj, hkInv, hjMono, hjFib⟩ := hfac a
    have := hC a b
    have := hC a c
    have := hWK
    have := hjMono
    have := hjFib
    have := hF a b
    have := hF a c
    have := kanComplex_discreteSimplicialHom (F.obj a) (F.obj b)
    have := kanComplex_discreteSimplicialHom (F.obj a) (F.obj c)
    have hpi_hom : ∀ {P Q : SSet.{u}} {f g : P ⟶ Q}, SSet.Homotopy f g →
        ∀ v : P _⦋0⦌, π₀.mk (f.app (op ⦋0⦌) v) = π₀.mk (g.app (op ⦋0⦌) v) := by
      intro P Q f g H v
      let eH : (Δ[1] : SSet.{u}) ⟶ Q :=
        lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h
      have he0 : Q.δ 1 (SSet.yonedaEquiv eH) = f.app (op ⦋0⦌) v := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        have hcomp : stdSimplex.δ (1 : Fin 2) ≫ eH = SSet.const (f.app (op ⦋0⦌) v) := by
          have hl : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
              SSet.const v ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀, SSet.comp_const]
            · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [← Category.assoc, hl, Category.assoc, H.h₀, SSet.const_comp]
        rw [hcomp, SSet.yonedaEquiv_const]
      have he1 : Q.δ 0 (SSet.yonedaEquiv eH) = g.app (op ⦋0⦌) v := by
        rw [← stdSimplex.yonedaEquiv_δ_comp]
        have hcomp : stdSimplex.δ (0 : Fin 2) ≫ eH = SSet.const (g.app (op ⦋0⦌) v) := by
          have hl : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 _) =
              SSet.const v ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁, SSet.comp_const]
            · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [← Category.assoc, hl, Category.assoc, H.h₁, SSet.const_comp]
        rw [hcomp, SSet.yonedaEquiv_const]
      exact SSet.π₀.sound (Edge.mk (SSet.yonedaEquiv eH) he0 he1)
    have hkBij : Function.Bijective (SSet.mapπ₀ k) := by
      obtain ⟨k', ⟨h1⟩, ⟨h2⟩⟩ := hkInv
      refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨vx, rfl⟩ := π₀.mk_surjective x
        obtain ⟨vy, rfl⟩ := π₀.mk_surjective y
        have hx := congrArg (SSet.mapπ₀ k') h
        have h1x : SSet.mapπ₀ k' (SSet.mapπ₀ k (π₀.mk vx)) = π₀.mk vx := hpi_hom h1 vx
        have h1y : SSet.mapπ₀ k' (SSet.mapπ₀ k (π₀.mk vy)) = π₀.mk vy := hpi_hom h1 vy
        exact h1x.symm.trans (hx.trans h1y)
      · obtain ⟨vy, rfl⟩ := π₀.mk_surjective y
        exact ⟨SSet.mapπ₀ k' (π₀.mk vy), hpi_hom h2 vy⟩
    let eπ : π₀ (a ⟶[SSet.{u}] b) ≃ π₀ W := Equiv.ofBijective (SSet.mapπ₀ k) hkBij
    have hsimplex_pi : ∀ {m : SimplexCategory} (w : W.obj (op m)) (i : Fin (m.len + 1)),
        π₀.mk (W.map (⦋0⦌.const m 0).op w) = π₀.mk (W.map (⦋0⦌.const m i).op w) := by
      intro m w i
      let α : ⦋1⦌ ⟶ m := SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then 0 else i, fun s t hst ↦ by
        fin_cases s <;> fin_cases t
        · exact le_rfl
        · exact Fin.zero_le i
        · exact absurd hst (by decide)
        · exact le_rfl⟩
      have h0 : SimplexCategory.δ (1 : Fin 2) ≫ α = ⦋0⦌.const m 0 := by ext k; fin_cases k; rfl
      have h1 : SimplexCategory.δ (0 : Fin 2) ≫ α = ⦋0⦌.const m i := by ext k; fin_cases k; rfl
      exact SSet.π₀.sound (Edge.mk (W.map α.op w)
        (by change W.map (SimplexCategory.δ (1 : Fin 2)).op (W.map α.op w) = _;
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, h0])
        (by change W.map (SimplexCategory.δ (0 : Fin 2)).op (W.map α.op w) = _;
            rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, h1]))
    let gW : W ⟶ (F.obj a ⟶[SSet.{u}] F.obj b) :=
      { app := fun n ↦ ↾fun w ↦
          eπ.symm (π₀.mk (W.map (⦋0⦌.const n.unop 0).op w))
        naturality := fun {m n} α ↦ by
          apply ConcreteCategory.hom_ext; intro w
          change eπ.symm (π₀.mk (W.map (⦋0⦌.const n.unop 0).op (W.map α w))) =
            (F.obj a ⟶[SSet.{u}] F.obj b).map α (eπ.symm (π₀.mk (W.map (⦋0⦌.const m.unop 0).op w)))
          rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
            ← Quiver.Hom.op_unop α, ← op_comp]
          have hconst : ⦋0⦌.const n.unop 0 ≫ α.unop = ⦋0⦌.const m.unop (α.unop.toOrderHom 0) := by
            ext k; fin_cases k; rfl
          rw [hconst]
          exact (congrArg eπ.symm (hsimplex_pi w (α.unop.toOrderHom 0)).symm).trans
            (discreteSimplicialHom_restrict (C := E) (x := F.obj a) (y := F.obj b) α.unop.op _).symm }
    have hkgW : k ≫ gW = F.map a b := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
      change eπ.symm (π₀.mk (W.map (⦋0⦌.const n.unop 0).op (k.app n s))) =
        π₀.mk ((a ⟶[SSet.{u}] b).map (⦋0⦌.const n.unop 0).op s)
      rw [← NatTrans.naturality_apply k (⦋0⦌.const n.unop 0).op s]
      change eπ.symm (eπ (π₀.mk ((a ⟶[SSet.{u}] b).map (⦋0⦌.const n.unop 0).op s))) = _
      exact eπ.symm_apply_apply _
    have hgw_sq : j ≫ F.map a c = gW ≫ enrichedHomPostcompose (F.obj a) (u ≫ F.map b c) := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro w
      obtain ⟨s, hs⟩ := eπ.surjective (π₀.mk (W.map (⦋0⦌.const n.unop 0).op w))
      obtain ⟨v, rfl⟩ := π₀.mk_surjective s
      have hwk : π₀.mk (k.app (op ⦋0⦌) v) = π₀.mk (W.map (⦋0⦌.const n.unop 0).op w) := hs
      have hjv : π₀.mk (j.app (op ⦋0⦌) (k.app (op ⦋0⦌) v)) =
          π₀.mk (j.app (op ⦋0⦌) (W.map (⦋0⦌.const n.unop 0).op w)) :=
        congrArg (SSet.mapπ₀ j) hwk
      have hcomm := ConcreteCategory.congr_hom
        (congr_app (enrichedHomPostcompose_commSq F a u).w (op ⦋0⦌)) v
      rw [← hkj] at hcomm
      have hLHS : (j ≫ F.map a c).app n w = π₀.mk (j.app (op ⦋0⦌) (W.map (⦋0⦌.const n.unop 0).op w)) := by
        change π₀.mk ((a ⟶[SSet.{u}] c).map (⦋0⦌.const n.unop 0).op (j.app n w)) = _
        rw [← NatTrans.naturality_apply j (⦋0⦌.const n.unop 0).op w]
      have hRHS : (gW ≫ enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app n w =
          (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app (op ⦋0⦌) (π₀.mk v) := by
        cases n with | op m =>
        change (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app (op m)
            (eπ.symm (π₀.mk (W.map (⦋0⦌.const m 0).op w))) = _
        rw [← hs, eπ.symm_apply_apply]
        have hnat := NatTrans.naturality_apply (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c))
          (⦋0⦌.const m 0).op (π₀.mk v)
        have hd1 : (F.obj a ⟶[SSet.{u}] F.obj b).map (⦋0⦌.const m 0).op (π₀.mk v) = π₀.mk v :=
          discreteSimplicialHom_restrict (C := E) (x := F.obj a) (y := F.obj b) _ _
        have hd2 : (F.obj a ⟶[SSet.{u}] F.obj c).map (⦋0⦌.const m 0).op
            ((enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app (op m) (π₀.mk v)) =
            (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app (op m) (π₀.mk v) :=
          discreteSimplicialHom_restrict (C := E) (x := F.obj a) (y := F.obj c) _ _
        exact hd2.symm.trans (hnat.symm.trans
          (congrArg ((enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app (op ⦋0⦌)) hd1))
      rw [hLHS, ← hjv, hRHS]
      change (F.map a c).app (op ⦋0⦌) (j.app (op ⦋0⦌) (k.app (op ⦋0⦌) v)) =
        (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)).app (op ⦋0⦌) ((F.map a b).app (op ⦋0⦌) v) at hcomm
      rw [hval, hval] at hcomm
      exact hcomm
    have hpb : IsPullback j gW (F.map a c) (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c)) := by
      refine isPullback_of_components j (isConstantSSet_discreteSimplicialHom _ _) hgw_sq ?_ ?_
      · intro s
        obtain ⟨v, hv⟩ := π₀.mk_surjective s
        refine ⟨k.app (op ⦋0⦌) v, ?_⟩
        have h1 := ConcreteCategory.congr_hom (congr_app hkgW (op ⦋0⦌)) v
        exact h1.trans ((hval v).trans hv)
      · intro v w h
        exact (hval v).symm.trans (h.trans (hval w))
    refine ⟨?_, ?_⟩
    · rw [isHomotopyCartesian_iff_of_fibration (enrichedHomPostcompose_commSq F a u)]
      have hLift : pullback.lift (enrichedHomPostcompose a u) (F.map a b)
          (enrichedHomPostcompose_commSq F a u).w = k ≫ hpb.isoPullback.hom := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst, hkj]
        · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd, hkgW]
      rw [hLift]
      have : (pullback (F.map a c) (enrichedHomPostcompose (F.obj a) (u ≫ F.map b c))).KanComplex := by
        have : Fibration hpb.isoPullback.inv :=
          (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _)
        exact isFibrant_of_fibration hpb.isoPullback.inv
      exact hasSimplicialHomotopyInverse_comp_of_kan hkInv
        (hasSimplicialHomotopyInverse_of_isIso _)
    · intro p q h
      have h' : (F.map a c).app (op ⦋0⦌) (j.app (op ⦋0⦌) (k.app (op ⦋0⦌) p)) =
          (F.map a c).app (op ⦋0⦌) (j.app (op ⦋0⦌) (k.app (op ⦋0⦌) q)) := by
        have hp : j.app (op ⦋0⦌) (k.app (op ⦋0⦌) p) = (enrichedHomPostcompose a u).app (op ⦋0⦌) p :=
          ConcreteCategory.congr_hom (congr_app hkj (op ⦋0⦌)) p
        have hq : j.app (op ⦋0⦌) (k.app (op ⦋0⦌) q) = (enrichedHomPostcompose a u).app (op ⦋0⦌) q :=
          ConcreteCategory.congr_hom (congr_app hkj (op ⦋0⦌)) q
        rw [hp, hq]
        exact (hval _).trans (h.trans (hval _).symm)
      have hq := ConcreteCategory.congr_hom (congr_app hpb.w (op ⦋0⦌)) (k.app (op ⦋0⦌) q)
      obtain ⟨r, hr, hr'⟩ := ((Types.isPullback_iff _ _ _ _).1 (hpb.app (op ⦋0⦌))).2.2 _ _
        (h'.trans hq)
      obtain rfl := (mono_iff_injective (j.app (op ⦋0⦌))).1 inferInstance hr
      have hp' := ConcreteCategory.congr_hom (congr_app hkgW (op ⦋0⦌)) p
      have hq' := ConcreteCategory.congr_hom (congr_app hkgW (op ⦋0⦌)) q
      exact (hval p).symm.trans (hp'.symm.trans (hr'.trans (hq'.trans (hval q))))
  have hcart : IsPCartesianEdge (simplicialNerveFunctor.map F) (SSet.yonedaEquiv.symm e.edge) := by
    rw [he]
    exact (isPCartesianEdge_coherentNerveEdgeOfPoint_iff F hC kanComplex_discreteSimplicialHom
      hF u).2 fun a ↦ (hsq_cart_and_inj a).1
  refine hcart.isMonomorphism ?_
  let u₀ : (b ⟶[SSet.{u}] c) _⦋0⦌ := SSet.unitHomEquiv _ u
  let g : LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} b ⟶
      LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} c :=
    LeanFormalizations.Quasicategories.SimplicialComponents.homMk u₀
  have hpost {a : C} (r : (a ⟶[SSet.{u}] b) _⦋0⦌) : (enrichedHomPostcompose a u).app (op ⦋0⦌) r =
      (eComp SSet.{u} a b c).app (op ⦋0⦌) (r, u₀) := by
    rw [enrichedHomPostcompose_formula]; rfl
  have hg : Mono g := by
    refine ⟨fun {a} p q hpq ↦ ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a' : C, a = LeanFormalizations.Quasicategories.SimplicialComponents.of.{u} a' :=
      ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := LeanFormalizations.Quasicategories.SimplicialComponents.homMk_surjective (C := C) a b p
    obtain ⟨q, rfl⟩ := LeanFormalizations.Quasicategories.SimplicialComponents.homMk_surjective (C := C) a b q
    replace hpq := (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_comp p u₀).symm.trans
      (hpq.trans (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_comp q u₀))
    exact (hsq_cart_and_inj a).2 p q ((congrArg π₀.mk (hpost p)).trans
      (hpq.trans (congrArg π₀.mk (hpost q)).symm))
  let q : simplicialNerveFunctor.obj (discreteSimplicialCategory E) ⟶ nerve E :=
    (discreteSimplicialNerveIso E).inv
  have : InnerFibration q := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  refine IsPCartesianEdge.isMonomorphism (p := q) (isCartesianEdge_of_isIso q _) ?_
  refine isMonomorphism_of_edge_eq g _ ?_
  have h₁ : (e.map (simplicialNerveFunctor.map F)).edge =
      discreteNerveChain (ComposableArrows.mk₁ g) := by
    rw [← coherentNerveEdge_discrete g ((coherentNerveEdgeOfPoint u).map F) (by
      refine (coherentNerveEdgeEquiv_naturality F _).trans ?_
      rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
      exact hval u₀)]
    change _ = SSet.yonedaEquiv ((coherentNerveEdgeOfPoint u).val ≫ simplicialNerveFunctor.map F)
    rw [← he, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  change q.app (op ⦋1⦌) (e.map (simplicialNerveFunctor.map F)).edge = _
  rw [h₁]
  have h₂ := ConcreteCategory.congr_hom
    (congr_app (discreteSimplicialNerveIso E).hom_inv_id (op ⦋1⦌)) (ComposableArrows.mk₁ g)
  rw [discreteSimplicialNerveIso_hom] at h₂
  exact h₂

private theorem simplicialULiftExpComparison_pre {X Y : SSet.{u}} (f : X ⟶ Y) (Z : SSet.{u}) :
    simplicialULiftExpComparison.{u, u + 1} Y Z ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app ((SSet.uliftFunctor.{u + 1, u}).obj Z) =
      (SSet.uliftFunctor.{u + 1, u}).map ((pre f).app Z) ≫
        simplicialULiftExpComparison.{u, u + 1} X Z := by
  dsimp only [simplicialULiftExpComparison]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre, MonoidalCategory.whisker_exchange_assoc,
    ← uncurry_eq, uncurry_curry, uncurry_natural_left, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  congr 2

private theorem enrichedHomPostcompose_op_homInclusion
    {X Y : SmallQuasicategory.{u}} (f : X.1 ⟶ Y.1) (Z : SmallQuasicategory.{u}) :
    enrichedHomPostcompose (C := NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u})
        (op Z) (catInfinity.homPointEquiv X Y f) ≫ catInfinity.homInclusion X Z =
      catInfinity.homInclusion Y Z ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map f)).app (catInfinity.lift Z) := by
  let L := catInfinity.lift
  let u := catInfinity.homPointEquiv X Y f
  let hY := catInfinity.homInclusion Y Z
  let HYZ : SSet.{u + 1} := Y ⟶[SSet.{u + 1}] Z
  have h1 : enrichedHomPostcompose (C := NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u})
        (op Z) u ≫ catInfinity.homInclusion X Z =
      (ρ_ HYZ).inv ≫ (HYZ ◁ u) ≫ (β_ HYZ (X ⟶[SSet.{u + 1}] Y)).hom ≫
        eComp SSet.{u + 1} X Y Z ≫ catInfinity.homInclusion X Z := by
    refine (congrArg (· ≫ catInfinity.homInclusion X Z)
      (enrichedHomPostcompose_formula
        (C := NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u}) (op Z) u)).trans ?_
    rfl
  rw [h1, catInfinity.eComp_homInclusion]
  have h2 : (HYZ ◁ u) ≫ (β_ HYZ (X ⟶[SSet.{u + 1}] Y)).hom ≫
        (catInfinity.homInclusion X Y ⊗ₘ hY) =
      (hY ⊗ₘ curry' ((SSet.uliftFunctor.{u + 1, u}).map f)) ≫
        (β_ ((ihom (L Y)).obj (L Z)) ((ihom (L X)).obj (L Y))).hom := by
    rw [← id_tensorHom, BraidedCategory.braiding_naturality_assoc,
      tensorHom_comp_tensorHom, Category.id_comp, catInfinity.homPointEquiv_homInclusion,
      ← BraidedCategory.braiding_naturality]
  rw [reassoc_of% h2]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left,
    uncurry_pre]
  dsimp only [MonoidalClosed.comp, curry']
  simp only [uncurry_curry]
  ext n ⟨x, g⟩
  rfl

/-- Yoneda-equivalent simplex of `edgeOp e` is `SSet.opObjEquiv.symm (SSet.yonedaEquiv e)`. -/
private theorem yonedaEquiv_edgeOp {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (edgeOp e) = SSet.opObjEquiv.symm (SSet.yonedaEquiv e) := by
  rw [edgeOp, SSet.yonedaEquiv_comp]
  have h0 : SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := by
    apply SSet.opObjEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply stdSimplex.objEquiv.injective
    ext k; fin_cases k <;> rfl
  rw [h0]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def myNerveOpComparison (B : SmallSimplicialCategory.{u}) :
    (simplicialNerveFunctor.obj B).op ⟶
      simplicialNerveFunctor.obj (NativeCoherentOpposite.enrichedOp.obj B) where
  app d := ↾fun f ↦
    (NativeCoherentOpposite.stdOppositeIso d.unop).hom ≫
      NativeCoherentOpposite.enrichedOp.map (SSet.opObjEquiv f)
  naturality := by
    intro d e t
    apply ConcreteCategory.hom_ext
    intro f
    change NativeCoherentOpposite.revForward e.unop ≫
        NativeCoherentOpposite.enrichedOp.map
          (cosimplicialThickening.map (SimplexCategory.rev.map t.unop) ≫ SSet.opObjEquiv f) =
      cosimplicialThickening.map t.unop ≫ NativeCoherentOpposite.revForward d.unop ≫
        NativeCoherentOpposite.enrichedOp.map (SSet.opObjEquiv f)
    rw [NativeCoherentOpposite.enrichedOp.map_comp, ← Category.assoc,
      ← NativeCoherentOpposite.stdOpposite_natural, Category.assoc,
      SimplexCategory.rev_map_rev_map]
    rfl

set_option backward.isDefEq.respectTransparency false in
private instance isIso_myNerveOpComparison (B : SmallSimplicialCategory.{u}) :
    IsIso (myNerveOpComparison B) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  exact ((Iso.homCongr (NativeCoherentOpposite.stdOppositeIso d.unop).symm (Iso.refl _)).bijective).comp
    ((NativeCoherentOpposite.opEquiv.fullyFaithfulFunctor.homEquiv.bijective).comp
      SSet.opObjEquiv.bijective)

set_option backward.isDefEq.respectTransparency false in
private theorem myNerveOpComparison_point {B : SmallSimplicialCategory.{u}} {b c : B}
    (v : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    edgeOp (coherentNerveEdgeOfPoint v).val ≫ myNerveOpComparison B =
      (coherentNerveEdgeOfPoint
        (C := NativeCoherentOpposite.enrichedOp.obj B)
        (b := Opposite.op c) (c := Opposite.op b) v).val := by
  let e := coherentNerveEdgeOfPoint v
  let k := SSet.yonedaEquiv e.val
  let q := edgeOp e.val ≫ myNerveOpComparison B
  have hk : SSet.yonedaEquiv q =
      NativeCoherentOpposite.revForward ⦋1⦌ ≫ NativeCoherentOpposite.enrichedOp.map k := by
    rw [show q = edgeOp e.val ≫ myNerveOpComparison B from rfl, SSet.yonedaEquiv_comp,
      yonedaEquiv_edgeOp]
    change NativeCoherentOpposite.revForward ⦋1⦌ ≫ NativeCoherentOpposite.enrichedOp.map
      (SSet.opObjEquiv (X := simplicialNerveFunctor.obj B) (SSet.opObjEquiv.symm k)) = _
    rw [Equiv.apply_symm_apply]
  have h₀ : k.obj coherentIntervalSource = b :=
    (coherentNerveEdge_source e.val).symm.trans e.property.1
  have h₁ : k.obj coherentIntervalTarget = c :=
    (coherentNerveEdge_target e.val).symm.trans e.property.2
  let e' : CoherentNerveEdge (C := NativeCoherentOpposite.enrichedOp.obj B)
      (Opposite.op c) (Opposite.op b) :=
    ⟨q, by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, hk]
      exact ⟨congrArg Opposite.op h₁, congrArg Opposite.op h₀⟩⟩
  change e'.val = _
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeEquiv_apply e', coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  have hh : LeanFormalizations.Quasicategories.RightMappingComparison.homMap (SSet.yonedaEquiv q)
      ((coherentNerveEdge_source q).symm.trans e'.property.1)
      ((coherentNerveEdge_target q).symm.trans e'.property.2) =
      (NativeCoherentOpposite.revForward ⦋1⦌).map coherentIntervalSource coherentIntervalTarget ≫
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap k h₀ h₁ := by
    have key : ∀ (F : cosimplicialThickening.obj ⦋1⦌ ⟶ NativeCoherentOpposite.enrichedOp.obj B)
        (hF : F = NativeCoherentOpposite.revForward ⦋1⦌ ≫ NativeCoherentOpposite.enrichedOp.map k)
        (h0' : F.obj coherentIntervalSource = Opposite.op c)
        (h1' : F.obj coherentIntervalTarget = Opposite.op b),
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap F h0' h1' =
          (NativeCoherentOpposite.revForward ⦋1⦌).map coherentIntervalSource coherentIntervalTarget ≫
            LeanFormalizations.Quasicategories.RightMappingComparison.homMap k h₀ h₁ := by
      rintro _ rfl _ _; rfl
    exact key _ hk _ _
  rw [hh, ← Category.assoc]
  have hpath : coherentIntervalPathIso.hom ≫
      (NativeCoherentOpposite.revForward.{u} ⦋1⦌).map coherentIntervalSource coherentIntervalTarget =
        coherentIntervalPathIso.hom :=
    LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.interval_hom_ext _ _
  rw [hpath]
  change SSet.unitHomEquiv (b ⟶[SSet.{u}] c)
      (coherentIntervalPathIso.hom ≫
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap (SSet.yonedaEquiv e.val) h₀ h₁) = _
  rw [← coherentNerveEdgeEquiv_apply e]
  change coherentNerveEdgeEquiv b c (coherentNerveEdgeOfPoint v) = _
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- If `f : X ⟶ Y` is a functor between quasicategories in `SSet.{u + 1}` such that
`((pre f).app Z)` is fully faithful for every quasicategory `Z`, then `edgeOp` of the
corresponding edge in `largeCatInfinity.{u}` is a monomorphism in `(largeCatInfinity.{u}).op`. -/
private theorem isMonomorphism_edgeOp_largeCatInfinity_of_isFullyFaithful_pre
    [(largeCatInfinity.{u}).op.Quasicategory]
    {X Y : SmallQuasicategory.{u + 1}} (f : X.1 ⟶ Y.1)
    (hpre : ∀ Z : SmallQuasicategory.{u + 1},
      have := X.2; have := Y.2; have := Z.2
      SimplicialMap.IsFullyFaithful ((pre f).app Z.1))
    {x y : (largeCatInfinity.{u}).op _⦋0⦌} (e : Edge x y)
    (he : SSet.yonedaEquiv.symm e.edge = edgeOp ((catInfinity.edgeEquiv.{u + 1} X Y).symm f).val) :
    IsMonomorphism e := by
  let cmp := myNerveOpComparison catInfinitySimplicial.{u + 1}
  have : IsIso cmp := inferInstance
  let Nop := simplicialNerveFunctor.obj
    (NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u + 1})
  have : InnerFibration (inv cmp) := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  have : Nop.Quasicategory := quasicategory_of_innerFibration (inv cmp)
  have hKan : ∀ a b : NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u + 1},
      (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ catInfinity.kanComplex_hom b.unop a.unop
  let u : 𝟙_ SSet.{u + 2} ⟶
      ((show catInfinitySimplicial.{u + 1} from X) ⟶[SSet.{u + 2}]
        (show catInfinitySimplicial.{u + 1} from Y)) :=
    catInfinity.homPointEquiv X Y f
  have hfac : ∀ a : NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u + 1},
      ∃ (W : SSet.{u + 2}) (_ : W.KanComplex)
        (k : (a ⟶[SSet.{u + 2}] op Y) ⟶ W) (j : W ⟶ (a ⟶[SSet.{u + 2}] op X)),
      k ≫ j = enrichedHomPostcompose a u ∧
      HasSimplicialHomotopyInverse k ∧ Mono j ∧ HomotopicalAlgebra.Fibration j := by
    intro a
    let Z : SmallQuasicategory.{u + 1} := a.unop
    have := X.2
    have := Y.2
    have := Z.2
    have hF : SimplicialMap.IsFullyFaithful ((pre f).app Z.1) := hpre Z
    let F := (pre f).app Z.1
    have : ((ihom Y.1).obj Z.1).Quasicategory := functorSimplicialSet_quasicategory _ _
    have : ((ihom X.1).obj Z.1).Quasicategory := functorSimplicialSet_quasicategory _ _
    have : (essentialImageSubcategory F : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    have hiso : enrichedHomPostcompose
        (C := NativeCoherentOpposite.enrichedOp.obj catInfinitySimplicial.{u + 1}) a u =
        (catInfinity.homIsoULiftEquivalenceCore Y Z).hom ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap F) ≫
            (catInfinity.homIsoULiftEquivalenceCore X Z).inv := by
      refine eq_comp_of_cores (catInfinity.homIsoULiftEquivalenceCore Y Z)
        (catInfinity.homIsoULiftEquivalenceCore X Z)
        (catInfinity.homIsoULiftEquivalenceCore_hom_comp Y Z)
        (catInfinity.homIsoULiftEquivalenceCore_hom_comp X Z)
        (enrichedHomPostcompose_op_homInclusion f Z) ?_
      rw [Category.assoc, simplicialULiftExpComparison_pre,
        ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc,
        equivalenceCoreMap_ι]
    let eCore := (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (toEssentialImage F))
    let jCore := (SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCoreMap (essentialImageSubcategory F).ι)
    have hej : (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap F) = eCore ≫ jCore := by
      dsimp only [eCore, jCore]
      rw [← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp]
      congr 1
    have : (equivalenceCore (essentialImageSubcategory F : SSet.{u + 1}) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    have : (equivalenceCore ((ihom Y.1).obj Z.1) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    have : (equivalenceCore ((ihom X.1).obj Z.1) : SSet.{u + 1}).KanComplex :=
      equivalenceCore_kanComplex _
    have hInvE : HasSimplicialHomotopyInverse (equivalenceCoreMap (toEssentialImage F)) :=
      LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        (categoricalEquivalences_toEssentialImage hF)
    have hInvE' : HasSimplicialHomotopyInverse eCore :=
      hasSimplicialHomotopyInverse_uliftFunctor_map hInvE
    have hMonoJ : Mono jCore := by
      have : Mono (equivalenceCoreMap (essentialImageSubcategory F).ι) := by
        have : Mono (equivalenceCoreMap (essentialImageSubcategory F).ι ≫
            (equivalenceCore ((ihom X.1).obj Z.1)).ι) := by
          rw [equivalenceCoreMap_ι]
          exact mono_comp _ _
        exact mono_of_mono _ (equivalenceCore ((ihom X.1).obj Z.1)).ι
      rw [NatTrans.mono_iff_mono_app] at this ⊢
      intro n
      exact (mono_iff_injective _).2 fun s t h ↦
        ULift.down_injective ((mono_iff_injective _).1 (this n) (congrArg ULift.down h))
    have hFibJ : HomotopicalAlgebra.Fibration jCore := by
      have := LeanFormalizations.Quasicategories.fibration_equivalenceCoreMap_of_quasicategoryIsofibrations
        (essentialImageSubcategory F).ι
        (quasicategoryIsofibrations_fullSubcategory_ι (essentialImageProperty F))
      exact SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2} _
    have hIsoY : IsIso (catInfinity.homIsoULiftEquivalenceCore Y Z).hom := Iso.isIso_hom _
    have hIsoX : IsIso (catInfinity.homIsoULiftEquivalenceCore X Z).inv := Iso.isIso_inv _
    have hMonoX : Mono (catInfinity.homIsoULiftEquivalenceCore X Z).inv := inferInstance
    have hFibTot : HomotopicalAlgebra.Fibration
        (jCore ≫ (catInfinity.homIsoULiftEquivalenceCore X Z).inv) :=
      (HomotopicalAlgebra.fibration_iff _).2
        (MorphismProperty.comp_mem _ _ _
          ((HomotopicalAlgebra.fibration_iff _).1 hFibJ)
          (MorphismProperty.of_isIso _ _))
    refine ⟨(SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (essentialImageSubcategory F : SSet.{u + 1}) : SSet.{u + 1}),
      inferInstance,
      (catInfinity.homIsoULiftEquivalenceCore Y Z).hom ≫ eCore,
      jCore ≫ (catInfinity.homIsoULiftEquivalenceCore X Z).inv, ?_, ?_,
      mono_comp _ _, hFibTot⟩
    · rw [Category.assoc, ← Category.assoc eCore, ← hej, ← hiso]
    · have := hKan a (op Y)
      exact hasSimplicialHomotopyInverse_comp_of_kan
        (hasSimplicialHomotopyInverse_of_isIso (catInfinity.homIsoULiftEquivalenceCore Y Z).hom) hInvE'
  have hMonoMap : IsMonomorphism (e.map cmp) := by
    refine isMonomorphism_of_coherentNerveEdgeOfPoint_factor hKan u hfac (e.map cmp) ?_
    rw [show SSet.yonedaEquiv.symm (e.map cmp).edge = SSet.yonedaEquiv.symm e.edge ≫ cmp by
      rw [SSet.yonedaEquiv_symm_comp]; rfl, he]
    have hpt : ((catInfinity.edgeEquiv.{u + 1} X Y).symm f).val = (coherentNerveEdgeOfPoint u).val := by
      apply congrArg Subtype.val
      apply (coherentNerveEdgeEquiv (show catInfinitySimplicial.{u + 1} from X) Y).injective
      rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
      unfold catInfinity.edgeEquiv
      rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
      dsimp only [catInfinity.homVertexEquiv, u]
      rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_symm]
    rw [hpt]
    exact myNerveOpComparison_point (B := catInfinitySimplicial.{u + 1}) u
  have : InnerFibration cmp := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact IsPCartesianEdge.isMonomorphism (p := cmp) (isCartesianEdge_of_isIso cmp _) hMonoMap

/-- The set of edges of `rTop.{u}` whose associated geometric morphism is algebraic. -/
@[expose] def rTopAlgebraicEdges :
    Set ((Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) :=
  { e | ∃ φ : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv e)).1)
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv e)).1),
      φ.pushforward = edgePushforward (Edge.mk' (SSet.yonedaEquiv e)) ∧ φ.IsAlgebraic }

/-- The set of edges of `rTop.{u}` whose associated geometric morphism has fully faithful inverse
image. -/
@[expose] def rTopFullyFaithfulInverseImageEdges :
    Set ((Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) :=
  { e | ∃ φ : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv e)).1)
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv e)).1),
      φ.pushforward = edgePushforward (Edge.mk' (SSet.yonedaEquiv e)) ∧
      SimplicialMap.IsFullyFaithful φ.inverseImage }

/-- An edge `e` of `rTop.{u}` represented by a geometric morphism `φ` lies in
`rTopAlgebraicEdges.{u}` if and only if `φ` is algebraic. -/
theorem mem_rTopAlgebraicEdges_iff {e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (φ : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv e)).1)
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv e)).1))
    (hφ : φ.pushforward = edgePushforward (Edge.mk' (SSet.yonedaEquiv e))) :
    e ∈ rTopAlgebraicEdges.{u} ↔ φ.IsAlgebraic := by
  refine ⟨?_, fun h ↦ ⟨φ, hφ, h⟩⟩
  rintro ⟨ψ, hψ, hA⟩
  have hhom : AreHomotopic ψ.inverseImage φ.inverseImage :=
    ψ.adjunction.areHomotopic_of_commonRightAdjoint ((hψ.trans hφ.symm) ▸ φ.adjunction)
  rw [GeometricMorphism.IsAlgebraic, GeometricMorphism.image,
    ← GeometricMorphism.imageObjects_eq_of_areHomotopic hhom]
  exact hA

/-- An edge `e` of `rTop.{u}` represented by a geometric morphism `φ` lies in
`rTopFullyFaithfulInverseImageEdges.{u}` if and only if `φ.inverseImage` is fully faithful. -/
theorem mem_rTopFullyFaithfulInverseImageEdges_iff
    {e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (φ : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv e)).1)
      (vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv e)).1))
    (hφ : φ.pushforward = edgePushforward (Edge.mk' (SSet.yonedaEquiv e))) :
    e ∈ rTopFullyFaithfulInverseImageEdges.{u} ↔ SimplicialMap.IsFullyFaithful φ.inverseImage := by
  refine ⟨?_, fun h ↦ ⟨φ, hφ, h⟩⟩
  rintro ⟨ψ, hψ, hFF⟩
  have hhom : AreHomotopic ψ.inverseImage φ.inverseImage :=
    ψ.adjunction.areHomotopic_of_commonRightAdjoint ((hψ.trans hφ.symm) ▸ φ.adjunction)
  have := φ.sourceTopos.quasicategory_ambient
  have := φ.targetTopos.quasicategory_ambient
  exact hFF.of_areHomotopic hhom

/-- `geometricMorphismEdge p` lies in `rTopAlgebraicEdges.{u}` iff `p` is algebraic. -/
theorem geometricMorphismEdge_mem_rTopAlgebraicEdges_iff {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    geometricMorphismEdge p ∈ rTopAlgebraicEdges.{u} ↔ p.IsAlgebraic := by
  obtain ⟨h₁, h₀, heq⟩ := edgeFunctor_geometricMorphismEdge p
  obtain ⟨φ, hφ⟩ := exists_geometricMorphism_edgePushforward
    (Edge.mk' (SSet.yonedaEquiv (geometricMorphismEdge p)))
  rw [mem_rTopAlgebraicEdges_iff φ hφ]
  have he : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have h1 : vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p))).1 = X := by
    change vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p)).1) = X
    rw [he]; exact congrArg Subtype.val h₁
  have h0 : vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p))).1 = Y := by
    change vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p)).1) = Y
    rw [he]; exact congrArg Subtype.val h₀
  have hpush : φ.pushforward = eqToHom h1 ≫ p.pushforward ≫ eqToHom h0.symm := by
    rw [hφ, edgePushforward_mk']
    have key : ∀ (s : (largeCatInfinity.{u}) _⦋1⦌)
        (hs : s = SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι))
        (e₁ : vertexCarrier ((largeCatInfinity.{u}).δ 1 s) = X)
        (e₀ : vertexCarrier ((largeCatInfinity.{u}).δ 0 s) = Y),
        edgeFunctor s = eqToHom e₁ ≫ p.pushforward ≫ eqToHom e₀.symm := by
      rintro _ rfl e₁ e₀
      exact heq
    exact key _ he h1 h0
  have key : ∀ {X' Y' : SSet.{u + 1}} (eX : X' = X) (eY : Y' = Y)
      (q : GeometricMorphism.{u, u + 1} X' Y'),
      q.pushforward = eqToHom eX ≫ p.pushforward ≫ eqToHom eY.symm →
      (q.IsAlgebraic ↔ p.IsAlgebraic) := by
    rintro _ _ rfl rfl q hq
    have := p.sourceTopos.quasicategory_ambient
    have := p.targetTopos.quasicategory_ambient
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hq
    have hhom : AreHomotopic q.inverseImage p.inverseImage :=
      q.adjunction.areHomotopic_of_commonRightAdjoint (hq ▸ p.adjunction)
    constructor <;> intro h
    · rw [GeometricMorphism.IsAlgebraic, GeometricMorphism.image,
        ← GeometricMorphism.imageObjects_eq_of_areHomotopic hhom]
      exact h
    · rw [GeometricMorphism.IsAlgebraic, GeometricMorphism.image,
        GeometricMorphism.imageObjects_eq_of_areHomotopic hhom]
      exact h
  exact key h1 h0 φ hpush

/-- `geometricMorphismEdge p` lies in `rTopFullyFaithfulInverseImageEdges.{u}` iff `p.inverseImage`
is fully faithful. -/
theorem geometricMorphismEdge_mem_rTopFullyFaithfulInverseImageEdges_iff {X Y : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y) :
    geometricMorphismEdge p ∈ rTopFullyFaithfulInverseImageEdges.{u} ↔
      SimplicialMap.IsFullyFaithful p.inverseImage := by
  obtain ⟨h₁, h₀, heq⟩ := edgeFunctor_geometricMorphismEdge p
  obtain ⟨φ, hφ⟩ := exists_geometricMorphism_edgePushforward
    (Edge.mk' (SSet.yonedaEquiv (geometricMorphismEdge p)))
  rw [mem_rTopFullyFaithfulInverseImageEdges_iff φ hφ]
  have he : (SSet.yonedaEquiv (geometricMorphismEdge p)).1 =
      SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have h1 : vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p))).1 = X := by
    change vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge p)).1) = X
    rw [he]; exact congrArg Subtype.val h₁
  have h0 : vertexCarrier ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p))).1 = Y := by
    change vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge p)).1) = Y
    rw [he]; exact congrArg Subtype.val h₀
  have hpush : φ.pushforward = eqToHom h1 ≫ p.pushforward ≫ eqToHom h0.symm := by
    rw [hφ, edgePushforward_mk']
    have key : ∀ (s : (largeCatInfinity.{u}) _⦋1⦌)
        (hs : s = SSet.yonedaEquiv (geometricMorphismEdge p ≫ rTop.{u}.ι))
        (e₁ : vertexCarrier ((largeCatInfinity.{u}).δ 1 s) = X)
        (e₀ : vertexCarrier ((largeCatInfinity.{u}).δ 0 s) = Y),
        edgeFunctor s = eqToHom e₁ ≫ p.pushforward ≫ eqToHom e₀.symm := by
      rintro _ rfl e₁ e₀
      exact heq
    exact key _ he h1 h0
  have key : ∀ {X' Y' : SSet.{u + 1}} (eX : X' = X) (eY : Y' = Y)
      (q : GeometricMorphism.{u, u + 1} X' Y'),
      q.pushforward = eqToHom eX ≫ p.pushforward ≫ eqToHom eY.symm →
      (SimplicialMap.IsFullyFaithful q.inverseImage ↔ SimplicialMap.IsFullyFaithful p.inverseImage) := by
    rintro _ _ rfl rfl q hq
    have := p.sourceTopos.quasicategory_ambient
    have := p.targetTopos.quasicategory_ambient
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hq
    have hhom : AreHomotopic q.inverseImage p.inverseImage :=
      q.adjunction.areHomotopic_of_commonRightAdjoint (hq ▸ p.adjunction)
    exact ⟨fun h ↦ h.of_areHomotopic hhom, fun h ↦ h.of_areHomotopic hhom.symm⟩
  exact key h1 h0 φ hpush

/-- **HTT Proposition 6.3.6.4(1) in `rTop.{u}`**: every edge of `rTopEt.{u}` lies in
`rTopAlgebraicEdges.{u}`. -/
theorem mem_rTopAlgebraicEdges_of_mem_rTopEt
    {e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (he : SSet.yonedaEquiv e ∈ rTopEt.{u}.obj (op ⦋1⦌)) :
    e ∈ rTopAlgebraicEdges.{u} := by
  obtain ⟨φ, hφ⟩ := exists_geometricMorphism_edgePushforward (Edge.mk' (SSet.yonedaEquiv e))
  rw [mem_rTopAlgebraicEdges_iff φ hφ]
  exact ((edge_mem_rTopEt_iff_isEtale (Edge.mk' (SSet.yonedaEquiv e)) φ hφ).1 he).isAlgebraic

/-- Canonical isomorphism between the opposite of a subcomplex and the subcomplex's opposite. -/
private def subcomplexOpIso {X : SSet.{u}} (A : X.Subcomplex) :
    (A : SSet.{u}).op ≅ (A.op : SSet.{u}) where
  hom := Subcomplex.lift (SSet.opFunctor.map A.ι) (by
    rintro d _ ⟨x, rfl⟩
    rw [Subcomplex.mem_op_obj_iff]
    exact (SSet.opObjEquiv x).property)
  inv :=
    { app := fun d ↦ ↾fun x ↦ SSet.opObjEquiv.symm ⟨SSet.opObjEquiv x.1,
        (Subcomplex.mem_op_obj_iff _ _).1 x.2⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by ext d x; rfl
  inv_hom_id := by ext d x; rfl

private theorem subcomplexOpIso_hom_ι {X : SSet.{u}} (A : X.Subcomplex) :
    (subcomplexOpIso A).hom ≫ A.op.ι = SSet.opFunctor.map A.ι := by
  dsimp only [subcomplexOpIso]
  exact Subcomplex.lift_ι _ _

/-- Every edge in `rTopFullyFaithfulInverseImageEdges.{u}` is an epimorphism in `rTop.{u}`, i.e.
its opposite edge is a monomorphism in `(rTop.{u} : SSet.{u + 2}).op`. -/
theorem isMonomorphism_edgeOp_of_mem_rTopFullyFaithfulInverseImageEdges
    {g : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (hg : g ∈ rTopFullyFaithfulInverseImageEdges.{u}) :
    let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (edgeOp g))) := by
  have : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have : (largeCatInfinity.{u}).op.Quasicategory := quasicategory_op
  obtain ⟨φ, hφ, hFF⟩ := hg
  let eOp := Edge.mk' (SSet.yonedaEquiv (edgeOp g))
  let rTopOp : ((largeCatInfinity.{u}).op).Subcomplex := rTop.{u}.op
  let isoOp := subcomplexOpIso rTop.{u}
  have : InnerFibration isoOp.inv := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  have : (rTopOp : SSet.{u + 2}).Quasicategory := quasicategory_of_innerFibration isoOp.inv
  have hrTopOp : ∀ (n : ℕ) (σ : (largeCatInfinity.{u}).op _⦋n⦌),
      (∀ i : Fin (n + 1),
        (largeCatInfinity.{u}).op.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ ∈ rTopOp.obj (op ⦋0⦌)) →
      (∀ α : ⦋1⦌ ⟶ ⦋n⦌, (largeCatInfinity.{u}).op.map α.op σ ∈ rTopOp.obj (op ⦋1⦌)) →
      σ ∈ rTopOp.obj (op ⦋n⦌) := by
    intro n σ hv he
    rw [Subcomplex.mem_op_obj_iff]
    refine mem_rTop_of_vertices_of_edges _ (fun i ↦ ?_) (fun α ↦ ?_)
    · have hi := (Subcomplex.mem_op_obj_iff rTop.{u} _).1 (hv i.rev)
      have hrev : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev) =
          SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
        ext k; fin_cases k
        change i.rev.rev.val = i.val
        rw [Fin.rev_rev]
      change (largeCatInfinity.{u}).map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.rev)).op
        (SSet.opObjEquiv σ) ∈ _ at hi
      rwa [hrev] at hi
    · have hα := (Subcomplex.mem_op_obj_iff rTop.{u} _).1 (he (SimplexCategory.rev.map α))
      change (largeCatInfinity.{u}).map (SimplexCategory.rev.map (SimplexCategory.rev.map α)).op
        (SSet.opObjEquiv σ) ∈ _ at hα
      rwa [SimplexCategory.rev_map_rev_map] at hα
  have hMonoOp : IsMonomorphism (eOp.map isoOp.hom) := by
    refine isMonomorphism_of_map_subcomplex_ι rTopOp hrTopOp _ ?_
    let X : SmallQuasicategory.{u + 1} :=
      catInfinity.vertexEquiv.{u + 1} ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv g)).1
    let Y : SmallQuasicategory.{u + 1} :=
      catInfinity.vertexEquiv.{u + 1} ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv g)).1
    refine isMonomorphism_edgeOp_largeCatInfinity_of_isFullyFaithful_pre (X := X) (Y := Y)
      φ.pushforward (fun Z ↦ by
        have := φ.sourceTopos.quasicategory_ambient
        have := φ.targetTopos.quasicategory_ambient
        have := Z.2
        exact isFullyFaithful_pre_of_leftAdjoint φ.adjunction hFF) _ ?_
    have h1 : SSet.yonedaEquiv.symm ((eOp.map isoOp.hom).map rTopOp.ι).edge =
        edgeOp (g ≫ rTop.{u}.ι) := by
      have hι : isoOp.hom ≫ rTopOp.ι = SSet.opFunctor.map rTop.{u}.ι := subcomplexOpIso_hom_ι rTop.{u}
      have he1 : SSet.yonedaEquiv.symm ((eOp.map isoOp.hom).map rTopOp.ι).edge =
          edgeOp g ≫ isoOp.hom ≫ rTopOp.ι := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        rfl
      rw [he1, hι, edgeOp, edgeOp, Category.assoc, ← SSet.opFunctor.map_comp]
    rw [h1]
    congr 1
    have h2 := edgeEquiv_symm_edgePushforward (Edge.mk' (SSet.yonedaEquiv g))
    rw [← hφ] at h2
    have h3 : SSet.yonedaEquiv.symm (Edge.mk' (SSet.yonedaEquiv g)).edge.1 = g ≫ rTop.{u}.ι := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    exact h3.symm.trans h2.symm
  have : InnerFibration isoOp.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact IsPCartesianEdge.isMonomorphism (p := isoOp.hom) (isCartesianEdge_of_isIso isoOp.hom _) hMonoOp

/-! ### Section 5: Orthogonality characterization of algebraic morphisms in `rTop.{u}` -/

/-- A morphism in `KanHomotopyCategory` between two `(-1)`-truncated Kan complexes is an
isomorphism whenever nonemptiness of its codomain implies nonemptiness of its domain. -/
private theorem isIso_kanHomotopyCategory_of_isHomotopyTruncated_neg_one
    {A B : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u}}
    (hA : IsHomotopyTruncated (-1) A.1) (hB : IsHomotopyTruncated (-1) B.1)
    (φ : A ⟶ B) (himp : Nonempty (B.1 _⦋0⦌) → Nonempty (A.1 _⦋0⦌)) :
    IsIso φ := by
  have : A.1.KanComplex := A.2
  have : B.1.KanComplex := B.2
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  by_cases hBne : Nonempty (B.1 _⦋0⦌)
  · have hAne : Nonempty (A.1 _⦋0⦌) := himp hBne
    have hAC : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from A.1) := by
      rcases isHomotopyTruncated_neg_one_iff.1 hA with hEmpty | hContr
      · exact ((nonempty_isInitial_iff_isEmpty.1 hEmpty).false hAne.some).elim
      · exact hContr
    have hBC : HasSimplicialHomotopyInverse (stdSimplex.isTerminalObj₀.from B.1) := by
      rcases isHomotopyTruncated_neg_one_iff.1 hB with hEmpty | hContr
      · exact ((nonempty_isInitial_iff_isEmpty.1 hEmpty).false hBne.some).elim
      · exact hContr
    let pt : LeanFormalizations.Quasicategories.KanHomotopyCategory.{u} :=
      ⟨(Δ[0] : SSet.{u}), kanComplex_standardPoint⟩
    have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := A) (Y := pt)
        (stdSimplex.isTerminalObj₀.from A.1)) :=
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := A) (Y := pt) _).2 hAC
    have : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := B) (Y := pt)
        (stdSimplex.isTerminalObj₀.from B.1)) :=
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
        (X := B) (Y := pt) _).2 hBC
    obtain ⟨f, rfl⟩ := Quot.mk_surjective φ
    have hfac : f ≫ stdSimplex.isTerminalObj₀.from B.1 = stdSimplex.isTerminalObj₀.from A.1 :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have hcomp : IsIso (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := A) (Y := B) f ≫
        LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := B) (Y := pt)
          (stdSimplex.isTerminalObj₀.from B.1)) := by
      rw [← LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf_comp, hfac]
      infer_instance
    exact IsIso.of_isIso_comp_right
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := A) (Y := B) f)
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.classOf (X := B) (Y := pt)
        (stdSimplex.isTerminalObj₀.from B.1))
  · have hBemp : IsEmpty (B.1 _⦋0⦌) := not_nonempty_iff.mp hBne
    obtain ⟨f, rfl⟩ := Quot.mk_surjective φ
    have hAemp : IsEmpty (A.1 _⦋0⦌) := ⟨fun a ↦ hBemp.false (f.app (op ⦋0⦌) a)⟩
    have hAinit : Limits.IsInitial A.1 := (nonempty_isInitial_iff_isEmpty.2 hAemp).some
    have hBinit : Limits.IsInitial B.1 := (nonempty_isInitial_iff_isEmpty.2 hBemp).some
    have : IsIso f := ⟨hBinit.to A.1, hAinit.hom_ext _ _, hBinit.hom_ext _ _⟩
    exact (LeanFormalizations.Quasicategories.KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
      (X := A) (Y := B) f).2 (hasSimplicialHomotopyInverse_of_isIso f)

/-- Face maps on `X.op` reverse face indices via `Fin.rev`. -/
private theorem opObjEquiv_symm_δ {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (σ : X _⦋n + 1⦌) :
    SSet.opObjEquiv.symm (X.δ i σ) = X.op.δ i.rev (SSet.opObjEquiv.symm σ) := by
  have hrev : SimplexCategory.rev.map (SimplexCategory.δ i.rev) = SimplexCategory.δ i := by
    ext k
    change ((i.rev.succAbove k.rev).rev).val = (i.succAbove k).val
    rw [Fin.succAbove_rev_left, Fin.rev_rev, Fin.rev_rev]
  change SSet.opObjEquiv.symm (X.map (SimplexCategory.δ i).op σ) =
    SSet.opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ i.rev)).op σ)
  rw [hrev]

private theorem edgeOp_injective {C : SSet.{u}} {f g : (Δ[1] : SSet.{u}) ⟶ C}
    (h : edgeOp f = edgeOp g) : f = g :=
  SSet.opEquivalence.functor.map_injective ((cancel_epi (SSet.stdSimplex.opIso ⦋1⦌).inv).1 h)

private theorem exists_homotopyInverse {P P' : SSet.{u}} [P.Quasicategory] [P'.Quasicategory]
    {e : P ⟶ P'} (he : categoricalEquivalences e) :
    ∃ s : P' ⟶ P, AreHomotopic (e ≫ s) (𝟙 P) ∧ AreHomotopic (s ≫ e) (𝟙 P') := by
  obtain ⟨s, h, h'⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h'⟩

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphism between the Book right mapping space `rightMappingSpace x y` and the shared
right vertex fiber `(rightVertexFiber (leftJoinExtensionsProjection (const y)) _ (const x)).obj`. -/
private noncomputable def rightMappingSpaceIsoRightVertexFiber {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) :
    rightMappingSpace x y ≅
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.rightVertexFiber
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const (X := Δ[0]) y))
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
        (SSet.const x)).obj where
  hom := pullback.lift (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (SSet.const y)).hom)
    (pullback.snd _ _)
    (by rw [Category.assoc, simplicialOvercategoryIsoShared_projection]; exact pullback.condition)
  inv := pullback.lift (pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (SSet.const y)).inv)
    (pullback.snd _ _)
    (by
      rw [Category.assoc, ← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
      exact pullback.condition)
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_of_fullSubcategory_cone {K C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (c : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{u}))
    (hc : IsColimitDiagram (c ≫ (fullSubcategory C P).ι)) :
    IsColimitDiagram c :=
  isColimitDiagram_of_fullSubcategory P c hc

/-- Limit diagrams in a full subcategory are detected in the ambient quasicategory. -/
private theorem isLimitDiagram_of_fullSubcategory_local {K C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory)
    (c : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (fullSubcategory C P : SSet.{u}))
    (hc : IsLimitDiagram (c ≫ (fullSubcategory C P).ι)) :
    IsLimitDiagram c := by
  have hEdgeDet : IsEdgeDeterminedSubcomplex (fullSubcategory C P) := fun f hf ↦
    range_le_fullSubcategory_of_vertices P f fun v ↦ by
      have hmem := hf (SSet.const (X := (Δ[1] : SSet.{u})) v) (op ⦋0⦌)
        ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩
      have hpt : (SSet.const (X := (Δ[1] : SSet.{u})) v ≫ f).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = f.app (op ⦋0⦌) v := by
        simp [SimplexCategory.const_eq_id]
      rw [hpt] at hmem
      exact (mem_fullSubcategory_obj_zero P _).1 hmem
  refine isLimitDiagram_of_isEdgeDeterminedSubcomplex hEdgeDet c hc fun F _ h1 h0 ↦
    range_le_fullSubcategory_of_vertices P _ fun a ↦ ?_
  have hcases : stdSimplex.obj₀Equiv a = 0 ∨ stdSimplex.obj₀Equiv a = 1 := by
    have : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
    exact this _
  rcases hcases with ha | ha
  · have ha' : a = (stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.obj₀Equiv.injective (ha.trans rfl)
    rw [ha']
    have hnat : (simplicialJoinInl (Δ[1] : SSet.{u}) K).app (op ⦋0⦌)
          ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 K)).app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
      (ConcreteCategory.congr_hom
        (congr_app (simplicialJoinInl_naturality (stdSimplex.δ (1 : Fin 2)) (𝟙 K)) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)).symm
    have hmem : (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ F).app (op ⦋0⦌)
        ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈
        (fullSubcategory C P).obj (op ⦋0⦌) := by
      change F.app (op ⦋0⦌) ((simplicialJoinInl (Δ[1] : SSet.{u}) K).app (op ⦋0⦌) _) ∈ _
      rw [hnat]
      exact h1 (op ⦋0⦌) ⟨(simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), rfl⟩
    exact (mem_fullSubcategory_obj_zero P _).1 hmem
  · have ha' : a = (stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.obj₀Equiv.injective (ha.trans rfl)
    rw [ha']
    have hnat : (simplicialJoinInl (Δ[1] : SSet.{u}) K).app (op ⦋0⦌)
          ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K)).app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
      (ConcreteCategory.congr_hom
        (congr_app (simplicialJoinInl_naturality (stdSimplex.δ (0 : Fin 2)) (𝟙 K)) (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)).symm
    have hmem : (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ F).app (op ⦋0⦌)
        ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈
        (fullSubcategory C P).obj (op ⦋0⦌) := by
      change F.app (op ⦋0⦌) ((simplicialJoinInl (Δ[1] : SSet.{u}) K).app (op ⦋0⦌) _) ∈ _
      rw [hnat]
      change (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 K) ≫ F).app (op ⦋0⦌) _ ∈ _
      rw [h0]
      exact (c.app (op ⦋0⦌) _).property
    exact (mem_fullSubcategory_obj_zero P _).1 hmem

/-- Extract the opposite triangle `CompStruct` in `X` from an edge `a ⟶ b` in `(X.op)_{/A}`. -/
private theorem exists_compStruct_of_overcategoryEdge_op {X : SSet.{u}} {A : X.op _⦋0⦌}
    {a b : (simplicialOvercategory (SSet.const A : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌}
    (l : Edge a b) :
    ∃ (eProj eA eB : (Δ[1] : SSet.{u}) ⟶ X),
      edgeOp eProj = SSet.yonedaEquiv.symm (l.map (simplicialOvercategoryProjection _)).edge ∧
      edgeOp eA = overcategoryVertexToEdge A a ∧
      edgeOp eB = overcategoryVertexToEdge A b ∧
      ∃ (τ : X _⦋2⦌),
        X.δ 2 τ = SSet.yonedaEquiv eB ∧
        X.δ 0 τ = SSet.yonedaEquiv eProj ∧
        X.δ 1 τ = SSet.yonedaEquiv eA := by
  let τOp : (Δ[2] : SSet.{u}) ⟶ X.op :=
    (simplicialJoinStdIso 1 0).inv ≫
      (simplicialOvercategoryHomEquiv (SSet.const A) (Δ[1] : SSet.{u})
        (SSet.yonedaEquiv.symm l.edge)).val
  have hProj_op : stdSimplex.δ (2 : Fin 3) ≫ τOp =
      SSet.yonedaEquiv.symm (l.map (simplicialOvercategoryProjection _)).edge := by
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u}) Δ[0] := by
      apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [← Category.assoc, h1, ← simplicialOvercategoryProjection_homEquiv, SSet.yonedaEquiv_symm_comp]
    rfl
  have hA_op : stdSimplex.δ (1 : Fin 3) ≫ τOp = overcategoryVertexToEdge A a := by
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
      apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnat
      change stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
        (simplicialJoinStdIso 0 0).inv ≫
          (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
            (simplicialJoinStdIso (0 + 1) 0).hom)
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [← Category.assoc, h1, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
      l.δ_one_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val]
    rfl
  have hB_op : stdSimplex.δ (0 : Fin 3) ≫ τOp = overcategoryVertexToEdge A b := by
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) := by
      apply (cancel_mono (simplicialJoinStdIso 1 0).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
      have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      rw [CategoryTheory.Functor.map_id] at hnat
      change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
        (simplicialJoinStdIso 0 0).inv ≫
          (simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
            (simplicialJoinStdIso (0 + 1) 0).hom)
      rw [hnat, Iso.inv_hom_id_assoc]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [← Category.assoc, h1, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
      l.δ_zero_yonedaEquiv_symm, ← simplicialOvercategoryVertexEquiv_apply_val]
    rfl
  let τ : X _⦋2⦌ := SSet.opObjEquiv (SSet.yonedaEquiv τOp)
  obtain ⟨eProj, heProj⟩ := exists_edgeOp_eq (stdSimplex.δ (2 : Fin 3) ≫ τOp)
  obtain ⟨eA, heA⟩ := exists_edgeOp_eq (stdSimplex.δ (1 : Fin 3) ≫ τOp)
  obtain ⟨eB, heB⟩ := exists_edgeOp_eq (stdSimplex.δ (0 : Fin 3) ≫ τOp)
  refine ⟨eProj, eA, eB, heProj.trans hProj_op, heA.trans hA_op, heB.trans hB_op, τ, ?_, ?_, ?_⟩
  · apply SSet.opObjEquiv.symm.injective
    rw [opObjEquiv_symm_δ, Equiv.symm_apply_apply, ← yonedaEquiv_edgeOp, heB,
      stdSimplex.yonedaEquiv_δ_comp]; rfl
  · apply SSet.opObjEquiv.symm.injective
    rw [opObjEquiv_symm_δ, Equiv.symm_apply_apply, ← yonedaEquiv_edgeOp, heProj,
      stdSimplex.yonedaEquiv_δ_comp]; rfl
  · apply SSet.opObjEquiv.symm.injective
    rw [opObjEquiv_symm_δ, Equiv.symm_apply_apply, ← yonedaEquiv_edgeOp, heA,
      stdSimplex.yonedaEquiv_δ_comp]; rfl

/-- Construct an edge `a ⟶ b` in `(X.op)_{/A}` from a 2-simplex `τ : X _⦋2⦌` whose `d₂` is
`eB` and `d₁` is `eA`. -/
private theorem exists_overcategoryEdge_of_twoSimplex_op {X : SSet.{u}} {A : X.op _⦋0⦌}
    {a b : (simplicialOvercategory (SSet.const A : (Δ[0] : SSet.{u}) ⟶ X.op)) _⦋0⦌}
    {eA eB : (Δ[1] : SSet.{u}) ⟶ X}
    (heA : edgeOp eA = overcategoryVertexToEdge A a)
    (heB : edgeOp eB = overcategoryVertexToEdge A b)
    (τ : X _⦋2⦌) (h₂ : X.δ 2 τ = SSet.yonedaEquiv eB) (h₁ : X.δ 1 τ = SSet.yonedaEquiv eA) :
    Nonempty (Edge a b) := by
  let τOp : (Δ[2] : SSet.{u}) ⟶ X.op := SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm τ)
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ τOp = overcategoryVertexToEdge A a := by
    rw [← heA]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_edgeOp,
      ← h₁, opObjEquiv_symm_δ]
    rfl
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ τOp = overcategoryVertexToEdge A b := by
    rw [← heB]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_edgeOp,
      ← h₂, opObjEquiv_symm_δ]
    rfl
  let lMap : (Δ[1] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const A : (Δ[0] : SSet.{u}) ⟶ X.op) :=
    (simplicialOvercategoryHomEquiv (SSet.const A) (Δ[1] : SSet.{u})).symm
      ⟨(simplicialJoinStdIso 1 0).hom ≫ τOp, by
        rw [← Category.assoc, simplicialJoinStdIso_inr]
        have hcomp : stdSimplex.map (AugmentedSimplexCategory.inr' ⦋1⦌ ⦋0⦌) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        rw [hcomp, Category.assoc, h0, delta_zero_comp_eq_const_edgeTarget,
          overcategoryVertexToEdge_target]⟩
  refine ⟨Edge.mk (SSet.yonedaEquiv lMap) ?_ ?_⟩
  · apply (simplicialOvercategoryVertexEquiv (SSet.const A)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
    dsimp only [lMap]
    rw [Equiv.apply_symm_apply]
    have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    have heq : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 1 0).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (1 : Fin 3) := by
      change simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso (0 + 1) 0).hom = _
      rw [hnat]
      congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [← Category.assoc, heq, Category.assoc, h1, overcategoryVertexToEdge, Iso.hom_inv_id_assoc]
  · apply (simplicialOvercategoryVertexEquiv (SSet.const A)).injective
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← stdSimplex.yonedaEquiv_δ_comp,
      Equiv.symm_apply_apply, simplicialOvercategoryHomEquiv_naturality]
    dsimp only [lMap]
    rw [Equiv.apply_symm_apply]
    have hnat := simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    rw [CategoryTheory.Functor.map_id] at hnat
    have heq : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0]) ≫
        (simplicialJoinStdIso 1 0).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (0 : Fin 3) := by
      change simplicialJoinBifunctor.map (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ×ₘ 𝟙 Δ[0]) ≫
          (simplicialJoinStdIso (0 + 1) 0).hom = _
      rw [hnat]
      congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [← Category.assoc, heq, Category.assoc, h0, overcategoryVertexToEdge, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The two vertices `overcategoryVertex (Edge.mk (SSet.yonedaEquiv f) ...)` and
`edgeToOvercategoryVertex f` in `C_{/edgeTarget f}` coincide. -/
private theorem overcategoryVertex_eq_edgeToOvercategoryVertex {C : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) :
    let hsrc : C.δ 1 (SSet.yonedaEquiv f) = edgeSource f := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, delta_one_comp_eq_const_edgeSource, SSet.yonedaEquiv_const]
    let htgt : C.δ 0 (SSet.yonedaEquiv f) = edgeTarget f := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const]
    overcategoryVertex (Edge.mk (SSet.yonedaEquiv f) hsrc htgt) = edgeToOvercategoryVertex f := by
  intro hsrc htgt
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const (edgeTarget f)
  let e : Edge (edgeSource f) (edgeTarget f) := Edge.mk (SSet.yonedaEquiv f) hsrc htgt
  apply (simplicialOvercategoryVertexEquiv p).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  dsimp only [edgeToOvercategoryVertex]
  rw [Equiv.apply_symm_apply]
  have h1 := simplicialOvercategoryIsoShared_homEquiv p (SSet.yonedaEquiv.symm (overcategoryVertex e))
  have h2 : SSet.yonedaEquiv.symm (overcategoryVertex e) ≫ (simplicialOvercategoryIsoShared p).hom =
      SSet.yonedaEquiv.symm (sharedOvercategoryVertex e) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change ((simplicialOvercategoryIsoShared p).inv ≫
      (simplicialOvercategoryIsoShared p).hom).app (op ⦋0⦌) (sharedOvercategoryVertex e) = _
    rw [(simplicialOvercategoryIsoShared p).inv_hom_id]; rfl
  have h3 := congrArg (fun z ↦ (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction
    (Δ[0] : SSet.{u})).homEquiv Δ[0] (Under.mk p)).symm z).right) h2
  have hval := h1.symm.trans (h3.trans ((simplicialJoinUnderRight_homEquiv_symm_yonedaEquiv_right p ⦋0⦌ _).trans
    (sharedOvercategoryVertex_simplexEquiv_val e)))
  rw [hval]
  dsimp only
  exact congrArg ((LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom ≫ ·)
    (Equiv.symm_apply_apply SSet.yonedaEquiv f)

/-- Every algebraic geometric morphism in `rTop.{u}` is right orthogonal to every geometric
morphism with fully faithful inverse image. -/
theorem isOrthogonal_of_mem_rTopFullyFaithfulInverseImageEdges_of_mem_rTopAlgebraicEdges
    {g h : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (hg : g ∈ rTopFullyFaithfulInverseImageEdges.{u})
    (hh : h ∈ rTopAlgebraicEdges.{u}) :
    IsOrthogonal g h := by
  have : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let C : SSet.{u + 2} := (rTop.{u} : SSet.{u + 2}).op
  have hMono : IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (edgeOp g))) :=
    isMonomorphism_edgeOp_of_mem_rTopFullyFaithfulInverseImageEdges hg
  rw [← isOrthogonal_op_iff]
  let A : C _⦋0⦌ := edgeTarget (edgeOp g)
  let O := simplicialOvercategory (SSet.const A : (Δ[0] : SSet.{u + 2}) ⟶ C)
  have : O.Quasicategory := quasicategory_simplicialOvercategory _
  rw [isOrthogonal_iff_forall_isIso_nativePrecomposition]
  intro l hl
  let m : O _⦋0⦌ := edgeToOvercategoryVertex (edgeOp g)
  have hmTrunc : IsTruncatedObject (-1) m := by
    have hsrc : C.δ 1 (SSet.yonedaEquiv (edgeOp g)) = edgeSource (edgeOp g) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, delta_one_comp_eq_const_edgeSource, SSet.yonedaEquiv_const]
    have htgt : C.δ 0 (SSet.yonedaEquiv (edgeOp g)) = edgeTarget (edgeOp g) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const]
    have hMono' : IsMonomorphism (Edge.mk (SSet.yonedaEquiv (edgeOp g)) hsrc htgt) := by
      have key : ∀ {s t : C _⦋0⦌} (hs : C.δ 1 (SSet.yonedaEquiv (edgeOp g)) = s)
          (ht : C.δ 0 (SSet.yonedaEquiv (edgeOp g)) = t),
          IsMonomorphism (Edge.mk (SSet.yonedaEquiv (edgeOp g)) hs ht) := by
        rintro _ _ rfl rfl; exact hMono
      exact key hsrc htgt
    have h1 := (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1)
      (Edge.mk (SSet.yonedaEquiv (edgeOp g)) hsrc htgt)).1 hMono'
    rwa [overcategoryVertex_eq_edgeToOvercategoryVertex (edgeOp g)] at h1
  let uO : O _⦋0⦌ := edgeTarget l
  let vO : O _⦋0⦌ := edgeSource l
  have hEqU : stdSimplex.δ (0 : Fin 2) ≫ l = SSet.const uO := delta_zero_comp_eq_const_edgeTarget l
  have hEqV : stdSimplex.δ (1 : Fin 2) ≫ l = SSet.const vO := delta_one_comp_eq_const_edgeSource l
  have hTruncU : IsHomotopyTruncated (-1)
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.rightVertexFiber
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const (X := Δ[0]) m))
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
        (stdSimplex.δ 0 ≫ l)).1 := by
    rw [hEqU]
    have : (rightMappingSpace uO m).KanComplex := rightMappingSpace_kanComplex _ _
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_of_isIso (rightMappingSpaceIsoRightVertexFiber uO m).hom) (-1)).1
      (hmTrunc uO)
  have hTruncV : IsHomotopyTruncated (-1)
      (LeanFormalizations.Quasicategories.KanHomotopyCategory.rightVertexFiber
        (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection (SSet.const (X := Δ[0]) m))
        (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection _)
        (stdSimplex.δ 1 ≫ l)).1 := by
    rw [hEqV]
    have : (rightMappingSpace vO m).KanComplex := rightMappingSpace_kanComplex _ _
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_of_isIso (rightMappingSpaceIsoRightVertexFiber vO m).hom) (-1)).1
      (hmTrunc vO)
  refine isIso_kanHomotopyCategory_of_isHomotopyTruncated_neg_one hTruncU hTruncV
    (LocalEquivalences.nativePrecomposition m l) fun hVne ↦ ?_
  rw [hEqV] at hVne
  rw [hEqU]
  -- Extract the two triangles in `rTop.{u}` from `l : vO ⟶ uO` and `αO : vO ⟶ m`.
  obtain ⟨eH', eV, eU, heH', heV, heU, τL, hτL₂, hτL₀, hτL₁⟩ :=
    exists_compStruct_of_overcategoryEdge_op (Edge.mk' (SSet.yonedaEquiv l))
  have hvO_eq : O.δ 1 (SSet.yonedaEquiv l) = vO := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, delta_one_comp_eq_const_edgeSource, SSet.yonedaEquiv_const]
  have huO_eq : O.δ 0 (SSet.yonedaEquiv l) = uO := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const]
  rw [hvO_eq] at heV
  rw [huO_eq] at heU
  have heH_eq : eH' = h := edgeOp_injective (by
    rw [heH']
    have hmap : SSet.yonedaEquiv.symm
        ((Edge.mk' (SSet.yonedaEquiv l)).map (simplicialOvercategoryProjection _)).edge =
        l ≫ simplicialOvercategoryProjection _ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]; rfl
    exact hmap.trans hl)
  subst eH'
  let αO : Edge vO m := rightMappingSpaceEdgeEquiv vO m
    ((rightMappingSpaceIsoRightVertexFiber vO m).inv.app (op ⦋0⦌) hVne.some)
  obtain ⟨eWY, eV', eG', heWY, heV', heG', τA, hτA₂, hτA₀, hτA₁⟩ :=
    exists_compStruct_of_overcategoryEdge_op αO
  have heV_eq : eV' = eV := edgeOp_injective (heV'.trans heV.symm)
  subst eV'
  have heG_eq : eG' = g := edgeOp_injective (by
    rw [heG', overcategoryVertexToEdge_edgeToOvercategoryVertex])
  subst eG'
  -- Now `τL` witnesses `eU ≫ h = eV` and `τA` witnesses `g ≫ eWY = eV` in `rTop.{u}`.
  obtain ⟨φg, hφg, hFFg⟩ := hg
  obtain ⟨φh, hφh, hAlgh⟩ := hh
  obtain ⟨φu, hφu⟩ := exists_geometricMorphism_edgePushforward (Edge.mk' (SSet.yonedaEquiv eU))
  obtain ⟨φwY, hφwY⟩ := exists_geometricMorphism_edgePushforward (Edge.mk' (SSet.yonedaEquiv eWY))
  -- Endpoint equalities from the 2-simplices `τL` and `τA`.
  have hSrcUG : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv eU) =
      (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv g) := by
    have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτL₂
    have h2 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτL₁
    have h3 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτA₂
    have h4 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτA₁
    have h12 : (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 2 τL) =
        (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 1 τL) :=
      ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (1 : Fin 2) ≤ 1 from le_rfl)) τL
    have h34 : (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 2 τA) =
        (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 1 τA) :=
      ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (1 : Fin 2) ≤ 1 from le_rfl)) τA
    rw [← h1, h12, h2, ← h4, ← h34, h3]
  have hTgtUH : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv eU) =
      (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv h) := by
    have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτL₂
    have h2 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτL₀
    have h12 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 2 τL) =
        (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 0 τL) :=
      ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)) τL
    rw [← h1, h12, h2]
  have hTgtGW : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv g) =
      (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv eWY) := by
    have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτA₂
    have h2 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτA₀
    have h12 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 2 τA) =
        (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 0 τA) :=
      ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)) τA
    rw [← h1, h12, h2]
  have hTgtHW : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv h) =
      (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv eWY) := by
    have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτL₀
    have h2 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτL₁
    have h3 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτA₀
    have h4 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτA₁
    have h12 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 1 τL) =
        (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 τL) :=
      ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 0 from le_rfl)) τL
    have h34 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 1 τA) =
        (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 τA) :=
      ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 0 from le_rfl)) τA
    rw [← h1, ← h12, h2, ← h4, h34, h3]
  -- Abstract out the vertex equalities cleanly so all compositions typecheck directly.
  have hExists : ∀ {vA vB vX vY : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
      (eg : Edge vA vB) (eh : Edge vX vY) (eu : Edge vA vX) (ewY : Edge vB vY) (ev : Edge vA vY),
      (∃ tL : Edge.CompStruct eu eh ev, True) →
      (∃ tA : Edge.CompStruct eg ewY ev, True) →
      (∃ ψg : GeometricMorphism.{u, u + 1} (vertexCarrier vA.1) (vertexCarrier vB.1),
        ψg.pushforward = edgePushforward eg ∧ SimplicialMap.IsFullyFaithful ψg.inverseImage) →
      (∃ ψh : GeometricMorphism.{u, u + 1} (vertexCarrier vX.1) (vertexCarrier vY.1),
        ψh.pushforward = edgePushforward eh ∧ ψh.IsAlgebraic) →
      ∃ (ewX : Edge vB vX), Nonempty (Edge.CompStruct eg ewX eu) := by
    intro vA vB vX vY eg eh eu ewY ev ⟨tL, _⟩ ⟨tA, _⟩ ⟨ψg, hψg, hFF⟩ ⟨ψh, hψh, hAlg⟩
    obtain ⟨ψu, hψu⟩ := exists_geometricMorphism_edgePushforward eu
    obtain ⟨ψwY, hψwY⟩ := exists_geometricMorphism_edgePushforward ewY
    have hPushL : AreHomotopic (edgePushforward ev) (ψu.pushforward ≫ ψh.pushforward) := by
      rw [hψu, hψh]
      exact (homMk_comp_homMk_rTop_iff eu eh ev).1 (HomotopyCategory.homMk_comp_homMk tL)
    have hPushA : AreHomotopic (edgePushforward ev) (ψg.pushforward ≫ ψwY.pushforward) := by
      rw [hψg, hψwY]
      exact (homMk_comp_homMk_rTop_iff eg ewY ev).1 (HomotopyCategory.homMk_comp_homMk tA)
    have hPushEq : AreHomotopic (ψg.pushforward ≫ ψwY.pushforward)
        (ψu.pushforward ≫ ψh.pushforward) := hPushA.symm.trans hPushL
    have hInvEq : AreHomotopic (ψh.inverseImage ≫ ψu.inverseImage)
        (ψwY.inverseImage ≫ ψg.inverseImage) :=
      ((ψu.comp ψh).adjunction.of_areHomotopic_right hPushEq.symm).areHomotopic_of_commonRightAdjoint
        (ψg.comp ψwY).adjunction
    have := ψg.sourceTopos.quasicategory_ambient
    have := ψg.targetTopos.quasicategory_ambient
    have := ψu.targetTopos.quasicategory_ambient
    have hX_mem : ∀ x : (vertexCarrier vX.1) _⦋0⦌,
        essentialImageProperty ψg.inverseImage
          (HomotopyCategory.mk (ψu.inverseImage.app (op ⦋0⦌) x)) := by
      have hEssColim : IsStableUnderSmallColimits.{u} (essentialImageProperty ψg.inverseImage) :=
        isStableUnderSmallColimits_essentialImageProperty ψg.targetTopos.admitsSmallColimits
          ψg.preservesSmallColimits_inverseImage hFF
      have hEssLim : IsStableUnderFiniteLimits (essentialImageProperty ψg.inverseImage) :=
        isStableUnderFiniteLimits_essentialImageProperty ψg.targetTopos.admitsFiniteColimits_op
          ψg.leftExact hFF
      refine ψh.isAlgebraic_iff_forall.1 hAlg
        ((essentialImageProperty ψg.inverseImage).inverseImage
          (mapHomotopyCategory ψu.inverseImage))
        (fun y ↦ ?_)
        (hEssColim.comap ψu.preservesSmallColimits_inverseImage)
        (hEssLim.comap ψu.leftExact)
      obtain ⟨i⟩ := hInvEq.nonempty_iso_app y
      exact ⟨HomotopyCategory.mk (ψwY.inverseImage.app (op ⦋0⦌) y), ⟨i.symm⟩⟩
    let S := essentialImageSubcategory ψg.inverseImage
    have : (S : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    have hToS : Subcomplex.range ψu.inverseImage ≤ S :=
      range_le_fullSubcategory_of_vertices _ ψu.inverseImage hX_mem
    let uToS : vertexCarrier vX.1 ⟶ (S : SSet.{u + 1}) := Subcomplex.lift ψu.inverseImage hToS
    have huToS_ι : uToS ≫ S.ι = ψu.inverseImage := Subcomplex.lift_ι _ _
    have hCatG : categoricalEquivalences (toEssentialImage ψg.inverseImage) :=
      categoricalEquivalences_toEssentialImage hFF
    obtain ⟨kInv, _, hk2⟩ := exists_homotopyInverse hCatG
    let wXInv : vertexCarrier vX.1 ⟶ vertexCarrier vB.1 := uToS ≫ kInv
    have hwXInv_comp : AreHomotopic (wXInv ≫ ψg.inverseImage) ψu.inverseImage := by
      rw [← toEssentialImage_ι ψg.inverseImage, ← Category.assoc]
      have h1 := ((hk2.comp_left uToS).comp_right S.ι)
      simpa only [S, wXInv, Category.assoc, Category.id_comp, Category.comp_id, huToS_ι] using h1
    have hwXColim : PresheafAmbient.PreservesSmallColimits.{u} wXInv := fun {_} _ c hc ↦ by
      refine (isColimitDiagram_comp_iff_of_categoricalEquivalences hCatG (c ≫ wXInv)).1 ?_
      have h2 : AreHomotopic ((c ≫ wXInv) ≫ toEssentialImage ψg.inverseImage) (c ≫ uToS) := by
        have := (hk2.comp_left uToS).comp_left c
        simpa only [S, wXInv, Category.assoc, Category.id_comp, Category.comp_id] using this
      refine (isColimitDiagram_iff_of_areHomotopic h2).2 ?_
      refine isColimitDiagram_of_fullSubcategory_cone (essentialImageProperty ψg.inverseImage) _ ?_
      have hcu : (c ≫ uToS) ≫ S.ι = c ≫ ψu.inverseImage := by rw [Category.assoc, huToS_ι]
      exact (congrArg IsColimitDiagram hcu).mpr (ψu.preservesSmallColimits_inverseImage c hc)
    have hwXLex : IsLeftExact wXInv := by
      refine (isLeftExact_iff_preservesFiniteLimitDiagrams
        ψu.targetTopos.admitsFiniteColimits_op _).2 fun K hK c hc ↦ ?_
      refine (isLimitDiagram_comp_iff_of_categoricalEquivalences hCatG (c ≫ wXInv)).1 ?_
      have h2 : AreHomotopic ((c ≫ wXInv) ≫ toEssentialImage ψg.inverseImage) (c ≫ uToS) := by
        have := (hk2.comp_left uToS).comp_left c
        simpa only [S, wXInv, Category.assoc, Category.id_comp, Category.comp_id] using this
      refine (isLimitDiagram_iff_of_areHomotopic h2).2 ?_
      refine isLimitDiagram_of_fullSubcategory_local (essentialImageProperty ψg.inverseImage) _ ?_
      rw [Category.assoc, huToS_ι]
      exact ψu.leftExact.isLimitDiagram_postcomp hK hc
    obtain ⟨wXPush, hwXAdj⟩ := ψu.targetTopos.exists_rightAdjoint ψg.targetTopos hwXColim
    let ψwX : GeometricMorphism.{u, u + 1} (vertexCarrier vB.1) (vertexCarrier vX.1) :=
      ⟨ψg.targetTopos, ψu.targetTopos, wXPush, wXInv, hwXAdj, hwXLex⟩
    obtain ⟨ewX, hewX⟩ := exists_edgePushforward_eq ψwX
    have hPushWX : AreHomotopic ψu.pushforward (ψg.pushforward ≫ ψwX.pushforward) :=
      IsQuasicategoryLeftAdjoint.areHomotopic_rightAdjoint
        (ψu.adjunction.of_areHomotopic_left hwXInv_comp.symm) (ψg.comp ψwX).adjunction
    have hHomEq : homMk eg ≫ homMk ewX = homMk eu :=
      (homMk_comp_homMk_rTop_iff eg ewX eu).2 (by rw [← hψu, ← hψg, hewX]; exact hPushWX)
    exact ⟨ewX, LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      hHomEq⟩
  -- Apply `hExists` to our concrete edges `g, h, eU, eWY, eV`!
  let vA := (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv g)
  let vB := (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv g)
  let vX := (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv h)
  let vY := (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv h)
  let eg : Edge vA vB := Edge.mk' (SSet.yonedaEquiv g)
  let eh : Edge vX vY := Edge.mk' (SSet.yonedaEquiv h)
  let eu : Edge vA vX := Edge.mk (SSet.yonedaEquiv eU) hSrcUG hTgtUH
  let ewY : Edge vB vY := Edge.mk (SSet.yonedaEquiv eWY) hTgtGW.symm hTgtHW.symm
  let ev : Edge vA vY := Edge.mk (SSet.yonedaEquiv eV)
    (by
      have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτA₂
      have h2 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 1) hτA₁
      have h12 : (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 2 τA) =
          (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 1 τA) :=
        ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (1 : Fin 2) ≤ 1 from le_rfl)) τA
      rw [← h2, ← h12, h1])
    (by
      have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτL₀
      have h2 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτL₁
      have h12 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 1 τL) =
          (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 τL) :=
        ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 0 from le_rfl)) τL
      rw [← h2, h12, h1])
  obtain ⟨ewX, ⟨tWX⟩⟩ := hExists eg eh eu ewY ev
    ⟨{ simplex := τL, d₂ := hτL₂, d₀ := hτL₀, d₁ := hτL₁ }, trivial⟩
    ⟨{ simplex := τA, d₂ := hτA₂, d₀ := hτA₀, d₁ := hτA₁ }, trivial⟩
    ⟨φg, hφg, hFFg⟩ ⟨φh, hφh, hAlgh⟩
  obtain ⟨eO⟩ := exists_overcategoryEdge_of_twoSimplex_op (a := uO) (b := m)
    heU (overcategoryVertexToEdge_edgeToOvercategoryVertex (edgeOp g)).symm
    tWX.simplex tWX.d₂ tWX.d₁
  exact ⟨(rightMappingSpaceIsoRightVertexFiber uO m).hom.app (op ⦋0⦌)
    ((rightMappingSpaceEdgeEquiv uO m).symm eO)⟩

/-- **Exact orthogonality characterization of algebraic geometric morphisms in `rTop.{u}`.**
An edge of `rTop.{u}` is algebraic if and only if it is right orthogonal to every edge of
`rTop.{u}` whose inverse image is fully faithful. -/
theorem rTopAlgebraicEdges_eq_rightOrthogonal :
    rTopAlgebraicEdges.{u} = rightOrthogonal rTopFullyFaithfulInverseImageEdges.{u} := by
  ext f
  constructor
  · intro hf g hg
    exact isOrthogonal_of_mem_rTopFullyFaithfulInverseImageEdges_of_mem_rTopAlgebraicEdges hg hf
  · intro hf
    obtain ⟨φ, hφ⟩ := exists_geometricMorphism_edgePushforward (Edge.mk' (SSet.yonedaEquiv f))
    rw [mem_rTopAlgebraicEdges_iff φ hφ]
    obtain ⟨g, h, hgInv, _, _, hghPush, hgFF, _⟩ := φ.exists_factorization
    -- Represent `g` and `h` as edges of `rTop.{u}` with the exact source/target vertices of `f`.
    let vX := (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv f)
    let vZ := (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv f)
    let vY : (rTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
      ⟨catInfinity.vertexEquiv.{u + 1}.symm (toSmallQuasicategory g.targetTopos),
       by
         refine ⟨fun i ↦ ?_, fun α ↦ ?_⟩
         · have hi : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
           rw [hi, sset_map_id_apply, vertexCarrier, Equiv.apply_symm_apply]
           exact g.targetTopos
         · have hα : α = SimplexCategory.σ (0 : Fin 1) ≫ 𝟙 ⦋0⦌ := by
             ext k; fin_cases k <;> exact (Nat.lt_one_iff.mp (α.toOrderHom _).isLt)
           rw [hα, ← sset_map_comp_apply, sset_map_id_apply]
           exact isGeometricMorphismEdge_degenerate (by
             rw [vertexCarrier, Equiv.apply_symm_apply]; exact g.targetTopos)⟩
    have hY_eq : vertexCarrier vY.1 = (φ.image : SSet.{u + 1}) := by
      dsimp only [vY, vertexCarrier]
      rw [Equiv.apply_symm_apply]; rfl
    let g' : GeometricMorphism.{u, u + 1} (vertexCarrier vX.1) (vertexCarrier vY.1) :=
      hY_eq.symm ▸ g
    let h' : GeometricMorphism.{u, u + 1} (vertexCarrier vY.1) (vertexCarrier vZ.1) :=
      hY_eq.symm ▸ h
    have hg'_inv : ∀ (Y' : SSet.{u + 1}) (eY : Y' = (φ.image : SSet.{u + 1})),
        SimplicialMap.IsFullyFaithful (eY.symm ▸ g : GeometricMorphism.{u, u + 1}
          (vertexCarrier vX.1) Y').inverseImage := by
      rintro _ rfl; exact hgFF
    have hCompPush : AreHomotopic φ.pushforward (g'.pushforward ≫ h'.pushforward) := by
      have key : ∀ (Y' : SSet.{u + 1}) (eY : Y' = (φ.image : SSet.{u + 1})),
          AreHomotopic φ.pushforward
            ((eY.symm ▸ g : GeometricMorphism.{u, u + 1} (vertexCarrier vX.1) Y').pushforward ≫
             (eY.symm ▸ h : GeometricMorphism.{u, u + 1} Y' (vertexCarrier vZ.1)).pushforward) := by
        rintro _ rfl; exact hghPush.symm
      exact key _ hY_eq
    obtain ⟨eg, heg⟩ := exists_edgePushforward_eq g'
    obtain ⟨eh, heh⟩ := exists_edgePushforward_eq h'
    let gEdge : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm eg.edge
    have hgMem : gEdge ∈ rTopFullyFaithfulInverseImageEdges.{u} := by
      have hsrc : (rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv gEdge) = vX := by
        rw [Equiv.apply_symm_apply]; exact eg.src_eq
      have htgt : (rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv gEdge) = vY := by
        rw [Equiv.apply_symm_apply]; exact eg.tgt_eq
      have key : ∀ {a b : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (ha : a = vX) (hb : b = vY)
          (e' : Edge a b), e'.edge = eg.edge →
          ∃ ψ : GeometricMorphism.{u, u + 1} (vertexCarrier a.1) (vertexCarrier b.1),
            ψ.pushforward = edgePushforward e' ∧ SimplicialMap.IsFullyFaithful ψ.inverseImage := by
        rintro _ _ rfl rfl e' he'
        obtain rfl : e' = eg := Edge.ext he'
        exact ⟨g', heg.symm, hg'_inv _ hY_eq⟩
      exact key hsrc htgt (Edge.mk' (SSet.yonedaEquiv gEdge)) (Equiv.apply_symm_apply _ _)
    have hOrth : IsOrthogonal gEdge f := hf gEdge hgMem
    -- Build a 2-simplex `σ : Δ[2] ⟶ rTop.{u}` witnessing `eg ≫ eh = f`.
    have hHomComp : homMk eg ≫ homMk eh = homMk (Edge.mk' (SSet.yonedaEquiv f)) :=
      (homMk_comp_homMk_rTop_iff eg eh _).2 (by rw [← hφ, heg, heh]; exact hCompPush)
    obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      hHomComp
    -- Pass to `rTop.{u}.op` and apply `exists_retract_data_of_isOrthogonal` to get `s : vY ⟶ vX`
    -- with `eg ≫ s = id` in `h(rTop)`.
    have : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    let σOp : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
      SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm t.simplex)
    have hσOp₁ : stdSimplex.δ (1 : Fin 3) ≫ σOp = edgeOp f := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_edgeOp]
      have ht1 : (rTop.{u} : SSet.{u + 2}).δ 1 t.simplex = SSet.yonedaEquiv f := t.d₁
      exact (opObjEquiv_symm_δ (1 : Fin 3) t.simplex).symm.trans (congrArg SSet.opObjEquiv.symm ht1)
    have hσOp₀ : stdSimplex.δ (0 : Fin 3) ≫ σOp = edgeOp gEdge := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_edgeOp,
        Equiv.apply_symm_apply]
      have ht2 : (rTop.{u} : SSet.{u + 2}).δ 2 t.simplex = eg.edge := t.d₂
      exact (opObjEquiv_symm_δ (2 : Fin 3) t.simplex).symm.trans (congrArg SSet.opObjEquiv.symm ht2)
    have hOrthOp : IsOrthogonal (edgeOp f) (stdSimplex.δ (0 : Fin 3) ≫ σOp) := by
      rw [hσOp₀]
      exact isOrthogonal_op_iff.2 hOrth
    obtain ⟨gU, ΔU, hgU_proj, hΔU₀, hΔU₁, -, -⟩ :=
      exists_retract_data_of_isOrthogonal σOp hσOp₁ hOrthOp
    -- Project `ΔU : Δ[2] ⟶ U` to `rTop.{u}.op`: its `d₀` is `edgeOp gEdge` and its `d₁` is `id`.
    let πU := simplicialUndercategoryProjection
      (SSet.const (edgeSource (edgeOp f)) : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    let τOp : (Δ[2] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op := ΔU ≫ πU
    have hτOp₀ : stdSimplex.δ (0 : Fin 3) ≫ τOp = edgeOp gEdge := by
      rw [← Category.assoc, hΔU₀, hgU_proj, hσOp₀]
    have hτOp₁ : stdSimplex.δ (1 : Fin 3) ≫ τOp = SSet.const (SSet.opObjEquiv.symm vX) := by
      rw [← Category.assoc, hΔU₁, SSet.const_comp]
      have h1 : πU.app (op ⦋0⦌) (edgeToUndercategoryVertex (edgeOp f)) = edgeTarget (edgeOp f) := by
        have := simplicialUndercategoryProjection_homEquiv (SSet.const (edgeSource (edgeOp f)))
          (SSet.const (X := (Δ[0] : SSet.{u + 2})) (edgeToUndercategoryVertex (edgeOp f)))
        rw [← SSet.yonedaEquiv_symm_zero (X := simplicialUndercategory _)] at this
        have h2 := congrArg SSet.yonedaEquiv this
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        dsimp only [edgeToUndercategoryVertex] at h2
        rw [← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply,
          ← Category.assoc, simplicialJoinInr_joinStdIso00, delta_zero_comp_eq_const_edgeTarget,
          SSet.yonedaEquiv_const] at h2
        exact h2
      rw [h1]
      congr 1
      have htgt : edgeTarget (edgeOp f) =
          (rTop.{u} : SSet.{u + 2}).op.δ 0 (SSet.yonedaEquiv (edgeOp f)) := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const]
      rw [htgt, yonedaEquiv_edgeOp]
      exact (opObjEquiv_symm_δ (1 : Fin 2) (SSet.yonedaEquiv f)).symm
    let τ : (rTop.{u} : SSet.{u + 2}) _⦋2⦌ := SSet.opObjEquiv (SSet.yonedaEquiv τOp)
    have hτ₂ : (rTop.{u} : SSet.{u + 2}).δ 2 τ = eg.edge := by
      apply SSet.opObjEquiv.symm.injective
      rw [opObjEquiv_symm_δ, Equiv.symm_apply_apply]
      have h := congrArg SSet.yonedaEquiv hτOp₀
      rw [stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_edgeOp, Equiv.apply_symm_apply] at h
      exact h
    have hτ₁ : (rTop.{u} : SSet.{u + 2}).δ 1 τ = (Edge.id vX).edge := by
      apply SSet.opObjEquiv.symm.injective
      rw [opObjEquiv_symm_δ, Equiv.symm_apply_apply]
      have h := congrArg SSet.yonedaEquiv hτOp₁
      rw [stdSimplex.yonedaEquiv_δ_comp] at h
      have hconst1 : SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv.symm vX) :
          (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op) =
          SSet.opObjEquiv.symm (Edge.id vX).edge := by
        rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
          SSet.yonedaEquiv_const]
        change SSet.opObjEquiv.symm ((rTop.{u} : SSet.{u + 2}).map
          (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op vX) = _
        have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ (0 : Fin 1) := by
          ext k; fin_cases k <;> rfl
        rw [hrev]; rfl
      exact h.trans hconst1
    let sEdge : Edge vY vX := Edge.mk ((rTop.{u} : SSet.{u + 2}).δ 0 τ)
      (by
        have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτ₂
        have h12 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 2 τ) =
            (rTop.{u} : SSet.{u + 2}).δ 1 ((rTop.{u} : SSet.{u + 2}).δ 0 τ) :=
          ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)) τ
        rw [← h12, h1, eg.tgt_eq])
      (by
        have h1 := congrArg ((rTop.{u} : SSet.{u + 2}).δ 0) hτ₁
        have h12 : (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 1 τ) =
            (rTop.{u} : SSet.{u + 2}).δ 0 ((rTop.{u} : SSet.{u + 2}).δ 0 τ) :=
          ConcreteCategory.congr_hom ((rTop.{u} : SSet.{u + 2}).δ_comp_δ (show (0 : Fin 2) ≤ 0 from le_rfl)) τ
        rw [← h12, h1, (Edge.id vX).tgt_eq])
    have hs : homMk eg ≫ homMk sEdge = 𝟙 _ := by
      have hc := HomotopyCategory.homMk_comp_homMk
        ({ simplex := τ, d₂ := hτ₂, d₀ := rfl, d₁ := hτ₁ } : Edge.CompStruct eg sEdge (Edge.id vX))
      exact hc.trans (HomotopyCategory.homMk_id vX)
    obtain ⟨ψ, hψ⟩ := exists_geometricMorphism_edgePushforward sEdge
    have hIdPush : AreHomotopic (𝟙 (vertexCarrier vX.1)) (g'.pushforward ≫ ψ.pushforward) := by
      have h := (homMk_comp_homMk_rTop_iff eg sEdge (Edge.id vX)).1
        (hs.trans (HomotopyCategory.homMk_id vX).symm)
      rw [edgePushforward_id, heg, ← hψ] at h
      exact h
    have hIdInv : AreHomotopic (ψ.inverseImage ≫ g'.inverseImage) (𝟙 (vertexCarrier vX.1)) :=
      ((g'.comp ψ).adjunction.of_areHomotopic_right hIdPush.symm).areHomotopic_of_commonRightAdjoint
        (isQuasicategoryLeftAdjoint_id_of_isInfinityTopos φ.sourceTopos)
    rw [GeometricMorphism.isAlgebraic_iff]
    intro x
    obtain ⟨i⟩ := hIdInv.nonempty_iso_app x
    have hmem : φ.imageObjects (HomotopyCategory.mk
        (g'.inverseImage.app (op ⦋0⦌) (ψ.inverseImage.app (op ⦋0⦌) x))) := by
      have key : ∀ (Y' : SSet.{u + 1}) (eY : Y' = (φ.image : SSet.{u + 1})) (y : Y' _⦋0⦌),
          φ.imageObjects (HomotopyCategory.mk
            ((eY.symm ▸ g : GeometricMorphism.{u, u + 1} (vertexCarrier vX.1) Y').inverseImage.app
              (op ⦋0⦌) y)) := by
        rintro _ rfl y
        rw [hgInv]
        exact (mem_fullSubcategory_obj_zero _ _).1 y.property
      exact key _ hY_eq _
    exact φ.imageObjects.prop_of_iso i hmem

/-! ### Section 6: HTT Proposition 6.3.6.4 (Part (2) and Combined Statement) -/

/-- **General limit stability of algebraic geometric morphisms in `RTop`.**
For any simplicial set `K : SSet.{u + 2}` and any limit diagram
`q : Δ⁰ ⋆ K ⟶ Fun(Δ¹, rTop.{u})`, if every diagram vertex `q(x)` (`x ∈ K₀`) is algebraic, then
the cone-point edge `q(0)` is also algebraic. -/
theorem mem_rTopAlgebraicEdges_of_isLimitDiagram {K : SSet.{u + 2}}
    {q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})}
    (hq : IsLimitDiagram q)
    (h : ∀ x : K _⦋0⦌,
      edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) x)) ∈
        rTopAlgebraicEdges.{u}) :
    edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ∈
      rTopAlgebraicEdges.{u} := by
  rw [rTopAlgebraicEdges_eq_rightOrthogonal] at h ⊢
  intro g hg
  exact isOrthogonal_of_isLimitDiagram_right_of_eval
    (isLimitDiagram_arrowEndpoint_zero hq)
    (isLimitDiagram_arrowEndpoint_one_of_exists_isInitial ⟨_, isInitial_trivialToposRTopVertex.{u}⟩ hq)
    (fun x ↦ h x g hg)

/-- **[HTT Proposition 6.3.6.4(2)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654).**
The collection of algebraic geometric morphisms of ∞-topoi is stable under filtered limits in
`Fun(Δ¹, RTop)`: for any filtered simplicial set `C` and any limit diagram
`q : Δ⁰ ⋆ Cᵒᵖ ⟶ Fun(Δ¹, rTop.{u})` whose diagram vertices `q(α)` are algebraic, the limit
geometric morphism `q(0)` is algebraic. -/
theorem mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram {C : SSet.{u + 2}}
    (_hC : IsFiltered C)
    {q : simplicialJoin (Δ[0] : SSet.{u + 2}) C.op ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})}
    (hq : IsLimitDiagram q)
    (h : ∀ α : C.op _⦋0⦌,
      edgeOfArrowVertex (q.app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α)) ∈
        rTopAlgebraicEdges.{u}) :
    edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) ∈
      rTopAlgebraicEdges.{u} :=
  mem_rTopAlgebraicEdges_of_isLimitDiagram hq h

/-- Direct `GeometricMorphism.IsAlgebraic` form of `mem_rTopAlgebraicEdges_of_isLimitDiagram`. -/
theorem isAlgebraic_of_isLimitDiagram {K : SSet.{u + 2}}
    {q : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶
      (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})}
    (hq : IsLimitDiagram q)
    (h : ∀ x : K _⦋0⦌,
      edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) x)) ∈
        rTopAlgebraicEdges.{u})
    {X Y : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} X Y)
    (hf : geometricMorphismEdge f =
      edgeOfArrowVertex (q.app (op ⦋0⦌)
        ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) :
    f.IsAlgebraic :=
  (geometricMorphismEdge_mem_rTopAlgebraicEdges_iff f).1
    (hf.symm ▸ mem_rTopAlgebraicEdges_of_isLimitDiagram hq h)

/-- **[HTT Proposition 6.3.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654)
(combined statement, Parts (1) and (2)).**
1. Every étale geometric morphism between ∞-topoi is algebraic.
2. The collection of algebraic geometric morphisms of ∞-topoi is stable under filtered limits in
   `Fun(Δ¹, RTop)`. -/
theorem proposition_6_3_6_4 :
    (∀ {X Y : SSet.{u + 1}} (π : GeometricMorphism.{u, u + 1} X Y),
      π.IsEtale → π.IsAlgebraic) ∧
    (∀ {C : SSet.{u + 2}} (_ : IsFiltered C)
      {q : simplicialJoin (Δ[0] : SSet.{u + 2}) C.op ⟶
        (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})},
      IsLimitDiagram q →
      (∀ α : C.op _⦋0⦌,
        edgeOfArrowVertex (q.app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌) α)) ∈
          rTopAlgebraicEdges.{u}) →
      edgeOfArrowVertex (q.app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 2}) C.op).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) ∈
        rTopAlgebraicEdges.{u}) :=
  ⟨fun _ hπ ↦ hπ.isAlgebraic, fun hC _ hq h ↦
    mem_rTopAlgebraicEdges_of_isFiltered_isLimitDiagram hC hq h⟩

end ProperGeometricMorphisms

end

end HigherToposTheory
